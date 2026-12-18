//! `sorry` locator and domain-agnostic mechanical repair candidate generator.

use super::apply::contains_word;
use super::spans::{find_top_level_proof_spans, leading_ws, strip_line_comment};
use super::{LineEditKind, RepairCandidate};
use crate::lean_pool::LeanDiag;
use crate::search::{query_mmap_search_index, search_index_cache_path};
use std::path::Path;

#[must_use]
pub fn find_sorry_lines(text: &str) -> Vec<usize> {
    let lines: Vec<&str> = text.split_inclusive('\n').collect();
    let top_spans = find_top_level_proof_spans(&lines);
    let mut out = Vec::new();

    for sp in top_spans {
        for (idx, line) in lines
            .iter()
            .enumerate()
            .take(sp.body_end)
            .skip(sp.body_start)
        {
            let code = strip_line_comment(line).trim();
            if code == "sorry" && leading_ws(line).len() >= 2 {
                out.push(idx);
            }
        }
    }
    out
}

fn is_structural_or_binder_line(code: &str) -> bool {
    let blocked_prefixes = [
        "theorem ",
        "lemma ",
        "def ",
        "abbrev ",
        "private ",
        "protected ",
        "noncomputable ",
        "instance ",
        "structure ",
        "class ",
        "inductive ",
        "import ",
        "open ",
        "section",
        "namespace",
        "end",
        "variable",
        "universe",
        "attribute",
        "set_option",
        "have ",
        "let ",
        "obtain ",
        "rcases ",
        "cases ",
        "induction ",
        "intro",
        "match ",
        "calc",
        "where",
        "if ",
        "else",
        "for ",
        "while ",
        "·",
        "|",
    ];
    if blocked_prefixes.iter().any(|p| code.starts_with(p)) {
        return true;
    }
    code.is_empty()
        || code.ends_with(":= by")
        || code.ends_with(" by")
        || code.ends_with("=>")
        || code.ends_with(":=")
        || code.ends_with("where")
        || code.ends_with('{')
        || code.ends_with('}')
        || code == "by"
}

fn flip_simple_rw(code: &str) -> Option<String> {
    let rest = code.strip_prefix("rw [")?;
    let inner = rest.strip_suffix(']')?.trim();
    if inner.is_empty() || inner.contains(',') {
        return None;
    }
    if let Some(stripped) = inner.strip_prefix('←').or_else(|| inner.strip_prefix("<-")) {
        Some(format!("rw [{}]", stripped.trim()))
    } else {
        Some(format!("rw [← {inner}]"))
    }
}

fn extract_missing_symbol_from_msg(msg: &str) -> Option<String> {
    let lower = msg.to_ascii_lowercase();
    for marker in [
        "unknown identifier",
        "unknown constant",
        "does not contain",
        "invalid field",
    ] {
        if let Some(pos) = lower.find(marker) {
            let after = msg[pos + marker.len()..].trim_start();
            let extracted = if let Some(r) = after.strip_prefix('`') {
                r.split('`').next()
            } else if let Some(r) = after.strip_prefix('\'') {
                r.split('\'').next()
            } else if let Some(r) = after.strip_prefix('‘') {
                r.split('’').next()
            } else {
                None
            };
            if let Some(sym) = extracted.map(str::trim).filter(|s| !s.is_empty()) {
                return Some(sym.to_string());
            }
        }
    }
    None
}

/// A column-aware tactic slice inside a single source line (handles standalone tactic lines,
/// inline `have ... := by ...; ...`, `| case => ...; ...`, `· ...; ...`, and `(by ...)`).
#[derive(Clone, Debug, PartialEq, Eq)]
struct TacticSlice<'a> {
    seg_start: usize,
    seg_end: usize,
    prev_semi: Option<usize>,
    is_whole_line: bool,
    code: &'a str,
}

fn utf16_col_to_byte(line: &str, col_u16: u32) -> usize {
    let mut u16_pos = 0u32;
    for (byte_idx, ch) in line.char_indices() {
        if u16_pos >= col_u16 {
            return byte_idx;
        }
        u16_pos += ch.len_utf16() as u32;
    }
    line.len()
}

fn extract_tactic_slice(line_no_nl: &str, col_0: u32) -> Option<TacticSlice<'_>> {
    let indent_len = leading_ws(line_no_nl).len();
    if indent_len < 2 {
        return None;
    }
    let code_all = strip_line_comment(line_no_nl);
    if code_all.len() <= indent_len {
        return None;
    }
    let trimmed_all = code_all[indent_len..].trim();
    if trimmed_all.is_empty() || trimmed_all.starts_with("--") || trimmed_all.starts_with("/-") {
        return None;
    }

    let col_byte = utf16_col_to_byte(code_all, col_0).clamp(indent_len, code_all.len());
    let bytes = code_all.as_bytes();

    // Detect if `col_byte` lies inside an inline `(by ...)` expression.
    let mut paren_stack: Vec<usize> = Vec::new();
    let mut inner_by: Option<(usize, usize)> = None;
    let mut i = indent_len;
    while i < code_all.len() {
        match bytes[i] {
            b'(' => paren_stack.push(i),
            b')' => {
                if let Some(open_pos) = paren_stack.pop()
                    && open_pos < col_byte
                    && col_byte <= i
                {
                    let inner = &code_all[open_pos + 1..i];
                    if let Some(rest) = inner.trim_start().strip_prefix("by ") {
                        let by_offset = inner.len() - rest.len();
                        let start = open_pos + 1 + by_offset;
                        if start <= col_byte {
                            inner_by = Some((start, i));
                        }
                    }
                }
            }
            _ => {}
        }
        i += 1;
    }

    let (region_start, region_end) = inner_by.unwrap_or((indent_len, code_all.len()));

    let mut seg_start = region_start;
    let mut prev_semi: Option<usize> = None;
    let mut seg_end = region_end;
    let mut depth: i32 = 0;

    let mut pos = region_start;
    while pos < region_end {
        let rest = &code_all[pos..region_end];
        let Some(ch) = rest.chars().next() else {
            break;
        };
        match ch {
            '(' | '[' | '{' | '⟨' => depth += 1,
            ')' | ']' | '}' | '⟩' => depth = (depth - 1).max(0),
            ';' if depth == 0 => {
                if pos < col_byte {
                    prev_semi = Some(pos);
                    seg_start = pos + 1;
                } else {
                    seg_end = pos;
                    break;
                }
            }
            '·' if depth == 0 && pos <= col_byte => {
                prev_semi = None;
                seg_start = pos + '·'.len_utf8();
            }
            ':' if depth == 0 && pos < col_byte && rest.starts_with(":= by") => {
                let after_by = pos + ":= by".len();
                let next_ok = code_all
                    .as_bytes()
                    .get(after_by)
                    .is_none_or(u8::is_ascii_whitespace);
                if next_ok && after_by <= col_byte {
                    prev_semi = None;
                    seg_start = after_by;
                    pos = after_by;
                    continue;
                }
            }
            '=' if depth == 0 && pos < col_byte && rest.starts_with("=>") => {
                let after_arrow = pos + 2;
                if after_arrow <= col_byte {
                    prev_semi = None;
                    seg_start = after_arrow;
                    pos = after_arrow;
                    continue;
                }
            }
            _ => {}
        }
        pos += ch.len_utf8();
    }

    while seg_start < seg_end && code_all.as_bytes()[seg_start].is_ascii_whitespace() {
        seg_start += 1;
    }
    while seg_end > seg_start && code_all.as_bytes()[seg_end - 1].is_ascii_whitespace() {
        seg_end -= 1;
    }
    if seg_start >= seg_end {
        return None;
    }

    let is_whole_line = seg_start == indent_len && seg_end == code_all.len() && inner_by.is_none();
    Some(TacticSlice {
        seg_start,
        seg_end,
        prev_semi,
        is_whole_line,
        code: &code_all[seg_start..seg_end],
    })
}

fn last_top_level_semicolon(code_all: &str, indent_len: usize) -> Option<usize> {
    let mut depth: i32 = 0;
    let mut last_semi = None;
    for (idx, ch) in code_all.char_indices() {
        if idx < indent_len {
            continue;
        }
        match ch {
            '(' | '[' | '{' | '⟨' => depth += 1,
            ')' | ']' | '}' | '⟩' => depth = (depth - 1).max(0),
            ';' if depth == 0 => last_semi = Some(idx),
            _ => {}
        }
    }
    last_semi
}

fn replace_slice_in_line(line_no_nl: &str, start: usize, end: usize, replacement: &str) -> String {
    let mut out = String::with_capacity(line_no_nl.len() + replacement.len());
    out.push_str(&line_no_nl[..start]);
    out.push_str(replacement);
    out.push_str(&line_no_nl[end..]);
    out
}

/// Find the last tactic line and body indentation of a multi-line `:= by` / `by` block
/// starting at 0-based `header_idx`. Returns `Some((last_tac_idx, body_indent))`.
fn find_by_block_end(full_lines: &[&str], header_idx: usize) -> Option<(usize, String)> {
    let header = *full_lines.get(header_idx)?;
    let code = strip_line_comment(header);
    if !(code.ends_with(":= by") || code.ends_with(" by") || code == "by") {
        return None;
    }
    let mut header_indent = leading_ws(header).len();
    let trimmed_header = header[header_indent..].trim_start();
    if !trimmed_header.starts_with("have ")
        && !trimmed_header.starts_with("have:")
        && !trimmed_header.starts_with("theorem ")
        && !trimmed_header.starts_with("lemma ")
        && !trimmed_header.starts_with("by")
    {
        // Multi-line `have`/`theorem` header where `:= by` sits on a more-indented continuation
        // line: walk backwards up to 8 lines to find the true layout anchor indentation.
        let mut k = header_idx;
        let limit = header_idx.saturating_sub(8);
        while k > limit {
            k -= 1;
            let prev = full_lines[k];
            if prev.trim().is_empty() {
                break;
            }
            let p_ws = leading_ws(prev).len();
            if p_ws < header_indent {
                header_indent = p_ws;
            }
            let p_tr = prev[p_ws..].trim_start();
            if p_tr.starts_with("have ")
                || p_tr.starts_with("have:")
                || p_tr.starts_with("theorem ")
                || p_tr.starts_with("lemma ")
                || p_tr.starts_with("private ")
                || p_tr.starts_with("protected ")
            {
                break;
            }
        }
    }
    let mut j = header_idx + 1;
    while j < full_lines.len() {
        let l = full_lines[j];
        if !l.trim().is_empty() && leading_ws(l).len() <= header_indent {
            break;
        }
        j += 1;
    }
    while j > header_idx + 1 && full_lines[j - 1].trim().is_empty() {
        j -= 1;
    }
    if j <= header_idx + 1 {
        return None;
    }
    let last_idx = j - 1;
    let last_line = full_lines[last_idx];
    let last_ws = leading_ws(last_line);
    let last_trimmed = last_line[last_ws.len()..].trim_start();
    // If the last line starts with a bullet `· `, align the appended closer inside the bullet.
    let body_indent = if last_trimmed.starts_with("· ") || last_trimmed.starts_with("·\t") {
        format!("{last_ws}  ")
    } else {
        last_ws.to_string()
    };
    Some((last_idx, body_indent))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum GoalDomain {
    BitVecOrBool,
    AnalysisOrTopology,
    RealOrComplex,
    General,
}

fn classify_goal_domain(goal: &str) -> GoalDomain {
    if goal.contains("BitVec")
        || goal.contains("UInt8")
        || goal.contains("UInt16")
        || goal.contains("UInt32")
        || goal.contains("UInt64")
        || goal.contains("UInt256")
        || goal.contains("Bool")
        || goal.contains("&&")
        || goal.contains("||")
        || goal.contains("^^^")
        || goal.contains("<<<")
        || goal.contains(">>>")
    {
        return GoalDomain::BitVecOrBool;
    }
    if goal.contains("Continuous")
        || goal.contains("Measurable")
        || goal.contains("AEMeasurable")
        || goal.contains("Differentiable")
        || goal.contains("Integrable")
        || goal.contains("Tendsto")
        || goal.contains("IsOpen")
        || goal.contains("IsClosed")
        || goal.contains("IsCompact")
    {
        return GoalDomain::AnalysisOrTopology;
    }
    if goal.contains('ℝ')
        || goal.contains('ℂ')
        || goal.contains('ℚ')
        || goal.contains("Real")
        || goal.contains("Complex")
        || goal.contains("Rat")
    {
        return GoalDomain::RealOrComplex;
    }
    GoalDomain::General
}

fn classify_goal_domain_from_context(err_msg: &str, error_goal: Option<&str>) -> GoalDomain {
    let full = if err_msg.contains('⊢') {
        err_msg
    } else if let Some(g) = error_goal {
        g
    } else {
        err_msg
    };

    let (hyps, goal) = match full.rsplit_once('⊢') {
        Some((h, g)) => (h, g),
        None => ("", full),
    };

    // 1. Explicit domain markers in the conclusion (`⊢ ...`) always win.
    let direct = classify_goal_domain(goal);
    if direct != GoalDomain::General {
        return direct;
    }

    // 2. Otherwise inspect ONLY hypothesis lines declaring variables referenced in the conclusion
    //    (so `x : ℝ ⊢ x ^ 2 ≥ 0` routes to `RealOrComplex`, while an unrelated `x : ℝ` above
    //    `a b : ℕ ⊢ a + b = b + a` stays `General`!).
    let mut relevant_hyp_types = String::new();
    for line in hyps.lines() {
        let Some((lhs, rhs)) = line.split_once(':') else {
            continue;
        };
        let referenced = lhs.split_whitespace().any(|var| {
            let v = var.trim_matches(|c: char| !c.is_alphanumeric() && c != '_');
            !v.is_empty() && contains_word(goal, v)
        });
        if referenced {
            relevant_hyp_types.push_str(rhs);
            relevant_hyp_types.push('\n');
        }
    }
    classify_goal_domain(&relevant_hyp_types)
}

/// Choose a compact, domain-agnostic Lean 4 meta-automation ladder routed by the active goal
/// conclusion (`⊢ ...`) and the types of variables actually referenced in that conclusion.
fn domain_agnostic_closers(err_msg: &str, error_goal: Option<&str>) -> Vec<&'static str> {
    match classify_goal_domain_from_context(err_msg, error_goal) {
        GoalDomain::BitVecOrBool => {
            vec!["bv_decide", "decide", "omega", "grind", "simp_all", "aesop"]
        }
        GoalDomain::AnalysisOrTopology => vec![
            "fun_prop",
            "continuity",
            "measurability",
            "aesop",
            "simp_all",
            "grind",
        ],
        GoalDomain::RealOrComplex => vec![
            "linarith",
            "nlinarith",
            "ring",
            "field_simp; ring",
            "positivity",
            "norm_num",
            "gcongr",
            "push_cast; ring",
            "grind",
            "simp_all",
            "aesop",
        ],
        GoalDomain::General => vec![
            "omega",
            "linarith",
            "ring",
            "push_cast; ring",
            "norm_num",
            "positivity",
            "nlinarith",
            "grind",
            "simp_all",
            "aesop",
        ],
    }
}

/// Choose a compact, goal-routed ladder of closing tactics for an `unsolved goals` error.
fn unsolved_goal_closers(err_msg: &str, error_goal: Option<&str>) -> Vec<&'static str> {
    let mut closers = domain_agnostic_closers(err_msg, error_goal);
    closers.truncate(7);
    closers
}

/// Generate a tightly-gated, column-aware list of concrete single-line repair candidates for a
/// Lean diagnostic (or a `sorry` hole when `diag` is `None`).
///
/// Supports multi-line `:= by` block-end closer insertion for `unsolved goals` when `full_lines`
/// is supplied via [`repair_candidates_in_file`].
#[must_use]
pub fn repair_candidates_for_line(
    line: &str,
    line_idx: usize,
    diag: Option<&LeanDiag>,
    error_goal: Option<&str>,
    project_root: Option<&Path>,
    allow_oracle: bool,
) -> Vec<RepairCandidate> {
    // Construct a minimal slice only for single-line callers/tests.
    repair_candidates_in_file(
        &[line],
        0,
        line_idx,
        diag,
        error_goal,
        project_root,
        allow_oracle,
    )
}

/// File-aware version of [`repair_candidates_for_line`] that can also append closing tactics at
/// the end of multi-line `:= by` blocks when Lean reports `unsolved goals` at the `by` token.
pub fn repair_candidates_in_file(
    full_lines: &[&str],
    slice_idx: usize,
    actual_line_idx: usize,
    diag: Option<&LeanDiag>,
    error_goal: Option<&str>,
    project_root: Option<&Path>,
    allow_oracle: bool,
) -> Vec<RepairCandidate> {
    let Some(&line) = full_lines.get(slice_idx) else {
        return Vec::new();
    };
    let line_no_nl = line.trim_end_matches(['\r', '\n']);
    let indent = leading_ws(line_no_nl);
    let code_all = strip_line_comment(line_no_nl);
    let trimmed_all = code_all[indent.len()..].trim();
    if trimmed_all.is_empty() || trimmed_all.starts_with("--") || trimmed_all.starts_with("/-") {
        return Vec::new();
    }

    let mut out: Vec<RepairCandidate> = Vec::new();
    let mut push_edit = |target_idx: usize, edit: LineEditKind, label: String, is_oracle: bool| {
        if let LineEditKind::Replace(ref s) = edit
            && target_idx == actual_line_idx
            && s == line_no_nl
        {
            return;
        }
        if !out
            .iter()
            .any(|c| c.line_idx == target_idx && c.edit == edit)
        {
            out.push(RepairCandidate {
                line_idx: target_idx,
                edit,
                label,
                is_try_this_oracle: is_oracle,
            });
        }
    };
    let mut push_full_line = |new_line: String, label: String, is_oracle: bool| {
        push_edit(
            actual_line_idx,
            LineEditKind::Replace(new_line),
            label,
            is_oracle,
        );
    };

    // Case 0: `sorry` hole auto-fill via domain-agnostic Lean 4 meta-automation!
    if diag.is_none() && indent.len() >= 2 && trimmed_all == "sorry" {
        for t in domain_agnostic_closers("", error_goal) {
            push_full_line(format!("{indent}{t}"), format!("`{t}`"), false);
        }
        if allow_oracle {
            push_full_line(format!("{indent}exact?"), "`exact?`".to_string(), true);
            push_full_line(format!("{indent}apply?"), "`apply?`".to_string(), true);
        }
        return out;
    }

    let Some(err) = diag else {
        return out;
    };
    if err.severity != 1 {
        return out;
    }

    let lower = err.message.to_ascii_lowercase();

    // Case 0.5: `unsolved goals` at a `:= by` / `by` block header (multi-line OR inline `by`)!
    // Lean 4 reports `unsolved goals` on the `by` token of the enclosing `have`/`theorem` block.
    // When <= 2 goals remain, appending a fast closer at the end of that `by` block kills
    // multi-turn arithmetic/cast/ring loops in ~150ms!
    if lower.contains("unsolved goals") && err.message.matches('⊢').count() <= 2 {
        // 0.5a: Multi-line `:= by` / `by` block -> insert closer line after the block's last tactic!
        if let Some((last_rel_idx, body_indent)) = find_by_block_end(full_lines, slice_idx) {
            let last_actual_idx = actual_line_idx + (last_rel_idx - slice_idx);
            let closers = unsolved_goal_closers(&err.message, error_goal);
            for cand in closers {
                push_edit(
                    last_actual_idx,
                    LineEditKind::InsertAfter(format!("{body_indent}{cand}")),
                    format!("append `{cand}` at end of block"),
                    false,
                );
            }
            if allow_oracle {
                push_edit(
                    last_actual_idx,
                    LineEditKind::InsertAfter(format!("{body_indent}exact?")),
                    "append `exact?` at end of block".to_string(),
                    true,
                );
            }
            return out;
        }

        // 0.5b: Inline `(by ...)` or single-line `... := by <tac>` -> append `; <cand>`!
        if indent.len() >= 2 {
            let col_byte = utf16_col_to_byte(code_all, err.col).clamp(indent.len(), code_all.len());
            let closers = unsolved_goal_closers(&err.message, error_goal);

            // Check if `col_byte` is at/inside an inline `(by ...)`.
            let bytes = code_all.as_bytes();
            let mut paren_stack: Vec<usize> = Vec::new();
            let mut inline_by_close: Option<usize> = None;
            for (i, &b) in bytes.iter().enumerate().skip(indent.len()) {
                if b == b'(' {
                    paren_stack.push(i);
                } else if b == b')'
                    && let Some(open_pos) = paren_stack.pop()
                    && open_pos <= col_byte
                    && col_byte <= i
                    && code_all[open_pos + 1..i].trim_start().starts_with("by ")
                {
                    inline_by_close = Some(i);
                }
            }

            if let Some(close_pos) = inline_by_close {
                for cand in closers {
                    let new_line = replace_slice_in_line(
                        line_no_nl,
                        close_pos,
                        close_pos,
                        &format!("; {cand}"),
                    );
                    push_full_line(new_line, format!("append `; {cand}`"), false);
                }
                if allow_oracle {
                    let new_line =
                        replace_slice_in_line(line_no_nl, close_pos, close_pos, "; exact?");
                    push_full_line(new_line, "append `; exact?`".to_string(), true);
                }
                return out;
            } else if code_all.contains(":= by ") {
                let end_pos = code_all.len();
                for cand in closers {
                    let new_line =
                        replace_slice_in_line(line_no_nl, end_pos, end_pos, &format!("; {cand}"));
                    push_full_line(new_line, format!("append `; {cand}`"), false);
                }
                if allow_oracle {
                    let new_line = replace_slice_in_line(line_no_nl, end_pos, end_pos, "; exact?");
                    push_full_line(new_line, "append `; exact?`".to_string(), true);
                }
                return out;
            }
        }
    }

    if indent.len() < 2 {
        return out;
    }

    // Case 1: `No goals to be solved` — handles BOTH standalone lines AND inline `; ring` / `; rfl`!
    if lower.contains("no goals to be solved") {
        if let Some(slice) = extract_tactic_slice(line_no_nl, err.col) {
            if let Some(semi_pos) = slice.prev_semi {
                let truncated = line_no_nl[..semi_pos].trim_end().to_string();
                let pruned_tac = slice.code;
                push_full_line(
                    truncated,
                    format!("prune redundant `; {pruned_tac}` (goal already closed)"),
                    false,
                );
                return out;
            }
            if slice.is_whole_line && !is_structural_or_binder_line(slice.code) {
                out.push(RepairCandidate {
                    line_idx: actual_line_idx,
                    edit: LineEditKind::Delete,
                    label: "prune redundant tactic (goal already closed)".to_string(),
                    is_try_this_oracle: false,
                });
                return out;
            }
        }
        if let Some(last_semi) = last_top_level_semicolon(code_all, indent.len()) {
            let truncated = line_no_nl[..last_semi].trim_end().to_string();
            let tail = code_all[last_semi + 1..].trim();
            push_full_line(
                truncated,
                format!("prune redundant `; {tail}` (goal already closed)"),
                false,
            );
        }
        return out;
    }

    // Hard zero-overhead reject for non-repairable structural/elaboration errors.
    if lower.contains("expected token")
        || lower.contains("unexpected token")
        || lower.contains("invalid `⟨")
        || lower.contains("insufficient number of fields")
        || lower.contains("function expected at")
        || lower.contains("application type mismatch")
        || lower.contains("failed to create binder")
        || lower.contains("ambiguous term")
        || lower.contains("invalid argument:")
        || lower.contains("tactic `rcases` failed")
        || lower.contains("tactic 'rcases' failed")
        || lower.contains("tactic `obtain` failed")
        || lower.contains("tactic 'obtain' failed")
    {
        return out;
    }

    // Case 2: Unknown identifier / invalid field -> probe top-2 symbol index matches directly!
    if (lower.contains("unknown identifier")
        || lower.contains("unknown constant")
        || lower.contains("invalid field"))
        && let Some(root) = project_root
        && let Some(missing) = extract_missing_symbol_from_msg(&err.message)
    {
        let cache_path = search_index_cache_path(root);
        if cache_path.is_file()
            && let Ok(resp) = query_mmap_search_index(&cache_path, &missing, 3)
        {
            let short = missing.rsplit('.').next().unwrap_or(&missing);
            let needle = if code_all.contains(&missing) {
                missing.as_str()
            } else if code_all.contains(short) {
                short
            } else {
                ""
            };
            if !needle.is_empty() {
                for hit in resp.hits.into_iter().take(2) {
                    let cand_line = line_no_nl.replacen(needle, &hit.name, 1);
                    if cand_line != line_no_nl {
                        push_full_line(cand_line, format!("`{needle}` → `{}`", hit.name), false);
                    }
                }
            }
        }
        return out;
    }

    let Some(slice) = extract_tactic_slice(line_no_nl, err.col) else {
        return out;
    };
    let code = slice.code;
    let mut push_slice = |tactic: String, label: String, is_oracle: bool| {
        if tactic == code {
            return;
        }
        let full = replace_slice_in_line(line_no_nl, slice.seg_start, slice.seg_end, &tactic);
        push_full_line(full, label, is_oracle);
    };

    // Case 3: `No applicable extensionality theorem` / ext on non-equality
    if lower.contains("extensionality") && code.starts_with("ext") {
        for t in ["funext", "Fin.ext", "Subtype.ext", "Set.ext", "congr 1"] {
            push_slice(t.to_string(), format!("`{t}`"), false);
        }
        return out;
    }

    // Case 4: `failed to synthesize` for generic `Fact _` / `NeZero _` instances
    if lower.contains("failed to synthesize") {
        if err.message.contains("Fact") && !is_structural_or_binder_line(code) {
            push_slice(
                format!("haveI : Fact _ := ⟨by assumption⟩; {code}"),
                "synthesize `Fact _`".to_string(),
                false,
            );
        } else if err.message.contains("NeZero") && !is_structural_or_binder_line(code) {
            push_slice(
                format!("haveI : NeZero _ := ⟨by positivity⟩; {code}"),
                "synthesize `NeZero _`".to_string(),
                false,
            );
            push_slice(
                format!("haveI : NeZero _ := ⟨by omega⟩; {code}"),
                "synthesize `NeZero _`".to_string(),
                false,
            );
        }
        return out;
    }

    // Case 5: `Tactic 'rewrite' failed` -> flip direction, `erw`, `simp only`, `push_cast; rw`
    if (lower.contains("rewrite") || lower.contains("did not find an occurrence"))
        && code.starts_with("rw [")
    {
        if let Some(flipped) = flip_simple_rw(code) {
            push_slice(flipped.clone(), format!("`{flipped}`"), false);
        }
        if let Some(rest) = code.strip_prefix("rw ") {
            push_slice(format!("erw {rest}"), format!("`erw {rest}`"), false);
            push_slice(
                format!("simp only {rest}"),
                format!("`simp only {rest}`"),
                false,
            );
            push_slice(
                format!("push_cast; {code}"),
                format!("`push_cast; {code}`"),
                false,
            );
        }
        return out;
    }

    // Case 6: `Type mismatch` ONLY on `exact <term>` (5 fast bridge variants)
    if lower.contains("type mismatch") {
        if let Some(term) = code.strip_prefix("exact ").map(str::trim)
            && !term.is_empty()
        {
            for (cand, lbl) in [
                (
                    format!("exact ({term}).symm"),
                    format!("`exact ({term}).symm`"),
                ),
                (format!("exact ({term}).le"), format!("`exact ({term}).le`")),
                (
                    format!("exact_mod_cast {term}"),
                    format!("`exact_mod_cast {term}`"),
                ),
                (
                    format!("simpa using {term}"),
                    format!("`simpa using {term}`"),
                ),
                (format!("linarith [{term}]"), format!("`linarith [{term}]`")),
            ] {
                push_slice(cand, lbl, false);
            }
        }
        return out;
    }

    // Case 7: Strict whitelist for closing-tactic failures (compact 4-5 tactic ladders!).
    let is_closing_tactic_error = lower.contains("linarith failed")
        || lower.contains("nlinarith failed")
        || lower.contains("omega could not prove")
        || lower.contains("ring failed")
        || lower.contains("failed to prove positivity")
        || lower.contains("made no progress")
        || lower.contains("tactic `rfl` failed")
        || lower.contains("tactic 'rfl' failed")
        || lower.contains("unsolved goals");

    if !is_closing_tactic_error || is_structural_or_binder_line(code) {
        return out;
    }

    if lower.contains("unsolved goals") {
        let ok_closers = [
            "simp",
            "ring",
            "linarith",
            "nlinarith",
            "omega",
            "norm_num",
            "positivity",
            "rfl",
            "field_simp",
            "gcongr",
            "push_cast",
            "norm_cast",
            "decide",
            "aesop",
        ];
        if !ok_closers.iter().any(|c| code.starts_with(c)) {
            return out;
        }
    }

    let domain = classify_goal_domain_from_context(&err.message, error_goal);
    let ladder: Vec<&'static str> = match domain {
        GoalDomain::BitVecOrBool => vec!["bv_decide", "decide", "omega", "grind", "simp_all"],
        GoalDomain::AnalysisOrTopology => {
            vec!["fun_prop", "continuity", "measurability", "aesop", "grind"]
        }
        _ if code.starts_with("linarith") || code.starts_with("positivity") => vec![
            "nlinarith",
            "positivity",
            "field_simp; ring",
            "gcongr",
            "grind",
        ],
        _ if code.starts_with("omega") => {
            vec!["linarith", "norm_num", "grind", "simp_all", "aesop"]
        }
        _ if code.starts_with("ring") || code.starts_with("rfl") => vec![
            "field_simp; ring",
            "push_cast; ring",
            "norm_num",
            "grind",
            "simp_all",
        ],
        _ if code.starts_with("simp") => {
            if domain == GoalDomain::RealOrComplex {
                vec!["simp_all", "grind", "norm_num", "ring", "aesop"]
            } else {
                vec!["simp_all", "grind", "norm_num", "omega", "aesop"]
            }
        }
        _ => domain_agnostic_closers(&err.message, error_goal)
            .into_iter()
            .take(5)
            .collect(),
    };

    for cand in ladder {
        push_slice(cand.to_string(), format!("`{cand}`"), false);
    }
    if allow_oracle {
        push_slice("exact?".to_string(), "`exact?`".to_string(), true);
        push_slice("apply?".to_string(), "`apply?`".to_string(), true);
    }

    out
}
