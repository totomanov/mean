//! Top-level `theorem`/`lemma` and nested `have ... : T := by` span detection,
//! downstream `sorry`-elision, and sound prefix truncation.

use super::{ELISION_MIN_DOWNSTREAM_LINES, ProofBodySpan};

pub(super) fn leading_ws(line: &str) -> &str {
    let no_nl = line.trim_end_matches(['\r', '\n']);
    let len = no_nl.len() - no_nl.trim_start_matches([' ', '\t']).len();
    &no_nl[..len]
}

pub(super) fn is_col0_non_blank(line: &str) -> bool {
    !line.trim().is_empty() && !line.starts_with(' ') && !line.starts_with('\t')
}

pub(super) fn is_top_level_command_start(line: &str) -> bool {
    if !is_col0_non_blank(line) {
        return false;
    }
    let trimmed = line.trim_start();
    [
        "theorem ",
        "lemma ",
        "def ",
        "abbrev ",
        "private ",
        "protected ",
        "noncomputable ",
        "partial ",
        "unsafe ",
        "structure ",
        "inductive ",
        "class ",
        "instance ",
        "example ",
        "axiom ",
        "opaque ",
        "section",
        "namespace ",
        "end",
        "open ",
        "variable ",
        "variables ",
        "universe ",
        "universes ",
        "attribute ",
        "set_option ",
        "import ",
        "export ",
        "syntax ",
        "macro ",
        "elab ",
        "notation ",
        "infix",
        "prefix",
        "postfix",
        "declare_syntax_cat ",
        "initialize ",
        "builtin_initialize ",
        "@[",
        "#",
    ]
    .iter()
    .any(|kw| trimmed.starts_with(kw))
}

fn is_top_level_proof_decl_start(line: &str) -> bool {
    if line.starts_with(' ') || line.starts_with('\t') {
        return false;
    }
    let trimmed = line.trim_start();
    [
        "theorem ",
        "lemma ",
        "private theorem ",
        "private lemma ",
        "protected theorem ",
        "protected lemma ",
    ]
    .iter()
    .any(|kw| trimmed.starts_with(kw))
}

pub(super) fn strip_line_comment(line: &str) -> &str {
    line.split("--").next().unwrap_or(line).trim_end()
}

/// Locate top-level `theorem` / `lemma` tactic-proof body spans (`:= by\n  ...`).
///
/// Supports multi-line Lean 4 headers whose binders (`(n : ℕ)`, `[Group G]`, `{x : α}`) or
/// `: Prop := by` lines start at column 0 (standard in `PutnamBench` and Mathlib).
#[must_use]
pub fn find_top_level_proof_spans(lines: &[&str]) -> Vec<ProofBodySpan> {
    let mut spans = Vec::new();
    let mut i = 0usize;

    while i < lines.len() {
        if !is_top_level_proof_decl_start(lines[i]) {
            i += 1;
            continue;
        }

        let header_line = i;
        let mut by_line = None;
        let mut j = i;
        while j < lines.len() {
            if j > i && is_top_level_command_start(lines[j]) {
                break;
            }
            let code = strip_line_comment(lines[j]);
            if code.ends_with(":= by") || code == ":= by" {
                by_line = Some(j);
                break;
            }
            if code.ends_with(":=") {
                // Handle `theorem foo ... :=\n  by\n    ...`
                let mut k = j + 1;
                while k < lines.len() && strip_line_comment(lines[k]).trim().is_empty() {
                    k += 1;
                }
                if k < lines.len() && strip_line_comment(lines[k]).trim() == "by" {
                    by_line = Some(k);
                }
                break;
            }
            if code.contains(":=") {
                break;
            }
            j += 1;
        }

        let Some(by_idx) = by_line else {
            i += 1;
            continue;
        };

        let body_start = by_idx + 1;
        let mut body_end = body_start;
        while body_end < lines.len() {
            if is_col0_non_blank(lines[body_end]) {
                break;
            }
            body_end += 1;
        }
        while body_end > body_start && lines[body_end - 1].trim().is_empty() {
            body_end -= 1;
        }

        if body_end > body_start {
            let body_indent = lines[body_start..body_end]
                .iter()
                .find(|l| !l.trim().is_empty())
                .map(|l| leading_ws(l).to_string())
                .filter(|w| !w.is_empty())
                .unwrap_or_else(|| "  ".to_string());
            spans.push(ProofBodySpan {
                header_line,
                body_start,
                body_end,
                body_indent,
                is_top_level: true,
            });
            i = body_end;
        } else {
            i = by_idx + 1;
        }
    }

    spans
}

/// Locate explicitly-typed `have ... : T := by\n    ...` tactic blocks inside top-level
/// `theorem`/`lemma` bodies.
///
/// In Lean 4, `have x : T := v; b` elaborates to `(fun x : T => b) v` — `v` is completely
/// invisible to `b` (unlike `let`). Only `have` blocks with an explicit `: ` type annotation
/// before `:= by` and a cleanly layout-indented body are returned, so eliding the body to
/// `sorry` preserves the exact local context and types for every subsequent line.
#[must_use]
pub fn find_have_proof_spans(lines: &[&str]) -> Vec<ProofBodySpan> {
    let top_spans = find_top_level_proof_spans(lines);
    let mut out = Vec::new();

    for top in &top_spans {
        let mut i = top.body_start;
        while i < top.body_end {
            let line = lines[i];
            let ws = leading_ws(line);
            let trimmed = line[ws.len()..].trim_start();

            if !trimmed.starts_with("have ") && !trimmed.starts_with("have:") {
                i += 1;
                continue;
            }

            let have_indent_len = ws.len();
            let mut has_colon = false;
            let mut by_line = None;
            let mut j = i;

            while j < top.body_end {
                let code = strip_line_comment(lines[j]);
                if j > i {
                    if lines[j].trim().is_empty() {
                        break;
                    }
                    let j_ws = leading_ws(lines[j]).len();
                    if j_ws <= have_indent_len {
                        break;
                    }
                }
                if let Some((before_assign, _)) = code.split_once(":=") {
                    if before_assign.contains(':') {
                        has_colon = true;
                    }
                    if code.ends_with(":= by") || code == ":= by" {
                        by_line = Some(j);
                    }
                    break;
                } else if code.contains(':') {
                    has_colon = true;
                }
                j += 1;
            }

            let Some(by_idx) = by_line.filter(|_| has_colon) else {
                i += 1;
                continue;
            };

            let body_start = by_idx + 1;
            let mut body_end = body_start;
            while body_end < top.body_end {
                let l = lines[body_end];
                if !l.trim().is_empty() && leading_ws(l).len() <= have_indent_len {
                    break;
                }
                body_end += 1;
            }
            while body_end > body_start && lines[body_end - 1].trim().is_empty() {
                body_end -= 1;
            }

            if body_end > body_start {
                let body_indent = lines[body_start..body_end]
                    .iter()
                    .find(|l| !l.trim().is_empty())
                    .map(|l| leading_ws(l).to_string())
                    .filter(|w| w.len() > have_indent_len)
                    .unwrap_or_else(|| format!("{ws}  "));
                out.push(ProofBodySpan {
                    header_line: i,
                    body_start,
                    body_end,
                    body_indent,
                    is_top_level: false,
                });
                // Skip past this `have` body so we only collect outermost `have` siblings
                // (never overlapping spans).
                i = body_end;
            } else {
                i = by_idx + 1;
            }
        }
    }

    out
}

/// Replace `spans` (sorted, non-overlapping) with `<body_indent>sorry\n` while keeping the
/// **exact same number of lines** (padding remaining lines in each elided body with blank lines)
/// so every line number in the entire file remains 100% unchanged!
pub(super) fn elide_spans_preserving_line_numbers(
    lines: &[&str],
    spans: &[&ProofBodySpan],
) -> String {
    let mut out = String::with_capacity(lines.iter().map(|l| l.len()).sum());
    let mut span_idx = 0usize;
    let mut line_idx = 0usize;

    while line_idx < lines.len() {
        if let Some(sp) = spans.get(span_idx)
            && line_idx == sp.body_start
        {
            out.push_str(&sp.body_indent);
            out.push_str("sorry\n");
            for _ in (sp.body_start + 1)..sp.body_end {
                out.push('\n');
            }
            line_idx = sp.body_end;
            span_idx += 1;
        } else {
            out.push_str(lines[line_idx]);
            line_idx += 1;
        }
    }
    out
}

/// Build a fast-fail prefix-truncated version of `new_full_text` when an edit touches code
/// strictly above >= [`ELISION_MIN_DOWNSTREAM_LINES`] lines of downstream proof code.
///
/// Unlike body-only `sorry` elision (which still forces Lean to elaborate every downstream `let`,
/// `have` type annotation, and tail tactic in a `sorry`-tainted context), true prefix truncation
/// terminates the enclosing `theorem`/`lemma` right after the edited block with
/// `<body_indent>all_goals sorry\n` and drops everything below. Every line strictly before
/// `cutoff_line` is 100% byte-identical and retains its exact line numbers.
///
/// Returns `Some((truncated_text, cutoff_line_1based))`.
#[must_use]
pub fn maybe_elide_downstream_proofs(
    old_full_text: &str,
    new_full_text: &str,
) -> Option<(String, u32)> {
    if old_full_text == new_full_text {
        return None;
    }
    let old_lines: Vec<&str> = old_full_text.split_inclusive('\n').collect();
    let new_lines: Vec<&str> = new_full_text.split_inclusive('\n').collect();
    if new_lines.len() < ELISION_MIN_DOWNSTREAM_LINES {
        return None;
    }

    let min_len = old_lines.len().min(new_lines.len());
    let mut prefix = 0usize;
    while prefix < min_len && old_lines[prefix] == new_lines[prefix] {
        prefix += 1;
    }
    let mut suffix = 0usize;
    while prefix + suffix < old_lines.len()
        && prefix + suffix < new_lines.len()
        && old_lines[old_lines.len() - 1 - suffix] == new_lines[new_lines.len() - 1 - suffix]
    {
        suffix += 1;
    }

    let new_changed_end = new_lines.len() - suffix;
    let last_changed_line = new_changed_end.saturating_sub(1).max(prefix);

    truncate_below_line(&new_lines, last_changed_line)
        .or_else(|| elide_below_line(&new_lines, last_changed_line))
}

/// Truncate `new_lines` cleanly after the smallest enclosing block containing `after_line_0`
/// (0-based), emitting `<top.body_indent>all_goals sorry\n` to close the enclosing theorem and
/// dropping all downstream lines whenever >= [`ELISION_MIN_DOWNSTREAM_LINES`] lines are skipped.
///
/// Returns `Some((truncated_text, cutoff_line_1based))`.
#[must_use]
pub fn truncate_below_line(new_lines: &[&str], after_line_0: usize) -> Option<(String, u32)> {
    let top_spans = find_top_level_proof_spans(new_lines);
    let have_spans = find_have_proof_spans(new_lines);

    // Case A: `after_line_0` lies inside a top-level `theorem`/`lemma` tactic body.
    if let Some(top) = top_spans
        .iter()
        .find(|sp| after_line_0 >= sp.header_line && after_line_0 < sp.body_end)
    {
        // Only truncate inside a tactic body (not inside a multi-line header before `:= by`).
        if after_line_0 < top.body_start {
            // Edited the theorem header itself: keep full declaration header + `all_goals sorry`?
            // No, we want to check the edited header + its proof, only dropping *later* decls.
            let dropped = new_lines.len().saturating_sub(top.body_end);
            if dropped >= ELISION_MIN_DOWNSTREAM_LINES {
                let text = new_lines[..top.body_end].concat();
                let cutoff_1 = (top.body_end as u32).saturating_add(1);
                return Some((text, cutoff_1));
            }
            return None;
        }

        let top_indent_len = top.body_indent.len();
        // Find the clean statement boundary `trunc_idx` strictly after `after_line_0`:
        // 1. If inside an outermost `have ... : T := by` block, cut at `hs.body_end`.
        // 2. Otherwise walk forward to the first non-continuation line at `indent <= top_indent_len`.
        let trunc_idx = if let Some(hs) = have_spans
            .iter()
            .find(|h| after_line_0 >= h.header_line && after_line_0 < h.body_end)
        {
            hs.body_end
        } else {
            let mut k = after_line_0 + 1;
            while k < top.body_end {
                let l = new_lines[k];
                let trimmed = l.trim();
                if !trimmed.is_empty() && !trimmed.starts_with("--") {
                    let ind = leading_ws(l).len();
                    let is_cont = trimmed.starts_with('|')
                        || trimmed.starts_with("·")
                        || trimmed.starts_with("where")
                        || trimmed.starts_with("else")
                        || trimmed.starts_with("in ")
                        || trimmed == "in";
                    if ind <= top_indent_len && !is_cont {
                        break;
                    }
                }
                k += 1;
            }
            k
        };

        let dropped = new_lines.len().saturating_sub(trunc_idx);
        if dropped < ELISION_MIN_DOWNSTREAM_LINES {
            return None;
        }

        let mut text = new_lines[..trunc_idx].concat();
        if !text.ends_with('\n') {
            text.push('\n');
        }
        text.push_str(&top.body_indent);
        text.push_str("all_goals sorry\n");
        let cutoff_1 = (trunc_idx as u32).saturating_add(1);
        return Some((text, cutoff_1));
    }

    // Case B: `after_line_0` is outside any top-level theorem body (e.g., editing a helper `def`
    // above later theorems). Drop all top-level commands starting strictly after `after_line_0`.
    let mut k = after_line_0 + 1;
    while k < new_lines.len() {
        if is_top_level_command_start(new_lines[k]) {
            break;
        }
        k += 1;
    }
    let dropped = new_lines.len().saturating_sub(k);
    if dropped < ELISION_MIN_DOWNSTREAM_LINES {
        return None;
    }
    let text = new_lines[..k].concat();
    let cutoff_1 = (k as u32).saturating_add(1);
    Some((text, cutoff_1))
}

/// Elide all non-overlapping `theorem`/`lemma` and `have ... : T := by` proof bodies whose
/// header starts strictly after `after_line_0` (0-based), preserving exact line numbers.
#[must_use]
pub fn elide_below_line(new_lines: &[&str], after_line_0: usize) -> Option<(String, u32)> {
    let top_spans = find_top_level_proof_spans(new_lines);
    let have_spans = find_have_proof_spans(new_lines);

    // Pick downstream top-level spans first, plus downstream `have` spans inside whichever
    // top-level declaration contains `after_line_0` (strictly non-overlapping!).
    let mut chosen: Vec<&ProofBodySpan> = Vec::new();
    for sp in &top_spans {
        if sp.header_line > after_line_0 {
            chosen.push(sp);
        }
    }
    for hs in &have_spans {
        if hs.header_line > after_line_0
            && !chosen
                .iter()
                .any(|t| hs.header_line >= t.header_line && hs.body_end <= t.body_end)
        {
            chosen.push(hs);
        }
    }
    chosen.sort_by_key(|sp| sp.header_line);

    let elided_lines: usize = chosen.iter().map(|sp| sp.body_end - sp.body_start).sum();
    if elided_lines < ELISION_MIN_DOWNSTREAM_LINES {
        return None;
    }

    let first_elided_header_1based = (chosen[0].header_line as u32).saturating_add(1);
    let elided_text = elide_spans_preserving_line_numbers(new_lines, &chosen);
    Some((elided_text, first_elided_header_1based))
}

/// Build an isolated version of `full_text` optimized for probing a single failing line
/// `target_line_0`: uses true prefix truncation strictly **below** `target_line_0` so Lean 4
/// reuses 100% of warm snapshots above `target_line_0` and skips all downstream `let`/`have`
/// typeclass elaboration.
#[must_use]
pub fn elide_below_for_probe(full_text: &str, target_line_0: usize) -> Option<String> {
    let lines: Vec<&str> = full_text.split_inclusive('\n').collect();
    truncate_below_line(&lines, target_line_0)
        .or_else(|| elide_below_line(&lines, target_line_0))
        .map(|(text, _)| text)
}
