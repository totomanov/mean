//! Pre-proof Library Gravity Map and Bridge-Theorem Radar (`mean radar`).
//!
//! Reads unsolved `theorem`/`lemma` (and open `have ... := by sorry`) headers
//! from a `.lean` file, extracts their hypothesis and conclusion token shapes,
//! and queries the symbol index in parallel to surface:
//! 1. Top Mathlib/project bridge theorems matching `context -> goal`.
//! 2. Carrier-type API density ("library gravity") flagging sparse carriers.

use super::index::{
    count_carrier_density, query_radar_bridges, save_search_index, search_index_cache_path,
};
use super::{SearchHit, load_olean_env_for_index};
use anyhow::{Context, Result};
use rustc_hash::FxHashSet;
use serde::{Deserialize, Serialize};
use std::fmt::Write as _;
use std::fs;
use std::path::Path;
use std::time::Instant;

/// Carrier type theorem density in the indexed environment.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct CarrierGravity {
    pub carrier: String,
    pub theorem_count: usize,
    pub sparse: bool,
}

/// Bridge-theorem radar results for one theorem, lemma, or open `have` subgoal.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct TargetRadar {
    pub name: String,
    pub kind: String,
    pub line: u32,
    pub has_sorry: bool,
    pub hyp_tokens: Vec<String>,
    pub concl_tokens: Vec<String>,
    pub bridge_strength: f64,
    pub bridges: Vec<SearchHit>,
}

/// Full pre-proof radar report for a `.lean` file.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct RadarReport {
    pub file: String,
    pub elapsed_ms: f64,
    pub carriers: Vec<CarrierGravity>,
    pub targets: Vec<TargetRadar>,
}

/// Extracted declaration target before index lookup.
#[derive(Clone, Debug)]
pub(crate) struct ParsedTarget {
    pub name: String,
    pub kind: String,
    pub line: u32,
    pub has_sorry: bool,
    pub hyp_tokens: Vec<String>,
    pub concl_tokens: Vec<String>,
    pub carriers: Vec<String>,
}

/// Ensure the symbol index cache exists for `project_root` and return its path.
pub fn ensure_search_index(project_root: &Path) -> Result<std::path::PathBuf> {
    let cache_path = search_index_cache_path(project_root);
    if !cache_path.is_file() {
        let env = load_olean_env_for_index(project_root)?;
        let _ = save_search_index(&env, &cache_path)?;
    }
    Ok(cache_path)
}

/// Analyze a `.lean` file against the symbol index and return its pre-proof library-gravity
/// and bridge-theorem radar report.
pub fn radar_for_file(project_root: &Path, file: &Path, limit: usize) -> Result<RadarReport> {
    let t0 = Instant::now();
    let content =
        fs::read_to_string(file).with_context(|| format!("failed to read {}", file.display()))?;
    let cache_path = ensure_search_index(project_root)?;
    radar_for_source(&content, &file.to_string_lossy(), &cache_path, limit, t0)
}

/// Run radar analysis over in-memory Lean source against an existing symbol index file.
pub fn radar_for_source(
    content: &str,
    display_path: &str,
    index_path: &Path,
    limit: usize,
    t0: Instant,
) -> Result<RadarReport> {
    let parsed = extract_radar_targets(content);

    let mut all_carriers: Vec<String> = Vec::new();
    let mut seen_c: FxHashSet<String> = FxHashSet::default();
    for t in &parsed {
        for c in &t.carriers {
            if seen_c.insert(c.clone()) {
                all_carriers.push(c.clone());
            }
        }
    }
    all_carriers.truncate(12);

    let carrier_counts = count_carrier_density(index_path, &all_carriers)?;
    let mut carriers: Vec<CarrierGravity> = carrier_counts
        .into_iter()
        .filter(|(_, cnt)| *cnt > 0)
        .map(|(carrier, theorem_count)| CarrierGravity {
            carrier,
            theorem_count,
            sparse: theorem_count < 400,
        })
        .collect();
    carriers.sort_by_key(|c| c.theorem_count);

    let per_target_limit = limit.clamp(1, 20);
    let mut targets = Vec::with_capacity(parsed.len());
    for t in parsed {
        let bridges =
            query_radar_bridges(index_path, &t.hyp_tokens, &t.concl_tokens, per_target_limit)
                .unwrap_or_default();
        let top_n = bridges.len().min(3);
        let bridge_strength = if top_n == 0 {
            0.0
        } else {
            bridges.iter().take(top_n).map(|h| h.score).sum::<f64>() / (top_n as f64)
        };
        targets.push(TargetRadar {
            name: t.name,
            kind: t.kind,
            line: t.line,
            has_sorry: t.has_sorry,
            hyp_tokens: t.hyp_tokens,
            concl_tokens: t.concl_tokens,
            bridge_strength,
            bridges,
        });
    }

    Ok(RadarReport {
        file: display_path.to_string(),
        elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
        carriers,
        targets,
    })
}

/// Format a [`RadarReport`] into concise, scannable plain text for terminals and agents.
#[must_use]
pub fn format_radar_report(report: &RadarReport) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "[mean radar] {} — {} target(s) analyzed in {:.1}ms",
        report.file,
        report.targets.len(),
        report.elapsed_ms
    );

    if !report.carriers.is_empty() {
        let _ = write!(out, "\nLibrary gravity (Mathlib theorems per carrier):");
        for c in &report.carriers {
            let tag = if c.sparse {
                " [SPARSE — consider lifting]"
            } else {
                ""
            };
            let _ = write!(
                out,
                "\n  {:20} {:>6} theorem(s){tag}",
                c.carrier, c.theorem_count
            );
        }
        out.push('\n');
    }

    for t in &report.targets {
        let status = if t.has_sorry {
            "open sorry"
        } else {
            "complete"
        };
        let _ = writeln!(
            out,
            "\n{} {} (line {}, {status}) [bridge_score={:.0}]:",
            t.kind, t.name, t.line, t.bridge_strength
        );
        if !t.hyp_tokens.is_empty() || !t.concl_tokens.is_empty() {
            let _ = writeln!(
                out,
                "  shape: [{}] -> [{}]",
                t.hyp_tokens.join(", "),
                t.concl_tokens.join(", ")
            );
        }
        if t.bridges.is_empty() {
            let _ = writeln!(
                out,
                "  (no direct bridge theorems found — try `mean search \"<hyp> -> <concl>\"`)"
            );
        } else {
            for hit in &t.bridges {
                let sig = truncate_sig(&hit.signature, 110);
                let _ = writeln!(out, "  - {} : {sig}", hit.name);
            }
        }
    }

    out
}

fn truncate_sig(s: &str, max_chars: usize) -> String {
    let mut chars = s.chars();
    let prefix: String = chars.by_ref().take(max_chars).collect();
    if chars.next().is_some() {
        format!("{prefix}…")
    } else {
        prefix
    }
}

/// Parse unsolved `theorem`/`lemma` blocks and open `have ... : T := by sorry` subgoals.
pub(crate) fn extract_radar_targets(content: &str) -> Vec<ParsedTarget> {
    let cleaned = strip_lean_comments_preserving_lines(content);
    let lines: Vec<&str> = cleaned.lines().collect();

    let mut top_targets: Vec<ParsedTarget> = Vec::new();
    let mut have_targets: Vec<ParsedTarget> = Vec::new();

    // 1. Find top-level theorem / lemma declarations and their spans.
    let mut decl_starts: Vec<(usize, &str, String)> = Vec::new();
    for (idx, line) in lines.iter().enumerate() {
        if line.starts_with(' ') || line.starts_with('\t') {
            continue;
        }
        let trimmed = line.trim();
        let rest = trimmed
            .strip_prefix("private ")
            .or_else(|| trimmed.strip_prefix("protected "))
            .unwrap_or(trimmed);
        let (kind, after) = if let Some(r) = rest.strip_prefix("theorem ") {
            ("theorem", r)
        } else if let Some(r) = rest.strip_prefix("lemma ") {
            ("lemma", r)
        } else if let Some(r) = rest.strip_prefix("example ") {
            ("example", r)
        } else {
            continue;
        };
        let name = if kind == "example" {
            format!("example@L{}", idx + 1)
        } else {
            after
                .split(|c: char| c.is_whitespace() || matches!(c, '(' | '{' | '[' | ':'))
                .next()
                .unwrap_or("")
                .trim()
                .to_string()
        };
        if !name.is_empty() {
            decl_starts.push((idx, kind, name));
        }
    }

    for (pos, &(start_idx, kind, ref name)) in decl_starts.iter().enumerate() {
        let end_idx = decl_starts
            .get(pos + 1)
            .map_or(lines.len(), |&(next_i, _, _)| next_i);
        let block = lines[start_idx..end_idx].join("\n");
        let has_sorry = contains_word(&block, "sorry");

        if let Some((hyp_part, concl_part)) = split_decl_header(&block) {
            let (hyp_tokens, hyp_carriers) = extract_source_tokens(&hyp_part);
            let (concl_tokens, concl_carriers) = extract_source_tokens(&concl_part);
            let mut carriers = hyp_carriers;
            for c in concl_carriers {
                if !carriers.contains(&c) {
                    carriers.push(c);
                }
            }
            top_targets.push(ParsedTarget {
                name: name.clone(),
                kind: kind.to_string(),
                line: u32::try_from(start_idx + 1).unwrap_or(u32::MAX),
                has_sorry,
                hyp_tokens,
                concl_tokens,
                carriers,
            });
        }
    }

    // 2. Also capture open `have <name> : <type> := by sorry` subgoals (for skeletons).
    for (idx, line) in lines.iter().enumerate() {
        let trimmed = line.trim();
        let Some(after) = trimmed.strip_prefix("have ") else {
            continue;
        };
        // Gather up to 4 continuation lines until `:=` to handle multi-line `have` statements.
        let mut snippet = after.to_string();
        let mut end_l = idx;
        while !snippet.contains(":=") && end_l + 1 < lines.len() && end_l < idx + 4 {
            end_l += 1;
            snippet.push(' ');
            snippet.push_str(lines[end_l].trim());
        }
        // Check if this `have` body is an open `sorry` (on same line or immediate next indented line).
        let after_assign = snippet.split_once(":=").map_or("", |(_, r)| r);
        let next_line_sorry = lines
            .get(end_l + 1)
            .is_some_and(|l| l.trim() == "sorry" || l.trim().starts_with("sorry "));
        let is_open_sorry = contains_word(after_assign, "sorry") || next_line_sorry;
        if !is_open_sorry {
            continue;
        }
        let Some((lhs, _)) = snippet.split_once(":=") else {
            continue;
        };
        let Some((hname_raw, ty_part)) = lhs.split_once(':') else {
            continue;
        };
        let hname = hname_raw.split_whitespace().next().unwrap_or("have");
        let (concl_tokens, carriers) = extract_source_tokens(ty_part);
        // Inherit enclosing theorem's hypotheses for richer bridge scoring.
        let enclosing_hyps = top_targets
            .iter()
            .rev()
            .find(|t| (t.line as usize) <= idx + 1)
            .map(|t| t.hyp_tokens.clone())
            .unwrap_or_default();
        have_targets.push(ParsedTarget {
            name: hname.to_string(),
            kind: "have".to_string(),
            line: u32::try_from(idx + 1).unwrap_or(u32::MAX),
            has_sorry: true,
            hyp_tokens: enclosing_hyps,
            concl_tokens,
            carriers,
        });
    }

    // Prefer unsolved targets when any exist; otherwise inspect all top-level theorems.
    let any_open_top = top_targets.iter().any(|t| t.has_sorry);
    let mut out: Vec<ParsedTarget> = if any_open_top {
        top_targets.into_iter().filter(|t| t.has_sorry).collect()
    } else {
        top_targets
    };
    out.extend(have_targets);
    out
}

/// Split a `theorem`/`lemma` header before `:=` into `(hypotheses_text, conclusion_text)`
/// at the last top-level `:` (depth 0 outside `()`, `{}`, `[]`, `⦃⦄`).
fn split_decl_header(block: &str) -> Option<(String, String)> {
    // Handle `example (...) : ... := by` where `example` has no name before parameters.
    let mut header = block.split(":=").next()?;
    if let Some(rest) = header.trim_start().strip_prefix("example") {
        header = rest;
    }
    let bytes = header.as_bytes();
    let mut depth = 0i32;
    let mut last_colon: Option<usize> = None;
    let mut i = 0usize;
    while i < bytes.len() {
        let ch = header[i..].chars().next()?;
        match ch {
            '(' | '{' | '[' | '⦃' => depth += 1,
            ')' | '}' | ']' | '⦄' => depth = (depth - 1).max(0),
            ':' if depth == 0 => {
                // Skip `:=` (already split) and `::`.
                let next_ch = header[i + ch.len_utf8()..].chars().next();
                if next_ch != Some(':') && next_ch != Some('=') {
                    last_colon = Some(i);
                }
            }
            _ => {}
        }
        i += ch.len_utf8();
    }
    let colon_pos = last_colon?;
    let before = header[..colon_pos].to_string();
    let after = header[colon_pos + 1..].to_string();
    Some((before, after))
}

/// Extract normalized mathematical head tokens and carrier type names from Lean source text.
pub fn extract_source_tokens(src: &str) -> (Vec<String>, Vec<String>) {
    let mut tokens: Vec<String> = Vec::new();
    let mut seen: FxHashSet<String> = FxHashSet::default();
    let mut carriers: Vec<String> = Vec::new();
    let mut seen_c: FxHashSet<String> = FxHashSet::default();

    let mut push_tok = |s: &str| {
        if tokens.len() < 12 && seen.insert(s.to_ascii_lowercase()) {
            tokens.push(s.to_string());
        }
    };
    let mut push_carrier = |s: &str| {
        if carriers.len() < 8 && seen_c.insert(s.to_string()) {
            carriers.push(s.to_string());
        }
    };

    // Map Lean Unicode math notation to canonical symbol index tokens.
    if src.contains('∫') {
        if src.contains("..") {
            push_tok("intervalIntegral");
            push_carrier("intervalIntegral");
        } else {
            push_tok("MeasureTheory.integral");
            push_carrier("MeasureTheory.integral");
        }
    }
    if src.contains("∑'") {
        push_tok("tsum");
        push_carrier("tsum");
    } else if src.contains('∑') {
        push_tok("Finset.sum");
        push_carrier("Finset");
    }
    if src.contains('∏') {
        push_tok("Finset.prod");
        push_carrier("Finset");
    }
    if src.contains("[X]") {
        push_tok("Polynomial");
        push_carrier("Polynomial");
    }
    if src.contains("^[") {
        push_tok("Function.iterate");
    }
    if src.contains('‖') {
        push_tok("norm");
    }
    if src.contains('ᵀ') {
        push_tok("Matrix.transpose");
    }
    if src.contains("''") {
        push_tok("Set.image");
    }
    if src.contains('∣') {
        push_tok("Dvd");
    }
    if src.contains('∈') {
        push_tok("Mem");
    }
    if src.contains('⊆') {
        push_tok("Subset");
    }

    // Scan dotted/bare identifiers.
    let mut i = 0usize;
    let bytes = src.as_bytes();
    while i < bytes.len() {
        let ch = src[i..].chars().next().unwrap_or(' ');
        if ch.is_alphabetic() || ch == '_' {
            let start = i;
            i += ch.len_utf8();
            while i < bytes.len() {
                let c2 = src[i..].chars().next().unwrap_or(' ');
                if c2.is_alphanumeric() || matches!(c2, '_' | '.' | '\'') {
                    i += c2.len_utf8();
                } else {
                    break;
                }
            }
            let raw = src[start..i].trim_matches('.');
            if raw.is_empty() {
                continue;
            }
            // Strip local-binder dot chains like `f.eval`, `Q.det`, `p.Prime`, `S.card`.
            let ident = normalize_source_ident(raw);
            if is_source_noise(ident) {
                continue;
            }
            let first_upper = ident.chars().next().is_some_and(char::is_uppercase);
            if first_upper && !is_basic_scalar_carrier(ident) {
                push_carrier(ident);
            }
            if first_upper || ident.contains('.') || ident.len() >= 3 {
                push_tok(ident);
            }
        } else {
            i += ch.len_utf8();
        }
    }

    // Add relational fallback if conclusion has `=`, `≠`, `<`, `≤` without specific head yet.
    drop(push_tok);
    drop(push_carrier);
    if tokens.is_empty() {
        let rel = if src.contains('≠') {
            Some("Ne")
        } else if src.contains('↔') {
            Some("Iff")
        } else if src.contains('=') {
            Some("Eq")
        } else if src.contains('<') || src.contains('>') {
            Some("LT")
        } else if src.contains('≤') || src.contains('≥') {
            Some("LE")
        } else {
            None
        };
        if let Some(r) = rel {
            tokens.push(r.to_string());
        }
    }

    (tokens, carriers)
}

fn normalize_source_ident(raw: &str) -> &str {
    // Strip field projections off single-letter or short lowercase variable names
    // (`P.map` -> `map`, `p.Prime` -> `Prime`, `A.charpoly` -> `charpoly`, `(Q - 1).det` -> `det`).
    if let Some((head, tail)) = raw.split_once('.')
        && (head.len() == 1
            || (head.chars().next().is_some_and(char::is_lowercase) && head.len() <= 3))
    {
        return tail;
    }
    raw
}

fn is_basic_scalar_carrier(s: &str) -> bool {
    matches!(
        s,
        "Nat"
            | "Int"
            | "Real"
            | "Rat"
            | "Complex"
            | "ℕ"
            | "ℤ"
            | "ℝ"
            | "ℚ"
            | "ℂ"
            | "Fin"
            | "Prop"
            | "Type"
            | "Bool"
            | "Eq"
            | "Ne"
            | "LT"
            | "LE"
            | "Iff"
    )
}

fn is_source_noise(s: &str) -> bool {
    if s.chars().count() <= 2 && !matches!(s, "pi" | "Eq" | "Ne" | "LT" | "LE") {
        return true;
    }
    if s.starts_with("putnam_") || s.starts_with("milestone") {
        return true;
    }
    // Common Lean keywords, ubiquitous scalar carriers, and hypothesis variable names.
    if matches!(
        s,
        "theorem"
            | "lemma"
            | "def"
            | "noncomputable"
            | "private"
            | "protected"
            | "where"
            | "by"
            | "fun"
            | "let"
            | "have"
            | "show"
            | "from"
            | "with"
            | "in"
            | "at"
            | "match"
            | "if"
            | "then"
            | "else"
            | "do"
            | "sorry"
            | "Prop"
            | "Type"
            | "Sort"
            | "Nat"
            | "Int"
            | "Real"
            | "Rat"
            | "Complex"
            | "Fin"
            | "True"
            | "False"
            | "and"
            | "not"
            | "npos"
            | "qpos"
            | "qodd"
            | "altb"
            | "fneg"
            | "fgcont"
            | "fgimg"
            | "fgint"
    ) {
        return true;
    }
    // Skip typical local hypothesis names (`h...` followed by uppercase or digits or short lowercase).
    let bytes = s.as_bytes();
    bytes.first() == Some(&b'h')
        && bytes.len() <= 8
        && !s.contains('.')
        && !matches!(s, "hasDerivAt" | "hasFDerivAt")
}

fn contains_word(haystack: &str, word: &str) -> bool {
    let bytes = haystack.as_bytes();
    let w = word.as_bytes();
    if w.is_empty() || w.len() > bytes.len() {
        return false;
    }
    let is_id = |b: u8| b.is_ascii_alphanumeric() || b == b'_';
    let mut i = 0usize;
    while i + w.len() <= bytes.len() {
        if &bytes[i..i + w.len()] == w {
            let left_ok = i == 0 || !is_id(bytes[i - 1]);
            let right_ok = i + w.len() == bytes.len() || !is_id(bytes[i + w.len()]);
            if left_ok && right_ok {
                return true;
            }
        }
        i += 1;
    }
    false
}

/// Strip `--` line comments and nested `/- ... -/` block comments while preserving newlines.
pub(crate) fn strip_lean_comments_preserving_lines(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    let bytes = src.as_bytes();
    let mut i = 0usize;
    let mut block_depth = 0usize;
    let mut in_line_comment = false;

    while i < bytes.len() {
        if in_line_comment {
            if bytes[i] == b'\n' {
                in_line_comment = false;
                out.push('\n');
            }
            i += 1;
            continue;
        }
        if block_depth > 0 {
            if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
                block_depth += 1;
                i += 2;
            } else if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'/' {
                block_depth -= 1;
                i += 2;
            } else {
                if bytes[i] == b'\n' {
                    out.push('\n');
                }
                i += 1;
            }
            continue;
        }
        if i + 1 < bytes.len() && bytes[i] == b'-' && bytes[i + 1] == b'-' {
            in_line_comment = true;
            i += 2;
            continue;
        }
        if i + 1 < bytes.len() && bytes[i] == b'/' && bytes[i + 1] == b'-' {
            block_depth = 1;
            i += 2;
            continue;
        }
        let ch = src[i..].chars().next().unwrap_or(' ');
        out.push(ch);
        i += ch.len_utf8();
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::search::save_search_index;
    use mean_core::{BinderInfo, ConstantInfo, Environment, NameId};

    #[test]
    fn radar_extracts_bridge_and_carrier_gravity() {
        let mut env = Environment::new();
        let matrix = env.names.intern_dotted("Matrix");
        let charpoly = env.names.intern_dotted("Matrix.charpoly");
        let det = env.names.intern_dotted("Matrix.det");
        let eq = env.names.intern_dotted("Eq");
        let real = env.names.intern_dotted("Real");
        let ratfunc = env.names.intern_dotted("RatFunc");

        let real_t = env.terms.mk_const(real, vec![]);
        let mat_t = env.terms.mk_const(matrix, vec![]);
        let cp_c = env.terms.mk_const(charpoly, vec![]);
        let cp_a = env.terms.mk_app(cp_c, mat_t);
        let det_c = env.terms.mk_const(det, vec![]);
        let det_a = env.terms.mk_app(det_c, mat_t);
        let eq_c0 = env.terms.mk_const(eq, vec![]);
        let eq_c1 = env.terms.mk_app(eq_c0, real_t);
        let eq_c2 = env.terms.mk_app(eq_c1, det_a);
        let eq_c = env.terms.mk_app(eq_c2, det_a);
        let hyp_0 = env.terms.mk_app(eq_c0, mat_t);
        let hyp_1 = env.terms.mk_app(hyp_0, cp_a);
        let hyp = env.terms.mk_app(hyp_1, cp_a);
        let ty = env
            .terms
            .mk_forall(NameId::ANON, BinderInfo::Default, hyp, eq_c);
        let thm = env.names.intern_dotted("Matrix.det_eq_of_charpoly_eq");
        env.constants.insert(
            thm,
            ConstantInfo::Theorem {
                name: thm,
                level_params: vec![],
                ty,
                val: None,
            },
        );
        let rf_t = env.terms.mk_const(ratfunc, vec![]);
        let rf_thm = env.names.intern_dotted("RatFunc.trivial_eq");
        env.constants.insert(
            rf_thm,
            ConstantInfo::Theorem {
                name: rf_thm,
                level_params: vec![],
                ty: env
                    .terms
                    .mk_forall(NameId::ANON, BinderInfo::Default, rf_t, eq_c),
                val: None,
            },
        );

        let idx_path =
            std::env::temp_dir().join(format!("mean-radar-test-{}.idx", std::process::id()));
        save_search_index(&env, &idx_path).expect("save symbol index");

        let src = "
import Mathlib
theorem demo_mat
    (A B : Matrix (Fin n) (Fin n) ℝ)
    (hcp : Matrix.charpoly A = Matrix.charpoly B) :
    (A).det = (B).det := by
  sorry
";
        let report =
            radar_for_source(src, "demo.lean", &idx_path, 5, Instant::now()).expect("radar");
        assert_eq!(report.targets.len(), 1);
        assert_eq!(report.targets[0].name, "demo_mat");
        assert!(
            report.targets[0]
                .bridges
                .iter()
                .any(|h| h.name == "Matrix.det_eq_of_charpoly_eq"),
            "expected bridge theorem in radar hits: {:?}",
            report.targets[0].bridges
        );
        assert!(
            report
                .carriers
                .iter()
                .any(|c| c.carrier == "Matrix" && c.sparse)
        );

        let _ = fs::remove_file(&idx_path);
    }
}
