//! Type-mismatch X-ray, synthesis target extraction, and goal-directed lemma queries.

use super::tokens::{
    extract_distinctive_symbols, extract_goal_relations, is_diagnostic_header,
    is_specific_typeclass, is_unicode_math_type, normalize_index_token, truncate_chars,
};
use crate::search::{SearchHit, query_mmap_search_index, query_radar_bridges};
use rustc_hash::FxHashSet;
use std::path::Path;

pub(super) fn extract_type_mismatch_blocks(stdout: &str, stderr: &str) -> Vec<(String, String)> {
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum State {
        Idle,
        SawMismatch,
        InGot,
        WaitingExpected,
        InExpected,
    }

    let mut blocks: Vec<(String, String)> = Vec::new();
    let mut state = State::Idle;
    let mut got_lines: Vec<String> = Vec::new();
    let mut exp_lines: Vec<String> = Vec::new();

    let finalize =
        |got: &mut Vec<String>, exp: &mut Vec<String>, out: &mut Vec<(String, String)>| {
            let g = got.join(" ").trim().to_string();
            let e = exp.join(" ").trim().to_string();
            if !g.is_empty() && !e.is_empty() {
                out.push((g, e));
            }
            got.clear();
            exp.clear();
        };

    for line in stdout.lines().chain(stderr.lines()) {
        let trimmed = line.trim();
        let lower_trimmed = trimmed.to_ascii_lowercase();

        if state == State::InExpected {
            let ends_expected = trimmed.is_empty()
                || lower_trimmed.starts_with("of sort ")
                || lower_trimmed.starts_with("in the application")
                || lower_trimmed.starts_with("note:")
                || lower_trimmed.starts_with("context:")
                || is_diagnostic_header(line)
                || (!line.starts_with(char::is_whitespace) && !exp_lines.is_empty());

            if ends_expected {
                finalize(&mut got_lines, &mut exp_lines, &mut blocks);
                state = State::Idle;
            } else {
                exp_lines.push(trimmed.to_string());
                continue;
            }
        }

        match state {
            State::Idle => {
                if lower_trimmed.contains("type mismatch") {
                    got_lines.clear();
                    exp_lines.clear();
                    state = State::SawMismatch;
                }
            }
            State::SawMismatch => {
                if let Some(pos) = lower_trimmed.find("has type") {
                    let after = trimmed[pos + "has type".len()..].trim();
                    if !after.is_empty() {
                        got_lines.push(after.to_string());
                    }
                    state = State::InGot;
                } else if trimmed.is_empty() || is_diagnostic_header(line) {
                    state = if lower_trimmed.contains("type mismatch") {
                        State::SawMismatch
                    } else {
                        State::Idle
                    };
                }
            }
            State::InGot => {
                if let Some(after) = strip_expected_type_prefix(trimmed, &lower_trimmed) {
                    if !after.is_empty() {
                        exp_lines.push(after.to_string());
                    }
                    state = State::InExpected;
                } else if lower_trimmed.starts_with("of sort ") {
                    state = State::WaitingExpected;
                } else if trimmed.is_empty() || is_diagnostic_header(line) {
                    got_lines.clear();
                    state = if lower_trimmed.contains("type mismatch") {
                        State::SawMismatch
                    } else {
                        State::Idle
                    };
                } else {
                    got_lines.push(trimmed.to_string());
                }
            }
            State::WaitingExpected => {
                if let Some(after) = strip_expected_type_prefix(trimmed, &lower_trimmed) {
                    if !after.is_empty() {
                        exp_lines.push(after.to_string());
                    }
                    state = State::InExpected;
                } else if lower_trimmed.starts_with("of sort ") {
                    // Skip extra sort annotations.
                } else if trimmed.is_empty() || is_diagnostic_header(line) {
                    got_lines.clear();
                    state = if lower_trimmed.contains("type mismatch") {
                        State::SawMismatch
                    } else {
                        State::Idle
                    };
                }
            }
            State::InExpected => {}
        }
    }

    if state == State::InExpected {
        finalize(&mut got_lines, &mut exp_lines, &mut blocks);
    }

    blocks
}

fn strip_expected_type_prefix<'a>(trimmed: &'a str, lower_trimmed: &str) -> Option<&'a str> {
    for prefix in ["but is expected to have type", "is expected to have type"] {
        if let Some(pos) = lower_trimmed.find(prefix) {
            return Some(trimmed[pos + prefix.len()..].trim());
        }
    }
    None
}

pub(super) fn extract_type_mismatch_pairs(stdout: &str, stderr: &str) -> Vec<(String, String)> {
    let mut pairs: Vec<(String, String)> = Vec::new();
    let mut seen_norm: FxHashSet<(String, String)> = FxHashSet::default();

    for (got_text, exp_text) in extract_type_mismatch_blocks(stdout, stderr) {
        let got_syms = extract_distinctive_symbols(&got_text, 4);
        let exp_syms = extract_distinctive_symbols(&exp_text, 4);

        let got_only: Vec<&String> = got_syms
            .iter()
            .filter(|g| {
                !exp_syms
                    .iter()
                    .any(|e| normalize_index_token(e) == normalize_index_token(g))
            })
            .collect();
        let exp_only: Vec<&String> = exp_syms
            .iter()
            .filter(|e| {
                !got_syms
                    .iter()
                    .any(|g| normalize_index_token(g) == normalize_index_token(e))
            })
            .collect();

        let candidate: Option<(String, String)> =
            if let (Some(&g), Some(&e)) = (got_only.first(), exp_only.first()) {
                Some((g.clone(), e.clone()))
            } else if let Some(&g) = got_only.first() {
                exp_syms
                    .iter()
                    .find(|e| normalize_index_token(e) != normalize_index_token(g))
                    .map(|e| (g.clone(), e.clone()))
            } else if let Some(&e) = exp_only.first() {
                got_syms
                    .iter()
                    .find(|g| normalize_index_token(g) != normalize_index_token(e))
                    .map(|g| (g.clone(), e.clone()))
            } else {
                let mut combined: Vec<String> = Vec::new();
                for s in got_syms.iter().chain(exp_syms.iter()) {
                    if !combined
                        .iter()
                        .any(|c| normalize_index_token(c) == normalize_index_token(s))
                    {
                        combined.push(s.clone());
                    }
                    if combined.len() >= 2 {
                        break;
                    }
                }
                if combined.len() >= 2 {
                    Some((combined[0].clone(), combined[1].clone()))
                } else {
                    None
                }
            };

        if let Some((g, e)) = candidate {
            let norm_key = (
                normalize_index_token(&g).to_string(),
                normalize_index_token(&e).to_string(),
            );
            if norm_key.0 != norm_key.1 && seen_norm.insert(norm_key) {
                pairs.push((g, e));
            }
        }
    }

    pairs
}

fn shorten_dotted_if_meaningful(sym: &str) -> Option<&str> {
    let (_, tail) = sym.rsplit_once('.')?;
    if tail.chars().count() >= 4 {
        Some(tail)
    } else {
        None
    }
}

pub(super) fn query_bridge_lemmas(
    cache_path: &Path,
    got_sym: &str,
    exp_sym: &str,
    limit: usize,
) -> Vec<SearchHit> {
    let g_norm = normalize_index_token(got_sym);
    let e_norm = normalize_index_token(exp_sym);
    let primary = format!("{g_norm}, {e_norm}");
    if let Ok(resp) = query_mmap_search_index(cache_path, &primary, limit)
        && !resp.hits.is_empty()
    {
        return resp.hits;
    }

    if g_norm != got_sym || e_norm != exp_sym {
        let raw = format!("{got_sym}, {exp_sym}");
        if let Ok(resp) = query_mmap_search_index(cache_path, &raw, limit)
            && !resp.hits.is_empty()
        {
            return resp.hits;
        }
    }

    let g_short = shorten_dotted_if_meaningful(g_norm);
    let e_short = shorten_dotted_if_meaningful(e_norm);
    if g_short.is_some() || e_short.is_some() {
        let fallback = format!(
            "{}, {}",
            g_short.unwrap_or(g_norm),
            e_short.unwrap_or(e_norm)
        );
        if let Ok(resp) = query_mmap_search_index(cache_path, &fallback, limit)
            && !resp.hits.is_empty()
        {
            return resp.hits;
        }
    }

    Vec::new()
}

pub(super) fn extract_failed_to_synthesize_targets(
    stdout: &str,
    stderr: &str,
) -> Vec<(String, Option<String>)> {
    let lines: Vec<&str> = stdout.lines().chain(stderr.lines()).collect();
    let mut targets: Vec<(String, Option<String>)> = Vec::new();
    let mut seen: FxHashSet<(String, Option<String>)> = FxHashSet::default();

    let mut idx = 0usize;
    while idx < lines.len() {
        let line = lines[idx];
        let lower = line.to_ascii_lowercase();
        let Some(pos) = lower.find("failed to synthesize") else {
            idx += 1;
            continue;
        };

        let mut after = line[pos + "failed to synthesize".len()..].trim();
        for noise in ["instance of type class", "instance", "of type class"] {
            if after.to_ascii_lowercase().starts_with(noise) {
                after = after[noise.len()..].trim();
            }
        }
        after = after.trim_start_matches(':').trim();

        let mut block_parts: Vec<&str> = Vec::new();
        if !after.is_empty() {
            block_parts.push(after);
        }

        let mut j = idx + 1;
        while j < lines.len() {
            let next = lines[j];
            let next_trimmed = next.trim();
            let next_lower = next_trimmed.to_ascii_lowercase();
            if next_trimmed.is_empty()
                || is_diagnostic_header(next)
                || next_lower.starts_with("additional diagnostic")
                || next_lower.starts_with("hint:")
                || next_lower.starts_with("note:")
                || (!next.starts_with(char::is_whitespace) && !block_parts.is_empty())
            {
                break;
            }
            if next.starts_with(char::is_whitespace) || block_parts.is_empty() {
                block_parts.push(next_trimmed);
            }
            j += 1;
        }
        idx = j;

        let block = block_parts.join(" ");
        let syms = extract_distinctive_symbols(&block, 4);
        let Some(class_sym) = syms.first() else {
            continue;
        };
        if is_unicode_math_type(class_sym) || class_sym.chars().count() < 4 {
            continue;
        }

        // Prefer a multi-char argument head (e.g. `Real.sin`, `Set.Ioo`, `convexHull`)
        // over a bare scalar type like `ℝ` when both are present.
        let arg_sym = syms[1..]
            .iter()
            .find(|s| !is_unicode_math_type(s) && s.chars().count() >= 3)
            .or_else(|| syms.get(1))
            .cloned();

        if arg_sym.is_none() && !is_specific_typeclass(class_sym) {
            continue;
        }

        let key = (class_sym.clone(), arg_sym);
        if seen.insert(key.clone()) {
            targets.push(key);
        }
    }

    targets
}

pub(super) fn query_synth_lemmas(
    cache_path: &Path,
    class_sym: &str,
    arg_sym: Option<&str>,
    limit: usize,
) -> Option<(String, Vec<SearchHit>)> {
    if let Some(arg) = arg_sym {
        let display = format!("{class_sym}, {arg}");
        let idx_q = format!(
            "{}, {}",
            normalize_index_token(class_sym),
            normalize_index_token(arg)
        );
        if let Ok(resp) = query_mmap_search_index(cache_path, &idx_q, limit)
            && !resp.hits.is_empty()
        {
            return Some((display, resp.hits));
        }

        if let Some((_, short_arg)) = arg.rsplit_once('.')
            && short_arg.chars().count() >= 3
        {
            let short_q = format!("{}, {short_arg}", normalize_index_token(class_sym));
            if let Ok(resp) = query_mmap_search_index(cache_path, &short_q, limit)
                && !resp.hits.is_empty()
            {
                return Some((format!("{class_sym}, {short_arg}"), resp.hits));
            }
        }
    }

    if is_specific_typeclass(class_sym) {
        if let Ok(resp) = query_mmap_search_index(cache_path, class_sym, limit)
            && !resp.hits.is_empty()
        {
            return Some((class_sym.to_string(), resp.hits));
        }
        // Fallback to signature-inclusive comma query if name-only scan returned nothing.
        let sig_q = format!("{class_sym},");
        if let Ok(resp) = query_mmap_search_index(cache_path, &sig_q, limit)
            && !resp.hits.is_empty()
        {
            return Some((class_sym.to_string(), resp.hits));
        }
    }

    None
}

pub(super) fn extract_first_unsolved_goal_conclusion(stdout: &str, stderr: &str) -> Option<String> {
    let lines: Vec<&str> = stdout.lines().chain(stderr.lines()).collect();
    let mut in_unsolved = false;

    for (idx, line) in lines.iter().enumerate() {
        let lower = line.to_ascii_lowercase();
        if lower.contains("unsolved goals") {
            in_unsolved = true;
            continue;
        }
        if !in_unsolved {
            continue;
        }
        if is_diagnostic_header(line) {
            in_unsolved = false;
            continue;
        }
        let trimmed = line.trim_start();
        if let Some(after_turnstile) = trimmed.strip_prefix('⊢') {
            let mut parts: Vec<&str> = Vec::new();
            let first = after_turnstile.trim();
            if !first.is_empty() {
                parts.push(first);
            }
            let base_indent = line.len() - trimmed.len();
            for cont in &lines[idx + 1..] {
                let c_trim = cont.trim();
                if c_trim.is_empty()
                    || c_trim.starts_with('⊢')
                    || c_trim.starts_with("case ")
                    || is_diagnostic_header(cont)
                {
                    break;
                }
                let cont_indent = cont.len() - cont.trim_start().len();
                if cont_indent > base_indent {
                    parts.push(c_trim);
                } else {
                    break;
                }
            }
            let conclusion = parts.join(" ");
            if !conclusion.is_empty() {
                return Some(conclusion);
            }
        }
    }

    None
}

pub(super) fn extract_unsolved_goal_symbols(stdout: &str, stderr: &str) -> Option<Vec<String>> {
    let conclusion = extract_first_unsolved_goal_conclusion(stdout, stderr)?;
    let idents = extract_distinctive_symbols(&conclusion, 5);
    let relations = extract_goal_relations(&conclusion);

    let mut strong_idents: Vec<String> = Vec::new();
    let mut other_idents: Vec<String> = Vec::new();
    for sym in idents {
        if sym.chars().count() >= 4 {
            strong_idents.push(sym);
        } else {
            other_idents.push(sym);
        }
    }

    // Require at least one identifier with len >= 4 so generic `≤` / `=` goals never spam.
    if strong_idents.is_empty() {
        return None;
    }

    let mut chosen: Vec<String> = Vec::with_capacity(3);
    for sym in strong_idents.iter().take(2) {
        chosen.push(sym.clone());
    }
    if let Some(&rel) = relations.first() {
        if chosen.len() < 3 {
            chosen.push(rel.to_string());
        }
    } else if let Some(third) = strong_idents.get(2) {
        chosen.push(third.clone());
    }
    if chosen.len() < 2 {
        for sym in other_idents {
            if chosen.len() >= 2 {
                break;
            }
            chosen.push(sym);
        }
    }

    if chosen.len() >= 2 {
        Some(chosen)
    } else {
        None
    }
}

/// Use the symbol index's type-shape bridge scorer on a live `$/lean/plainGoal` snapshot (or an
/// `unsolved goals` block) containing hypotheses above `⊢` and a conclusion after `⊢`.
pub(super) fn query_goal_radar_bridges(
    cache_path: &Path,
    goal_text: &str,
    limit: usize,
) -> Option<(String, Vec<SearchHit>)> {
    let (hyps_raw, concl_raw) = goal_text.split_once('⊢')?;
    let concl_line = concl_raw.lines().next()?.trim();
    if concl_line.is_empty() {
        return None;
    }
    let (mut concl_syms, _) = crate::search::radar::extract_source_tokens(concl_line);
    for sym in extract_distinctive_symbols(concl_line, 4) {
        if sym.chars().count() >= 4 && !concl_syms.iter().any(|s| s.eq_ignore_ascii_case(&sym)) {
            concl_syms.push(sym);
        }
    }
    if concl_syms.is_empty() {
        return None;
    }
    let (mut hyp_syms, _) = crate::search::radar::extract_source_tokens(hyps_raw);
    for sym in extract_distinctive_symbols(hyps_raw, 6) {
        if sym.chars().count() >= 4 && !hyp_syms.iter().any(|s| s.eq_ignore_ascii_case(&sym)) {
            hyp_syms.push(sym);
        }
    }
    if hyp_syms.is_empty() && concl_syms.len() < 2 {
        return None;
    }

    let hits = query_radar_bridges(cache_path, &hyp_syms, &concl_syms, limit).ok()?;
    if hits.is_empty() {
        return None;
    }
    let label = if hyp_syms.is_empty() {
        concl_syms
            .iter()
            .take(3)
            .cloned()
            .collect::<Vec<_>>()
            .join(", ")
    } else {
        format!(
            "{} -> {}",
            hyp_syms
                .iter()
                .take(2)
                .cloned()
                .collect::<Vec<_>>()
                .join(", "),
            concl_syms
                .iter()
                .take(2)
                .cloned()
                .collect::<Vec<_>>()
                .join(", ")
        )
    };
    Some((label, hits))
}

pub(super) fn query_goal_lemmas(
    cache_path: &Path,
    goal_syms: &[String],
    limit: usize,
) -> Option<(String, Vec<SearchHit>)> {
    let display = goal_syms.join(", ");
    let idx_tokens: Vec<&str> = goal_syms.iter().map(|s| normalize_index_token(s)).collect();
    let idx_q = idx_tokens.join(", ");

    if let Ok(resp) = query_mmap_search_index(cache_path, &idx_q, limit)
        && !resp.hits.is_empty()
    {
        return Some((display, resp.hits));
    }

    if goal_syms.len() == 3 {
        let broader_display = goal_syms[..2].join(", ");
        let broader_q = idx_tokens[..2].join(", ");
        if let Ok(resp) = query_mmap_search_index(cache_path, &broader_q, limit)
            && !resp.hits.is_empty()
        {
            return Some((broader_display, resp.hits));
        }
    }

    // Fallback: shorten dotted symbols (e.g. `MeasureTheory.volume` -> `volume`) or map `≥` -> `≤`.
    let mut alt_tokens: Vec<&str> = idx_tokens
        .iter()
        .take(2)
        .map(|&s| {
            if s == "≥" {
                "≤"
            } else {
                shorten_dotted_if_meaningful(s).unwrap_or(s)
            }
        })
        .collect();
    if goal_syms.len() == 3 && idx_tokens[2] == "≥" {
        alt_tokens.push("≤");
    }
    let alt_q = alt_tokens.join(", ");
    if alt_q != idx_q
        && let Ok(resp) = query_mmap_search_index(cache_path, &alt_q, limit)
        && !resp.hits.is_empty()
    {
        return Some((alt_q, resp.hits));
    }

    None
}

pub(super) fn build_type_mismatch_xray(stdout: &str, stderr: &str) -> Option<String> {
    let all_lines: Vec<&str> = stdout.lines().chain(stderr.lines()).collect();
    let mut i = 0usize;
    while i < all_lines.len() {
        if all_lines[i].trim() == "has type" {
            let mut got_lines = Vec::new();
            let mut j = i + 1;
            while j < all_lines.len()
                && all_lines[j].trim() != "but is expected to have type"
                && !is_diagnostic_header(all_lines[j])
            {
                let t = all_lines[j].trim();
                if !t.is_empty() {
                    got_lines.push(t);
                }
                j += 1;
            }
            if j < all_lines.len() && all_lines[j].trim() == "but is expected to have type" {
                let mut exp_lines = Vec::new();
                let mut k = j + 1;
                while k < all_lines.len()
                    && !all_lines[k].trim().is_empty()
                    && !is_diagnostic_header(all_lines[k])
                {
                    exp_lines.push(all_lines[k].trim());
                    k += 1;
                }
                let got = got_lines.join(" ");
                let exp_raw = exp_lines.join(" ");
                // Strip Lean's trailing `in the application ...` suffix so token diffs stay sharp.
                let exp = exp_raw
                    .split(" in the application")
                    .next()
                    .unwrap_or(&exp_raw)
                    .trim();
                if !got.is_empty()
                    && !exp.is_empty()
                    && let Some(msg) = diagnose_type_diff(&got, exp)
                {
                    return Some(msg);
                }
            }
        }
        i += 1;
    }
    None
}

pub(super) fn diagnose_type_diff(got: &str, exp: &str) -> Option<String> {
    // 1. Flipped equality (`a = b` vs `b = a`).
    if let (Some((gl, gr)), Some((el, er))) = (got.split_once(" = "), exp.split_once(" = "))
        && gl.trim() == er.trim()
        && gr.trim() == el.trim()
    {
        return Some(
            "[mean xray] Flipped equality (`a = b` vs `b = a`) — try `.symm`.".to_string(),
        );
    }
    // 2. Strict vs non-strict inequality (`a < b` vs `a ≤ b` or `b ≥ a`).
    if let (Some((gl, gr)), Some((el, er))) = (got.split_once(" < "), exp.split_once(" ≤ "))
        && gl.trim() == el.trim()
        && gr.trim() == er.trim()
    {
        return Some("[mean xray] Strict vs non-strict (`<` vs `≤`) — try `.le`.".to_string());
    }
    // 3. Numeric coercion mismatch (`ℕ`/`ℤ`/`ℚ`/`ℝ`/`ℂ`) — only when BOTH sides contain
    //    distinct non-empty numeric types (otherwise fall through to the sharper token diff).
    let num_types = [
        "ℕ", "ℤ", "ℚ", "ℝ", "ℂ", "Nat", "Int", "Rat", "Real", "Complex",
    ];
    let got_nums: Vec<&str> = num_types
        .iter()
        .copied()
        .filter(|t| got.contains(t))
        .collect();
    let exp_nums: Vec<&str> = num_types
        .iter()
        .copied()
        .filter(|t| exp.contains(t))
        .collect();
    if got_nums != exp_nums && !got_nums.is_empty() && !exp_nums.is_empty() {
        return Some(format!(
            "[mean xray] Numeric/coercion mismatch (`{}` vs `{}`) — try `exact_mod_cast` / `push_cast` / `norm_cast`.",
            got_nums.join("/"),
            exp_nums.join("/")
        ));
    }
    // 3.5. Explicit coercion arrow `↑` asymmetry where stripping `↑` aligns the terms.
    if got.contains('↑') != exp.contains('↑') && got.replace('↑', "") == exp.replace('↑', "")
    {
        return Some(
            "[mean xray] Coercion mismatch (`↑`) — try `exact_mod_cast` / `push_cast` / `norm_cast`."
                .to_string(),
        );
    }
    // 4. Token-level first divergence (highlights e.g. `Fin.castSucc` vs `Fin.succAbove`).
    let gt: Vec<&str> = got.split_whitespace().collect();
    let et: Vec<&str> = exp.split_whitespace().collect();
    let mut prefix = 0usize;
    while prefix < gt.len() && prefix < et.len() && gt[prefix] == et[prefix] {
        prefix += 1;
    }
    let mut suffix = 0usize;
    while prefix + suffix < gt.len()
        && prefix + suffix < et.len()
        && gt[gt.len() - 1 - suffix] == et[et.len() - 1 - suffix]
    {
        suffix += 1;
    }
    let g_diff = gt[prefix..gt.len() - suffix].join(" ");
    let e_diff = et[prefix..et.len() - suffix].join(" ");
    if !g_diff.is_empty() && !e_diff.is_empty() && (prefix > 0 || suffix > 0) {
        return Some(format!(
            "[mean xray] Minimal type diff: got `{}` vs expected `{}`",
            truncate_chars(&g_diff, 55),
            truncate_chars(&e_diff, 55)
        ));
    }
    None
}
