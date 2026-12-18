//! Distinctive token extraction, boilerplate filtering, and symbol index queries.

use super::{MAX_HITS_PER_SYMBOL, MAX_SIG_CHARS};
use crate::search::{SearchHit, query_mmap_search_index};
use rustc_hash::FxHashSet;
use std::path::Path;

pub(super) fn merge_search_hits(
    hits: &mut Vec<SearchHit>,
    seen: &mut FxHashSet<String>,
    resp_hits: Vec<SearchHit>,
) {
    for h in resp_hits {
        if hits.len() >= MAX_HITS_PER_SYMBOL {
            break;
        }
        if seen.insert(h.name.clone()) {
            hits.push(h);
        }
    }
}

pub(super) fn query_similar_decls(cache_path: &Path, sym: &str) -> Vec<SearchHit> {
    let mut hits: Vec<SearchHit> = Vec::new();
    let mut seen: FxHashSet<String> = FxHashSet::default();

    if let Ok(resp) = query_mmap_search_index(cache_path, sym, 5) {
        merge_search_hits(&mut hits, &mut seen, resp.hits);
    }

    if hits.len() < 2 {
        let tokens = meaningful_tokens(sym);
        if tokens.len() >= 2 {
            let take = tokens.len().min(3);
            let comma_query = tokens[..take].join(", ");
            if let Ok(resp) = query_mmap_search_index(cache_path, &comma_query, 5) {
                merge_search_hits(&mut hits, &mut seen, resp.hits);
            }
            // If a 3-token comma query was overly restrictive (e.g. typo in the 3rd token),
            // broaden once to the top 2 tokens.
            if hits.len() < 2 && take == 3 {
                let broader = tokens[..2].join(", ");
                if let Ok(resp) = query_mmap_search_index(cache_path, &broader, 5) {
                    merge_search_hits(&mut hits, &mut seen, resp.hits);
                }
            }
        }
    }

    hits.truncate(MAX_HITS_PER_SYMBOL);
    hits
}

fn meaningful_tokens(sym: &str) -> Vec<&str> {
    let mut out: Vec<&str> = Vec::new();
    let mut seen_lower: FxHashSet<String> = FxHashSet::default();

    // Prioritize tokens from the declaration's short name (final `.` segment),
    // then include namespace tokens so qualified lookups like `Type.baz` yield `["baz", "Type"]`.
    let (ns_part, short_part) = match sym.rsplit_once('.') {
        Some((ns, short)) => (Some(ns), short),
        None => (None, sym),
    };

    for tok in short_part.split('_') {
        if tok.len() >= 3 && seen_lower.insert(tok.to_ascii_lowercase()) {
            out.push(tok);
        }
    }
    if let Some(ns) = ns_part {
        for tok in ns.split(['.', '_']) {
            if tok.len() >= 3 && seen_lower.insert(tok.to_ascii_lowercase()) {
                out.push(tok);
            }
        }
    }
    out
}

pub(super) fn format_search_hit(hit: &SearchHit) -> String {
    let compact_sig: String = hit
        .signature
        .split_whitespace()
        .collect::<Vec<_>>()
        .join(" ");
    if compact_sig.is_empty() {
        return format!("  {}", hit.name);
    }
    let truncated = truncate_chars(&compact_sig, MAX_SIG_CHARS);
    format!("  {} : {}", hit.name, truncated)
}

pub(super) fn truncate_chars(s: &str, max_chars: usize) -> String {
    let mut chars = s.chars();
    let prefix: String = chars.by_ref().take(max_chars).collect();
    if chars.next().is_some() {
        format!("{prefix}...")
    } else {
        prefix
    }
}

pub(super) fn is_diagnostic_header(line: &str) -> bool {
    if line.starts_with(char::is_whitespace) {
        return false;
    }
    line.contains(": error:")
        || line.contains(": warning:")
        || line.contains(": info:")
        || line.starts_with("error:")
        || line.starts_with("warning:")
}

pub(super) fn normalize_index_token(sym: &str) -> &str {
    match sym {
        "Nat" => "ℕ",
        "Int" => "ℤ",
        "Rat" => "ℚ",
        "Real" => "ℝ",
        "Complex" => "ℂ",
        other => other,
    }
}

pub(super) fn is_unicode_math_type(sym: &str) -> bool {
    matches!(sym, "ℕ" | "ℤ" | "ℚ" | "ℝ" | "ℂ")
}

pub(super) fn is_boilerplate_token(tok: &str) -> bool {
    matches!(
        tok,
        "Prop"
            | "Type"
            | "Sort"
            | "True"
            | "False"
            | "Eq"
            | "Ne"
            | "And"
            | "Or"
            | "Not"
            | "Iff"
            | "Exists"
            | "Unit"
            | "PUnit"
            | "Empty"
            | "PEmpty"
            | "Bool"
            | "OfNat"
            | "HAdd"
            | "HSub"
            | "HMul"
            | "HDiv"
            | "HMod"
            | "HPow"
            | "HAppend"
            | "Neg"
            | "Inv"
            | "Zero"
            | "One"
            | "Add"
            | "Mul"
            | "Sub"
            | "Div"
            | "Coe"
            | "CoeTC"
            | "CoeOut"
            | "CoeSort"
            | "CoeFun"
            | "AutoParam"
            | "OutParam"
            | "OptParam"
            | "fun"
            | "forall"
            | "let"
            | "of"
            | "at"
            | "is"
            | "to"
            | "in"
            | "by"
            | "do"
            | "if"
            | "then"
            | "else"
            | "match"
            | "with"
            | "where"
            | "have"
            | "show"
            | "from"
            | "return"
            | "def"
            | "theorem"
            | "lemma"
            | "axiom"
            | "structure"
            | "class"
            | "instance"
            | "open"
            | "section"
            | "namespace"
            | "end"
            | "sorry"
            | "true"
            | "false"
            | "and"
            | "or"
            | "not"
            | "the"
            | "this"
    )
}

pub(super) fn is_specific_typeclass(cls: &str) -> bool {
    cls.chars().count() >= 6
        && !matches!(
            cls,
            "Inhabited" | "Nonempty" | "Decidable" | "Hashable" | "ToString" | "Subsingleton"
        )
}

fn is_subscript_char(c: char) -> bool {
    matches!(c, '₀'..='₉' | 'ₐ'..='ₜ' | 'ᵢ' | 'ⱼ')
}

pub(super) fn is_distinctive_identifier(tok: &str) -> bool {
    if tok.is_empty() {
        return false;
    }
    if is_unicode_math_type(tok) {
        return true;
    }
    if is_boilerplate_token(tok) {
        return false;
    }
    if tok.starts_with('_') || tok.starts_with('?') {
        return false;
    }

    if tok.contains('.') {
        let mut valid_seg = false;
        for seg in tok.split('.') {
            if seg.is_empty() || seg.starts_with('_') || seg.starts_with('?') {
                return false;
            }
            if seg.chars().any(|c| c.is_ascii_alphabetic()) {
                valid_seg = true;
            }
        }
        return valid_seg;
    }

    let chars: Vec<char> = tok.chars().collect();
    if chars.len() < 2 {
        return false;
    }
    if chars.iter().all(|c| c.is_ascii_digit() || *c == '_') {
        return false;
    }
    // Filter local variable patterns like `x1`, `x_1`, `x'`, `u_1`, `a₀`.
    if chars[0].is_alphabetic()
        && chars[1..]
            .iter()
            .all(|c| c.is_ascii_digit() || *c == '_' || *c == '\'' || is_subscript_char(*c))
    {
        return false;
    }
    // Filter 2-char lowercase glue/local names (`hx`, `hy`, `hf`, `hs`, `id`, `eq`, `le`).
    if chars.len() == 2 && chars.iter().all(char::is_ascii_lowercase) {
        return false;
    }
    // Filter 2-char hypothesis names (`hA`, `hS`, `h0`).
    if chars.len() == 2 && chars[0] == 'h' {
        return false;
    }
    true
}

fn push_distinctive(out: &mut Vec<String>, sym: &str, max_syms: usize) {
    if out.len() < max_syms && !out.iter().any(|existing| existing == sym) {
        out.push(sym.to_string());
    }
}

pub(super) fn extract_distinctive_symbols(text: &str, max_syms: usize) -> Vec<String> {
    let mut out: Vec<String> = Vec::with_capacity(max_syms);
    let bytes = text.as_bytes();
    let mut i = 0usize;

    while i < bytes.len() && out.len() < max_syms {
        let rest = &text[i..];

        if rest.starts_with("ℝ≥0∞") {
            push_distinctive(&mut out, "ENNReal", max_syms);
            i += "ℝ≥0∞".len();
            continue;
        }
        if rest.starts_with("ℝ≥0") {
            push_distinctive(&mut out, "NNReal", max_syms);
            i += "ℝ≥0".len();
            continue;
        }
        if rest.starts_with("∑'") {
            push_distinctive(&mut out, "tsum", max_syms);
            i += "∑'".len();
            continue;
        }

        let Some(ch) = rest.chars().next() else {
            break;
        };

        match ch {
            '∑' => {
                push_distinctive(&mut out, "Finset.sum", max_syms);
                i += ch.len_utf8();
                continue;
            }
            '∏' => {
                push_distinctive(&mut out, "Finset.prod", max_syms);
                i += ch.len_utf8();
                continue;
            }
            '∫' => {
                if text.contains("..") {
                    push_distinctive(&mut out, "intervalIntegral", max_syms);
                }
                i += ch.len_utf8();
                continue;
            }
            'ℕ' | 'ℤ' | 'ℚ' | 'ℝ' | 'ℂ' => {
                push_distinctive(&mut out, &rest[..ch.len_utf8()], max_syms);
                i += ch.len_utf8();
                continue;
            }
            '?' => {
                // Skip Lean metavariables such as `?m.123`.
                i += 1;
                while i < bytes.len() {
                    let b = bytes[i];
                    if b.is_ascii_alphanumeric() || b == b'_' || b == b'.' {
                        i += 1;
                    } else {
                        break;
                    }
                }
                continue;
            }
            _ => {}
        }

        if ch.is_ascii_alphabetic() || ch == '_' {
            let start = i;
            i += ch.len_utf8();
            let mut prev_dot = false;
            while i < bytes.len() {
                let rem = &text[i..];
                let Some(nc) = rem.chars().next() else {
                    break;
                };
                if nc.is_ascii_alphanumeric() || nc == '_' || nc == '\'' || is_subscript_char(nc) {
                    i += nc.len_utf8();
                    prev_dot = false;
                } else if nc == '.' && !prev_dot {
                    let after_dot = &rem[1..];
                    if after_dot
                        .chars()
                        .next()
                        .is_some_and(|c| c.is_ascii_alphabetic() || c == '_')
                    {
                        i += 1;
                        prev_dot = true;
                    } else {
                        break;
                    }
                } else {
                    break;
                }
            }

            let raw = &text[start..i];
            let cleaned = raw
                .split("._@")
                .next()
                .unwrap_or(raw)
                .trim_end_matches(['.', '\'']);

            // Convert dot-notation on a single-letter local receiver (`s.encard`, `l.length`)
            // into its method name (`encard`, `length`) so it matches index entries.
            let candidate = if let Some((head, tail)) = cleaned.split_once('.') {
                if head.len() == 1 && head.as_bytes()[0].is_ascii_lowercase() && !tail.is_empty() {
                    tail
                } else {
                    cleaned
                }
            } else {
                cleaned
            };

            if is_distinctive_identifier(candidate) {
                push_distinctive(&mut out, candidate, max_syms);
            }
        } else {
            i += ch.len_utf8();
        }
    }

    out
}

pub(super) fn extract_goal_relations(text: &str) -> Vec<&'static str> {
    const PRIORITY: [&str; 8] = ["≤", "∣", "∈", "↔", "=", "≥", "<", ">"];
    let mut found: FxHashSet<&'static str> = FxHashSet::default();
    let chars: Vec<char> = text.chars().collect();
    let mut i = 0usize;

    while i < chars.len() {
        // Skip `ℝ≥0∞` and `ℝ≥0` so `≥` inside the type notation is not misclassified as a relation.
        if chars[i] == 'ℝ' && chars.get(i + 1) == Some(&'≥') && chars.get(i + 2) == Some(&'0') {
            i += if chars.get(i + 3) == Some(&'∞') {
                4
            } else {
                3
            };
            continue;
        }
        let prev = i.checked_sub(1).and_then(|p| chars.get(p).copied());
        let next = chars.get(i + 1).copied();
        let next2 = chars.get(i + 2).copied();

        match chars[i] {
            '≤' => {
                found.insert("≤");
            }
            '≥' => {
                found.insert("≥");
            }
            '∣' => {
                found.insert("∣");
            }
            '∈' => {
                found.insert("∈");
            }
            '↔' => {
                found.insert("↔");
            }
            '<' => {
                if next == Some('=') {
                    found.insert("≤");
                    i += 1;
                } else if next == Some('-') && next2 == Some('>') {
                    found.insert("↔");
                    i += 2;
                } else if prev != Some('<') && next != Some('-') {
                    found.insert("<");
                }
            }
            '>' => {
                if next == Some('=') {
                    found.insert("≥");
                    i += 1;
                } else if !matches!(prev, Some('-' | '=' | '>')) {
                    found.insert(">");
                }
            }
            '=' if !matches!(prev, Some(':' | '<' | '>' | '!' | '='))
                && !matches!(next, Some('>' | '=')) =>
            {
                found.insert("=");
            }
            _ => {}
        }
        i += 1;
    }

    PRIORITY
        .iter()
        .copied()
        .filter(|op| found.contains(op))
        .collect()
}
