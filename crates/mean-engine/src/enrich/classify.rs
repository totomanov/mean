//! Error classification and missing-symbol extraction from Lean 4 output.

use super::MAX_MISSING_SYMBOLS;

pub(super) fn classify_errors(stdout: &str, stderr: &str) -> Vec<String> {
    let mut unknown_ident = false;
    let mut invalid_field = false;
    let mut type_mismatch = false;
    let mut unsolved_goals = false;
    let mut tactic_failed = false;
    let mut syntax = false;
    let mut timeout_or_depth = false;
    let mut unknown_tactic = false;

    let mut lower = String::with_capacity(128);
    for line in stdout.lines().chain(stderr.lines()) {
        lower.clear();
        lower.push_str(line);
        lower.make_ascii_lowercase();
        if lower.contains("unknown identifier") || lower.contains("unknown constant") {
            unknown_ident = true;
        }
        if lower.contains("invalid field") || lower.contains("does not contain") {
            invalid_field = true;
        }
        if lower.contains("type mismatch")
            || lower.contains("function expected at")
            || lower.contains("insufficient number of fields")
            || lower.contains("invalid `⟨")
        {
            type_mismatch = true;
        }
        if lower.contains("unsolved goals") {
            unsolved_goals = true;
        }
        if matches_tactic_failed(&lower) {
            tactic_failed = true;
        }
        if lower.contains("expected token") || lower.contains("unexpected token") {
            syntax = true;
        }
        if lower.contains("deterministic timeout")
            || lower.contains("maximum recursion depth")
            || lower.contains("heartbeats")
        {
            timeout_or_depth = true;
        }
        if lower.contains("unknown tactic") {
            unknown_tactic = true;
        }
    }

    let mut kinds = Vec::with_capacity(8);
    if unknown_ident {
        kinds.push("unknown_ident".to_string());
    }
    if invalid_field {
        kinds.push("invalid_field".to_string());
    }
    if type_mismatch {
        kinds.push("type_mismatch".to_string());
    }
    if unsolved_goals {
        kinds.push("unsolved_goals".to_string());
    }
    if tactic_failed {
        kinds.push("tactic_failed".to_string());
    }
    if syntax {
        kinds.push("syntax".to_string());
    }
    if timeout_or_depth {
        kinds.push("timeout_or_depth".to_string());
    }
    if unknown_tactic {
        kinds.push("unknown_tactic".to_string());
    }
    kinds
}

fn matches_tactic_failed(line_lower: &str) -> bool {
    if line_lower.contains("failed to synthesize")
        || line_lower.contains("linarith failed")
        || line_lower.contains("nlinarith failed")
        || line_lower.contains("omega could not prove")
        || line_lower.contains("ring failed")
        || line_lower.contains("made no progress")
        || line_lower.contains("no goals to be solved")
        || line_lower.contains("no applicable extensionality")
        || line_lower.contains("extensionality tactic only applies")
        || line_lower.contains("failed to prove positivity")
        || line_lower.contains("typeclass instance problem is stuck")
        || line_lower.contains("aesop: failed")
        || line_lower.contains("aesop failed")
        || line_lower.contains("failed to rewrite")
        || line_lower.contains("did not find an occurrence")
        || line_lower.contains("did not find instance of the pattern")
        || line_lower.contains("did not make any progress")
        || line_lower.contains("could not unify")
        || line_lower.contains("'show' tactic failed")
        || line_lower.contains("`show` tactic failed")
        || line_lower.contains("invalid 'rw'")
        || (line_lower.contains("positivity") && line_lower.contains("failed"))
        || (line_lower.contains("gcongr") && line_lower.contains("failed"))
        || (line_lower.contains("norm_num") && line_lower.contains("failed"))
    {
        return true;
    }
    for (prefix, close) in [("tactic '", '\''), ("tactic `", '`')] {
        let mut rest = line_lower;
        while let Some(pos) = rest.find(prefix) {
            let after = &rest[pos + prefix.len()..];
            if let Some(end_q) = after.find(close) {
                if after[end_q + 1..].starts_with(" failed") {
                    return true;
                }
                rest = &after[end_q + 1..];
            } else {
                break;
            }
        }
    }
    false
}

fn push_unique_symbol(symbols: &mut Vec<String>, sym: String) {
    if symbols.len() < MAX_MISSING_SYMBOLS && !sym.is_empty() && !symbols.contains(&sym) {
        symbols.push(sym);
    }
}

pub(super) fn extract_missing_symbols(stdout: &str, stderr: &str) -> Vec<String> {
    let mut symbols: Vec<String> = Vec::with_capacity(MAX_MISSING_SYMBOLS);

    for line in stdout.lines().chain(stderr.lines()) {
        if symbols.len() >= MAX_MISSING_SYMBOLS {
            break;
        }
        let lower = line.to_ascii_lowercase();

        if let Some(sym) = extract_quoted_after(line, &lower, "unknown identifier") {
            push_unique_symbol(&mut symbols, sym);
        }
        if let Some(sym) = extract_quoted_after(line, &lower, "unknown constant") {
            push_unique_symbol(&mut symbols, sym);
        }
        if lower.contains("invalid field") {
            // Prefer the qualified `Type.field` symbol first, then the bare `field` name.
            if let Some(qual) = extract_quoted_after(line, &lower, "does not contain") {
                push_unique_symbol(&mut symbols, qual);
            }
            if let Some(field) = extract_quoted_after(line, &lower, "invalid field") {
                push_unique_symbol(&mut symbols, field);
            }
        } else if let Some(qual) = extract_quoted_after(line, &lower, "does not contain") {
            push_unique_symbol(&mut symbols, qual);
        }
        if let Some(ns) = extract_quoted_after(line, &lower, "unknown namespace") {
            push_unique_symbol(&mut symbols, ns);
        }
    }

    symbols
}

pub(super) fn extract_quoted_after(line: &str, lower_line: &str, marker: &str) -> Option<String> {
    let pos = lower_line.find(marker)?;
    // `to_ascii_lowercase` preserves UTF-8 byte offsets 1:1.
    let after = line[pos + marker.len()..].trim_start();
    let sym = if let Some(rest) = after.strip_prefix('`') {
        let end = rest.find('`')?;
        &rest[..end]
    } else if let Some(rest) = after.strip_prefix('\'') {
        let bytes = rest.as_bytes();
        let mut end = None;
        for (idx, &b) in bytes.iter().enumerate() {
            if b == b'\'' {
                let next = bytes.get(idx + 1).copied();
                let continues_ident = next.is_some_and(|nb| {
                    nb.is_ascii_alphanumeric() || nb == b'_' || nb == b'.' || nb == b'\''
                });
                if !continues_ident {
                    end = Some(idx);
                    break;
                }
            }
        }
        &rest[..end?]
    } else {
        let rest = after.strip_prefix('‘')?;
        let end = rest.find('’')?;
        &rest[..end]
    };

    let trimmed = sym.trim();
    if trimmed.is_empty() || trimmed.chars().any(char::is_whitespace) {
        return None;
    }
    Some(trimmed.to_string())
}
