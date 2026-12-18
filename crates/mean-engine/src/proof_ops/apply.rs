//! Statement-preserving single-line edit application and safety invariants.

use super::spans::{find_top_level_proof_spans, strip_line_comment};
use super::{LineEditKind, VerifiedLineEdit};
use crate::lean_pool::LeanDiag;

/// Extract the concrete tactic from a Lean `Try this:` info diagnostic produced by `exact?`/`apply?`.
#[must_use]
pub fn extract_try_this_tactic(diags: &[LeanDiag], target_line_1: u32) -> Option<String> {
    for d in diags {
        if d.severity != 3 || d.line != target_line_1 {
            continue;
        }
        let lines: Vec<&str> = d.message.lines().collect();
        for (idx, line) in lines.iter().enumerate() {
            if let Some(pos) = line.find("Try this:") {
                let same_line = line[pos + "Try this:".len()..].trim();
                let raw = if !same_line.is_empty() {
                    same_line
                } else if let Some(next) = lines.get(idx + 1) {
                    next.trim()
                } else {
                    ""
                };
                // Strip optional `[apply] ` tag emitted by Lean 4.20+ `exact?`.
                let cleaned = raw.strip_prefix("[apply]").unwrap_or(raw).trim();
                if !cleaned.is_empty() && !contains_banned_token(cleaned) {
                    return Some(cleaned.to_string());
                }
            }
        }
    }
    None
}

/// Apply a single [`LineEditKind`] to `text` at 0-based `line_idx`.
#[must_use]
pub fn apply_single_line_edit(text: &str, line_idx: usize, edit: &LineEditKind) -> Option<String> {
    let lines: Vec<&str> = text.split_inclusive('\n').collect();
    let orig = *lines.get(line_idx)?;
    let ending = if orig.ends_with("\r\n") {
        "\r\n"
    } else if orig.ends_with('\n') {
        "\n"
    } else {
        ""
    };

    let mut out = String::with_capacity(text.len() + 64);
    for (idx, line) in lines.iter().enumerate() {
        if idx == line_idx {
            match edit {
                LineEditKind::Replace(new_no_nl) => {
                    out.push_str(new_no_nl);
                    out.push_str(ending);
                }
                LineEditKind::InsertAfter(new_no_nl) => {
                    out.push_str(line);
                    if !line.ends_with('\n') {
                        out.push('\n');
                    }
                    out.push_str(new_no_nl);
                    out.push_str(if ending.is_empty() { "\n" } else { ending });
                }
                LineEditKind::Delete => {}
            }
        } else {
            out.push_str(line);
        }
    }
    Some(out)
}

const BANNED_TOKENS: &[&str] = &[
    "sorry",
    "admit",
    "native_decide",
    "implemented_by",
    "skipKernelTC",
];

fn contains_banned_token(s: &str) -> bool {
    let code = strip_line_comment(s);
    for tok in BANNED_TOKENS {
        if contains_word(code, tok) {
            return true;
        }
    }
    contains_word(code, "axiom")
}

pub(super) fn contains_word(haystack: &str, word: &str) -> bool {
    let bytes = haystack.as_bytes();
    let mut start = 0usize;
    while let Some(pos) = haystack[start..].find(word) {
        let abs = start + pos;
        let end = abs + word.len();
        let left_ok =
            abs == 0 || !(bytes[abs - 1].is_ascii_alphanumeric() || bytes[abs - 1] == b'_');
        let right_ok =
            end == bytes.len() || !(bytes[end].is_ascii_alphanumeric() || bytes[end] == b'_');
        if left_ok && right_ok {
            return true;
        }
        start = end;
    }
    false
}

/// Extract all top-level non-body lines (imports, defs, theorem/lemma headers) so we can assert
/// byte-exact statement immutability before committing any auto-fix to disk.
fn extract_non_proof_skeleton(text: &str) -> Vec<&str> {
    let lines: Vec<&str> = text.split_inclusive('\n').collect();
    let spans = find_top_level_proof_spans(&lines);
    let mut skeleton = Vec::with_capacity(lines.len());
    for (idx, &line) in lines.iter().enumerate() {
        let inside_proof = spans
            .iter()
            .any(|sp| idx >= sp.body_start && idx < sp.body_end);
        if !inside_proof {
            skeleton.push(line);
        }
    }
    skeleton
}

/// Atomically apply a batch of verified line edits (sorted bottom-up) and verify:
/// 1. Every edited line lies strictly inside a top-level `theorem`/`lemma` tactic body.
/// 2. Zero banned tokens (`sorry`, `axiom`, `admit`, `native_decide`, `implemented_by`, `skipKernelTC`) are introduced.
/// 3. The entire non-proof skeleton (imports, defs, theorem/lemma statements) is byte-identical.
#[must_use]
pub fn apply_verified_edits_safely(orig_text: &str, edits: &[VerifiedLineEdit]) -> Option<String> {
    if edits.is_empty() {
        return None;
    }
    let lines: Vec<&str> = orig_text.split_inclusive('\n').collect();
    let top_spans = find_top_level_proof_spans(&lines);

    // Check every edit is strictly inside a proof body and introduces zero banned tokens.
    for e in edits {
        let inside = top_spans
            .iter()
            .any(|sp| e.line_idx >= sp.body_start && e.line_idx < sp.body_end);
        if !inside {
            return None;
        }
        if let LineEditKind::Replace(ref s) | LineEditKind::InsertAfter(ref s) = e.edit
            && contains_banned_token(s)
        {
            return None;
        }
    }

    // Deduplicate by line_idx and sort descending so deletions never shift earlier indices.
    let mut sorted: Vec<&VerifiedLineEdit> = edits.iter().collect();
    sorted.sort_by_key(|a| std::cmp::Reverse(a.line_idx));
    sorted.dedup_by_key(|e| e.line_idx);

    let mut cur = orig_text.to_string();
    for e in sorted {
        cur = apply_single_line_edit(&cur, e.line_idx, &e.edit)?;
    }

    // Hard statement-immutability check.
    if extract_non_proof_skeleton(orig_text) != extract_non_proof_skeleton(&cur) {
        return None;
    }

    Some(cur)
}
