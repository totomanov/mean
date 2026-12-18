//! Import-header splitting, local `.olean` signature hashing, line-diff
//! computation, and Lean CLI diagnostic formatting.

use super::LeanDiag;
use crate::jsonrpc::path_to_uri;
use serde_json::Value;
use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::time::{Duration, UNIX_EPOCH};
use walkdir::WalkDir;
use xxhash_rust::xxh3::{Xxh3, xxh3_64};

/// Split a Lean file's content into `(header_line_count, header_text, body_text)`.
///
/// `header_text` contains all leading lines that are either blank (whitespace-only) or
/// `import ...` statements, preserving exact line endings so `header_text + body_text == content`.
pub(super) fn split_import_header(content: &str) -> (usize, &str, &str) {
    let mut header_lines = 0usize;
    let mut split_byte = 0usize;

    for chunk in content.split_inclusive('\n') {
        let trimmed = chunk.trim();
        if trimmed.is_empty() || is_import_line(trimmed) {
            header_lines += 1;
            split_byte += chunk.len();
        } else {
            break;
        }
    }

    (header_lines, &content[..split_byte], &content[split_byte..])
}

/// Normalize an import header for worker-slot matching so `"import Mathlib\n"` (`--stdin`)
/// and `"import Mathlib\n\n"` (normal `.lean` files) always share the same warm Mathlib worker.
pub(super) fn canonical_import_header(header: &str) -> String {
    header
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .collect::<Vec<_>>()
        .join("\n")
}

pub(super) fn is_import_line(trimmed: &str) -> bool {
    match trimmed.strip_prefix("import") {
        Some(rest) => rest.starts_with(' ') || rest.starts_with('\t'),
        None => false,
    }
}

/// Extract imported module names from a file's `header_text`.
pub(super) fn extract_import_modules(header_text: &str) -> Vec<&str> {
    let mut modules = Vec::new();
    for line in header_text.lines() {
        let trimmed = line.trim();
        let Some(rest) = trimmed.strip_prefix("import") else {
            continue;
        };
        if !(rest.starts_with(' ') || rest.starts_with('\t')) {
            continue;
        }
        let mut rest = rest.trim_start();
        if let Some(after_all) = rest.strip_prefix("all")
            && (after_all.starts_with(' ') || after_all.starts_with('\t'))
        {
            rest = after_all.trim_start();
        }
        let code = rest.split("--").next().unwrap_or("").trim();
        if let Some(mod_name) = code.split_whitespace().next()
            && !mod_name.is_empty()
        {
            modules.push(mod_name);
        }
    }
    modules
}

/// Check whether any `import Mod` in `header_text` corresponds to a local `.lean` source file
/// (or local compiled `.olean`) in `project_root`.
pub(super) fn has_local_workspace_import(project_root: &Path, header_text: &str) -> bool {
    let local_olean_dir = project_root.join(".lake/build/lib/lean");
    for module in extract_import_modules(header_text) {
        let rel_stem = module.replace('.', "/");
        let rel_source = format!("{rel_stem}.lean");
        if project_root.join(&rel_source).is_file()
            || project_root.join("src").join(&rel_source).is_file()
            || project_root.join("lean").join(&rel_source).is_file()
        {
            return true;
        }
        let rel_artifact = format!("{rel_stem}.olean");
        if local_olean_dir.join(&rel_artifact).is_file() {
            return true;
        }
    }
    false
}

/// Compute a deterministic signature of local `.olean` artifacts under
/// `<project_root>/.lake/build/lib/lean`.
///
/// Returns `0` when the file has no local workspace imports (so local edits never invalidate
/// a pure-Mathlib warm worker) or when no local `.olean` files exist.
pub(super) fn compute_local_olean_sig(project_root: &Path, header_text: &str) -> u64 {
    if !has_local_workspace_import(project_root, header_text) {
        return 0;
    }
    hash_local_oleans(&project_root.join(".lake/build/lib/lean"))
}

pub(super) fn hash_local_oleans(olean_dir: &Path) -> u64 {
    if !olean_dir.is_dir() {
        return 0;
    }
    let mut entries: Vec<(String, u128, u64)> = Vec::new();
    for entry in WalkDir::new(olean_dir).into_iter().filter_map(Result::ok) {
        if !entry.file_type().is_file() {
            continue;
        }
        let path = entry.path();
        if path.extension().and_then(|e| e.to_str()) != Some("olean") {
            continue;
        }
        let Ok(meta) = entry.metadata() else {
            continue;
        };
        let mtime_nanos = meta
            .modified()
            .ok()
            .and_then(|t| t.duration_since(UNIX_EPOCH).ok())
            .map_or(0, |d| d.as_nanos());
        let rel = path
            .strip_prefix(olean_dir)
            .unwrap_or(path)
            .to_string_lossy()
            .into_owned();
        entries.push((rel, mtime_nanos, meta.len()));
    }
    if entries.is_empty() {
        return 0;
    }
    entries.sort_by(|a, b| a.0.cmp(&b.0));

    let mut hasher = Xxh3::new();
    for (rel, mtime, len) in entries {
        hasher.update(rel.as_bytes());
        hasher.update(&[0u8]);
        hasher.update(&mtime.to_le_bytes());
        hasher.update(&len.to_le_bytes());
    }
    hasher.digest()
}

/// Compute the content-hash cache key `(xxh3_64(content), local_olean_sig)`.
pub(super) fn content_cache_key(content: &str, local_olean_sig: u64) -> (u64, u64) {
    (xxh3_64(content.as_bytes()), local_olean_sig)
}

pub(super) fn severity_label(severity: u8) -> &'static str {
    match severity {
        1 => "error",
        2 => "warning",
        _ => "info",
    }
}

/// Parse an LSP `diagnostics` JSON array into sorted 1-based-line, 0-based-col [`LeanDiag`]s.
pub(super) fn parse_lsp_diagnostics(raw_diags: &[Value]) -> Vec<LeanDiag> {
    let mut diags = Vec::with_capacity(raw_diags.len());
    for item in raw_diags {
        let severity = item
            .get("severity")
            .and_then(Value::as_u64)
            .map_or(1, |s| s.clamp(1, 3) as u8);
        let start = item.get("range").and_then(|r| r.get("start"));
        let line_0 = start
            .and_then(|s| s.get("line"))
            .and_then(Value::as_u64)
            .unwrap_or(0) as u32;
        let col_0 = start
            .and_then(|s| s.get("character"))
            .and_then(Value::as_u64)
            .unwrap_or(0) as u32;
        let message = item
            .get("message")
            .and_then(Value::as_str)
            .unwrap_or("")
            .trim_end_matches('\n')
            .to_string();
        diags.push(LeanDiag {
            severity,
            line: line_0.saturating_add(1),
            col: col_0,
            message,
        });
    }
    diags.sort_by_key(|d| (d.line, d.col));
    diags
}

/// Format diagnostics into Lean CLI-compatible `stdout` lines using `display_path`.
pub(super) fn format_diagnostics(display_path: &str, diags: &[LeanDiag]) -> String {
    let mut out = String::new();
    for d in diags {
        let _ = writeln!(
            out,
            "{display_path}:{}:{}: {}: {}",
            d.line,
            d.col,
            severity_label(d.severity),
            d.message
        );
    }
    out
}

pub(super) fn exit_code_for_diags(diags: &[LeanDiag]) -> i32 {
    i32::from(diags.iter().any(|d| d.severity == 1))
}

pub(super) fn canonicalize_file(canon_root: &Path, file: &Path) -> PathBuf {
    std::fs::canonicalize(file).unwrap_or_else(|_| {
        if file.is_absolute() {
            file.to_path_buf()
        } else {
            canon_root.join(file)
        }
    })
}

pub(super) fn file_uri_for_worker(canon_root: &Path, canon_file: &Path) -> String {
    if let Ok(rel) = canon_file.strip_prefix(canon_root) {
        let root_str = canon_root.to_string_lossy().replace(' ', "%20");
        let rel_str = rel.to_string_lossy().replace(' ', "%20");
        format!("file://{root_str}/{rel_str}")
    } else {
        path_to_uri(canon_file)
    }
}

pub(super) fn utf16_len(s: &str) -> u32 {
    s.encode_utf16().count() as u32
}

/// Compute a byte-exact minimal `(start_line, start_char, end_line, end_char, replacement)`
/// LSP incremental edit (0-based positions, UTF-16 code-unit columns) transforming `old_text`
/// into `new_text`, or `None` if both texts are identical.
pub(super) fn compute_incremental_change(
    old_text: &str,
    new_text: &str,
    min_prefix_lines: usize,
) -> Option<(u32, u32, u32, u32, String)> {
    let old_lines: Vec<&str> = old_text.split_inclusive('\n').collect();
    let new_lines: Vec<&str> = new_text.split_inclusive('\n').collect();

    let min_len = old_lines.len().min(new_lines.len());
    let mut prefix = 0usize;
    while prefix < min_len && old_lines[prefix] == new_lines[prefix] {
        prefix += 1;
    }
    if min_prefix_lines <= min_len && old_lines[..min_prefix_lines] == new_lines[..min_prefix_lines]
    {
        prefix = prefix.max(min_prefix_lines);
    }

    if prefix == old_lines.len() && prefix == new_lines.len() {
        return None;
    }

    let mut suffix = 0usize;
    while prefix + suffix < old_lines.len()
        && prefix + suffix < new_lines.len()
        && old_lines[old_lines.len() - 1 - suffix] == new_lines[new_lines.len() - 1 - suffix]
    {
        suffix += 1;
    }

    let start_line = prefix as u32;
    let start_char = 0u32;

    let old_end_idx = old_lines.len() - suffix;
    let (end_line, end_char) = if old_end_idx < old_lines.len() {
        (old_end_idx as u32, 0u32)
    } else if old_lines.is_empty() || old_text.ends_with('\n') {
        (old_lines.len() as u32, 0u32)
    } else {
        let last_idx = old_lines.len() - 1;
        (last_idx as u32, utf16_len(old_lines[last_idx]))
    };

    let replacement = new_lines[prefix..new_lines.len() - suffix].concat();
    Some((start_line, start_char, end_line, end_char, replacement))
}

// ---------------------------------------------------------------------------
// Live `$/lean/plainGoal`, speculative autofix, and downstream `sorry`-elision
// ---------------------------------------------------------------------------

pub(super) const PLAIN_GOAL_TIMEOUT: Duration = Duration::from_millis(300);
pub(super) const PLAIN_GOAL_MAX_LINES: usize = 14;
const PLAIN_GOAL_MAX_CHARS: usize = 900;
pub(super) const AUTOFIX_HINT_TOTAL_BUDGET: Duration = Duration::from_millis(1200);
pub(super) const AUTOFIX_HEAL_TOTAL_BUDGET: Duration = Duration::from_millis(2200);
pub(super) const AUTOFIX_FAST_FILE_MAX_MS: f64 = 2200.0;
pub(super) const AUTOFIX_NO_GOALS_MAX_MS: f64 = 5000.0;
pub(super) const MAX_SHARD_WORKERS: usize = 2;
pub(super) const MAX_REPAIR_TARGETS: usize = 2;

pub(super) fn parse_plain_goal_result(val: &Value) -> Option<String> {
    if val.is_null() {
        return None;
    }
    let raw = if let Some(goals) = val.get("goals").and_then(Value::as_array) {
        let joined: Vec<&str> = goals
            .iter()
            .filter_map(Value::as_str)
            .map(str::trim)
            .filter(|s| !s.is_empty())
            .collect();
        if joined.is_empty() {
            return None;
        }
        joined.join("\n\n")
    } else {
        let rendered = val.get("rendered").and_then(Value::as_str)?;
        let s = rendered.trim();
        let s = s
            .strip_prefix("```lean")
            .or_else(|| s.strip_prefix("```"))
            .unwrap_or(s);
        let s = s.strip_suffix("```").unwrap_or(s).trim();
        if s.is_empty() || s.eq_ignore_ascii_case("no goals") {
            return None;
        }
        s.to_string()
    };

    if raw.eq_ignore_ascii_case("no goals") {
        return None;
    }

    let mut out = String::new();
    let mut char_count = 0usize;
    let mut truncated = false;

    for (line_count, line) in raw.lines().enumerate() {
        if line_count >= PLAIN_GOAL_MAX_LINES {
            truncated = true;
            break;
        }
        let line_chars = line.chars().count();
        if char_count + line_chars > PLAIN_GOAL_MAX_CHARS {
            let rem = PLAIN_GOAL_MAX_CHARS.saturating_sub(char_count);
            if rem > 16 {
                if !out.is_empty() {
                    out.push('\n');
                }
                let prefix: String = line.chars().take(rem).collect();
                out.push_str(prefix.trim_end());
                out.push_str("...");
            }
            truncated = true;
            break;
        }
        if !out.is_empty() {
            out.push('\n');
            char_count += 1;
        }
        out.push_str(line);
        char_count += line_chars;
    }

    if truncated && !out.ends_with("...") {
        out.push_str("\n  ...");
    }

    if out.trim().is_empty() {
        None
    } else {
        Some(out)
    }
}
