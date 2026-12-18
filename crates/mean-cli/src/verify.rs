//! Clean raw-kernel verification (`mean verify`) with forbidden-token auditing
//! and optional file/proof modularity caps.

use anyhow::{Context, Result, bail};
use mean_engine::search::LocalHypergraph;
use mean_engine::{find_project_root, find_real_binary};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};

const VERIFY_BANNED_TOKENS: &[&str] = &[
    "sorry",
    "sorryAx",
    "admit",
    "axiom",
    "native_decide",
    "implemented_by",
    "skipKernelTC",
    "ofReduceBool",
];

const DECL_MODIFIERS: &[&str] = &[
    "private ",
    "protected ",
    "public ",
    "noncomputable ",
    "partial ",
    "unsafe ",
    "meta ",
];

const TOP_CMD_KEYWORDS: &[&str] = &[
    "theorem",
    "lemma",
    "def",
    "abbrev",
    "structure",
    "inductive",
    "instance",
    "class",
    "opaque",
    "axiom",
    "example",
    "namespace",
    "section",
    "end",
    "open",
    "variable",
    "universe",
    "set_option",
    "attribute",
    "mutual",
];

/// Options controlling `mean verify`.
#[derive(Clone, Copy, Debug, Default)]
pub(crate) struct VerifyOptions {
    pub(crate) allow_sorry: bool,
    pub(crate) max_file_lines: Option<usize>,
    pub(crate) max_proof_lines: Option<usize>,
    pub(crate) no_style: bool,
}

impl VerifyOptions {
    /// Resolve effective style caps from CLI flags and optional environment
    /// variables (`MEAN_MAX_FILE_LINES`, `MEAN_MAX_PROOF_LINES`).
    fn effective_caps(self) -> (Option<usize>, Option<usize>) {
        if self.no_style {
            return (None, None);
        }
        let file_cap = self
            .max_file_lines
            .or_else(|| env_usize("MEAN_MAX_FILE_LINES"));
        let proof_cap = self
            .max_proof_lines
            .or_else(|| env_usize("MEAN_MAX_PROOF_LINES"));
        (file_cap, proof_cap)
    }
}

fn env_usize(name: &str) -> Option<usize> {
    std::env::var(name)
        .ok()
        .and_then(|v| v.trim().parse::<usize>().ok())
        .filter(|&n| n > 0)
}

/// Run clean raw-kernel verification on a `.lean` file or a Lake module name.
pub(crate) fn run_verify_cmd(target: &str, opts: VerifyOptions) -> Result<i32> {
    let target_path = Path::new(target);
    if target_path.is_file() {
        return verify_file(target_path, opts);
    }

    // Treat non-path targets (e.g. `MyPkg.MyMod`) as a Lake module name.
    if target_path
        .extension()
        .is_some_and(|e| e.eq_ignore_ascii_case("lean"))
        || target.contains(std::path::MAIN_SEPARATOR)
    {
        bail!("file not found: {target}");
    }

    let cwd = std::env::current_dir().context("failed to determine current working directory")?;
    let project = find_project_root(&cwd);
    let mod_file: PathBuf = project
        .join(target.replace('.', "/"))
        .with_extension("lean");
    if mod_file.is_file() {
        let content = std::fs::read_to_string(&mod_file)
            .with_context(|| format!("failed to read {}", mod_file.display()))?;
        if !check_source_gates(&mod_file, &content, opts) {
            return Ok(1);
        }
    }

    let real_lake = find_real_binary("lake")?;
    let status = Command::new(&real_lake)
        .args(["build", target])
        .current_dir(&project)
        .env("MEAN_SHIM_BYPASS", "1")
        .stdin(Stdio::inherit())
        .stdout(Stdio::inherit())
        .stderr(Stdio::inherit())
        .status()
        .with_context(|| format!("failed to execute {}", real_lake.display()))?;
    Ok(status.code().unwrap_or(1))
}

fn verify_file(file: &Path, opts: VerifyOptions) -> Result<i32> {
    let content = std::fs::read_to_string(file)
        .with_context(|| format!("failed to read {}", file.display()))?;
    if !check_source_gates(file, &content, opts) {
        return Ok(1);
    }

    let project = find_project_root(file);
    if !opts.allow_sorry {
        let hg = LocalHypergraph::build(&project);
        let taints = hg.file_taint_reports(&project, file);
        if !taints.is_empty() {
            for report in &taints {
                eprintln!(
                    "{}: error: transitive sorry/axiom taint detected — {report}",
                    file.display()
                );
            }
            return Ok(1);
        }
    }
    let real_lake = find_real_binary("lake")?;
    let real_lean = find_real_binary("lean")?;
    let has_lake =
        project.join("lakefile.toml").is_file() || project.join("lakefile.lean").is_file();

    let status = if has_lake {
        Command::new(&real_lake)
            .args(["env", "lean"])
            .arg(file)
            .current_dir(&project)
            .env("MEAN_SHIM_BYPASS", "1")
            .stdin(Stdio::inherit())
            .stdout(Stdio::inherit())
            .stderr(Stdio::inherit())
            .status()
            .with_context(|| format!("failed to execute {}", real_lake.display()))?
    } else {
        Command::new(&real_lean)
            .arg(file)
            .env("MEAN_SHIM_BYPASS", "1")
            .stdin(Stdio::inherit())
            .stdout(Stdio::inherit())
            .stderr(Stdio::inherit())
            .status()
            .with_context(|| format!("failed to execute {}", real_lean.display()))?
    };

    Ok(status.code().unwrap_or(1))
}

fn check_source_gates(file: &Path, content: &str, opts: VerifyOptions) -> bool {
    let token_violations = scan_banned_tokens(content, opts.allow_sorry);
    for (line_no, tok) in &token_violations {
        eprintln!(
            "{}:{line_no}: error: forbidden token `{tok}` found during verification",
            file.display()
        );
    }

    let (file_cap, proof_cap) = opts.effective_caps();
    let style_issues = check_modularity(file, content, file_cap, proof_cap);
    for issue in &style_issues {
        eprintln!("{}: error: {issue}", file.display());
    }

    token_violations.is_empty() && style_issues.is_empty()
}

fn scan_banned_tokens(content: &str, allow_sorry: bool) -> Vec<(usize, &'static str)> {
    let mut violations = Vec::new();
    let mut in_block_comment = 0usize;
    for (idx, line) in content.lines().enumerate() {
        let mut rest = line;
        if rest.contains("/-") {
            in_block_comment += rest.matches("/-").count();
        }
        if in_block_comment > 0 {
            in_block_comment = in_block_comment.saturating_sub(rest.matches("-/").count());
            continue;
        }
        if let Some(pos) = rest.find("--") {
            rest = &rest[..pos];
        }
        for &tok in VERIFY_BANNED_TOKENS {
            if allow_sorry && matches!(tok, "sorry" | "sorryAx" | "admit") {
                continue;
            }
            if contains_identifier(rest, tok) {
                violations.push((idx + 1, tok));
            }
        }
    }
    violations
}

fn check_modularity(
    file: &Path,
    content: &str,
    max_file_lines: Option<usize>,
    max_proof_lines: Option<usize>,
) -> Vec<String> {
    if max_file_lines.is_none() && max_proof_lines.is_none() {
        return Vec::new();
    }

    let lines: Vec<&str> = content.lines().collect();
    if is_generated_file(&lines) {
        return Vec::new();
    }

    let mut problems = Vec::new();

    if let Some(cap) = max_file_lines
        && lines.len() > cap
    {
        if let Some(head_len) = git_head_line_count(file)
            && head_len > cap
        {
            if lines.len() > head_len {
                problems.push(format!(
                    "file grew from {head_len} to {} lines (already over {cap}-line cap); extract new proofs into a submodule",
                    lines.len()
                ));
            }
        } else {
            problems.push(format!(
                "file is {} lines (cap {cap}); split into submodules",
                lines.len()
            ));
        }
    }

    let is_cert_file = file
        .file_name()
        .and_then(|n| n.to_str())
        .is_some_and(|n| n.ends_with("Cert.lean"));

    if let Some(proof_cap) = max_proof_lines
        && !is_cert_file
    {
        let mut i = 0;
        while i < lines.len() {
            let Some((decl_indent, decl_name)) = parse_proof_decl(lines[i]) else {
                i += 1;
                continue;
            };
            let mut j = i + 1;
            while j < lines.len() {
                let ln = lines[j];
                if !ln.trim().is_empty() {
                    let indent = ln.len() - ln.trim_start_matches(' ').len();
                    if indent <= decl_indent && is_top_cmd_start(ln.trim_start_matches(' ')) {
                        break;
                    }
                }
                j += 1;
            }
            let mut end = j;
            while end > i + 1 && lines[end - 1].trim().is_empty() {
                end -= 1;
            }
            let span = end - i;
            if span > proof_cap {
                problems.push(format!(
                    "`{decl_name}` (line {}) is {span} lines (cap {proof_cap}); factor out helper lemmas",
                    i + 1
                ));
            }
            i = j;
        }
    }

    problems
}

fn is_generated_file(lines: &[&str]) -> bool {
    lines.iter().take(15).any(|ln| {
        let lower = ln.to_ascii_lowercase();
        lower.contains("auto-generated")
            || lower.contains("autogenerated")
            || lower.contains("auto generated")
            || lower.contains("do not edit")
            || lower.contains("generated by")
    })
}

fn git_head_line_count(file: &Path) -> Option<usize> {
    let abs = std::fs::canonicalize(file).ok()?;
    let parent = abs.parent()?;
    let top_out = Command::new("git")
        .args(["-C"])
        .arg(parent)
        .args(["rev-parse", "--show-toplevel"])
        .output()
        .ok()?;
    if !top_out.status.success() {
        return None;
    }
    let root = std::fs::canonicalize(String::from_utf8_lossy(&top_out.stdout).trim()).ok()?;
    let rel = abs.strip_prefix(&root).ok()?;
    let spec = format!("HEAD:{}", rel.to_string_lossy());
    let show_out = Command::new("git")
        .args(["-C"])
        .arg(&root)
        .args(["show", &spec])
        .output()
        .ok()?;
    if !show_out.status.success() {
        return None;
    }
    Some(String::from_utf8_lossy(&show_out.stdout).lines().count())
}

fn strip_leading_attrs_and_modifiers(mut s: &str) -> &str {
    loop {
        s = s.trim_start();
        if let Some(after_at) = s.strip_prefix("@[")
            && let Some(close) = after_at.find(']')
        {
            s = &after_at[close + 1..];
            continue;
        }
        let mut stripped = false;
        for prefix in DECL_MODIFIERS {
            if let Some(after) = s.strip_prefix(prefix) {
                s = after;
                stripped = true;
                break;
            }
        }
        if !stripped {
            return s;
        }
    }
}

fn parse_proof_decl(line: &str) -> Option<(usize, &str)> {
    let indent = line.len() - line.trim_start_matches(' ').len();
    let rest = strip_leading_attrs_and_modifiers(&line[indent..]);
    let after_kw = rest
        .strip_prefix("theorem ")
        .or_else(|| rest.strip_prefix("lemma "))?
        .trim_start();
    let name_end = after_kw
        .find(|c: char| !(c.is_alphanumeric() || matches!(c, '_' | '.' | '\'')))
        .unwrap_or(after_kw.len());
    let name = &after_kw[..name_end];
    (!name.is_empty()).then_some((indent, name))
}

fn is_top_cmd_start(trimmed: &str) -> bool {
    if trimmed.starts_with("@[")
        || trimmed.starts_with("/-!")
        || trimmed.starts_with("/--")
        || trimmed.starts_with('#')
    {
        return true;
    }
    let rest = strip_leading_attrs_and_modifiers(trimmed);
    TOP_CMD_KEYWORDS.iter().any(|&kw| {
        rest.starts_with(kw)
            && rest
                .as_bytes()
                .get(kw.len())
                .is_none_or(|&b| !is_ident_byte(b))
    })
}

fn contains_identifier(haystack: &str, needle: &str) -> bool {
    let bytes = haystack.as_bytes();
    let mut start = 0;
    while let Some(pos) = haystack[start..].find(needle) {
        let abs = start + pos;
        let end = abs + needle.len();
        let left_ok = abs == 0 || !is_ident_byte(bytes[abs - 1]);
        let right_ok = end == bytes.len() || !is_ident_byte(bytes[end]);
        if left_ok && right_ok {
            return true;
        }
        start = abs + 1;
    }
    false
}

const fn is_ident_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric() || b == b'_' || b == b'\''
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::fmt::Write as _;

    #[test]
    fn scans_banned_tokens_ignoring_comments() {
        let src = "-- sorry in comment\n/- native_decide -/\ntheorem a : True := by\n  sorry\n";
        let hits = scan_banned_tokens(src, false);
        assert_eq!(hits, vec![(4, "sorry")]);
        assert_eq!(scan_banned_tokens(src, true), Vec::<(usize, &str)>::new());
    }

    #[test]
    fn enforces_opt_in_file_and_proof_caps() {
        let mut long_proof = String::from("theorem big : True := by\n");
        for _ in 0..10 {
            long_proof.push_str("  have : True := trivial\n");
        }
        long_proof.push_str("  trivial\n");

        // Disabled by default (None, None)
        assert_eq!(
            check_modularity(Path::new("A.lean"), &long_proof, None, None),
            Vec::<String>::new()
        );

        // Triggered when caps are passed
        let errs = check_modularity(Path::new("A.lean"), &long_proof, Some(8), Some(5));
        assert_eq!(errs.len(), 2, "expected file + proof cap errors: {errs:?}");
        assert!(errs[0].contains("cap 8"));
        assert!(errs[1].contains("`big`"));

        // Generated files and *Cert.lean proof caps are respected
        let mut generated = String::from("-- Auto-generated file. DO NOT EDIT.\n");
        let _ = write!(generated, "{long_proof}");
        assert_eq!(
            check_modularity(Path::new("Gen.lean"), &generated, Some(8), Some(5)),
            Vec::<String>::new()
        );
        assert_eq!(
            check_modularity(Path::new("TableCert.lean"), &long_proof, None, Some(5)),
            Vec::<String>::new()
        );
    }
}
