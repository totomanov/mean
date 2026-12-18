//! Deterministic `<100ms` pre-proof API dossier (`mean brief` and zero-mention `sorry` dossier).
//!
//! Parses a `.lean` file's imports, local helpers/definitions, and open `sorry` targets,
//! expands referenced local definitions up to 2 hops, and runs a single parallel pass over
//! the memory-mapped `MEANIDX4` index to surface exact Mathlib declarations and goal structure.

use super::index::{BriefAnchor, BriefApiHit, BriefQuery, query_brief_dossier};
use super::radar::ensure_search_index;
use anyhow::{Context, Result};
use rustc_hash::{FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};
use std::fmt::Write as _;
use std::fs;
use std::path::Path;
use std::time::Instant;
use xxhash_rust::xxh3::Xxh3;

const MAX_SIG_DISPLAY_CHARS: usize = 160;
const MAX_LOCAL_HELPERS: usize = 10;

/// Compact summary of a local definition or already-proved helper declaration in the same file.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LocalDeclSummary {
    pub name: String,
    pub kind: String,
    pub line: u32,
    pub signature: String,
}

/// Goal structure and extracted query anchors for one target theorem/lemma/subgoal.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct BriefTarget {
    pub name: String,
    pub kind: String,
    pub line: u32,
    pub has_sorry: bool,
    pub hyps_summary: String,
    pub goal_text: String,
    pub goal_head: Option<String>,
    pub anchors: Vec<String>,
}

/// Complete deterministic API dossier for a `.lean` file.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct BriefReport {
    pub file: String,
    pub elapsed_ms: f64,
    pub imports: Vec<String>,
    pub imports_full_mathlib: bool,
    pub local_helpers: Vec<LocalDeclSummary>,
    pub targets: Vec<BriefTarget>,
    pub apis: Vec<BriefApiHit>,
    pub dossier_hash: Option<String>,
}

#[derive(Clone, Debug)]
struct ParsedDecl {
    name: String,
    qualified_name: String,
    kind: String,
    line: u32,
    has_sorry: bool,
    header_norm: String,
    hyp_part: String,
    concl_part: String,
    body_text: String,
}

#[derive(Clone, Debug)]
struct ParsedFile {
    imports: Vec<String>,
    imports_full_mathlib: bool,
    import_keywords: Vec<String>,
    local_defs: Vec<ParsedDecl>,
    local_proved: Vec<ParsedDecl>,
    open_targets: Vec<ParsedDecl>,
    all_theorems: Vec<ParsedDecl>,
}

/// Compute per-target deterministic hashes for every open top-level `sorry` target in `content`
/// scoped to `abs_file`.
///
/// Hashes `(abs_file, target_kind, target_name, normalized_header)` independently per target
/// so closing one theorem never re-triggers the dossier for another unchanged open theorem.
#[must_use]
pub fn compute_sorry_dossier_hashes(abs_file: &Path, content: &str) -> Vec<String> {
    let parsed = parse_lean_file(content);
    hash_open_targets(abs_file, &parsed.open_targets)
}

/// Convenience wrapper returning a single comma-joined dossier hash string (or `None` if no
/// open top-level `sorry` target exists).
#[must_use]
pub fn compute_sorry_dossier_hash(abs_file: &Path, content: &str) -> Option<String> {
    let hashes = compute_sorry_dossier_hashes(abs_file, content);
    if hashes.is_empty() {
        None
    } else {
        Some(hashes.join(","))
    }
}

fn hash_open_targets(file_key: &Path, open_targets: &[ParsedDecl]) -> Vec<String> {
    let file_bytes = file_key.to_string_lossy();
    let mut out = Vec::with_capacity(open_targets.len());
    for t in open_targets {
        let mut h = Xxh3::new();
        h.update(b"MEANBRIEF2");
        h.update(file_bytes.as_bytes());
        h.update(&[0]);
        h.update(t.kind.as_bytes());
        h.update(&[0]);
        h.update(t.qualified_name.as_bytes());
        h.update(&[0]);
        h.update(t.header_norm.as_bytes());
        h.update(&[0]);
        out.push(format!("{:016x}", h.digest()));
    }
    out
}

/// Build a [`BriefReport`] for a `.lean` file against the project's `MEANIDX4` cache.
pub fn brief_for_file(project_root: &Path, file: &Path, limit: usize) -> Result<BriefReport> {
    let t0 = Instant::now();
    let content =
        fs::read_to_string(file).with_context(|| format!("failed to read {}", file.display()))?;
    let cache_path = ensure_search_index(project_root)?;
    let abs_file = fs::canonicalize(file).unwrap_or_else(|_| file.to_path_buf());
    brief_for_source_with_key(
        &content,
        &file.to_string_lossy(),
        &abs_file,
        &cache_path,
        limit,
        t0,
    )
}

/// Build a [`BriefReport`] for in-memory Lean source against an existing `MEANIDX4` index file.
pub fn brief_for_source(
    content: &str,
    display_path: &str,
    index_path: &Path,
    limit: usize,
    t0: Instant,
) -> Result<BriefReport> {
    brief_for_source_with_key(
        content,
        display_path,
        Path::new(display_path),
        index_path,
        limit,
        t0,
    )
}

/// Like [`brief_for_source`], using `file_key` (canonical path) for [`BriefReport::dossier_hash`].
pub fn brief_for_source_with_key(
    content: &str,
    display_path: &str,
    file_key: &Path,
    index_path: &Path,
    limit: usize,
    t0: Instant,
) -> Result<BriefReport> {
    let parsed = parse_lean_file(content);
    let hashes = hash_open_targets(file_key, &parsed.open_targets);
    let dossier_hash = if hashes.is_empty() {
        None
    } else {
        Some(hashes.join(","))
    };

    // Choose open sorry targets; if none exist (e.g. `mean brief` on a complete file),
    // fall back to the last top-level theorem/lemma/example.
    let active_decls: Vec<&ParsedDecl> = if parsed.open_targets.is_empty() {
        parsed.all_theorems.iter().rev().take(1).collect()
    } else {
        parsed.open_targets.iter().collect()
    };

    let def_map: FxHashMap<&str, &ParsedDecl> = parsed
        .local_defs
        .iter()
        .flat_map(|d| [(d.name.as_str(), d), (d.qualified_name.as_str(), d)])
        .collect();

    let mut local_names: FxHashSet<String> = FxHashSet::default();
    for d in parsed
        .local_defs
        .iter()
        .chain(parsed.local_proved.iter())
        .chain(parsed.all_theorems.iter())
    {
        local_names.insert(d.name.clone());
        local_names.insert(d.qualified_name.clone());
    }

    let mut combined_query = BriefQuery {
        import_keywords: parsed.import_keywords.clone(),
        imports_full_mathlib: parsed.imports_full_mathlib,
        exclude_names: local_names.iter().cloned().collect(),
        ..BriefQuery::default()
    };
    let mut seen_anchors: FxHashSet<String> = FxHashSet::default();
    let mut seen_ctx: FxHashSet<String> = FxHashSet::default();
    let mut seen_hyp: FxHashSet<String> = FxHashSet::default();
    let mut seen_concl: FxHashSet<String> = FxHashSet::default();
    let mut seen_scalars: FxHashSet<String> = FxHashSet::default();
    let mut seen_domains: FxHashSet<String> = FxHashSet::default();

    // Activate domain namespaces mentioned anywhere in the file's imports.
    for imp in &parsed.imports {
        collect_active_domains(imp, &mut seen_domains, &mut combined_query.active_domains);
    }

    let mut targets: Vec<BriefTarget> = Vec::with_capacity(active_decls.len());
    for decl in &active_decls {
        let binders = extract_binder_names(&decl.hyp_part, &decl.concl_part);
        let expanded_def_text =
            expand_referenced_local_defs(&decl.hyp_part, &decl.concl_part, &def_map);

        let full_text = format!(
            "{}\n{}\n{}",
            decl.hyp_part, decl.concl_part, expanded_def_text
        );
        let scalars = extract_scalar_types(&full_text);
        for s in &scalars {
            if seen_scalars.insert(s.clone()) {
                combined_query.scalar_types.push(s.clone());
            }
        }
        collect_active_domains(
            &full_text,
            &mut seen_domains,
            &mut combined_query.active_domains,
        );

        let goal_head = detect_goal_head(&decl.concl_part, &scalars);
        if combined_query.goal_head.is_none() {
            combined_query.goal_head.clone_from(&goal_head);
        }

        let concl_ext =
            extract_math_terms(&decl.concl_part, &scalars, &binders, &local_names, true);
        let hyp_ext = extract_math_terms(&decl.hyp_part, &scalars, &binders, &local_names, false);
        let def_ext = if expanded_def_text.is_empty() {
            ExtractedTerms::default()
        } else {
            extract_math_terms(&expanded_def_text, &scalars, &binders, &local_names, false)
        };

        let mut target_anchors: Vec<String> = Vec::new();
        let mut add_anchor = |tok: &str, weight: f64, target_anchors: &mut Vec<String>| {
            let key = tok.to_ascii_lowercase();
            if !target_anchors.iter().any(|a| a.eq_ignore_ascii_case(tok))
                && target_anchors.len() < 6
            {
                target_anchors.push(tok.to_string());
            }
            if combined_query.anchors.len() < 6 && seen_anchors.insert(key) {
                combined_query.anchors.push(BriefAnchor {
                    token: tok.to_string(),
                    weight,
                });
            }
        };

        for a in &concl_ext.anchors {
            add_anchor(a, 1.2, &mut target_anchors);
        }
        for a in &hyp_ext.anchors {
            add_anchor(a, 1.0, &mut target_anchors);
        }
        for a in &def_ext.anchors {
            add_anchor(a, 0.9, &mut target_anchors);
        }

        // Fallback: if no specific anchors were found, use goal_head or narrow import keywords.
        if target_anchors.is_empty() {
            if let Some(gh) = goal_head.as_deref()
                && !matches!(gh, "Eq" | "LE" | "LT" | "Ne" | "Iff" | "Exists")
            {
                add_anchor(gh, 1.0, &mut target_anchors);
            }
            if !parsed.imports_full_mathlib {
                for kw in parsed.import_keywords.iter().take(2) {
                    add_anchor(kw, 0.85, &mut target_anchors);
                }
            }
        }

        for tok in concl_ext
            .context
            .iter()
            .chain(hyp_ext.context.iter())
            .chain(def_ext.context.iter())
        {
            if seen_ctx.insert(tok.to_ascii_lowercase()) && combined_query.context_tokens.len() < 16
            {
                combined_query.context_tokens.push(tok.clone());
            }
        }
        for tok in &concl_ext.shape_tokens {
            if seen_concl.insert(tok.to_ascii_lowercase()) && combined_query.concl_tokens.len() < 10
            {
                combined_query.concl_tokens.push(tok.clone());
            }
        }
        for tok in hyp_ext
            .shape_tokens
            .iter()
            .chain(def_ext.shape_tokens.iter())
        {
            if seen_hyp.insert(tok.to_ascii_lowercase()) && combined_query.hyp_tokens.len() < 12 {
                combined_query.hyp_tokens.push(tok.clone());
            }
        }

        targets.push(BriefTarget {
            name: decl.qualified_name.clone(),
            kind: decl.kind.clone(),
            line: decl.line,
            has_sorry: decl.has_sorry,
            hyps_summary: compact_ws_truncated(&strip_decl_prefix(&decl.hyp_part), 180),
            goal_text: compact_ws_truncated(&decl.concl_part, 200),
            goal_head,
            anchors: target_anchors,
        });
    }

    let apis = if index_path.is_file() {
        query_brief_dossier(index_path, &combined_query, limit.clamp(1, 24)).unwrap_or_default()
    } else {
        Vec::new()
    };

    // Collect local proved helpers & defs preceding the last open target.
    let max_target_line = targets.iter().map(|t| t.line).max().unwrap_or(u32::MAX);
    let mut local_helpers: Vec<LocalDeclSummary> = parsed
        .local_defs
        .iter()
        .chain(parsed.local_proved.iter())
        .filter(|d| d.line < max_target_line)
        .map(|d| LocalDeclSummary {
            name: d.qualified_name.clone(),
            kind: d.kind.clone(),
            line: d.line,
            signature: compact_ws_truncated(&d.header_norm, 120),
        })
        .collect();
    local_helpers.sort_by_key(|d| d.line);
    if local_helpers.len() > MAX_LOCAL_HELPERS {
        let start = local_helpers.len() - MAX_LOCAL_HELPERS;
        local_helpers = local_helpers.split_off(start);
    }

    Ok(BriefReport {
        file: display_path.to_string(),
        elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
        imports: parsed.imports,
        imports_full_mathlib: parsed.imports_full_mathlib,
        local_helpers,
        targets,
        apis,
        dossier_hash,
    })
}

/// Format a [`BriefReport`] for `mean brief <file.lean>` on stdout.
#[must_use]
pub fn format_brief_report(report: &BriefReport) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "[mean brief] {} ({:.1}ms, {} target(s))",
        report.file,
        report.elapsed_ms,
        report.targets.len()
    );
    if !report.imports.is_empty() {
        let imp_list: Vec<&str> = report.imports.iter().take(8).map(String::as_str).collect();
        let more = if report.imports.len() > 8 {
            format!(" (+{} more)", report.imports.len() - 8)
        } else {
            String::new()
        };
        let _ = writeln!(out, "Imports: {}{more}", imp_list.join(", "));
    }
    if !report.local_helpers.is_empty() {
        out.push_str("Local declarations in file:\n");
        for h in &report.local_helpers {
            let _ = writeln!(
                out,
                "  - {} {} (L{}) : {}",
                h.kind, h.name, h.line, h.signature
            );
        }
    }
    for t in &report.targets {
        let status = if t.has_sorry {
            "open sorry"
        } else {
            "complete"
        };
        let _ = writeln!(
            out,
            "Target {} `{}` (L{}, {status}):",
            t.kind, t.name, t.line
        );
        if !t.hyps_summary.is_empty() {
            let _ = writeln!(out, "  hyps: {}", t.hyps_summary);
        }
        let _ = writeln!(out, "  goal: {}", t.goal_text);
        if !t.anchors.is_empty() {
            let _ = writeln!(out, "  keys: {}", t.anchors.join(", "));
        }
    }
    if report.apis.is_empty() {
        out.push_str("Mathlib APIs: (no matching declarations in index)\n");
    } else {
        let _ = writeln!(
            out,
            "Mathlib APIs ({} exact MEANIDX4 signatures):",
            report.apis.len()
        );
        for hit in &report.apis {
            let sig = format_conclusion_preserving_sig(&hit.signature, MAX_SIG_DISPLAY_CHARS);
            let _ = writeln!(out, "  - {} : {sig}", hit.name);
        }
    }
    out
}

/// Format an ultra-compact `[mean dossier]` block for auto-appending in the transparent `lean` shim.
#[must_use]
pub fn format_shim_dossier(report: &BriefReport, max_apis: usize) -> String {
    if report.apis.is_empty() && report.local_helpers.is_empty() {
        return String::new();
    }
    let mut out = String::new();
    let _ = write!(
        out,
        "[mean dossier] Mathlib API brief for open `sorry` in {} ({:.1}ms):",
        report.file, report.elapsed_ms
    );
    for t in report.targets.iter().take(2) {
        let _ = write!(
            out,
            "\n  target `{}` (L{}) | goal: {}",
            t.name,
            t.line,
            compact_ws_truncated(&t.goal_text, 140)
        );
    }
    for hit in report.apis.iter().take(max_apis) {
        let sig = format_conclusion_preserving_sig(&hit.signature, 145);
        let _ = write!(out, "\n  - {} : {sig}", hit.name);
    }
    out
}

/// Keep the conclusion (tail) of long signatures visible instead of cutting off the RHS.
fn format_conclusion_preserving_sig(sig: &str, max_chars: usize) -> String {
    let compact: String = sig.split_whitespace().collect::<Vec<_>>().join(" ");
    let chars: Vec<char> = compact.chars().collect();
    if chars.len() <= max_chars {
        return compact;
    }
    let head_len = (max_chars / 3).min(48);
    let tail_len = max_chars.saturating_sub(head_len + 5);
    let head: String = chars[..head_len].iter().collect();
    let tail: String = chars[chars.len() - tail_len..].iter().collect();
    format!("{head} ... {tail}")
}

fn compact_ws_truncated(s: &str, max_chars: usize) -> String {
    let compact: String = s.split_whitespace().collect::<Vec<_>>().join(" ");
    let mut chars = compact.chars();
    let prefix: String = chars.by_ref().take(max_chars).collect();
    if chars.next().is_some() {
        format!("{prefix}…")
    } else {
        prefix
    }
}

fn strip_decl_prefix(hyp_part: &str) -> String {
    let trimmed = hyp_part.trim();
    // Drop `<kind> <name>` at the start so only binders remain.
    let mut parts = trimmed.splitn(3, char::is_whitespace);
    let _ = parts.next();
    let _ = parts.next();
    parts.next().unwrap_or("").trim().to_string()
}

fn parse_lean_file(content: &str) -> ParsedFile {
    let cleaned = strip_comments_and_strings_preserving_lines(content);
    let lines: Vec<&str> = cleaned.lines().collect();

    let mut imports: Vec<String> = Vec::new();
    let mut ns_stack: Vec<String> = Vec::new();
    let mut decl_starts: Vec<(usize, String, String, String)> = Vec::new();

    for (idx, line) in lines.iter().enumerate() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        // Parse `import`, `public import`, `private import`, `meta import`.
        if let Some(mod_name) = parse_import_line(trimmed) {
            imports.push(mod_name.to_string());
            continue;
        }
        if let Some(rest) = trimmed.strip_prefix("namespace ") {
            if let Some(ns) = rest.split_whitespace().next()
                && !ns.is_empty()
            {
                ns_stack.push(ns.to_string());
            }
            continue;
        }
        if trimmed == "end" || trimmed.starts_with("end ") {
            let _ = ns_stack.pop();
            continue;
        }
        if line.starts_with(' ') || line.starts_with('\t') {
            continue;
        }

        if let Some((kind, name)) = parse_top_decl_start(trimmed, idx + 1) {
            let qualified = if ns_stack.is_empty() || kind == "example" {
                name.clone()
            } else {
                format!("{}.{name}", ns_stack.join("."))
            };
            decl_starts.push((idx, kind.to_string(), name, qualified));
        }
    }

    let imports_full_mathlib = imports.iter().any(|m| m == "Mathlib");
    let import_keywords = extract_import_keywords(&imports);

    let mut local_defs = Vec::new();
    let mut local_proved = Vec::new();
    let mut open_targets = Vec::new();
    let mut all_theorems = Vec::new();

    for (pos, (start_idx, kind, name, qualified)) in decl_starts.iter().enumerate() {
        let end_idx = decl_starts
            .get(pos + 1)
            .map_or(lines.len(), |(next_i, _, _, _)| *next_i);
        let block = lines[*start_idx..end_idx].join("\n");
        let has_sorry = contains_word(&block, "sorry");

        let (header_raw, body_text) = split_header_and_body(&block);
        let header_norm = header_raw.split_whitespace().collect::<Vec<_>>().join(" ");
        let (hyp_part, concl_part) = split_first_top_colon(header_raw)
            .unwrap_or_else(|| (header_raw.to_string(), String::new()));

        let decl = ParsedDecl {
            name: name.clone(),
            qualified_name: qualified.clone(),
            kind: kind.clone(),
            line: u32::try_from(*start_idx + 1).unwrap_or(u32::MAX),
            has_sorry,
            header_norm,
            hyp_part,
            concl_part,
            body_text: body_text.to_string(),
        };

        if matches!(kind.as_str(), "theorem" | "lemma" | "example") {
            if has_sorry {
                open_targets.push(decl.clone());
            } else {
                local_proved.push(decl.clone());
            }
            all_theorems.push(decl);
        } else {
            local_defs.push(decl);
        }
    }

    ParsedFile {
        imports,
        imports_full_mathlib,
        import_keywords,
        local_defs,
        local_proved,
        open_targets,
        all_theorems,
    }
}

fn parse_import_line(trimmed: &str) -> Option<&str> {
    let mut rest = trimmed;
    loop {
        if let Some(r) = rest.strip_prefix("public ") {
            rest = r.trim_start();
        } else if let Some(r) = rest.strip_prefix("private ") {
            rest = r.trim_start();
        } else if let Some(r) = rest.strip_prefix("meta ") {
            rest = r.trim_start();
        } else {
            break;
        }
    }
    let after = rest.strip_prefix("import ")?;
    after.split_whitespace().next().filter(|s| !s.is_empty())
}

fn parse_top_decl_start(trimmed: &str, line_1: usize) -> Option<(&'static str, String)> {
    let mut rest = trimmed;
    // Strip leading inline attributes like `@[simp] theorem ...` or `@[expose] noncomputable def ...`.
    while rest.starts_with("@[") {
        let close = rest.find(']')?;
        rest = rest[close + 1..].trim_start();
    }
    while let Some(r) = rest
        .strip_prefix("public ")
        .or_else(|| rest.strip_prefix("private "))
        .or_else(|| rest.strip_prefix("protected "))
        .or_else(|| rest.strip_prefix("noncomputable "))
        .or_else(|| rest.strip_prefix("meta "))
        .or_else(|| rest.strip_prefix("partial "))
        .or_else(|| rest.strip_prefix("local "))
        .or_else(|| rest.strip_prefix("scoped "))
    {
        rest = r.trim_start();
    }
    let (kind, after) = if let Some(r) = rest.strip_prefix("theorem ") {
        ("theorem", r)
    } else if let Some(r) = rest.strip_prefix("lemma ") {
        ("lemma", r)
    } else if let Some(r) = rest.strip_prefix("example ") {
        ("example", r)
    } else if let Some(r) = rest.strip_prefix("def ") {
        ("def", r)
    } else if let Some(r) = rest.strip_prefix("abbrev ") {
        ("abbrev", r)
    } else if let Some(r) = rest.strip_prefix("structure ") {
        ("structure", r)
    } else {
        let r = rest.strip_prefix("inductive ")?;
        ("inductive", r)
    };
    let name = if kind == "example" {
        format!("example@L{line_1}")
    } else {
        after
            .trim_start()
            .split(|c: char| c.is_whitespace() || matches!(c, '(' | '{' | '[' | '⦃' | ':'))
            .next()
            .unwrap_or("")
            .trim()
            .to_string()
    };
    if name.is_empty() {
        None
    } else {
        Some((kind, name))
    }
}

/// Split a declaration block into `(header, body)` at the first top-level `:=`
/// or pattern-match arm `\n  | `.
fn split_header_and_body(block: &str) -> (&str, &str) {
    let bytes = block.as_bytes();
    let mut depth = 0i32;
    let mut i = 0usize;
    while i < bytes.len() {
        let ch = block[i..].chars().next().unwrap_or(' ');
        match ch {
            '(' | '{' | '[' | '⦃' => depth += 1,
            ')' | '}' | ']' | '⦄' => depth = (depth - 1).max(0),
            ':' if depth == 0 && bytes.get(i + 1) == Some(&b'=') => {
                return (&block[..i], &block[i + 2..]);
            }
            '|' if depth == 0 && i > 0 => {
                // Pattern-matching `def foo : A → B\n  | ... => ...`
                let line_start = block[..i].rfind('\n').map_or(0, |p| p + 1);
                if block[line_start..i].trim().is_empty() {
                    return (&block[..line_start], &block[line_start..]);
                }
            }
            _ => {}
        }
        i += ch.len_utf8();
    }
    (block, "")
}

/// Split a declaration header at the FIRST top-level `:` (outside `()`, `{}`, `[]`, `⦃⦄`).
///
/// All parameter binders live inside brackets (`depth >= 1`), so the first depth-0 `:`
/// cleanly separates the binders from the theorem's conclusion even when the conclusion
/// contains top-level `∀ x : T, ∃ y : U, ...` quantifiers.
fn split_first_top_colon(header: &str) -> Option<(String, String)> {
    let bytes = header.as_bytes();
    let mut depth = 0i32;
    let mut i = 0usize;
    while i < bytes.len() {
        let ch = header[i..].chars().next()?;
        match ch {
            '(' | '{' | '[' | '⦃' => depth += 1,
            ')' | '}' | ']' | '⦄' => depth = (depth - 1).max(0),
            ':' if depth == 0 => {
                let next = header[i + 1..].chars().next();
                if next != Some(':') && next != Some('=') {
                    return Some((header[..i].to_string(), header[i + 1..].to_string()));
                }
            }
            _ => {}
        }
        i += ch.len_utf8();
    }
    None
}

fn extract_import_keywords(imports: &[String]) -> Vec<String> {
    let mut out = Vec::new();
    let mut seen = FxHashSet::default();
    for imp in imports {
        for seg in imp.split('.') {
            if seg.len() < 3
                || matches!(
                    seg,
                    "Mathlib"
                        | "Init"
                        | "Std"
                        | "Lean"
                        | "Batteries"
                        | "Data"
                        | "Algebra"
                        | "Analysis"
                        | "Order"
                        | "Group"
                        | "Ring"
                        | "Basic"
                        | "Defs"
                        | "Tactic"
                        | "SpecialFunctions"
                        | "BigOperators"
                        | "Logic"
                        | "Control"
                )
            {
                continue;
            }
            if seen.insert(seg.to_ascii_lowercase()) && out.len() < 8 {
                out.push(seg.to_string());
            }
        }
    }
    out
}

fn extract_binder_names(hyp_part: &str, concl_part: &str) -> FxHashSet<String> {
    let mut names = FxHashSet::default();
    // Scan top-level `(...)`, `{...}`, `⦃...⦄` groups in hyp_part for `<vars> : <type>`.
    let bytes = hyp_part.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        let ch = hyp_part[i..].chars().next().unwrap_or(' ');
        let close_ch = match ch {
            '(' => Some(')'),
            '{' => Some('}'),
            '⦃' => Some('⦄'),
            _ => None,
        };
        if let Some(close) = close_ch {
            let start = i + ch.len_utf8();
            let mut depth = 1i32;
            let mut j = start;
            let mut inner_colon: Option<usize> = None;
            while j < bytes.len() && depth > 0 {
                let c2 = hyp_part[j..].chars().next().unwrap_or(' ');
                if matches!(c2, '(' | '{' | '[' | '⦃') {
                    depth += 1;
                } else if matches!(c2, ')' | '}' | ']' | '⦄') {
                    depth -= 1;
                    if depth == 0 && c2 == close {
                        break;
                    }
                } else if c2 == ':' && depth == 1 && inner_colon.is_none() {
                    inner_colon = Some(j);
                }
                j += c2.len_utf8();
            }
            if let Some(cpos) = inner_colon {
                for tok in hyp_part[start..cpos].split_whitespace() {
                    if is_simple_ident(tok) {
                        names.insert(tok.to_string());
                    }
                }
            }
            i = j.saturating_add(1).min(bytes.len());
        } else {
            i += ch.len_utf8();
        }
    }

    // Also capture quantifier/binder variables after `∀`, `∃`, `∑`, `∏`, `fun` in both sides.
    for text in [hyp_part, concl_part] {
        for kw in ["∀ ", "∃ ", "∑ ", "∏ ", "fun "] {
            let mut rest = text;
            while let Some(pos) = rest.find(kw) {
                rest = &rest[pos + kw.len()..];
                for tok in rest.split_whitespace().take(4) {
                    let clean = tok.trim_matches(|c: char| matches!(c, '(' | ')' | ',' | ':'));
                    if matches!(clean, ":" | "," | "∈" | "=>" | "↦") || clean.is_empty() {
                        break;
                    }
                    if is_simple_ident(clean) {
                        names.insert(clean.to_string());
                    }
                }
            }
        }
    }
    names
}

fn is_simple_ident(s: &str) -> bool {
    let mut chars = s.chars();
    let Some(first) = chars.next() else {
        return false;
    };
    (first.is_alphabetic() || first == '_')
        && chars.all(|c| c.is_alphanumeric() || matches!(c, '_' | '\''))
}

/// Follow up to 2 hops of in-file `def`/`abbrev` bodies referenced by the target statement.
fn expand_referenced_local_defs(
    hyp_part: &str,
    concl_part: &str,
    def_map: &FxHashMap<&str, &ParsedDecl>,
) -> String {
    if def_map.is_empty() {
        return String::new();
    }
    let mut expanded = String::new();
    let mut visited: FxHashSet<&str> = FxHashSet::default();
    let mut frontier = format!("{hyp_part}\n{concl_part}");

    for _hop in 0..2 {
        let mut next_frontier = String::new();
        for (&def_name, decl) in def_map {
            if !visited.contains(decl.qualified_name.as_str()) && contains_word(&frontier, def_name)
            {
                visited.insert(decl.qualified_name.as_str());
                expanded.push_str(&decl.header_norm);
                expanded.push('\n');
                expanded.push_str(&decl.body_text);
                expanded.push('\n');
                next_frontier.push_str(&decl.body_text);
                next_frontier.push('\n');
            }
        }
        if next_frontier.is_empty() {
            break;
        }
        frontier = next_frontier;
    }
    expanded
}

fn extract_scalar_types(text: &str) -> Vec<String> {
    let mut out = Vec::new();
    let checks: &[(&str, &[&str])] = &[
        ("Nat", &["ℕ", "Nat"]),
        ("Int", &["ℤ", "Int"]),
        ("Real", &["ℝ", "Real"]),
        ("Rat", &["ℚ", "Rat"]),
        ("Complex", &["ℂ", "Complex"]),
    ];
    for &(canon, pats) in checks {
        if pats.iter().any(|p| {
            if p.is_ascii() {
                contains_word(text, p)
            } else {
                text.contains(p)
            }
        }) {
            out.push(canon.to_string());
        }
    }
    out
}

fn collect_active_domains(text: &str, seen: &mut FxHashSet<String>, out: &mut Vec<String>) {
    let markers: &[(&str, &[&str])] = &[
        ("complex", &["Complex", "ℂ"]),
        ("ordinal", &["Ordinal"]),
        ("cardinal", &["Cardinal"]),
        ("pnat", &["PNat", "ℕ+"]),
        ("enat", &["ENat", "ℕ∞"]),
        ("nnreal", &["NNReal", "ℝ≥0"]),
        ("ennreal", &["ENNReal", "ℝ≥0∞"]),
        ("zmod", &["ZMod"]),
        ("padic", &["Padic"]),
        ("mvpolynomial", &["MvPolynomial"]),
        ("laurentpolynomial", &["LaurentPolynomial"]),
        ("powerseries", &["PowerSeries"]),
        ("mvpowerseries", &["MvPowerSeries"]),
        ("manifold", &["Manifold", "ChartedSpace", "SmoothManifold"]),
        ("categorytheory", &["CategoryTheory", "Functor"]),
        ("algebraicgeometry", &["AlgebraicGeometry", "Scheme"]),
        ("scheme", &["Scheme"]),
        ("condensed", &["Condensed"]),
        ("wittvector", &["WittVector"]),
        ("modularform", &["ModularForm"]),
        ("measuretheory", &["MeasureTheory", "Measure", "∫"]),
        ("probabilitytheory", &["ProbabilityTheory"]),
        ("metric", &["Metric", "dist"]),
        ("uniformspace", &["UniformSpace", "UniformContinuous"]),
        ("filter", &["Filter", "Tendsto", "Eventually"]),
        (
            "topology",
            &["Topology", "Continuous", "IsOpen", "IsClosed", "nhds"],
        ),
        ("matrix", &["Matrix", "ᵀ"]),
        (
            "polynomial",
            &["Polynomial", "[X]", "ascPochhammer", "descPochhammer"],
        ),
        ("multiset", &["Multiset"]),
        ("finsupp", &["Finsupp"]),
        ("linearmap", &["LinearMap", "→ₗ"]),
        ("submodule", &["Submodule"]),
        ("ideal", &["Ideal"]),
        ("galois", &["Galois"]),
        ("simplegraph", &["SimpleGraph"]),
    ];
    for &(dom, pats) in markers {
        if pats.iter().any(|p| text.contains(p)) && seen.insert(dom.to_string()) {
            out.push(dom.to_string());
        }
    }
}

fn detect_goal_head(concl: &str, scalars: &[String]) -> Option<String> {
    if concl.contains("[MOD") || concl.contains('≡') {
        if scalars.iter().any(|s| s == "Int") && !scalars.iter().any(|s| s == "Nat") {
            return Some("Int.ModEq".to_string());
        }
        return Some("Nat.ModEq".to_string());
    }
    if concl.contains('↔') {
        return Some("Iff".to_string());
    }
    if concl.contains('≤') || concl.contains('≥') {
        return Some("LE".to_string());
    }
    if concl.contains('<') || concl.contains('>') {
        return Some("LT".to_string());
    }
    if concl.contains('≠') {
        return Some("Ne".to_string());
    }
    if concl.contains('=') {
        return Some("Eq".to_string());
    }
    if concl.contains('∣') {
        return Some("Dvd".to_string());
    }
    if concl.contains('∈') {
        return Some("Mem".to_string());
    }
    if concl.contains('⊆') {
        return Some("Subset".to_string());
    }
    if concl.contains('∃') {
        return Some("Exists".to_string());
    }
    None
}

#[derive(Default)]
struct ExtractedTerms {
    anchors: Vec<String>,
    context: Vec<String>,
    shape_tokens: Vec<String>,
}

impl ExtractedTerms {
    fn push_anchor(
        &mut self,
        seen_a: &mut FxHashSet<String>,
        seen_s: &mut FxHashSet<String>,
        tok: &str,
    ) {
        let lower = tok.to_ascii_lowercase();
        if seen_a.insert(lower.clone()) && self.anchors.len() < 8 {
            self.anchors.push(tok.to_string());
        }
        if seen_s.insert(lower) && self.shape_tokens.len() < 12 {
            self.shape_tokens.push(tok.to_string());
        }
    }

    fn push_ctx(&mut self, seen_c: &mut FxHashSet<String>, tok: &str) {
        if seen_c.insert(tok.to_ascii_lowercase()) && self.context.len() < 16 {
            self.context.push(tok.to_string());
        }
    }

    fn push_shape(&mut self, seen_s: &mut FxHashSet<String>, tok: &str) {
        if seen_s.insert(tok.to_ascii_lowercase()) && self.shape_tokens.len() < 12 {
            self.shape_tokens.push(tok.to_string());
        }
    }
}

fn extract_math_terms(
    text: &str,
    scalars: &[String],
    binders: &FxHashSet<String>,
    local_names: &FxHashSet<String>,
    is_concl: bool,
) -> ExtractedTerms {
    let mut res = ExtractedTerms::default();
    let mut seen_a = FxHashSet::default();
    let mut seen_c = FxHashSet::default();
    let mut seen_s = FxHashSet::default();

    let has_real = scalars.iter().any(|s| s == "Real");
    let has_nat = scalars.iter().any(|s| s == "Nat");
    let has_int = scalars.iter().any(|s| s == "Int");

    // 1. General Lean 4 & Mathlib notation → canonical constant anchors.
    if text.contains("[MOD") || text.contains('≡') {
        let modeq = if has_int && !has_nat {
            "Int.ModEq"
        } else {
            "Nat.ModEq"
        };
        res.push_anchor(&mut seen_a, &mut seen_s, modeq);
        res.push_ctx(&mut seen_c, "modeq");
    }
    if has_factorial_notation(text) {
        res.push_anchor(&mut seen_a, &mut seen_s, "Nat.factorial");
        res.push_ctx(&mut seen_c, "factorial");
    }
    if has_card_hash_notation(text) {
        if text.contains("Finset") || text.contains('∑') || text.contains('∈') || !is_concl {
            res.push_anchor(&mut seen_a, &mut seen_s, "Finset.card");
        }
        res.push_ctx(&mut seen_c, "card");
    }
    if text.contains("∑'") {
        res.push_anchor(&mut seen_a, &mut seen_s, "tsum");
        res.push_ctx(&mut seen_c, "tsum");
    } else if text.contains('∑') {
        res.push_anchor(&mut seen_a, &mut seen_s, "Finset.sum");
        res.push_ctx(&mut seen_c, "sum");
    }
    if text.contains("∏'") {
        res.push_anchor(&mut seen_a, &mut seen_s, "tprod");
        res.push_ctx(&mut seen_c, "tprod");
    } else if text.contains('∏') {
        res.push_anchor(&mut seen_a, &mut seen_s, "Finset.prod");
        res.push_ctx(&mut seen_c, "prod");
    }
    if text.contains('∫') {
        if text.contains("..") {
            res.push_anchor(&mut seen_a, &mut seen_s, "intervalIntegral");
        } else {
            res.push_anchor(&mut seen_a, &mut seen_s, "MeasureTheory.integral");
        }
    }
    if text.contains("[X]") {
        res.push_anchor(&mut seen_a, &mut seen_s, "Polynomial");
    }
    if text.contains("^[") {
        res.push_anchor(&mut seen_a, &mut seen_s, "Function.iterate");
    }
    if text.contains('‖') {
        res.push_anchor(&mut seen_a, &mut seen_s, "norm");
    }
    if text.contains('ᵀ') {
        res.push_anchor(&mut seen_a, &mut seen_s, "Matrix.transpose");
    }
    if text.contains("''") {
        res.push_anchor(&mut seen_a, &mut seen_s, "Set.image");
    }
    if text.contains("⁻¹'") {
        res.push_anchor(&mut seen_a, &mut seen_s, "Set.preimage");
    }
    if text.contains('√') {
        res.push_anchor(&mut seen_a, &mut seen_s, "Real.sqrt");
    }
    if text.contains('⌊') {
        res.push_ctx(&mut seen_c, "floor");
    }
    if text.contains('⌈') {
        res.push_ctx(&mut seen_c, "ceil");
    }
    if text.contains('∣') {
        res.push_shape(&mut seen_s, "Dvd");
        res.push_ctx(&mut seen_c, "dvd");
    }
    if text.contains('∈') {
        res.push_shape(&mut seen_s, "Mem");
        res.push_ctx(&mut seen_c, "mem");
    }
    if text.contains('⊆') {
        res.push_shape(&mut seen_s, "Subset");
    }
    if text.contains("Fin 2") {
        res.push_ctx(&mut seen_c, "fin_two");
        res.push_ctx(&mut seen_c, "two");
    } else if text.contains("Fin 3") {
        res.push_ctx(&mut seen_c, "fin_three");
    }
    if text.contains('^') {
        res.push_ctx(&mut seen_c, "pow");
        // Real exponentiation `(k ^ (x / k - 1))` vs Nat exponentiation.
        if has_real && text.contains('/') && !is_concl {
            res.push_anchor(&mut seen_a, &mut seen_s, "Real.rpow");
            res.push_ctx(&mut seen_c, "rpow");
        } else if has_nat && !has_real && !is_concl {
            res.push_anchor(&mut seen_a, &mut seen_s, "Nat.pow");
        }
    }
    if text.contains('≤') || text.contains('≥') {
        res.push_shape(&mut seen_s, "LE");
    }
    if text.contains('<') || text.contains('>') {
        res.push_shape(&mut seen_s, "LT");
    }

    // 2. Scan dotted and bare identifiers, skipping local binders and file-local decl names.
    let bytes = text.as_bytes();
    let mut i = 0usize;
    while i < bytes.len() {
        let ch = text[i..].chars().next().unwrap_or(' ');
        if ch.is_alphabetic() || ch == '_' {
            let start = i;
            i += ch.len_utf8();
            while i < bytes.len() {
                let c2 = text[i..].chars().next().unwrap_or(' ');
                if c2.is_alphanumeric() || matches!(c2, '_' | '.' | '\'') {
                    i += c2.len_utf8();
                } else {
                    break;
                }
            }
            let raw = text[start..i].trim_matches('.');
            if raw.is_empty() {
                continue;
            }
            // Handle method calls after closing parens like `(ascPochhammer ℝ n).eval`:
            // `start` is right after `.` in `).eval`.
            let after_dot_paren = start >= 2
                && bytes[start - 1] == b'.'
                && matches!(bytes[start - 2], b')' | b']' | b'}');
            if after_dot_paren {
                if !is_brief_keyword_noise(raw) && raw.len() >= 3 {
                    res.push_ctx(&mut seen_c, raw);
                    res.push_shape(&mut seen_s, raw);
                }
                continue;
            }

            if binders.contains(raw) || local_names.contains(raw) {
                continue;
            }
            let ident = strip_local_receiver(raw, binders);
            if ident.is_empty()
                || binders.contains(ident)
                || local_names.contains(ident)
                || is_brief_keyword_noise(ident)
            {
                continue;
            }

            if ident.contains('.') {
                res.push_anchor(&mut seen_a, &mut seen_s, ident);
                if let Some((_, leaf)) = ident.rsplit_once('.')
                    && leaf.len() >= 3
                {
                    res.push_ctx(&mut seen_c, leaf);
                }
            } else if is_scalar_or_generic_type(ident) {
                res.push_ctx(&mut seen_c, ident);
            } else if ident.chars().next().is_some_and(char::is_uppercase) || ident.len() >= 5 {
                res.push_anchor(&mut seen_a, &mut seen_s, ident);
                res.push_ctx(&mut seen_c, ident);
            } else if ident.len() >= 3 {
                res.push_ctx(&mut seen_c, ident);
                res.push_shape(&mut seen_s, ident);
            }
        } else {
            i += ch.len_utf8();
        }
    }

    res
}

fn strip_local_receiver<'a>(raw: &'a str, binders: &FxHashSet<String>) -> &'a str {
    if let Some((head, tail)) = raw.split_once('.')
        && (binders.contains(head)
            || (head.len() <= 2 && head.chars().next().is_some_and(char::is_lowercase)))
    {
        return tail;
    }
    raw
}

fn has_factorial_notation(text: &str) -> bool {
    let bytes = text.as_bytes();
    for (i, &b) in bytes.iter().enumerate() {
        if b == b'!' && i > 0 {
            let prev = bytes[i - 1];
            let next = bytes.get(i + 1).copied();
            if (prev == b')' || prev.is_ascii_alphanumeric())
                && !matches!(next, Some(b'=' | b'!' | b'-'))
            {
                return true;
            }
        }
    }
    false
}

fn has_card_hash_notation(text: &str) -> bool {
    let bytes = text.as_bytes();
    for (i, &b) in bytes.iter().enumerate() {
        if b == b'#' {
            let prev_ok = i == 0 || !bytes[i - 1].is_ascii_alphanumeric();
            let next = bytes.get(i + 1).copied();
            if prev_ok && matches!(next, Some(c) if c.is_ascii_alphabetic() || c == b'(') {
                // Skip `#check`, `#print`, `#eval`, `#reduce`.
                let rest = &text[i + 1..];
                if rest.starts_with("check")
                    || rest.starts_with("print")
                    || rest.starts_with("eval")
                    || rest.starts_with("reduce")
                {
                    continue;
                }
                return true;
            }
        }
    }
    false
}

fn is_scalar_or_generic_type(s: &str) -> bool {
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
            | "LE"
            | "LT"
            | "Iff"
    )
}

fn is_brief_keyword_noise(s: &str) -> bool {
    if s.chars().count() <= 2 {
        return true;
    }
    matches!(
        s,
        "theorem"
            | "lemma"
            | "example"
            | "def"
            | "abbrev"
            | "structure"
            | "inductive"
            | "class"
            | "instance"
            | "noncomputable"
            | "private"
            | "protected"
            | "public"
            | "meta"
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
            | "True"
            | "False"
            | "and"
            | "not"
            | "MOD"
            | "rfl"
            | "simp"
            | "ring"
            | "omega"
            | "linarith"
            | "calc"
    )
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

/// Strip `--` line comments, nested `/- ... -/` block comments, and double-quoted string
/// literals while preserving line numbers.
fn strip_comments_and_strings_preserving_lines(src: &str) -> String {
    let mut out = String::with_capacity(src.len());
    let bytes = src.as_bytes();
    let mut i = 0usize;
    let mut block_depth = 0usize;
    let mut in_line_comment = false;
    let mut in_string = false;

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
        if in_string {
            if bytes[i] == b'\\' && i + 1 < bytes.len() {
                if bytes[i + 1] == b'\n' {
                    out.push('\n');
                } else {
                    out.push(' ');
                }
                i += 2;
            } else if bytes[i] == b'"' {
                in_string = false;
                out.push(' ');
                i += 1;
            } else {
                out.push(if bytes[i] == b'\n' { '\n' } else { ' ' });
                i += 1;
            }
            continue;
        }
        if bytes[i] == b'"' {
            in_string = true;
            out.push(' ');
            i += 1;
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

    fn build_demo_index(path: &Path) {
        let mut env = Environment::new();
        let nat = env.names.intern_dotted("Nat");
        let nat_t = env.terms.mk_const(nat, vec![]);
        let real = env.names.intern_dotted("Real");
        let real_t = env.terms.mk_const(real, vec![]);
        let complex = env.names.intern_dotted("Complex");
        let complex_t = env.terms.mk_const(complex, vec![]);
        let modeq = env.names.intern_dotted("Nat.ModEq");
        let modeq_t = env.terms.mk_const(modeq, vec![]);
        let dvd = env.names.intern_dotted("Dvd.dvd");
        let dvd_t = env.terms.mk_const(dvd, vec![]);
        let eq = env.names.intern_dotted("Eq");
        let eq_t = env.terms.mk_const(eq, vec![]);
        let gamma = env.names.intern_dotted("Real.Gamma");
        let gamma_t = env.terms.mk_const(gamma, vec![]);
        let cgamma = env.names.intern_dotted("Complex.Gamma");
        let cgamma_t = env.terms.mk_const(cgamma, vec![]);
        let poch = env.names.intern_dotted("ascPochhammer");
        let poch_t = env.terms.mk_const(poch, vec![]);

        let add_thm = |env: &mut Environment,
                       full: &str,
                       hyp: mean_core::TermId,
                       concl: mean_core::TermId| {
            let nm = env.names.intern_dotted(full);
            let ty = env
                .terms
                .mk_forall(NameId::ANON, BinderInfo::Default, hyp, concl);
            env.constants.insert(
                nm,
                ConstantInfo::Theorem {
                    name: nm,
                    level_params: vec![],
                    ty,
                    val: None,
                },
            );
        };

        let eq_real_gamma = env.terms.mk_app(eq_t, gamma_t);
        let eq_complex_gamma = env.terms.mk_app(eq_t, cgamma_t);
        let eq_poch = env.terms.mk_app(eq_t, poch_t);

        add_thm(&mut env, "Nat.modEq_iff_dvd", dvd_t, modeq_t);
        add_thm(&mut env, "Nat.ModEq.pow", modeq_t, modeq_t);
        add_thm(&mut env, "Ordinal.mod_le", nat_t, nat_t);
        add_thm(&mut env, "Real.Gamma_add_one", real_t, eq_real_gamma);
        add_thm(
            &mut env,
            "Complex.Gamma_add_one",
            complex_t,
            eq_complex_gamma,
        );
        add_thm(&mut env, "ascPochhammer_succ_eval", nat_t, eq_poch);

        save_search_index(&env, path).expect("save demo MEANIDX4");
    }

    #[test]
    fn brief_splits_quantified_conclusion_and_extracts_modeq_and_factorial() {
        let src = "
import Mathlib
theorem t1 (u : ℕ → ℝ) (hudet : ∀ n : ℕ, Matrix.det (fun i j : Fin 2 => u (n + i * 2 + j)) = (n)!)
    : ∀ n : ℕ, ∃ m : ℤ, u n = m :=
sorry
";
        let parsed = parse_lean_file(src);
        assert_eq!(parsed.open_targets.len(), 1);
        assert!(parsed.open_targets[0].concl_part.contains("∀ n : ℕ"));
        assert!(parsed.open_targets[0].concl_part.contains("∃ m : ℤ"));
        assert!(has_factorial_notation(&parsed.open_targets[0].hyp_part));

        let src_mod = "
import Mathlib
def tetration : ℕ → ℕ → ℕ
  | _, 0 => 1
  | b, (m + 1) => b ^ (tetration b m)
theorem t2 (n : ℕ) (hn : n ≥ 2) : tetration 2 n ≡ tetration 2 (n - 1) [MOD n] :=
sorry
";
        let idx = std::env::temp_dir().join(format!("mean-brief-test-{}.idx", std::process::id()));
        build_demo_index(&idx);

        let rep = brief_for_source(src_mod, "t2.lean", &idx, 8, Instant::now()).expect("brief");
        assert_eq!(rep.targets.len(), 1);
        assert_eq!(rep.targets[0].goal_head.as_deref(), Some("Nat.ModEq"));
        assert!(rep.apis.iter().any(|h| h.name == "Nat.modEq_iff_dvd"));
        assert!(
            !rep.apis.iter().any(|h| h.name.starts_with("Ordinal.")),
            "inactive domain Ordinal must be excluded"
        );

        let _ = fs::remove_file(&idx);
    }

    #[test]
    fn brief_expands_local_defs_and_excludes_inactive_complex_domain() {
        let idx = std::env::temp_dir().join(format!("mean-brief-def-{}.idx", std::process::id()));
        build_demo_index(&idx);

        let src = "
module
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
namespace Real
noncomputable def kGamma (k x : ℝ) : ℝ := k ^ (x / k - 1) * Real.Gamma (x / k)
theorem kGamma_one (x : ℝ) : kGamma 1 x = Real.Gamma x := by rfl
noncomputable def kPoch (k x : ℝ) (n : ℤ) : ℝ := kGamma k (x + (n : ℝ) * k) / kGamma k x
theorem target_thm {k α : ℝ} (hk : 0 < k) (n : ℕ) :
    kPoch k α n = k ^ n * (ascPochhammer ℝ n).eval (α / k) := by
  sorry
end Real
";
        let rep = brief_for_source(src, "kgamma.lean", &idx, 8, Instant::now()).expect("brief");
        assert!(!rep.imports_full_mathlib);
        assert_eq!(
            rep.imports,
            vec!["Mathlib.Analysis.SpecialFunctions.Gamma.Basic"]
        );
        assert!(
            rep.local_helpers
                .iter()
                .any(|h| h.name == "Real.kGamma_one")
        );
        assert!(rep.apis.iter().any(|h| h.name == "ascPochhammer_succ_eval"));
        assert!(rep.apis.iter().any(|h| h.name == "Real.Gamma_add_one"));
        assert!(
            !rep.apis.iter().any(|h| h.name == "Complex.Gamma_add_one"),
            "Complex.Gamma must be excluded when Complex is inactive"
        );

        let _ = fs::remove_file(&idx);
    }

    #[test]
    fn dossier_hash_is_stable_across_proof_body_edits_and_none_when_complete() {
        let p = Path::new("/tmp/demo.lean");
        let v1 = "import Mathlib\ntheorem foo (n : ℕ) : n = n := sorry\n";
        let v2 = "import Mathlib\ntheorem foo (n : ℕ) : n = n := by\n  have h : n = n := by sorry\n  exact h\n";
        let v3 = "import Mathlib\ntheorem foo (n : ℕ) : n = n := rfl\n";

        let h1 = compute_sorry_dossier_hash(p, v1).expect("open sorry hash");
        let h2 = compute_sorry_dossier_hash(p, v2).expect("skeleton sorry hash");
        assert_eq!(
            h1, h2,
            "editing proof body must keep theorem dossier hash stable"
        );
        assert!(compute_sorry_dossier_hash(p, v3).is_none());

        // Multi-theorem stability: closing theorem A must keep theorem B's individual hash identical.
        let both = "import Mathlib\ntheorem a : 1 = 1 := sorry\ntheorem b : 2 = 2 := sorry\n";
        let only_b = "import Mathlib\ntheorem a : 1 = 1 := rfl\ntheorem b : 2 = 2 := sorry\n";
        let hb_both = compute_sorry_dossier_hashes(p, both);
        let hb_only = compute_sorry_dossier_hashes(p, only_b);
        assert_eq!(hb_both.len(), 2);
        assert_eq!(hb_only.len(), 1);
        assert_eq!(
            hb_both[1], hb_only[0],
            "closing theorem A must not change theorem B hash"
        );
    }
}
