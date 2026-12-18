//! Diagnostic enrichment for intercepted Lean 4 checks.
//!
//! Classifies compiler errors, extracts missing symbols and type-mismatch
//! divergences, and queries the memory-mapped `.olean` index to attach
//! compact, actionable hints without adding measurable latency.

mod classify;
#[cfg(test)]
mod tests;
mod tokens;
mod xray;

use crate::search::{LocalHypergraph, SearchHit, query_statement_views, search_index_cache_path};
use classify::{classify_errors, extract_missing_symbols};
use rustc_hash::FxHashSet;
use serde::{Deserialize, Serialize};
use std::path::{Path, PathBuf};
use std::time::Instant;
use tokens::{format_search_hit, query_similar_decls, truncate_chars};
use xray::{
    build_type_mismatch_xray, extract_failed_to_synthesize_targets,
    extract_first_unsolved_goal_conclusion, extract_type_mismatch_pairs,
    extract_unsolved_goal_symbols, query_bridge_lemmas, query_goal_lemmas,
    query_goal_radar_bridges, query_synth_lemmas,
};

const MAX_HINT_LINES: usize = 14;
pub(super) const MAX_HITS_PER_SYMBOL: usize = 4;
pub(super) const MAX_MISSING_SYMBOLS: usize = 3;
pub(super) const MAX_SIG_CHARS: usize = 120;
const MAX_BRIDGE_CANDIDATES: usize = 2;
const MAX_SYNTH_CANDIDATES: usize = 2;
const MAX_SECTION_HITS: usize = 3;

#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct EnrichmentResult {
    pub hint_block: String,
    pub hints_count: usize,
    pub error_kinds: Vec<String>,
    pub elapsed_ms: f64,
    pub index_cache_missing: bool,
}

struct LazyIndexCache<'a> {
    project_root: &'a Path,
    resolved: Option<(PathBuf, bool)>,
    missing: bool,
}

impl<'a> LazyIndexCache<'a> {
    fn new(project_root: &'a Path) -> Self {
        Self {
            project_root,
            resolved: None,
            missing: false,
        }
    }

    fn path(&mut self) -> Option<&Path> {
        let (path, exists) = self.resolved.get_or_insert_with(|| {
            let p = search_index_cache_path(self.project_root);
            let ok = p.is_file();
            (p, ok)
        });
        if *exists {
            Some(path.as_path())
        } else {
            self.missing = true;
            None
        }
    }
}

/// Analyze `lean`/`lake` `stdout` and `stderr`, classifying error kinds and generating
/// concise `[mean hint]` suggestions when `exit_code != 0`.
#[must_use]
pub fn enrich_lean_output(
    project_root: &Path,
    file: Option<&Path>,
    stdout: &str,
    stderr: &str,
    exit_code: i32,
) -> EnrichmentResult {
    enrich_lean_output_with_goal(project_root, file, stdout, stderr, exit_code, None)
}

/// Like [`enrich_lean_output`], also using an optional live `$/lean/plainGoal` snapshot when
/// Lean's diagnostic text itself does not include a `⊢` goal line.
pub fn enrich_lean_output_with_goal(
    project_root: &Path,
    file: Option<&Path>,
    stdout: &str,
    stderr: &str,
    exit_code: i32,
    error_goal: Option<&str>,
) -> EnrichmentResult {
    let t0 = Instant::now();
    let error_kinds = classify_errors(stdout, stderr);

    if exit_code == 0 {
        return EnrichmentResult {
            hint_block: String::new(),
            hints_count: 0,
            error_kinds,
            elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
            index_cache_missing: false,
        };
    }

    let mut hint_lines: Vec<String> = Vec::new();
    let mut hints_count: usize = 0;
    let mut seen_hit_names: FxHashSet<String> = FxHashSet::default();
    let mut cache = LazyIndexCache::new(project_root);

    // Priority 1: `unknown_ident` / `invalid_field` similar declarations.
    let missing_symbols = extract_missing_symbols(stdout, stderr);
    if !missing_symbols.is_empty()
        && let Some(cache_path) = cache.path().map(Path::to_path_buf)
    {
        for sym in &missing_symbols {
            if hint_lines.len() + 2 > MAX_HINT_LINES {
                break;
            }
            let hits = query_similar_decls(&cache_path, sym);
            emit_hit_section(
                &mut hint_lines,
                &mut hints_count,
                &mut seen_hit_names,
                format!("[mean hint] Similar declarations for `{sym}`:"),
                hits,
                MAX_HITS_PER_SYMBOL,
            );
        }
    }

    // Priority 2.5: Structural `Type mismatch` X-Ray (exact divergence + coercion/symmetry advice).
    if hint_lines.len() < MAX_HINT_LINES
        && error_kinds.iter().any(|k| k == "type_mismatch")
        && let Some(xray) = build_type_mismatch_xray(stdout, stderr)
    {
        hint_lines.push(xray);
        hints_count += 1;
    }

    // Priority 3: `type_mismatch` bridge-lemma hints.
    if hint_lines.len() + 2 <= MAX_HINT_LINES && error_kinds.iter().any(|k| k == "type_mismatch") {
        let bridge_pairs = extract_type_mismatch_pairs(stdout, stderr);
        if !bridge_pairs.is_empty()
            && let Some(cache_path) = cache.path().map(Path::to_path_buf)
        {
            let query_limit = 4 + seen_hit_names.len();
            for (got_sym, exp_sym) in bridge_pairs.into_iter().take(MAX_BRIDGE_CANDIDATES) {
                if hint_lines.len() + 2 > MAX_HINT_LINES {
                    break;
                }
                let hits = query_bridge_lemmas(&cache_path, &got_sym, &exp_sym, query_limit);
                if emit_hit_section(
                    &mut hint_lines,
                    &mut hints_count,
                    &mut seen_hit_names,
                    format!("[mean hint] Bridge lemmas (`{got_sym}` ↔ `{exp_sym}`):"),
                    hits,
                    MAX_SECTION_HITS,
                ) > 0
                {
                    break;
                }
            }
        }
    }

    // Priority 4: `failed to synthesize` / `tactic_failed` instance & lemma hints.
    if hint_lines.len() + 2 <= MAX_HINT_LINES && error_kinds.iter().any(|k| k == "tactic_failed") {
        let synth_targets = extract_failed_to_synthesize_targets(stdout, stderr);
        if !synth_targets.is_empty()
            && let Some(cache_path) = cache.path().map(Path::to_path_buf)
        {
            let query_limit = 4 + seen_hit_names.len();
            for (class_sym, arg_sym) in synth_targets.into_iter().take(MAX_SYNTH_CANDIDATES) {
                if hint_lines.len() + 2 > MAX_HINT_LINES {
                    break;
                }
                if let Some((query_label, hits)) =
                    query_synth_lemmas(&cache_path, &class_sym, arg_sym.as_deref(), query_limit)
                    && emit_hit_section(
                        &mut hint_lines,
                        &mut hints_count,
                        &mut seen_hit_names,
                        format!("[mean hint] Related lemmas for `{query_label}`:"),
                        hits,
                        MAX_SECTION_HITS,
                    ) > 0
                {
                    break;
                }
            }
        }
    }

    // Priority 4.5: Project-local upstream `find_uses` (fast-skipped on standalone single-file
    // `import Mathlib` scripts via `may_have_local_context`, capped at 1 symbol / 3 lines so it
    // never crowds out Mathlib bridge hints).
    let live_goal_concl = extract_first_unsolved_goal_conclusion(stdout, stderr).or_else(|| {
        error_goal.and_then(|g| {
            g.split_once('⊢')
                .and_then(|(_, rhs)| rhs.lines().next())
                .map(|s| s.trim().to_string())
                .filter(|s| !s.is_empty())
        })
    });

    if hint_lines.len() + 2 <= MAX_HINT_LINES
        && let Some(cur_file) = file
        && (live_goal_concl.is_some() || error_goal.is_some())
        && LocalHypergraph::may_have_local_context(cur_file)
    {
        let first_err_line = extract_first_error_line(stdout, stderr).unwrap_or(u32::MAX);
        let hg = LocalHypergraph::build(project_root);
        if hg.module_files.len() > 1 || hg.nodes.len() > 2 {
            let mut scan_text = String::new();
            if let Some(concl) = live_goal_concl.as_deref() {
                scan_text.push_str(concl);
                scan_text.push('\n');
            }
            if let Some(full_goal) = error_goal {
                scan_text.push_str(full_goal);
            }
            for (tok, uses) in hg.find_visible_uses_for_text(
                project_root,
                cur_file,
                first_err_line,
                &scan_text,
                1,
                3,
            ) {
                if hint_lines.len() + 2 > MAX_HINT_LINES {
                    break;
                }
                hint_lines.push(format!(
                    "[mean local-uses] Clean upstream lemmas using `{tok}`:"
                ));
                for u in uses
                    .into_iter()
                    .take((MAX_HINT_LINES - hint_lines.len()).min(3))
                {
                    let idiom = if u.proof_snippet.is_empty() {
                        String::new()
                    } else {
                        format!("  [idiom: {}]", truncate_chars(&u.proof_snippet, 60))
                    };
                    hint_lines.push(format!(
                        "  - {} ({}:{}) : {}{idiom}",
                        u.name,
                        u.file,
                        u.line,
                        truncate_chars(&u.signature, 95)
                    ));
                    hints_count += 1;
                }
            }
        }
    }

    // Priority 5: Type-shaped bridge lemmas first (never crowded out), then bounded
    // multi-view α-normalized canonical statement matches (`MEANIDX4`), then token fallback.
    if hint_lines.len() + 2 <= MAX_HINT_LINES
        && (error_kinds.iter().any(|k| k == "unsolved_goals") || error_goal.is_some())
        && let Some(cache_path) = cache.path().map(Path::to_path_buf)
    {
        let query_limit = 4 + seen_hit_names.len();
        let radar_hit = error_goal
            .and_then(|g| query_goal_radar_bridges(&cache_path, g, query_limit))
            .or_else(|| query_goal_radar_bridges(&cache_path, stdout, query_limit))
            .or_else(|| query_goal_radar_bridges(&cache_path, stderr, query_limit));

        let emitted_radar = if let Some((shape_label, hits)) = radar_hit {
            emit_hit_section(
                &mut hint_lines,
                &mut hints_count,
                &mut seen_hit_names,
                format!("[mean hint] Type-shaped bridge lemmas (`{shape_label}`):"),
                hits,
                MAX_SECTION_HITS,
            )
        } else {
            0
        };

        let mut emitted_stmt = 0usize;
        if hint_lines.len() + 2 <= MAX_HINT_LINES
            && let Some(concl) = live_goal_concl.as_deref()
            && let Ok(stmt_hits) = query_statement_views(&cache_path, concl, 4)
            && !stmt_hits.is_empty()
        {
            let mut fresh_stmt = Vec::new();
            for (hit, mode) in stmt_hits {
                if seen_hit_names.insert(hit.name.clone()) {
                    fresh_stmt.push((hit, mode));
                }
                if fresh_stmt.len() >= 2 {
                    break;
                }
            }
            if !fresh_stmt.is_empty() && hint_lines.len() + 1 + fresh_stmt.len() <= MAX_HINT_LINES {
                hint_lines.push("[mean hint] α-normalized goal statement matches:".to_string());
                for (hit, mode) in fresh_stmt {
                    hint_lines.push(format!(
                        "  - {} ({mode}) : {}",
                        hit.name,
                        truncate_chars(&hit.signature, MAX_SIG_CHARS)
                    ));
                    hints_count += 1;
                    emitted_stmt += 1;
                }
            }
        }

        if emitted_radar == 0
            && emitted_stmt == 0
            && let Some(goal_syms) = extract_unsolved_goal_symbols(stdout, stderr)
                .or_else(|| error_goal.and_then(|g| extract_unsolved_goal_symbols("", g)))
            && let Some((comma_query, hits)) =
                query_goal_lemmas(&cache_path, &goal_syms, query_limit)
        {
            emit_hit_section(
                &mut hint_lines,
                &mut hints_count,
                &mut seen_hit_names,
                format!("[mean hint] Candidate lemmas for goal (`{comma_query}`):"),
                hits,
                MAX_SECTION_HITS,
            );
        }
    }

    EnrichmentResult {
        hint_block: hint_lines.join("\n"),
        hints_count,
        error_kinds,
        elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
        index_cache_missing: cache.missing,
    }
}

fn emit_hit_section(
    hint_lines: &mut Vec<String>,
    hints_count: &mut usize,
    seen_hit_names: &mut FxHashSet<String>,
    header: String,
    hits: Vec<SearchHit>,
    max_hits: usize,
) -> usize {
    if hint_lines.len() + 2 > MAX_HINT_LINES {
        return 0;
    }
    let budget = max_hits.min(MAX_HINT_LINES - hint_lines.len() - 1);
    let mut fresh: Vec<SearchHit> = Vec::with_capacity(budget);
    for hit in hits {
        if fresh.len() >= budget {
            break;
        }
        if seen_hit_names.insert(hit.name.clone()) {
            fresh.push(hit);
        }
    }
    if fresh.is_empty() {
        return 0;
    }
    hint_lines.push(header);
    let emitted = fresh.len();
    for hit in fresh {
        hint_lines.push(format_search_hit(&hit));
        *hints_count += 1;
    }
    emitted
}

/// Extract a compact normalized summary of the first Lean `error:` line (capped to 160 chars)
/// for telemetry analysis of unclassified errors.
pub fn extract_first_error(stdout: &str, stderr: &str) -> Option<String> {
    for line in stdout.lines().chain(stderr.lines()) {
        let trimmed = line.trim();
        let body = if let Some((_, rest)) = trimmed.split_once(": error:") {
            Some(rest.trim())
        } else {
            trimmed.strip_prefix("error:").map(str::trim)
        };
        if let Some(msg) = body
            && !msg.is_empty()
        {
            let compact: String = msg.split_whitespace().collect::<Vec<_>>().join(" ");
            return Some(truncate_chars(&compact, 160));
        }
    }
    None
}

fn extract_first_error_line(stdout: &str, stderr: &str) -> Option<u32> {
    for line in stdout.lines().chain(stderr.lines()) {
        if let Some((prefix, _)) = line.split_once(": error:") {
            let mut parts = prefix.rsplit(':');
            let _col = parts.next()?;
            if let Ok(line_no) = parts.next()?.trim().parse::<u32>() {
                return Some(line_no);
            }
        }
    }
    None
}
