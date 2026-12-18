//! Persistent zero-daemon memory-mapped symbol search index (`MEANIDX4`),
//! multi-view α-normalized statement matcher, pre-proof library-gravity radar (`mean radar`),
//! and project-local import-DAG proof hypergraph (`find_uses`, `expand_cone`, taint).
//!
//! Built once per `(lean-toolchain, lake-manifest, olean dirs)` fingerprint and
//! memory-mapped in `<1ms` on subsequent queries. Local `.lean` declarations
//! are scanned directly from workspace source files and merged on query.

pub mod brief;
pub mod canon;
pub mod hypergraph;
mod index;
mod local;
mod pretty;
pub mod radar;
pub mod shape;

pub use brief::{
    BriefReport, BriefTarget, LocalDeclSummary, brief_for_file, brief_for_source,
    brief_for_source_with_key, compute_sorry_dossier_hash, compute_sorry_dossier_hashes,
    format_brief_report, format_shim_dossier,
};
pub use canon::{canonicalize_goal_text, extract_canonical_views};
pub use hypergraph::{LocalDeclNode, LocalHypergraph, UseHit};
pub use index::{
    BriefAnchor, BriefApiHit, BriefQuery, count_carrier_density, query_brief_dossier,
    query_mmap_search_index, query_radar_bridges, query_statement_views, save_search_index,
    search_index_cache_path,
};
pub use local::search_workspace_decls;
pub use pretty::{is_internal_search_noise, pretty_search_sig};
pub use radar::{
    CarrierGravity, RadarReport, TargetRadar, ensure_search_index, format_radar_report,
    radar_for_file, radar_for_source,
};
pub use shape::{TypeShape, extract_type_shape};

use anyhow::Result;
use mean_core::Environment;
use mean_core::olean::{
    LoadOptions, discover_lean_search_paths, load_olean_tree_parallel, resolve_module_path,
};
use rustc_hash::FxHashSet;
use serde::{Deserialize, Serialize};
use std::path::Path;

/// Single ranked symbol hit returned by [`search_with_mmap_cache`].
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SearchHit {
    pub name: String,
    pub kind: String,
    pub file: Option<String>,
    pub line: Option<u32>,
    pub signature: String,
    pub score: f64,
}

/// Response returned by [`search_with_mmap_cache`] and [`query_mmap_search_index`].
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SearchResponse {
    pub query: String,
    pub total_searched: usize,
    pub hits: Vec<SearchHit>,
    pub elapsed_ms: f64,
}

/// Load only the project's `.olean` dependencies into a fresh [`Environment`].
///
/// Both theorem proof terms and definition bodies are skipped so indexing
/// Mathlib decodes only constant names and types.
pub fn load_olean_env_for_index(project_root: &Path) -> Result<Environment> {
    let olean_dirs = discover_lean_search_paths(project_root);
    let mut roots: Vec<String> = Vec::new();
    if resolve_module_path(&olean_dirs, "Mathlib").is_some() {
        roots.push("Mathlib".to_string());
    } else {
        for cand in ["Init", "Std", "Batteries"] {
            if resolve_module_path(&olean_dirs, cand).is_some() {
                roots.push(cand.to_string());
            }
        }
        if roots.is_empty() && resolve_module_path(&olean_dirs, "Init.Prelude").is_some() {
            roots.push("Init.Prelude".to_string());
        }
    }

    let mut env = Environment::new();
    if !roots.is_empty() {
        let opts = LoadOptions {
            erase_theorem_bodies: true,
            load_def_values: false,
        };
        let _ = load_olean_tree_parallel(&olean_dirs, &roots, &mut env, &opts)?;
    }
    Ok(env)
}

/// Search the persistent mmap `.olean` index and merge local workspace
/// declarations in `<1ms`. Builds and persists the index once on a cold miss.
pub fn search_with_mmap_cache(
    project_root: &Path,
    query: &str,
    limit: usize,
) -> Result<(SearchResponse, &'static str)> {
    let cache_path = search_index_cache_path(project_root);
    let mut source = "mmap-cache";
    if !cache_path.is_file() {
        let env = load_olean_env_for_index(project_root)?;
        let _ = save_search_index(&env, &cache_path);
        source = "olean+indexed";
    }

    if cache_path.is_file()
        && let Ok(mut cached) = query_mmap_search_index(&cache_path, query, limit)
    {
        if !query.trim().is_empty() {
            let ws_resp = search_workspace_decls(project_root, query, limit);
            cached.total_searched += ws_resp.total_searched;
            if !ws_resp.hits.is_empty() {
                let mut seen: FxHashSet<String> =
                    ws_resp.hits.iter().map(|h| h.name.clone()).collect();
                let mut merged = ws_resp.hits;
                for h in cached.hits {
                    if seen.insert(h.name.clone()) {
                        merged.push(h);
                    }
                }
                merged.sort_by(|a, b| {
                    b.score
                        .total_cmp(&a.score)
                        .then_with(|| a.name.len().cmp(&b.name.len()))
                        .then_with(|| a.name.cmp(&b.name))
                });
                merged.truncate(limit.max(1));
                cached.hits = merged;
            }
        }
        return Ok((cached, source));
    }

    // Fallback if cache dir is unwritable: return workspace-local matches.
    let resp = search_workspace_decls(project_root, query, limit);
    Ok((resp, "workspace-only"))
}
