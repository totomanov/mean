use super::OleanError;
use super::decode::{
    DecodedModule, LoadOptions, MergeScratch, decode_olean_isolated, merge_decoded_module,
};
use super::paths::resolve_module_path;
use crate::Environment;
use rayon::prelude::*;
use rustc_hash::FxHashSet;
use std::path::PathBuf;
use std::time::Instant;

/// Summary metrics returned by [`load_olean_tree_parallel`].
#[derive(Clone, Debug, Default)]
pub struct LoadSummary {
    pub modules_loaded: usize,
    pub constants_loaded: usize,
    pub total_bytes: u64,
    pub missing_imports: Vec<String>,
    pub elapsed_ms: f64,
}

/// Discover transitive `.olean` dependencies starting from `root_modules`, mmap & decode them
/// in parallel via `rayon` into per-module IR, and merge everything into `env`.
///
/// Modules already present in `env.loaded_modules` are skipped.
pub fn load_olean_tree_parallel(
    search_dirs: &[PathBuf],
    root_modules: &[String],
    env: &mut Environment,
    opts: &LoadOptions,
) -> anyhow::Result<LoadSummary> {
    let t0 = Instant::now();

    let mut seen: FxHashSet<String> = env
        .loaded_modules
        .iter()
        .map(|&id| env.names.format(id))
        .collect();

    let mut missing_imports: Vec<String> = Vec::new();
    let mut frontier: Vec<(String, PathBuf)> = Vec::new();

    for root in root_modules {
        if !seen.insert(root.clone()) {
            continue;
        }
        match resolve_module_path(search_dirs, root) {
            Some(path) => frontier.push((root.clone(), path)),
            None => {
                return Err(OleanError::ModuleNotFound {
                    module: root.clone(),
                }
                .into());
            }
        }
    }

    // Wavefront parallel BFS: each file is opened, mmapped, and decoded exactly ONCE.
    let mut all_decoded: Vec<DecodedModule> = Vec::new();
    while !frontier.is_empty() {
        let wave_results: Vec<anyhow::Result<DecodedModule>> = frontier
            .into_par_iter()
            .map(|(mod_name, path)| decode_olean_isolated(mod_name, &path, opts))
            .collect();

        let mut next_frontier: Vec<(String, PathBuf)> = Vec::new();
        for res in wave_results {
            let decoded = res?;
            for imp in &decoded.imports {
                if !seen.insert(imp.clone()) {
                    continue;
                }
                match resolve_module_path(search_dirs, imp) {
                    Some(path) => next_frontier.push((imp.clone(), path)),
                    None => missing_imports.push(imp.clone()),
                }
            }
            all_decoded.push(decoded);
        }
        frontier = next_frontier;
    }

    // Merge in reverse wave order (dependencies before dependents) so downstream modules
    // override any shared metadata naturally. Pre-size arenas once to avoid repeated rehashes.
    let total_constants: usize = all_decoded.iter().map(|m| m.constants.len()).sum();
    let max_terms: usize = all_decoded.iter().map(|m| m.terms.len()).sum();
    let max_names: usize = all_decoded.iter().map(|m| m.names.len()).sum();
    let max_levels: usize = all_decoded.iter().map(|m| m.levels.len()).sum();
    let term_est = if all_decoded.len() <= 1 {
        max_terms
    } else {
        max_terms / 2
    };
    let name_est = if all_decoded.len() <= 1 {
        max_names
    } else {
        max_names / 2
    };
    env.reserve(total_constants);
    env.terms.reserve(term_est);
    env.names.reserve(name_est);
    env.levels.reserve(max_levels.min(4_096));

    let mut modules_loaded = 0usize;
    let mut constants_loaded = 0usize;
    let mut total_bytes = 0u64;

    let mut scratch = MergeScratch::default();
    for decoded in all_decoded.into_iter().rev() {
        total_bytes += decoded.file_bytes;
        constants_loaded += merge_decoded_module(decoded, env, &mut scratch);
        modules_loaded += 1;
    }

    Ok(LoadSummary {
        modules_loaded,
        constants_loaded,
        total_bytes,
        missing_imports,
        elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
    })
}
