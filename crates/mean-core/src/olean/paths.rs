use super::decode::decode_imports_raw;
use super::mmap_olean;
use super::raw::Region;
use anyhow::Context;
use std::fs;
use std::path::{Path, PathBuf};

/// Resolve a Lean module name (e.g. `"Init.Prelude"` or `"MyPkg.Sub.Mod"`)
/// to the first matching `.olean` path inside `search_dirs`.
#[must_use]
pub fn resolve_module_path(search_dirs: &[PathBuf], module_name: &str) -> Option<PathBuf> {
    if module_name.is_empty() {
        return None;
    }
    let mut rel = PathBuf::new();
    let mut parts = module_name.split('.').peekable();
    while let Some(part) = parts.next() {
        if parts.peek().is_none() {
            rel.push(format!("{part}.olean"));
        } else {
            rel.push(part);
        }
    }
    search_dirs
        .iter()
        .map(|dir| dir.join(&rel))
        .find(|cand| cand.is_file())
}

/// Fast imports-only peek of an `.olean` file (reads only header + `ModuleData.imports`).
pub fn read_olean_imports(path: &Path) -> anyhow::Result<Vec<String>> {
    let (mmap, header) = mmap_olean(path)?;
    let region = Region::new(&mmap, header.base_addr);
    decode_imports_raw(region, header.root_offset)
        .with_context(|| format!("failed to read imports from {}", path.display()))
}

/// Discover all `.olean` search directories for a Lean 4 project WITHOUT invoking slow `lake env`.
///
/// Order of precedence:
/// 1. Project build dir: `.lake/build/lib/lean` (and legacy `build/lib/lean`)
/// 2. Lake package build dirs: `.lake/packages/*/.lake/build/lib/lean` and `.lake/packages/*/build/lib/lean`
/// 3. Lean toolchain `lib/lean` (from `lean-toolchain` -> `$ELAN_HOME/toolchains/<tc>/lib/lean`)
#[must_use]
pub fn discover_lean_search_paths(project_root: &Path) -> Vec<PathBuf> {
    let mut dirs: Vec<PathBuf> = Vec::new();
    let mut push_unique = |p: PathBuf| {
        if p.is_dir() && !dirs.contains(&p) {
            dirs.push(p);
        }
    };

    push_unique(project_root.join(".lake/build/lib/lean"));
    push_unique(project_root.join("build/lib/lean"));

    let packages_dir = project_root.join(".lake/packages");
    if let Ok(entries) = fs::read_dir(&packages_dir) {
        let mut pkg_paths: Vec<PathBuf> = entries
            .filter_map(|e| e.ok().map(|de| de.path()))
            .filter(|p| p.is_dir())
            .collect();
        pkg_paths.sort();
        for pkg in pkg_paths {
            push_unique(pkg.join(".lake/build/lib/lean"));
            push_unique(pkg.join("build/lib/lean"));
        }
    }

    if let Some(tc_lib) = find_toolchain_lib_dir(project_root) {
        push_unique(tc_lib);
    }

    dirs
}

pub(crate) fn elan_home() -> Option<PathBuf> {
    if let Ok(v) = std::env::var("ELAN_HOME")
        && !v.is_empty()
    {
        return Some(PathBuf::from(v));
    }
    std::env::var_os("HOME").map(|h| PathBuf::from(h).join(".elan"))
}

fn find_toolchain_file(start: &Path) -> Option<PathBuf> {
    let mut cur = Some(start);
    while let Some(dir) = cur {
        let cand = dir.join("lean-toolchain");
        if cand.is_file() {
            return Some(cand);
        }
        cur = dir.parent();
    }
    None
}

fn find_toolchain_lib_dir(project_root: &Path) -> Option<PathBuf> {
    let elan = elan_home()?;
    let toolchains_dir = elan.join("toolchains");
    if !toolchains_dir.is_dir() {
        return None;
    }

    // Prefer project's lean-toolchain; fall back to default_toolchain in ~/.elan/settings.toml.
    let raw_spec = find_toolchain_file(project_root)
        .and_then(|p| fs::read_to_string(p).ok())
        .map(|s| s.trim().to_string())
        .filter(|s| !s.is_empty())
        .or_else(|| read_default_elan_toolchain(&elan))?;

    // Standard elan directory name: replace '/' with '--' and ':' with '---'.
    let normalized = raw_spec.replace('/', "--").replace(':', "---");
    let mut candidates = vec![
        toolchains_dir.join(&normalized).join("lib/lean"),
        toolchains_dir.join(&raw_spec).join("lib/lean"),
    ];

    if !raw_spec.contains('/') {
        let with_v = if raw_spec.starts_with('v') {
            raw_spec
        } else {
            format!("v{raw_spec}")
        };
        candidates.push(
            toolchains_dir
                .join(format!("leanprover--lean4---{with_v}"))
                .join("lib/lean"),
        );
    } else if let Some((repo, tag)) = raw_spec.split_once(':')
        && !tag.starts_with('v')
    {
        let norm_v = format!("{}---v{}", repo.replace('/', "--"), tag);
        candidates.push(toolchains_dir.join(norm_v).join("lib/lean"));
    }

    candidates.into_iter().find(|p| p.is_dir())
}

fn read_default_elan_toolchain(elan: &Path) -> Option<String> {
    let settings = fs::read_to_string(elan.join("settings.toml")).ok()?;
    for line in settings.lines() {
        let line = line.trim();
        if let Some(rest) = line.strip_prefix("default_toolchain") {
            let val = rest
                .trim()
                .strip_prefix('=')?
                .trim()
                .trim_matches(['"', '\''])
                .trim();
            if !val.is_empty() {
                return Some(val.to_string());
            }
        }
    }
    None
}
