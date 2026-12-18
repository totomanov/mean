//! Warm Lean 4 LSP worker pool, sound proof-editing operations, diagnostic
//! enrichment, memory-mapped `.olean` symbol search, telemetry, and stdio MCP
//! server.

pub mod enrich;
pub mod jsonrpc;
pub mod lean_pool;
pub mod mcp;
pub mod proof_ops;
pub mod search;
pub mod telemetry;

use anyhow::{Result, bail};
use std::fs;
use std::path::{Path, PathBuf};

/// Walk upward from `start` until a Lean project marker (`lakefile.toml`,
/// `lakefile.lean`, or `lean-toolchain`) is found; falls back to the starting
/// directory if no marker exists.
#[must_use]
pub fn find_project_root(start: &Path) -> PathBuf {
    let abs = fs::canonicalize(start).unwrap_or_else(|_| start.to_path_buf());
    let cur_start = if abs.is_file() || (!abs.exists() && abs.extension().is_some()) {
        abs.parent().unwrap_or(&abs).to_path_buf()
    } else {
        abs
    };
    let mut cur = cur_start.as_path();
    loop {
        if cur.join("lakefile.toml").is_file()
            || cur.join("lakefile.lean").is_file()
            || cur.join("lean-toolchain").is_file()
        {
            return cur.to_path_buf();
        }
        match cur.parent() {
            Some(p) if p != cur => cur = p,
            _ => return cur_start,
        }
    }
}

/// Locate the real `name` executable (e.g. `lean` or `lake`) on `PATH` or in
/// elan's bin directory, excluding any symlink or binary that resolves to the
/// current `mean` executable so shim dispatch cannot recurse.
pub fn find_real_binary(name: &str) -> Result<PathBuf> {
    let current_exe = std::env::current_exe().ok();
    let current_exe_canon = current_exe
        .as_deref()
        .and_then(|p| fs::canonicalize(p).ok());

    if let Some(path_var) = std::env::var_os("PATH") {
        for dir in std::env::split_paths(&path_var) {
            let candidate = dir.join(name);
            if is_real_executable(
                &candidate,
                current_exe_canon.as_deref(),
                current_exe.as_deref(),
            ) {
                return Ok(candidate);
            }
        }
    }

    if let Some(elan_home) = std::env::var_os("ELAN_HOME").filter(|v| !v.is_empty()) {
        let candidate = PathBuf::from(elan_home).join("bin").join(name);
        if is_real_executable(
            &candidate,
            current_exe_canon.as_deref(),
            current_exe.as_deref(),
        ) {
            return Ok(candidate);
        }
    }

    if let Some(home) = std::env::var_os("HOME").filter(|v| !v.is_empty()) {
        let candidate = PathBuf::from(home).join(".elan").join("bin").join(name);
        if is_real_executable(
            &candidate,
            current_exe_canon.as_deref(),
            current_exe.as_deref(),
        ) {
            return Ok(candidate);
        }
    }

    bail!(
        "could not locate real `{name}` binary on PATH, $ELAN_HOME/bin, or $HOME/.elan/bin (excluding mean shim)"
    )
}

fn is_real_executable(
    candidate: &Path,
    self_canon: Option<&Path>,
    self_raw: Option<&Path>,
) -> bool {
    let Ok(meta) = fs::metadata(candidate) else {
        return false;
    };
    if !meta.is_file() {
        return false;
    }

    #[cfg(unix)]
    {
        use std::os::unix::fs::PermissionsExt;
        if (meta.permissions().mode() & 0o111) == 0 {
            return false;
        }
    }

    if let Some(self_path) = self_canon {
        match fs::canonicalize(candidate) {
            Ok(cand_canon) => {
                if cand_canon == self_path {
                    return false;
                }
            }
            Err(_) => {
                if self_raw.is_some_and(|raw| raw == candidate) {
                    return false;
                }
            }
        }
    } else if self_raw.is_some_and(|raw| raw == candidate) {
        return false;
    }

    true
}
