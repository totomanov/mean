//! User-facing `mean shim`, `mean fix`, `mean fill`, and `mean stats` command
//! handlers.

use super::run_single_file_check_with_options;
use anyhow::{Context, Result};
use mean_engine::lean_pool::{
    PoolStatus, pool_status, run_pool_daemon, stop_all_pool_daemons, stop_pool_daemon,
};
use mean_engine::telemetry::{
    default_telemetry_path, format_summary, load_summary, reset_telemetry,
};
use mean_engine::{find_project_root, find_real_binary};
use std::fs;
use std::path::{Path, PathBuf};

pub(super) fn default_shim_dir() -> PathBuf {
    std::env::var_os("HOME")
        .filter(|v| !v.is_empty())
        .map_or_else(|| PathBuf::from("."), PathBuf::from)
        .join(".local")
        .join("share")
        .join("mean")
        .join("shims")
}

/// Install or refresh `lean` and `lake` symlinks in `dir` (defaulting to [`default_shim_dir`])
/// pointing to the current `mean` executable.
pub(crate) fn install_shims(dir: Option<PathBuf>) -> Result<i32> {
    let shim_dir = dir.unwrap_or_else(default_shim_dir);
    fs::create_dir_all(&shim_dir)
        .with_context(|| format!("failed to create shim directory {}", shim_dir.display()))?;

    let exe_raw = std::env::current_exe().context("failed to resolve current mean executable")?;
    let exe = fs::canonicalize(&exe_raw).unwrap_or(exe_raw);

    for name in ["lean", "lake"] {
        let link_path = shim_dir.join(name);
        if fs::symlink_metadata(&link_path).is_ok() {
            fs::remove_file(&link_path).with_context(|| {
                format!("failed to replace existing shim at {}", link_path.display())
            })?;
        }

        #[cfg(unix)]
        {
            std::os::unix::fs::symlink(&exe, &link_path).with_context(|| {
                format!(
                    "failed to create symlink {} -> {}",
                    link_path.display(),
                    exe.display()
                )
            })?;
        }
        #[cfg(not(unix))]
        {
            fs::hard_link(&exe, &link_path)
                .or_else(|_| fs::copy(&exe, &link_path).map(|_| ()))
                .with_context(|| {
                    format!(
                        "failed to install shim {} -> {}",
                        link_path.display(),
                        exe.display()
                    )
                })?;
        }

        println!(
            "[mean shim] installed {} -> {}",
            link_path.display(),
            exe.display()
        );
    }

    for name in ["lean", "lake"] {
        match find_real_binary(name) {
            Ok(real) => println!("[mean shim] real {name}: {}", real.display()),
            Err(e) => eprintln!("[mean shim] warning: {e}"),
        }
    }

    println!("\nAdd to your shell profile or current session:");
    println!("  export PATH=\"{}:$PATH\"", shim_dir.display());
    Ok(0)
}

/// Print installed shim symlinks, resolved real `lean`/`lake` paths, and active warm LSP pools.
pub(crate) fn print_shim_status(dir: Option<PathBuf>) -> i32 {
    let shim_dir = dir.unwrap_or_else(default_shim_dir);
    let exe_canon = std::env::current_exe()
        .ok()
        .and_then(|p| fs::canonicalize(p).ok());

    let shim_dir_canon = fs::canonicalize(&shim_dir).unwrap_or_else(|_| shim_dir.clone());
    let on_path = std::env::var_os("PATH").is_some_and(|path_var| {
        std::env::split_paths(&path_var)
            .any(|p| fs::canonicalize(&p).map_or_else(|_| p == shim_dir, |c| c == shim_dir_canon))
    });

    println!(
        "MEAN Shim Status (dir: {}, on PATH: {})",
        shim_dir.display(),
        if on_path { "yes" } else { "no" }
    );

    println!("\nShims:");
    for name in ["lean", "lake"] {
        let link_path = shim_dir.join(name);
        match fs::read_link(&link_path) {
            Ok(target) => {
                let target_canon = fs::canonicalize(&link_path).ok();
                let matches_self = exe_canon.is_some() && target_canon == exe_canon;
                let note = if matches_self { "" } else { " (stale target)" };
                println!(
                    "  {name}: {} -> {}{note}",
                    link_path.display(),
                    target.display()
                );
            }
            Err(_) if link_path.exists() => {
                println!(
                    "  {name}: {} (regular file, not symlink)",
                    link_path.display()
                );
            }
            Err(_) => {
                println!("  {name}: not installed");
            }
        }
    }

    println!("\nReal binaries:");
    for name in ["lean", "lake"] {
        match find_real_binary(name) {
            Ok(real) => println!("  {name}: {}", real.display()),
            Err(e) => println!("  {name}: NOT FOUND ({e})"),
        }
    }

    println!("\nTelemetry log: {}", default_telemetry_path().display());

    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let cwd_root = find_project_root(&cwd);
    println!(
        "\nWarm Lean LSP pool (current project: {}):",
        cwd_root.display()
    );
    match pool_status(&cwd_root) {
        Some(st) => print_pool_status(&st),
        None => println!("  (not running)"),
    }

    let pool_sockets = list_pool_sockets();
    println!("\nActive pool sockets in /tmp ({}):", pool_sockets.len());
    if pool_sockets.is_empty() {
        println!("  (none)");
    } else {
        for sock in pool_sockets {
            println!("  {}", sock.display());
        }
    }

    0
}

fn print_pool_status(st: &PoolStatus) {
    println!(
        "  RUNNING {} (pid={}, workers={}, checks={}, warm_hits={}, cache_hits={}, cache_entries={})",
        st.project_root,
        st.pid,
        st.workers,
        st.checks_served,
        st.warm_hits,
        st.cache_hits,
        st.cache_entries
    );
}

fn list_pool_sockets() -> Vec<PathBuf> {
    let Ok(entries) = fs::read_dir("/tmp") else {
        return Vec::new();
    };
    let mut sockets: Vec<PathBuf> = entries
        .filter_map(Result::ok)
        .filter_map(|entry| {
            let name = entry.file_name();
            let s = name.to_string_lossy();
            if s.starts_with("mean-lean-pool-") && s.ends_with(".sock") {
                Some(entry.path())
            } else {
                None
            }
        })
        .collect();
    sockets.sort();
    sockets
}

/// Stop the warm Lean LSP pool daemon for `project`, or all running pool daemons if `None`.
pub(crate) fn stop_shims(project: Option<PathBuf>) -> i32 {
    if let Some(proj) = project {
        let root = find_project_root(&proj);
        let stopped = stop_pool_daemon(&root);
        if stopped {
            println!("[mean shim] stopped warm LSP pool for {}", root.display());
        } else {
            println!(
                "[mean shim] no warm LSP pool running for {}",
                root.display()
            );
        }
    } else {
        let count = stop_all_pool_daemons();
        println!("[mean shim] stopped {count} warm LSP pool daemon(s)");
    }
    0
}

/// Internal entrypoint backing the detached `mean shim pool-serve ...` daemon process.
pub(crate) fn run_pool_serve_cmd(
    project: &Path,
    real_lake: &Path,
    real_lean: &Path,
    idle_secs: u64,
) -> Result<i32> {
    run_pool_daemon(project, real_lake, real_lean, idle_secs)?;
    Ok(0)
}

/// Check a single `.lean` file through the warm Lean 4 LSP pool (`mean check`).
pub(crate) fn run_check_cmd(file: &Path, auto_heal: bool) -> Result<i32> {
    let real_lean = find_real_binary("lean")?;
    let real_lake = find_real_binary("lake").ok();
    let file_arg = file.to_string_lossy().into_owned();
    run_single_file_check_with_options(
        "mean check",
        &file_arg,
        std::slice::from_ref(&file_arg),
        &real_lean,
        real_lake.as_deref(),
        auto_heal,
        false,
    )
}

/// Autonomously repair mechanical proof errors (and optionally fill `sorry` holes) in-place
/// via the warm Lean 4 LSP pool (`mean fix` / `mean fill`).
pub(crate) fn run_fix_or_fill_cmd(file: &Path, fill_sorries: bool) -> Result<i32> {
    let real_lean = find_real_binary("lean")?;
    let real_lake = find_real_binary("lake").ok();
    let file_arg = file.to_string_lossy().into_owned();
    let tool = if fill_sorries {
        "mean fill"
    } else {
        "mean fix"
    };
    run_single_file_check_with_options(
        tool,
        &file_arg,
        std::slice::from_ref(&file_arg),
        &real_lean,
        real_lake.as_deref(),
        true,
        fill_sorries,
    )
}

/// Display or reset aggregated shim telemetry (`mean stats`).
pub(crate) fn run_stats_cmd(reset: bool, json: bool) -> Result<i32> {
    if reset {
        reset_telemetry(None)?;
        println!(
            "[mean stats] reset telemetry log ({})",
            default_telemetry_path().display()
        );
        return Ok(0);
    }

    let summary = load_summary(None)?;
    if json {
        println!("{}", serde_json::to_string_pretty(&summary)?);
    } else {
        println!("{}", format_summary(&summary));
    }
    Ok(0)
}

/// Remove `lean` and `lake` shims from `dir` (or [`default_shim_dir`]) if they
/// point to the `mean` binary.
pub(crate) fn uninstall_shims(dir: Option<PathBuf>) -> Result<i32> {
    let shim_dir = dir.unwrap_or_else(default_shim_dir);
    let current_exe = std::env::current_exe()
        .ok()
        .and_then(|p| fs::canonicalize(p).ok());
    let mut removed = 0usize;

    for name in ["lean", "lake"] {
        let link = shim_dir.join(name);
        if fs::symlink_metadata(&link).is_err() {
            continue;
        }
        let points_to_mean = fs::canonicalize(&link)
            .ok()
            .zip(current_exe.as_ref())
            .is_some_and(|(target, exe)| &target == exe);
        if points_to_mean {
            fs::remove_file(&link)
                .with_context(|| format!("failed to remove shim {}", link.display()))?;
            println!("Removed {}", link.display());
            removed += 1;
        } else {
            eprintln!(
                "Skipping {} (does not point to this mean binary)",
                link.display()
            );
        }
    }

    if removed == 0 {
        println!("No mean shims found in {}.", shim_dir.display());
    }
    Ok(0)
}
