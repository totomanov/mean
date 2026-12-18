//! Background `.olean` search-index pre-warmer with global live-PID locking.

use super::args::{INDEX_WARM_LOCK_TTL_SECS, SHIM_BYPASS_ENV};
use mean_engine::search::search_index_cache_path;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::time::{Duration, SystemTime};
use xxhash_rust::xxh3::xxh3_64;

fn pid_is_alive(pid: u32) -> bool {
    if pid == 0 {
        return false;
    }
    #[cfg(target_os = "linux")]
    {
        Path::new(&format!("/proc/{pid}")).exists()
    }
    #[cfg(not(target_os = "linux"))]
    {
        false
    }
}

/// Read a PID written to a lock file and return true if that process is still alive.
fn lock_pid_is_alive(lock_path: &Path) -> bool {
    fs::read_to_string(lock_path)
        .ok()
        .and_then(|s| s.trim().parse::<u32>().ok())
        .is_some_and(pid_is_alive)
}

/// Spawn a detached one-shot `mean search "" <project_root> --limit 1` process to build the
/// persistent mmap search index in the background without blocking error output.
///
/// Enforces a global single-warmer live-PID lock (`/tmp/mean-idx-warm-global.pid`) plus a
/// per-cache-key cooldown so concurrent or repeated checks can NEVER fork-bomb memory.
pub(super) fn spawn_background_index_warmer(project_root: &Path) {
    let global_lock = PathBuf::from("/tmp/mean-idx-warm-global.pid");
    if lock_pid_is_alive(&global_lock) {
        return;
    }

    let cache_path = search_index_cache_path(project_root);
    if cache_path.is_file() {
        return;
    }
    let key_hash = xxh3_64(cache_path.to_string_lossy().as_bytes());
    let key_lock = PathBuf::from(format!("/tmp/mean-idx-warm-{key_hash:016x}.lock"));

    if lock_pid_is_alive(&key_lock) {
        return;
    }
    if let Ok(meta) = fs::metadata(&key_lock)
        && let Ok(modified) = meta.modified()
        && let Ok(age) = SystemTime::now().duration_since(modified)
        && age < Duration::from_secs(INDEX_WARM_LOCK_TTL_SECS)
    {
        return;
    }

    let canon = fs::canonicalize(project_root).unwrap_or_else(|_| project_root.to_path_buf());
    let Ok(exe_raw) = std::env::current_exe() else {
        return;
    };
    let exe = fs::canonicalize(&exe_raw).unwrap_or(exe_raw);

    let mut cmd = Command::new(exe);
    cmd.arg("search")
        .arg("")
        .arg(&canon)
        .arg("--limit")
        .arg("1")
        .env(SHIM_BYPASS_ENV, "1")
        .env("RAYON_NUM_THREADS", "2")
        .stdin(Stdio::null())
        .stdout(Stdio::null())
        .stderr(Stdio::null());

    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        cmd.process_group(0);
    }

    if let Ok(child) = cmd.spawn() {
        let pid_str = format!("{}\n", child.id());
        let _ = fs::write(&global_lock, &pid_str);
        let _ = fs::write(&key_lock, &pid_str);
    }
}
