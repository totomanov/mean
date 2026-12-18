//! Persistent, header-sharing warm Lean 4 LSP worker pool daemon (`lake serve`).
//!
//! Keeps up to 4 warm `lake serve` processes (scaled to host RAM) alive per project
//! root behind a Unix domain socket. Files sharing an identical import header
//! reuse an already-elaborated Lean 4 `Environment` snapshot via incremental
//! `textDocument/didChange`, while identical `(content, local_olean_sig)`
//! requests hit the in-RAM cache in `<1ms`.

mod cache;
mod daemon;
mod format;
mod pool;
mod probe;
mod sys;
#[cfg(test)]
mod tests;
mod worker;

pub use daemon::{
    check_content_via_pool, check_file_via_pool, check_file_via_pool_with_options,
    pool_socket_path, pool_status, run_pool_daemon, stop_all_pool_daemons, stop_pool_daemon,
};

use serde::{Deserialize, Serialize};
use std::path::PathBuf;
use std::sync::Arc;
use std::sync::atomic::{AtomicU64, AtomicUsize, Ordering};
use std::time::{Duration, Instant};

/// Default maximum number of concurrent warm `lake serve` workers per project pool daemon
/// (adapted dynamically at startup to host RAM via `detect_max_workers()`).
pub(super) const MAX_WORKERS: usize = 4;

/// Minimum line count for a `.lean` file to be treated as "substantial" (sticky slot affinity
/// prefers an empty/pre-warmed slot rather than evicting another substantial file's snapshots).
pub(super) const STICKY_FILE_MIN_LINES: usize = 60;

/// Minimum cold-boot duration (ms) before spawning 1 background spare pre-warmed worker for
/// the same import header (domain-agnostic: activates automatically for Mathlib & heavy deps,
/// skips tiny stdlib files).
pub(super) const SPARE_PREWARM_MIN_COLD_MS: f64 = 3000.0;

pub(super) fn detect_max_workers() -> usize {
    if let Ok(val) = std::env::var("MEAN_POOL_WORKERS")
        && let Ok(n) = val.trim().parse::<usize>()
    {
        return n.clamp(1, 6);
    }
    #[cfg(target_os = "linux")]
    if let Ok(meminfo) = std::fs::read_to_string("/proc/meminfo") {
        for line in meminfo.lines() {
            if let Some(rest) = line.strip_prefix("MemTotal:") {
                let kb: u64 = rest
                    .split_whitespace()
                    .next()
                    .and_then(|s| s.parse().ok())
                    .unwrap_or(0);
                let gib = kb / (1024 * 1024);
                return if gib >= 38 {
                    4
                } else if gib >= 26 {
                    3
                } else {
                    2
                };
            }
        }
    }
    MAX_WORKERS
}

/// Maximum number of content-hash cache entries retained in RAM per pool daemon.
pub(super) const MAX_CACHE_ENTRIES: usize = 4096;

/// Maximum number of verified per-block (`have`/`theorem`) proof entries retained in RAM.
pub(super) const MAX_BLOCK_CACHE_ENTRIES: usize = 16384;

/// Fallback timeout (seconds) when a caller passes `timeout_secs == 0`.
pub(super) const DEFAULT_CHECK_TIMEOUT_SECS: u64 = 60;

/// Maximum time a client waits for an auto-spawned pool daemon socket to accept connections.
pub(super) const DAEMON_START_TIMEOUT: Duration = Duration::from_secs(5);

/// A single diagnostic reported by Lean 4 (1-based line, 0-based column, matching Lean CLI).
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct LeanDiag {
    /// Severity level: 1 = error, 2 = warning, 3 = info.
    pub severity: u8,
    /// 1-based line number (matching Lean CLI output).
    pub line: u32,
    /// 0-based column offset (matching Lean CLI output).
    pub col: u32,
    /// Diagnostic message text.
    pub message: String,
}

/// Result of checking a `.lean` file via the warm Lean LSP pool (or fallback).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct LeanCheckResult {
    pub exit_code: i32,
    pub stdout: String,
    pub stderr: String,
    pub elapsed_ms: f64,
    /// Execution path: `"cache_hit"`, `"warm_lsp"`, `"cold_lsp"`, or `"cold_lean"`.
    pub path: String,
    pub fallback_reason: Option<String>,
    pub diagnostics: Vec<LeanDiag>,
    /// Live `$/lean/plainGoal` snapshot at the first error cursor (when Lean's diagnostic lacks `⊢`).
    #[serde(default)]
    pub error_goal: Option<String>,
    /// First speculative single-line tactic autofix verified on the warm LSP worker.
    #[serde(default)]
    pub autofix_hint: Option<String>,
    /// All verified single-line autofix suggestions across up to 6 failing lines.
    #[serde(default)]
    pub autofix_hints: Vec<String>,
    /// Edits actually applied in-place to disk (when `auto_heal` or `fill_sorries` was requested).
    #[serde(default)]
    pub applied_fixes: Vec<String>,
}

/// Live status snapshot of a running project Lean LSP pool daemon.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PoolStatus {
    pub project_root: String,
    pub pid: u32,
    pub workers: usize,
    pub cache_entries: usize,
    pub checks_served: u64,
    pub warm_hits: u64,
    pub cache_hits: u64,
}

// ---------------------------------------------------------------------------
// Internal Unix-socket RPC protocol
// ---------------------------------------------------------------------------

#[derive(Debug, Serialize, Deserialize)]
#[serde(tag = "op", rename_all = "snake_case")]
pub(super) enum PoolRequest {
    Check {
        file: String,
        display_path: String,
        timeout_secs: u64,
        #[serde(default)]
        auto_heal: bool,
        #[serde(default)]
        fill_sorries: bool,
    },
    CheckContent {
        content: String,
        display_path: String,
        timeout_secs: u64,
    },
    Status,
    Shutdown,
}

#[derive(Debug, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub(super) enum PoolResponse {
    Check(LeanCheckResult),
    Status(PoolStatus),
    Ok,
    Err { message: String },
}

pub(super) struct SocketGuard {
    pub(super) path: PathBuf,
}

impl Drop for SocketGuard {
    fn drop(&mut self) {
        let _ = std::fs::remove_file(&self.path);
    }
}

pub(super) struct InFlightGuard {
    pub(super) counter: Arc<AtomicUsize>,
    daemon_start: Instant,
    last_activity_secs: Arc<AtomicU64>,
}

impl Drop for InFlightGuard {
    fn drop(&mut self) {
        self.last_activity_secs
            .store(self.daemon_start.elapsed().as_secs(), Ordering::Release);
        self.counter.fetch_sub(1, Ordering::AcqRel);
    }
}
