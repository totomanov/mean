//! Sticky RAM-aware multi-slot LSP worker pool, background spare pre-warmer,
//! and incremental file/stdin check orchestration.

use super::cache::{BlockProofCache, CachedCheck, ContentCache};
use super::format::{
    PLAIN_GOAL_TIMEOUT, canonical_import_header, canonicalize_file, compute_local_olean_sig,
    content_cache_key, exit_code_for_diags, file_uri_for_worker, format_diagnostics,
    split_import_header,
};
use super::worker::LspWorker;
use super::{
    DEFAULT_CHECK_TIMEOUT_SECS, LeanCheckResult, LeanDiag, PoolStatus, SPARE_PREWARM_MIN_COLD_MS,
    STICKY_FILE_MIN_LINES, detect_max_workers,
};
use crate::proof_ops::{apply_verified_edits_safely, find_sorry_lines};
use anyhow::{Context, anyhow};
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicBool, AtomicU64, AtomicUsize, Ordering};
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant};
use xxhash_rust::xxh3::xxh3_64;

#[derive(Clone, Debug, Default)]
pub(super) struct SlotMeta {
    pub(super) in_use: bool,
    pub(super) occupied: bool,
    pub(super) header_hash: u64,
    pub(super) header_text: String,
    pub(super) local_olean_sig: u64,
    pub(super) last_file: Option<PathBuf>,
    pub(super) last_file_lines: usize,
    pub(super) last_used_seq: u64,
}

/// Choose the best idle worker slot for `(abs_file, file_lines, is_scratch, header_hash, header_text, local_olean_sig)`:
/// - Priority 1 (non-scratch): idle worker with `last_file == Some(abs_file)` and matching header.
/// - Priority 2: pre-warmed spare / scratch idle slot (`last_file.is_none()`) with matching header.
/// - Priority 3 (substantial file `>= STICKY_FILE_MIN_LINES`): empty idle slot if every occupied
///   matching-header slot belongs to a different substantial file (prevents snapshot ping-pong!).
/// - Priority 4: matching-header idle slot evicting tiny files first, then LRU (oldest finished).
/// - Priority 5: empty idle slot, else global LRU idle slot eviction.
pub(super) fn select_slot_index(
    metas: &[SlotMeta],
    abs_file: &Path,
    file_lines: usize,
    is_scratch: bool,
    header_hash: u64,
    header_text: &str,
    local_olean_sig: u64,
) -> Option<usize> {
    let matches_header = |m: &SlotMeta| {
        !m.in_use
            && m.occupied
            && m.header_hash == header_hash
            && m.local_olean_sig == local_olean_sig
            && m.header_text == header_text
    };

    // Priority 1: Same-file warm idle slot (preserves command- and tactic-level snapshots).
    if !is_scratch {
        let same_file_match = metas
            .iter()
            .enumerate()
            .filter(|(_, m)| matches_header(m) && m.last_file.as_deref() == Some(abs_file))
            .max_by_key(|(_, m)| m.last_used_seq)
            .map(|(idx, _)| idx);

        if same_file_match.is_some() {
            return same_file_match;
        }
    }

    // Priority 2: Pre-warmed spare / scratch idle slot with exact matching header (0ms handoff,
    // zero eviction of any active `.lean` file!).
    let spare_match = metas
        .iter()
        .enumerate()
        .filter(|(_, m)| matches_header(m) && m.last_file.is_none())
        .max_by_key(|(_, m)| m.last_used_seq)
        .map(|(idx, _)| idx);

    if spare_match.is_some() {
        return spare_match;
    }

    let empty_slot = metas
        .iter()
        .enumerate()
        .find(|(_, m)| !m.in_use && !m.occupied)
        .map(|(idx, _)| idx);

    // Priority 3: Sticky protection for substantial files — prefer spawning into an empty slot
    // rather than wiping another substantial file's warm tactic snapshots.
    if !is_scratch
        && file_lines >= STICKY_FILE_MIN_LINES
        && let Some(empty_idx) = empty_slot
    {
        let has_tiny_header_match = metas
            .iter()
            .any(|m| matches_header(m) && m.last_file_lines < STICKY_FILE_MIN_LINES);
        if !has_tiny_header_match {
            return Some(empty_idx);
        }
    }

    // Priority 4: Cross-file warm idle slot matching header — evict tiny files first, then LRU
    // (oldest finished file, NEVER MRU!).
    let header_match = metas
        .iter()
        .enumerate()
        .filter(|(_, m)| matches_header(m))
        .min_by_key(|(_, m)| (m.last_file_lines >= STICKY_FILE_MIN_LINES, m.last_used_seq))
        .map(|(idx, _)| idx);

    if header_match.is_some() {
        return header_match;
    }

    // Priority 5a: Empty idle slot (cold spawn without evicting a warm worker).
    if empty_slot.is_some() {
        return empty_slot;
    }

    // Priority 5b: Global LRU idle slot eviction.
    metas
        .iter()
        .enumerate()
        .filter(|(_, m)| !m.in_use)
        .min_by_key(|(_, m)| m.last_used_seq)
        .map(|(idx, _)| idx)
}

pub(super) struct PoolState {
    pub(super) project_root: PathBuf,
    pub(super) real_lake: PathBuf,
    pub(super) _real_lean: PathBuf,
    pub(super) sock_path: PathBuf,
    pub(super) slots: Vec<Arc<Mutex<Option<LspWorker>>>>,
    pub(super) slot_meta: Mutex<Vec<SlotMeta>>,
    pub(super) slot_cv: Condvar,
    pub(super) lru_seq: AtomicU64,
    pub(super) cache: Mutex<ContentCache>,
    pub(super) block_cache: Mutex<BlockProofCache>,
    pub(super) checks_served: AtomicU64,
    pub(super) warm_hits: AtomicU64,
    pub(super) cache_hits: AtomicU64,
    pub(super) shutdown: Arc<AtomicBool>,
    pub(super) daemon_start: Instant,
    pub(super) last_activity_secs: Arc<AtomicU64>,
    pub(super) in_flight: Arc<AtomicUsize>,
    pub(super) prewarm_in_flight: AtomicBool,
}

/// RAII lease over a single worker slot index. Guarantees `in_use` is cleared and waiters
/// notified even on error or unwind.
pub(super) struct SlotLease<'a> {
    pub(super) pool: &'a PoolState,
    pub(super) slot_idx: usize,
    pub(super) occupied: bool,
    pub(super) header_hash: u64,
    pub(super) header_text: String,
    pub(super) local_olean_sig: u64,
    pub(super) last_file: Option<PathBuf>,
    pub(super) last_file_lines: usize,
}

impl SlotLease<'_> {
    pub(super) fn set_worker_meta(
        &mut self,
        header_hash: u64,
        header_text: String,
        local_olean_sig: u64,
        last_file: Option<PathBuf>,
        last_file_lines: usize,
    ) {
        self.occupied = true;
        self.header_hash = header_hash;
        self.header_text = header_text;
        self.local_olean_sig = local_olean_sig;
        self.last_file = last_file;
        self.last_file_lines = last_file_lines;
    }

    pub(super) fn set_last_file(&mut self, last_file: Option<PathBuf>, last_file_lines: usize) {
        self.last_file = last_file;
        self.last_file_lines = last_file_lines;
    }

    pub(super) fn clear_worker_meta(&mut self) {
        self.occupied = false;
        self.header_hash = 0;
        self.header_text.clear();
        self.local_olean_sig = 0;
        self.last_file = None;
        self.last_file_lines = 0;
    }
}

impl Drop for SlotLease<'_> {
    fn drop(&mut self) {
        if let Ok(mut metas) = self.pool.slot_meta.lock()
            && let Some(meta) = metas.get_mut(self.slot_idx)
        {
            meta.in_use = false;
            meta.occupied = self.occupied;
            meta.header_hash = self.header_hash;
            meta.header_text = std::mem::take(&mut self.header_text);
            meta.local_olean_sig = self.local_olean_sig;
            meta.last_file = self.last_file.take();
            meta.last_file_lines = self.last_file_lines;
        }
        self.pool.slot_cv.notify_one();
    }
}

impl PoolState {
    pub(super) fn new(
        project_root: PathBuf,
        real_lake: PathBuf,
        real_lean: PathBuf,
        sock_path: PathBuf,
        shutdown: Arc<AtomicBool>,
    ) -> Self {
        let cap = detect_max_workers();
        let mut slots = Vec::with_capacity(cap);
        let mut metas = Vec::with_capacity(cap);
        for _ in 0..cap {
            slots.push(Arc::new(Mutex::new(None)));
            metas.push(SlotMeta::default());
        }
        Self {
            project_root,
            real_lake,
            _real_lean: real_lean,
            sock_path,
            slots,
            slot_meta: Mutex::new(metas),
            slot_cv: Condvar::new(),
            lru_seq: AtomicU64::new(1),
            cache: Mutex::new(ContentCache::new()),
            block_cache: Mutex::new(BlockProofCache::new()),
            checks_served: AtomicU64::new(0),
            warm_hits: AtomicU64::new(0),
            cache_hits: AtomicU64::new(0),
            shutdown,
            daemon_start: Instant::now(),
            last_activity_secs: Arc::new(AtomicU64::new(0)),
            in_flight: Arc::new(AtomicUsize::new(0)),
            prewarm_in_flight: AtomicBool::new(false),
        }
    }

    pub(super) fn touch_activity(&self) {
        self.last_activity_secs
            .store(self.daemon_start.elapsed().as_secs(), Ordering::Release);
    }

    pub(super) fn status(&self) -> PoolStatus {
        let workers = self
            .slot_meta
            .lock()
            .map_or(0, |m| m.iter().filter(|s| s.occupied).count());
        let cache_entries = self.cache.lock().map_or(0, |c| c.len());
        PoolStatus {
            project_root: self.project_root.to_string_lossy().into_owned(),
            pid: std::process::id(),
            workers,
            cache_entries,
            checks_served: self.checks_served.load(Ordering::Relaxed),
            warm_hits: self.warm_hits.load(Ordering::Relaxed),
            cache_hits: self.cache_hits.load(Ordering::Relaxed),
        }
    }

    /// Acquire the best available idle worker slot:
    /// 1. Idle slot with `last_file == Some(abs_file)` and exact matching `(header_text, local_olean_sig)`.
    /// 2. Idle slot with exact matching `(header_text, local_olean_sig)` (cross-file header sharing).
    /// 3. Empty idle slot, else least-recently-used idle slot (eviction).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn acquire_slot(
        &self,
        abs_file: &Path,
        file_lines: usize,
        is_scratch: bool,
        header_hash: u64,
        header_text: &str,
        local_olean_sig: u64,
        deadline: Instant,
    ) -> anyhow::Result<SlotLease<'_>> {
        let mut metas = self
            .slot_meta
            .lock()
            .map_err(|_| anyhow!("pool slot metadata mutex poisoned"))?;

        loop {
            if self.shutdown.load(Ordering::Acquire) {
                return Err(anyhow!("pool daemon is shutting down"));
            }

            if let Some(idx) = select_slot_index(
                &metas,
                abs_file,
                file_lines,
                is_scratch,
                header_hash,
                header_text,
                local_olean_sig,
            ) {
                let seq = self.lru_seq.fetch_add(1, Ordering::Relaxed);
                let meta = &mut metas[idx];
                meta.in_use = true;
                meta.last_used_seq = seq;
                return Ok(SlotLease {
                    pool: self,
                    slot_idx: idx,
                    occupied: meta.occupied,
                    header_hash: meta.header_hash,
                    header_text: meta.header_text.clone(),
                    local_olean_sig: meta.local_olean_sig,
                    last_file: meta.last_file.clone(),
                    last_file_lines: meta.last_file_lines,
                });
            }

            let now = Instant::now();
            let remaining = deadline
                .checked_duration_since(now)
                .ok_or_else(|| anyhow!("timed out waiting for an idle Lean LSP worker slot"))?;
            let (guard, wait_res) = self
                .slot_cv
                .wait_timeout(metas, remaining)
                .map_err(|_| anyhow!("pool slot condvar mutex poisoned"))?;
            metas = guard;
            if wait_res.timed_out() {
                return Err(anyhow!(
                    "timed out waiting for an idle Lean LSP worker slot"
                ));
            }
        }
    }

    /// Non-blocking extra slot acquisition for parallel sharding and parallel multi-error probing.
    /// Guarantees zero deadlocks even when multiple clients check concurrently.
    pub(super) fn try_acquire_extra_slot(
        &self,
        abs_file: &Path,
        header_hash: u64,
        header_text: &str,
        local_olean_sig: u64,
        warm_only: bool,
    ) -> Option<SlotLease<'_>> {
        if self.shutdown.load(Ordering::Acquire) {
            return None;
        }
        let mut metas = self.slot_meta.lock().ok()?;
        let idx = if warm_only {
            metas
                .iter()
                .enumerate()
                .filter(|(_, m)| {
                    !m.in_use
                        && m.occupied
                        && m.last_file.is_none()
                        && m.header_hash == header_hash
                        && m.local_olean_sig == local_olean_sig
                        && m.header_text == header_text
                })
                .max_by_key(|(_, m)| m.last_used_seq)
                .map(|(i, _)| i)
        } else {
            select_slot_index(
                &metas,
                abs_file,
                0,
                true,
                header_hash,
                header_text,
                local_olean_sig,
            )
        }?;

        let seq = self.lru_seq.fetch_add(1, Ordering::Relaxed);
        let meta = &mut metas[idx];
        meta.in_use = true;
        meta.last_used_seq = seq;
        Some(SlotLease {
            pool: self,
            slot_idx: idx,
            occupied: meta.occupied,
            header_hash: meta.header_hash,
            header_text: meta.header_text.clone(),
            local_olean_sig: meta.local_olean_sig,
            last_file: meta.last_file.clone(),
            last_file_lines: meta.last_file_lines,
        })
    }

    /// Quietly pre-warm 1 spare `lake serve` worker in an empty slot for heavy headers (e.g.
    /// `import Mathlib`) while the caller is idle, so the next new file or `--stdin` check gets
    /// an instant 0ms warm handoff without evicting the active file's tactic snapshots.
    fn maybe_spawn_spare_prewarm(
        self: &Arc<Self>,
        header_hash: u64,
        header_text: &str,
        local_olean_sig: u64,
    ) {
        if self.slots.len() < 2
            || header_text.trim().is_empty()
            || self.shutdown.load(Ordering::Acquire)
            || std::env::var_os("MEAN_NO_PREWARM").as_deref() == Some(std::ffi::OsStr::new("1"))
        {
            return;
        }
        if self
            .prewarm_in_flight
            .compare_exchange(false, true, Ordering::AcqRel, Ordering::Acquire)
            .is_err()
        {
            return;
        }

        let empty_idx = {
            let Ok(mut metas) = self.slot_meta.lock() else {
                self.prewarm_in_flight.store(false, Ordering::Release);
                return;
            };
            let already_has_spare = metas.iter().any(|m| {
                m.occupied
                    && m.last_file.is_none()
                    && m.header_hash == header_hash
                    && m.local_olean_sig == local_olean_sig
                    && m.header_text == header_text
            });
            if already_has_spare {
                self.prewarm_in_flight.store(false, Ordering::Release);
                return;
            }
            let Some(idx) = metas
                .iter()
                .enumerate()
                .find(|(_, m)| !m.in_use && !m.occupied)
                .map(|(i, _)| i)
            else {
                self.prewarm_in_flight.store(false, Ordering::Release);
                return;
            };
            metas[idx].in_use = true;
            metas[idx].last_used_seq = self.lru_seq.fetch_add(1, Ordering::Relaxed);
            idx
        };

        let pool = Arc::clone(self);
        let hdr = header_text.to_string();
        std::thread::spawn(move || {
            let mut lease = SlotLease {
                pool: &pool,
                slot_idx: empty_idx,
                occupied: false,
                header_hash: 0,
                header_text: String::new(),
                local_olean_sig: 0,
                last_file: None,
                last_file_lines: 0,
            };
            let deadline = Instant::now() + Duration::from_secs(DEFAULT_CHECK_TIMEOUT_SECS);
            let scratch_path = pool
                .project_root
                .join(format!("_mean_spare_{empty_idx}.lean"));
            let uri = file_uri_for_worker(&pool.project_root, &scratch_path);
            let seed_text = format!("{hdr}\n");
            let slot_arc = Arc::clone(&pool.slots[empty_idx]);
            if let Ok(mut guard) = slot_arc.lock()
                && !pool.shutdown.load(Ordering::Acquire)
                && let Ok(mut worker) =
                    LspWorker::spawn(&pool.project_root, &pool.real_lake, deadline)
                && worker
                    .open_and_check_raw(
                        scratch_path,
                        uri,
                        &seed_text,
                        &hdr,
                        local_olean_sig,
                        deadline,
                    )
                    .is_ok()
            {
                worker.last_file = None;
                worker.last_full_text.clear();
                *guard = Some(worker);
                lease.set_worker_meta(header_hash, hdr, local_olean_sig, None, 0);
            }
            drop(lease);
            pool.prewarm_in_flight.store(false, Ordering::Release);
        });
    }

    /// Ensure a leased slot contains a live worker matching `(header_text, local_olean_sig)`,
    /// checking `text` via warm incremental `didChange` or cold `didOpen`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn run_text_on_lease(
        &self,
        lease: &mut SlotLease<'_>,
        abs_file: &Path,
        header_hash: u64,
        header_line_count: usize,
        header_text: &str,
        local_olean_sig: u64,
        text: &str,
        update_last_full: bool,
        deadline: Instant,
    ) -> anyhow::Result<(Vec<LeanDiag>, &'static str)> {
        let slot_arc = Arc::clone(&self.slots[lease.slot_idx]);
        let mut slot_guard = slot_arc
            .lock()
            .map_err(|_| anyhow!("Lean LSP worker slot mutex poisoned"))?;

        let can_reuse = match slot_guard.as_mut() {
            Some(worker) if worker.matches(header_text, local_olean_sig) => {
                if worker.is_alive() {
                    true
                } else {
                    *slot_guard = None;
                    lease.clear_worker_meta();
                    false
                }
            }
            _ => false,
        };

        if can_reuse {
            let Some(worker) = slot_guard.as_mut() else {
                return Err(anyhow!("worker disappeared unexpectedly from slot"));
            };
            match worker.check_raw_warm(
                abs_file.to_path_buf(),
                header_line_count,
                text,
                update_last_full,
                deadline,
            ) {
                Ok(diags) => {
                    if update_last_full {
                        lease.set_last_file(Some(abs_file.to_path_buf()), text.lines().count());
                    }
                    self.warm_hits.fetch_add(1, Ordering::Relaxed);
                    Ok((diags, "warm_lsp"))
                }
                Err(e) => {
                    *slot_guard = None;
                    lease.clear_worker_meta();
                    Err(e)
                }
            }
        } else {
            if slot_guard.is_some() {
                *slot_guard = None;
                lease.clear_worker_meta();
            }
            let mut worker = LspWorker::spawn(&self.project_root, &self.real_lake, deadline)?;
            let uri = file_uri_for_worker(&self.project_root, abs_file);
            match worker.open_and_check_raw(
                abs_file.to_path_buf(),
                uri,
                text,
                header_text,
                local_olean_sig,
                deadline,
            ) {
                Ok(diags) => {
                    *slot_guard = Some(worker);
                    let last_f = if update_last_full {
                        Some(abs_file.to_path_buf())
                    } else {
                        None
                    };
                    let last_n = if update_last_full {
                        text.lines().count()
                    } else {
                        0
                    };
                    lease.set_worker_meta(
                        header_hash,
                        header_text.to_string(),
                        local_olean_sig,
                        last_f,
                        last_n,
                    );
                    Ok((diags, "cold_lsp"))
                }
                Err(e) => {
                    lease.clear_worker_meta();
                    Err(e)
                }
            }
        }
    }

    /// Check a `.lean` file on disk through the warm LSP pool, using the
    /// content-hash cache, fast-fail downstream elision, parallel sharding, and
    /// optional verified auto-heal.
    pub(super) fn check_file(
        self: &Arc<Self>,
        file: &Path,
        display_path: &str,
        timeout_secs: u64,
        auto_heal: bool,
        fill_sorries: bool,
    ) -> anyhow::Result<LeanCheckResult> {
        let t0 = Instant::now();
        let eff_timeout = if timeout_secs == 0 {
            DEFAULT_CHECK_TIMEOUT_SECS
        } else {
            timeout_secs
        };
        let deadline = t0 + Duration::from_secs(eff_timeout);

        let abs_file = canonicalize_file(&self.project_root, file);
        let mut content = std::fs::read_to_string(&abs_file)
            .with_context(|| format!("failed to read Lean file {}", file.display()))?;
        let file_lines = content.lines().count();
        let (header_line_count, header_text_ref, _body_text) = split_import_header(&content);
        let header_text = canonical_import_header(header_text_ref);
        let local_olean_sig = compute_local_olean_sig(&self.project_root, &header_text);
        let cache_key = content_cache_key(&content, local_olean_sig);

        // 1. Sub-millisecond content-hash cache hit (bypassed when `auto_heal`/`fill_sorries`
        //    is asked on a failing file or file containing `sorry`s so healing can run!).
        let has_sorries = fill_sorries && !find_sorry_lines(&content).is_empty();
        if let Ok(cache) = self.cache.lock()
            && let Some(cached) = cache.get(cache_key)
            && !has_sorries
            && !(auto_heal && cached.exit_code != 0)
        {
            self.checks_served.fetch_add(1, Ordering::Relaxed);
            self.cache_hits.fetch_add(1, Ordering::Relaxed);
            let stdout = format_diagnostics(display_path, &cached.diagnostics);
            return Ok(LeanCheckResult {
                exit_code: cached.exit_code,
                stdout,
                stderr: String::new(),
                elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
                path: "cache_hit".to_string(),
                fallback_reason: None,
                diagnostics: cached.diagnostics,
                error_goal: cached.error_goal,
                autofix_hint: cached.autofix_hint,
                autofix_hints: cached.autofix_hints,
                applied_fixes: Vec::new(),
            });
        }

        // 2. Acquire primary worker slot (same-file > pre-warmed spare > sticky empty > LRU header).
        let header_hash = xxh3_64(header_text.as_bytes());
        let mut lease = self.acquire_slot(
            &abs_file,
            file_lines,
            false,
            header_hash,
            &header_text,
            local_olean_sig,
            deadline,
        )?;

        // 3. Fast-fail prefix truncation on same-file warm edits.
        let mut fast_failed: Option<(Vec<LeanDiag>, u32)> = None;
        {
            let slot_arc = Arc::clone(&self.slots[lease.slot_idx]);
            let mut slot_guard = slot_arc
                .lock()
                .map_err(|_| anyhow!("Lean LSP worker slot mutex poisoned"))?;
            if let Some(worker) = slot_guard.as_mut()
                && worker.matches(&header_text, local_olean_sig)
                && worker.is_alive()
            {
                match worker.try_fast_fail_elided(&abs_file, header_line_count, &content, deadline)
                {
                    Ok(Some((diags, cutoff))) => {
                        lease.set_last_file(Some(abs_file.clone()), file_lines);
                        self.warm_hits.fetch_add(1, Ordering::Relaxed);
                        fast_failed = Some((diags, cutoff));
                    }
                    Ok(None) => {}
                    Err(e) => {
                        *slot_guard = None;
                        lease.clear_worker_meta();
                        return Err(e);
                    }
                }
            }
        }

        // 4. Full check: parallel 2-worker sharding on large monoliths, else single worker.
        let (mut diagnostics, exec_path, fast_fail_cutoff) =
            if let Some((diags, cutoff)) = fast_failed {
                (diags, "warm_lsp", Some(cutoff))
            } else if let Some((sharded_diags, path_lbl)) = self.try_parallel_shard_check(
                &mut lease,
                &abs_file,
                header_hash,
                header_line_count,
                &header_text,
                local_olean_sig,
                &content,
                deadline,
            ) {
                (sharded_diags, path_lbl, None)
            } else {
                let (d, p) = self.run_text_on_lease(
                    &mut lease,
                    &abs_file,
                    header_hash,
                    header_line_count,
                    &header_text,
                    local_olean_sig,
                    &content,
                    true,
                    deadline,
                )?;
                (d, p, None)
            };

        // 5. Query live `$/lean/plainGoal` at the first error cursor (<5ms) if Lean omitted `⊢`.
        let base_check_ms = t0.elapsed().as_secs_f64() * 1000.0;
        let mut error_goal = {
            let slot_arc = Arc::clone(&self.slots[lease.slot_idx]);
            if let Some(first_err) = diagnostics.iter().find(|d| d.severity == 1)
                && !first_err.message.contains('⊢')
                && let Ok(mut guard) = slot_arc.lock()
                && let Some(worker) = guard.as_mut()
            {
                worker.query_plain_goal(first_err.line, first_err.col, PLAIN_GOAL_TIMEOUT)
            } else {
                None
            }
        };

        // 6. Multi-error parallel probing (+ optional autonomous in-place healing / `sorry` fill).
        let orig_err_count = diagnostics.iter().filter(|d| d.severity == 1).count();
        let orig_sorry_count = find_sorry_lines(&content).len();
        let should_probe = orig_err_count > 0 || (fill_sorries && orig_sorry_count > 0);
        let mut autofix_hints: Vec<String> = Vec::new();
        let mut applied_fixes: Vec<String> = Vec::new();

        if should_probe {
            let verified_edits = self.probe_repair_targets(
                &lease,
                &abs_file,
                header_hash,
                header_line_count,
                &header_text,
                local_olean_sig,
                &content,
                &diagnostics,
                error_goal.as_deref(),
                base_check_ms,
                auto_heal,
                fill_sorries,
                deadline,
            );
            if let Ok(guard) = self.slots[lease.slot_idx].lock()
                && guard.is_none()
            {
                lease.clear_worker_meta();
            }

            if !verified_edits.is_empty() {
                if auto_heal || fill_sorries {
                    if let Some(patched_text) =
                        apply_verified_edits_safely(&content, &verified_edits)
                        && let Ok((patched_diags, _)) = self.run_text_on_lease(
                            &mut lease,
                            &abs_file,
                            header_hash,
                            header_line_count,
                            &header_text,
                            local_olean_sig,
                            &patched_text,
                            true,
                            deadline,
                        )
                    {
                        let new_err_count =
                            patched_diags.iter().filter(|d| d.severity == 1).count();
                        let new_err_count_in_scope = if let Some(cutoff) = fast_fail_cutoff {
                            patched_diags
                                .iter()
                                .filter(|d| d.severity == 1 && d.line < cutoff)
                                .count()
                        } else {
                            new_err_count
                        };
                        let new_sorry_count = find_sorry_lines(&patched_text).len();
                        let improved = new_err_count_in_scope < orig_err_count
                            || (new_err_count == 0 && new_sorry_count < orig_sorry_count);
                        if improved && std::fs::write(&abs_file, &patched_text).is_ok() {
                            content = patched_text;
                            diagnostics = patched_diags;
                            applied_fixes =
                                verified_edits.iter().map(|e| e.summary.clone()).collect();
                            // Refresh `error_goal` for any remaining first error after healing.
                            error_goal = {
                                let slot_arc = Arc::clone(&self.slots[lease.slot_idx]);
                                if let Some(first_err) =
                                    diagnostics.iter().find(|d| d.severity == 1)
                                    && !first_err.message.contains('⊢')
                                    && let Ok(mut guard) = slot_arc.lock()
                                    && let Some(worker) = guard.as_mut()
                                {
                                    worker.query_plain_goal(
                                        first_err.line,
                                        first_err.col,
                                        PLAIN_GOAL_TIMEOUT,
                                    )
                                } else {
                                    None
                                }
                            };
                        } else {
                            // Patched file didn't improve globally; surface hints read-only instead.
                            autofix_hints =
                                verified_edits.iter().map(|e| e.summary.clone()).collect();
                        }
                    } else {
                        autofix_hints = verified_edits.iter().map(|e| e.summary.clone()).collect();
                    }
                } else {
                    autofix_hints = verified_edits.iter().map(|e| e.summary.clone()).collect();
                }
            }
        }

        drop(lease);

        // Quietly pre-warm 1 spare worker for heavy headers so the next new file or `--stdin`
        // check gets a 0ms warm handoff without evicting the active file's tactic snapshots.
        if (exec_path == "cold_lsp" && base_check_ms >= SPARE_PREWARM_MIN_COLD_MS)
            || file_lines >= STICKY_FILE_MIN_LINES
        {
            self.maybe_spawn_spare_prewarm(header_hash, &header_text, local_olean_sig);
        }

        let autofix_hint = autofix_hints.first().cloned();
        let exit_code = exit_code_for_diags(&diagnostics);
        let stdout = format_diagnostics(display_path, &diagnostics);

        // Only cache complete-file results (not prefix-truncated fast-fail diagnostics!).
        if fast_fail_cutoff.is_none() {
            let final_cache_key = content_cache_key(&content, local_olean_sig);
            if let Ok(mut cache) = self.cache.lock() {
                cache.insert(
                    final_cache_key,
                    CachedCheck {
                        exit_code,
                        diagnostics: diagnostics.clone(),
                        error_goal: error_goal.clone(),
                        autofix_hint: autofix_hint.clone(),
                        autofix_hints: autofix_hints.clone(),
                    },
                );
            }
        }
        self.checks_served.fetch_add(1, Ordering::Relaxed);

        Ok(LeanCheckResult {
            exit_code,
            stdout,
            stderr: String::new(),
            elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
            path: exec_path.to_string(),
            fallback_reason: None,
            diagnostics,
            error_goal,
            autofix_hint,
            autofix_hints,
            applied_fixes,
        })
    }

    /// Check in-memory Lean source (`lean --stdin` / `lake env lean --stdin`) on a scratch/spare
    /// warm LSP worker without evicting active sticky `.lean` file snapshots.
    pub(super) fn check_content(
        self: &Arc<Self>,
        content: &str,
        display_path: &str,
        timeout_secs: u64,
    ) -> anyhow::Result<LeanCheckResult> {
        let t0 = Instant::now();
        let eff_timeout = if timeout_secs == 0 {
            DEFAULT_CHECK_TIMEOUT_SECS
        } else {
            timeout_secs
        };
        let deadline = t0 + Duration::from_secs(eff_timeout);

        let (header_line_count, header_text_ref, _body_text) = split_import_header(content);
        let header_text = canonical_import_header(header_text_ref);
        let local_olean_sig = compute_local_olean_sig(&self.project_root, &header_text);
        let cache_key = content_cache_key(content, local_olean_sig);

        if let Ok(cache) = self.cache.lock()
            && let Some(cached) = cache.get(cache_key)
        {
            self.checks_served.fetch_add(1, Ordering::Relaxed);
            self.cache_hits.fetch_add(1, Ordering::Relaxed);
            let stdout = format_diagnostics(display_path, &cached.diagnostics);
            return Ok(LeanCheckResult {
                exit_code: cached.exit_code,
                stdout,
                stderr: String::new(),
                elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
                path: "cache_hit".to_string(),
                fallback_reason: None,
                diagnostics: cached.diagnostics,
                error_goal: cached.error_goal,
                autofix_hint: None,
                autofix_hints: Vec::new(),
                applied_fixes: Vec::new(),
            });
        }

        let header_hash = xxh3_64(header_text.as_bytes());
        let scratch_file = self.project_root.join("_mean_stdin.lean");
        let mut lease = self.acquire_slot(
            &scratch_file,
            0,
            true,
            header_hash,
            &header_text,
            local_olean_sig,
            deadline,
        )?;

        let (diagnostics, exec_path) = self.run_text_on_lease(
            &mut lease,
            &scratch_file,
            header_hash,
            header_line_count,
            &header_text,
            local_olean_sig,
            content,
            false,
            deadline,
        )?;
        // Mark this slot as a reusable scratch/spare slot (`last_file = None`).
        if lease.occupied {
            lease.set_last_file(None, 0);
        }

        let error_goal = {
            let slot_arc = Arc::clone(&self.slots[lease.slot_idx]);
            if let Some(first_err) = diagnostics.iter().find(|d| d.severity == 1)
                && !first_err.message.contains('⊢')
                && let Ok(mut guard) = slot_arc.lock()
                && let Some(worker) = guard.as_mut()
            {
                worker.query_plain_goal(first_err.line, first_err.col, PLAIN_GOAL_TIMEOUT)
            } else {
                None
            }
        };

        let base_check_ms = t0.elapsed().as_secs_f64() * 1000.0;
        drop(lease);

        if exec_path == "cold_lsp" && base_check_ms >= SPARE_PREWARM_MIN_COLD_MS {
            self.maybe_spawn_spare_prewarm(header_hash, &header_text, local_olean_sig);
        }

        let exit_code = exit_code_for_diags(&diagnostics);
        let stdout = format_diagnostics(display_path, &diagnostics);

        self.checks_served.fetch_add(1, Ordering::Relaxed);
        if let Ok(mut cache) = self.cache.lock() {
            cache.insert(
                cache_key,
                CachedCheck {
                    exit_code,
                    diagnostics: diagnostics.clone(),
                    error_goal: error_goal.clone(),
                    autofix_hint: None,
                    autofix_hints: Vec::new(),
                },
            );
        }

        Ok(LeanCheckResult {
            exit_code,
            stdout,
            stderr: String::new(),
            elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
            path: exec_path.to_string(),
            fallback_reason: None,
            diagnostics,
            error_goal,
            autofix_hint: None,
            autofix_hints: Vec::new(),
            applied_fixes: Vec::new(),
        })
    }

    pub(super) fn shutdown_all_workers(&self) {
        for slot in &self.slots {
            if let Ok(mut guard) = slot.lock() {
                *guard = None;
            }
        }
        if let Ok(mut metas) = self.slot_meta.lock() {
            for meta in metas.iter_mut() {
                meta.occupied = false;
                meta.in_use = false;
                meta.header_hash = 0;
                meta.header_text.clear();
                meta.local_olean_sig = 0;
                meta.last_file = None;
                meta.last_file_lines = 0;
            }
        }
    }
}
