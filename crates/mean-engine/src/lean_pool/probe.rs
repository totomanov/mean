//! Parallel multi-worker sharding and speculative tactic repair / auto-heal
//! probing on pooled Lean 4 LSP workers.

use super::LeanDiag;
use super::format::{
    AUTOFIX_FAST_FILE_MAX_MS, AUTOFIX_HEAL_TOTAL_BUDGET, AUTOFIX_HINT_TOTAL_BUDGET,
    AUTOFIX_NO_GOALS_MAX_MS, MAX_REPAIR_TARGETS, MAX_SHARD_WORKERS,
};
use super::pool::{PoolState, SlotLease};
use crate::proof_ops::{
    ProofShard, VerifiedLineEdit, build_shards_with_verified_mask, compute_block_cache_keys,
    extract_shardable_units, filter_shard_diagnostics, find_sorry_lines, repair_candidates_in_file,
};
use anyhow::anyhow;
use std::path::Path;
use std::sync::Arc;
use std::time::{Duration, Instant};

impl PoolState {
    #[allow(clippy::too_many_arguments)]
    pub(super) fn try_parallel_shard_check<'a>(
        &'a self,
        primary_lease: &mut SlotLease<'a>,
        abs_file: &Path,
        header_hash: u64,
        header_line_count: usize,
        header_text: &str,
        local_olean_sig: u64,
        full_content: &str,
        deadline: Instant,
    ) -> Option<(Vec<LeanDiag>, &'static str)> {
        if std::env::var_os("MEAN_NO_SHARD").as_deref() == Some(std::ffi::OsStr::new("1")) {
            return None;
        }
        // Never destroy an already-warm same-file tactic snapshot tree — Lean 4's native
        // incremental elaborator checks same-file edits in ~0.8-1.8s when left intact!
        if primary_lease.occupied && primary_lease.last_file.as_deref() == Some(abs_file) {
            return None;
        }
        let units = extract_shardable_units(full_content)?;
        let block_keys =
            compute_block_cache_keys(full_content, header_hash, local_olean_sig, &units);

        let verified_mask: Vec<bool> = match self.block_cache.lock() {
            Ok(bc) => block_keys.iter().map(|k| bc.contains(k)).collect(),
            Err(_) => vec![false; units.len()],
        };
        let cached_count = verified_mask.iter().filter(|&&v| v).count();

        let probe_shards = build_shards_with_verified_mask(
            full_content,
            &units,
            &verified_mask,
            MAX_SHARD_WORKERS,
        )?;
        let wanted_extra = probe_shards.len().saturating_sub(1);

        // Only grab ALREADY-WARM idle workers (`warm_only = true`) so sharding NEVER triggers
        // simultaneous cold Mathlib `lake serve` spawns (~18-24 GB RAM thrashing).
        let mut extra_leases: Vec<SlotLease<'_>> = Vec::with_capacity(wanted_extra);
        for _ in 0..wanted_extra {
            if let Some(l) = self.try_acquire_extra_slot(
                abs_file,
                header_hash,
                header_text,
                local_olean_sig,
                true,
            ) {
                extra_leases.push(l);
            } else {
                break;
            }
        }
        // Only engage sharding if we either skip >= 1 cached block OR have >= 2 workers in parallel!
        if cached_count == 0 && extra_leases.is_empty() {
            return None;
        }

        let total_workers = 1 + extra_leases.len();
        let shards: Vec<ProofShard> = if total_workers == probe_shards.len() {
            probe_shards
        } else {
            build_shards_with_verified_mask(full_content, &units, &verified_mask, total_workers)?
        };
        extra_leases.truncate(shards.len().saturating_sub(1));

        let mut all_leases: Vec<&mut SlotLease<'_>> = Vec::with_capacity(shards.len());
        all_leases.push(primary_lease);
        for l in &mut extra_leases {
            all_leases.push(l);
        }

        let results: Vec<anyhow::Result<(Vec<LeanDiag>, &'static str)>> =
            std::thread::scope(|scope| {
                let mut handles = Vec::with_capacity(shards.len());
                for (shard_idx, (lease_ref, shard)) in
                    all_leases.into_iter().zip(shards.iter()).enumerate()
                {
                    handles.push(scope.spawn(move || {
                        let (raw_diags, path_lbl) = self.run_text_on_lease(
                            lease_ref,
                            abs_file,
                            header_hash,
                            header_line_count,
                            header_text,
                            local_olean_sig,
                            &shard.text,
                            false,
                            deadline,
                        )?;
                        let filtered = filter_shard_diagnostics(shard_idx, shard, &raw_diags);
                        Ok((filtered, path_lbl))
                    }));
                }
                handles
                    .into_iter()
                    .map(|h| {
                        h.join()
                            .unwrap_or_else(|_| Err(anyhow!("parallel shard worker panicked")))
                    })
                    .collect()
            });

        let mut merged: Vec<LeanDiag> = Vec::new();
        let mut any_warm = false;
        for res in results {
            let Ok((diags, path_lbl)) = res else {
                return None;
            };
            if path_lbl == "warm_lsp" {
                any_warm = true;
            }
            merged.extend(diags);
        }
        merged.sort_by(|a, b| {
            (a.line, a.col, a.severity)
                .cmp(&(b.line, b.col, b.severity))
                .then_with(|| a.message.cmp(&b.message))
        });
        merged.dedup();

        // Cache every freshly elaborated proof block that had 0 errors inside its span
        // (and 0 glue/signature errors strictly before its span!).
        let first_err_line = merged
            .iter()
            .filter(|d| d.severity == 1)
            .map(|d| d.line)
            .min()
            .unwrap_or(u32::MAX);
        if let Ok(mut bc) = self.block_cache.lock() {
            for (idx, u) in units.iter().enumerate() {
                if verified_mask[idx] {
                    continue;
                }
                let start_1 = (u.header_line as u32).saturating_add(1);
                let end_1 = u.body_end as u32;
                let has_own_err = merged
                    .iter()
                    .any(|d| d.severity == 1 && d.line >= start_1 && d.line <= end_1);
                if !has_own_err && first_err_line >= start_1 {
                    bc.insert(block_keys[idx]);
                }
            }
        }

        // Record `last_full_text` on primary worker so subsequent edits diff cleanly.
        let primary_slot = Arc::clone(&self.slots[primary_lease.slot_idx]);
        if let Ok(mut guard) = primary_slot.lock()
            && let Some(w) = guard.as_mut()
        {
            w.last_full_text = full_content.to_string();
            w.last_file = Some(abs_file.to_path_buf());
        }

        Some((merged, if any_warm { "warm_lsp" } else { "cold_lsp" }))
    }

    /// Probe up to [`MAX_REPAIR_TARGETS`] failing lines (and `sorry` lines when `fill_sorries`
    /// is enabled) using adaptive timeouts so probes actually complete on Mathlib files while
    /// skipping slow files (> 2.5s) where probing would be negative EV.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn probe_repair_targets(
        &self,
        primary_lease: &SlotLease<'_>,
        abs_file: &Path,
        header_hash: u64,
        header_line_count: usize,
        header_text: &str,
        local_olean_sig: u64,
        full_content: &str,
        diags: &[LeanDiag],
        first_error_goal: Option<&str>,
        base_check_ms: f64,
        auto_heal: bool,
        fill_sorries: bool,
        deadline: Instant,
    ) -> Vec<VerifiedLineEdit> {
        if std::env::var_os("MEAN_NO_AUTOFIX").as_deref() == Some(std::ffi::OsStr::new("1")) {
            return Vec::new();
        }

        let total_errs = diags.iter().filter(|d| d.severity == 1).count();
        let is_fast_file =
            base_check_ms <= AUTOFIX_FAST_FILE_MAX_MS || (fill_sorries && total_errs == 0);
        let allow_no_goals_only = !is_fast_file && base_check_ms <= AUTOFIX_NO_GOALS_MAX_MS;
        // Reserve `exact?`/`apply?` for explicit `sorry` fills on error-free files so normal
        // error checks never burn 3-5s on Mathlib oracle scans.
        let allow_oracle = false;
        let full_lines: Vec<&str> = full_content.split_inclusive('\n').collect();

        let mut raw_errs: Vec<&LeanDiag> = diags.iter().filter(|d| d.severity == 1).collect();
        raw_errs.sort_by_key(|d| {
            let is_no_goals = d
                .message
                .to_ascii_lowercase()
                .contains("no goals to be solved");
            (!is_no_goals, d.line)
        });

        let mut targets: Vec<(usize, Option<LeanDiag>)> = Vec::new();
        let mut seen_lines: Vec<usize> = Vec::new();
        for d in raw_errs {
            if targets.len() >= MAX_REPAIR_TARGETS {
                break;
            }
            let is_no_goals = d
                .message
                .to_ascii_lowercase()
                .contains("no goals to be solved");
            if !is_fast_file && (!allow_no_goals_only || !is_no_goals) {
                continue;
            }
            let idx = d.line.saturating_sub(1) as usize;
            if seen_lines.contains(&idx) || idx >= full_lines.len() {
                continue;
            }
            if repair_candidates_in_file(
                &full_lines,
                idx,
                idx,
                Some(d),
                first_error_goal,
                Some(&self.project_root),
                allow_oracle,
            )
            .is_empty()
            {
                continue;
            }
            seen_lines.push(idx);
            targets.push((idx, Some(d.clone())));
        }
        if !auto_heal && total_errs > 6 {
            targets.truncate(2);
        }

        if fill_sorries && (base_check_ms <= AUTOFIX_NO_GOALS_MAX_MS || total_errs == 0) {
            for s_idx in find_sorry_lines(full_content) {
                if targets.len() >= MAX_REPAIR_TARGETS {
                    break;
                }
                if !seen_lines.contains(&s_idx) {
                    seen_lines.push(s_idx);
                    targets.push((s_idx, None));
                }
            }
        }

        if targets.is_empty() {
            return Vec::new();
        }

        let cand_timeout = if is_fast_file {
            Duration::from_millis(((base_check_ms * 1.2) as u64 + 350).clamp(700, 1800))
        } else {
            Duration::from_millis(((base_check_ms * 1.2) as u64 + 400).clamp(1200, 5500))
        };
        let budget = if !is_fast_file {
            Duration::from_millis(6000)
        } else if auto_heal || fill_sorries {
            AUTOFIX_HEAL_TOTAL_BUDGET
        } else {
            AUTOFIX_HINT_TOTAL_BUDGET
        };
        let keep_winner_buffer = (auto_heal || fill_sorries) && targets.len() == 1;
        let total_dl = deadline.min(Instant::now() + budget);

        let mut extra_leases: Vec<SlotLease<'_>> = Vec::new();
        if targets.len() >= 2 {
            let want = (targets.len() - 1).min(MAX_SHARD_WORKERS - 1);
            for _ in 0..want {
                if let Some(l) = self.try_acquire_extra_slot(
                    abs_file,
                    header_hash,
                    header_text,
                    local_olean_sig,
                    true,
                ) {
                    extra_leases.push(l);
                } else {
                    break;
                }
            }
        }

        let worker_count = 1 + extra_leases.len();
        let mut slot_indices = Vec::with_capacity(worker_count);
        slot_indices.push(primary_lease.slot_idx);
        for l in &extra_leases {
            slot_indices.push(l.slot_idx);
        }

        let mut buckets: Vec<Vec<(usize, Option<LeanDiag>, bool)>> = vec![Vec::new(); worker_count];
        for (i, (line_idx, diag)) in targets.into_iter().enumerate() {
            buckets[i % worker_count].push((line_idx, diag, i == 0));
        }

        let edits: Vec<VerifiedLineEdit> = std::thread::scope(|scope| {
            let mut handles = Vec::with_capacity(worker_count);
            for (slot_idx, bucket) in slot_indices.into_iter().zip(buckets) {
                if bucket.is_empty() {
                    continue;
                }
                let slot_arc = Arc::clone(&self.slots[slot_idx]);
                handles.push(scope.spawn(move || {
                    let mut local_edits = Vec::new();
                    let Ok(mut guard) = slot_arc.lock() else {
                        return local_edits;
                    };
                    for (line_idx, diag, is_first) in bucket {
                        if Instant::now() >= total_dl {
                            break;
                        }
                        let Some(worker) = guard.as_mut() else {
                            break;
                        };
                        let goal_hint = if is_first { first_error_goal } else { None };
                        let use_oracle = diag.is_none() || allow_oracle;
                        let (edit_opt, healthy) = worker.probe_single_target(
                            full_content,
                            line_idx,
                            diag.as_ref(),
                            &self.project_root,
                            header_line_count,
                            goal_hint,
                            use_oracle,
                            keep_winner_buffer,
                            cand_timeout,
                            total_dl,
                        );
                        if let Some(edit) = edit_opt {
                            local_edits.push(edit);
                        }
                        if !healthy {
                            *guard = None;
                            break;
                        }
                    }
                    local_edits
                }));
            }
            let mut all = Vec::new();
            for h in handles {
                if let Ok(v) = h.join() {
                    all.extend(v);
                }
            }
            all
        });

        let mut sorted = edits;
        sorted.sort_by_key(|e| e.line_idx);
        sorted
    }
}
