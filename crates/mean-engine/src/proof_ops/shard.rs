//! Parallel proof sharding and per-block cache key computation.

use super::apply::contains_word;
use super::spans::{
    elide_spans_preserving_line_numbers, find_have_proof_spans, find_top_level_proof_spans,
};
use super::{ProofBodySpan, ProofShard, SHARD_MIN_BLOCKS, SHARD_MIN_PROOF_LINES};
use crate::lean_pool::LeanDiag;

/// opaque proof bodies replaced by `sorry` — so editing an earlier `have` body never invalidates
/// unrelated downstream `have` blocks, while changing ANY import, `def`, `let`, theorem signature,
/// or earlier `have` type immediately invalidates every downstream unit.
#[must_use]
pub fn compute_block_cache_keys(
    full_text: &str,
    header_hash: u64,
    local_olean_sig: u64,
    units: &[ProofBodySpan],
) -> Vec<(u64, u64, u64, u64)> {
    let lines: Vec<&str> = full_text.split_inclusive('\n').collect();
    let mut keys = Vec::with_capacity(units.len());

    let mut skeleton_lines: Vec<&str> = lines.clone();
    for u in units {
        if u.body_start < skeleton_lines.len() {
            skeleton_lines[u.body_start] = "  sorry\n";
            for slot in skeleton_lines
                .iter_mut()
                .take(u.body_end.min(lines.len()))
                .skip(u.body_start + 1)
            {
                *slot = "";
            }
        }
    }

    let mut prefix_hasher = xxhash_rust::xxh3::Xxh3::new();
    let mut cursor = 0usize;

    for u in units {
        while cursor < u.body_start.min(skeleton_lines.len()) {
            prefix_hasher.update(skeleton_lines[cursor].as_bytes());
            cursor += 1;
        }
        let prefix_sig_hash = prefix_hasher.digest();

        let mut body_hasher = xxhash_rust::xxh3::Xxh3::new();
        for &l in lines
            .iter()
            .take(u.body_end.min(lines.len()))
            .skip(u.body_start)
        {
            body_hasher.update(l.as_bytes());
        }
        let body_hash = body_hasher.digest();

        keys.push((header_hash, local_olean_sig, prefix_sig_hash, body_hash));
    }
    keys
}

/// Extract disjoint opaque proof units (`have ... : T := by` blocks + standalone `theorem`/`lemma`
/// bodies) eligible for per-block caching and parallel sharding.
#[must_use]
pub fn extract_shardable_units(full_text: &str) -> Option<Vec<ProofBodySpan>> {
    let lines: Vec<&str> = full_text.split_inclusive('\n').collect();
    if lines.len() < SHARD_MIN_PROOF_LINES {
        return None;
    }

    // Never shard files that already mention `sorry` so warning attribution is 100% exact.
    if contains_word(full_text, "sorry") {
        return None;
    }

    let top_spans = find_top_level_proof_spans(&lines);
    let have_spans = find_have_proof_spans(&lines);

    let mut units: Vec<ProofBodySpan> = Vec::new();
    for top in &top_spans {
        let nested: Vec<&ProofBodySpan> = have_spans
            .iter()
            .filter(|h| h.header_line >= top.body_start && h.body_end <= top.body_end)
            .collect();
        if nested.len() >= 3 {
            let min_indent = nested
                .iter()
                .map(|h| h.body_indent.len())
                .min()
                .unwrap_or(0);
            for h in nested {
                if h.body_indent.len() <= min_indent + 2 {
                    units.push(h.clone());
                }
            }
        } else {
            units.push(top.clone());
        }
    }
    units.sort_by_key(|u| u.header_line);

    let mut clean_units: Vec<ProofBodySpan> = Vec::new();
    for u in units {
        if clean_units
            .last()
            .is_none_or(|prev| u.header_line >= prev.body_end)
        {
            clean_units.push(u);
        }
    }

    if clean_units.len() < SHARD_MIN_BLOCKS {
        return None;
    }

    let total_proof_lines: usize = clean_units.iter().map(|u| u.body_end - u.body_start).sum();
    if total_proof_lines < SHARD_MIN_PROOF_LINES {
        return None;
    }

    Some(clean_units)
}

/// Build verification shards over `units`, eliding any unit marked `true` in `already_verified`
/// (served from the sound per-block proof cache). Always emits at least 1 shard so all imports,
/// signatures, `def`s, `let`s, and non-unit glue lines are 100% kernel-verified on every check.
#[must_use]
pub fn build_shards_with_verified_mask(
    full_text: &str,
    units: &[ProofBodySpan],
    already_verified: &[bool],
    max_shards: usize,
) -> Option<Vec<ProofShard>> {
    if units.is_empty() {
        return None;
    }
    let lines: Vec<&str> = full_text.split_inclusive('\n').collect();

    let unverified_idxs: Vec<usize> = (0..units.len())
        .filter(|&i| !already_verified.get(i).copied().unwrap_or(false))
        .collect();

    if unverified_idxs.is_empty() {
        let elided_refs: Vec<&ProofBodySpan> = units.iter().collect();
        let elided_ranges: Vec<(u32, u32)> = units
            .iter()
            .map(|u| ((u.header_line as u32).saturating_add(1), u.body_end as u32))
            .collect();
        let text = elide_spans_preserving_line_numbers(&lines, &elided_refs);
        return Some(vec![ProofShard {
            text,
            owned_ranges: Vec::new(),
            elided_ranges,
        }]);
    }

    let unverified_lines: usize = unverified_idxs
        .iter()
        .map(|&i| units[i].body_end - units[i].body_start)
        .sum();

    let shard_count = if max_shards < 2 || unverified_idxs.len() < 4 || unverified_lines < 80 {
        1
    } else {
        max_shards.min(unverified_idxs.len() / 2).max(2)
    };

    let target_per_shard = unverified_lines.div_ceil(shard_count);
    let mut buckets: Vec<Vec<usize>> = vec![Vec::new()];
    let mut cur_lines = 0usize;
    for idx in unverified_idxs {
        let sz = units[idx].body_end - units[idx].body_start;
        if cur_lines >= target_per_shard && buckets.len() < shard_count {
            buckets.push(Vec::new());
            cur_lines = 0;
        }
        if let Some(last) = buckets.last_mut() {
            last.push(idx);
        }
        cur_lines += sz;
    }
    buckets.retain(|b| !b.is_empty());

    let mut shards = Vec::with_capacity(buckets.len());
    for owned_idxs in &buckets {
        let mut elided_refs: Vec<&ProofBodySpan> = Vec::new();
        let mut owned_ranges: Vec<(u32, u32)> = Vec::new();
        let mut elided_ranges: Vec<(u32, u32)> = Vec::new();

        for (idx, u) in units.iter().enumerate() {
            let start_1 = (u.header_line as u32).saturating_add(1);
            let end_1 = u.body_end as u32;
            if owned_idxs.contains(&idx) {
                owned_ranges.push((start_1, end_1));
            } else {
                elided_refs.push(u);
                elided_ranges.push((start_1, end_1));
            }
        }

        let text = elide_spans_preserving_line_numbers(&lines, &elided_refs);
        shards.push(ProofShard {
            text,
            owned_ranges,
            elided_ranges,
        });
    }

    Some(shards)
}

/// Partition a large file's opaque proof blocks into up to `max_shards` balanced shards.
#[must_use]
pub fn build_parallel_shards(full_text: &str, max_shards: usize) -> Option<Vec<ProofShard>> {
    if max_shards < 2 {
        return None;
    }
    let units = extract_shardable_units(full_text)?;
    let none_verified = vec![false; units.len()];
    let shards = build_shards_with_verified_mask(full_text, &units, &none_verified, max_shards)?;
    if shards.len() < 2 { None } else { Some(shards) }
}

/// Filter diagnostics returned by a parallel shard:
/// - Drops synthetic `declaration uses 'sorry'` warnings.
/// - On shard `0`: keeps all diagnostics NOT inside any `elided_ranges` (captures imports,
///   signatures, glue lines, and shard 0's own proof blocks).
/// - On shard `k > 0`: keeps diagnostics strictly inside `owned_ranges`.
#[must_use]
pub fn filter_shard_diagnostics(
    shard_idx: usize,
    shard: &ProofShard,
    diags: &[LeanDiag],
) -> Vec<LeanDiag> {
    let mut out = Vec::new();
    for d in diags {
        if d.severity == 2 && d.message.contains("declaration uses 'sorry'") {
            continue;
        }
        let in_elided = shard
            .elided_ranges
            .iter()
            .any(|&(s, e)| d.line >= s && d.line <= e);
        if in_elided {
            continue;
        }
        if shard_idx == 0 {
            out.push(d.clone());
        } else {
            let in_owned = shard
                .owned_ranges
                .iter()
                .any(|&(s, e)| d.line >= s && d.line <= e);
            if in_owned {
                out.push(d.clone());
            }
        }
    }
    out
}
