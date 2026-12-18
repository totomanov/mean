//! Sound source-level proof operations for the warm Lean 4 LSP worker pool:
//!
//! 1. Top-level and nested `have` proof span detection and downstream elision /
//!    prefix truncation (preserving exact 1-based line numbers).
//! 2. Parallel sharding and per-block proof cache keying for large files.
//! 3. Verified mechanical repair candidate generation and statement-preserving
//!    in-place patch application.

mod apply;
pub mod blueprint;
mod repair;
mod shard;
mod spans;
#[cfg(test)]
mod tests;

pub use apply::{apply_single_line_edit, apply_verified_edits_safely, extract_try_this_tactic};
pub use blueprint::{
    RaceReport, SkeletonReport, SkeletonSubgoal, SubgoalStatus, analyze_skeleton,
    format_race_report, format_skeleton_report, probe_false_have_subgoals, race_plans,
};
pub use repair::{find_sorry_lines, repair_candidates_for_line, repair_candidates_in_file};
pub use shard::{
    build_parallel_shards, build_shards_with_verified_mask, compute_block_cache_keys,
    extract_shardable_units, filter_shard_diagnostics,
};
pub use spans::{
    elide_below_for_probe, elide_below_line, find_have_proof_spans, find_top_level_proof_spans,
    maybe_elide_downstream_proofs, truncate_below_line,
};

pub const ELISION_MIN_DOWNSTREAM_LINES: usize = 35;

/// Minimum total `have`/proof body lines required before 4-worker parallel sharding activates.
pub const SHARD_MIN_PROOF_LINES: usize = 160;

/// Minimum number of disjoint top-level proof blocks required for parallel sharding.
pub const SHARD_MIN_BLOCKS: usize = 6;

/// A layout-delimited opaque tactic proof body (`:= by\n  ...`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofBodySpan {
    /// 0-based line index of the `theorem`/`lemma`/`have` header line.
    pub header_line: usize,
    /// 0-based first line of the indented tactic body (immediately after `:= by`).
    pub body_start: usize,
    /// 0-based exclusive end line of the tactic body.
    pub body_end: usize,
    /// Leading whitespace string to emit before `sorry` when eliding this body.
    pub body_indent: String,
    /// True for top-level `theorem`/`lemma`, false for nested `have ... : T := by`.
    pub is_top_level: bool,
}

/// One shard in a parallel verification plan over a large proof file.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ProofShard {
    /// Full file text with all non-owned opaque proof bodies replaced by `sorry`.
    pub text: String,
    /// 1-based inclusive line intervals owned by this shard. Diagnostics inside these
    /// intervals (plus non-sorry diagnostics outside elided spans on shard 0) are authoritative.
    pub owned_ranges: Vec<(u32, u32)>,
    /// 1-based inclusive line intervals of elided bodies in this shard (whose synthetic
    /// `declaration uses 'sorry'` warnings must be filtered out).
    pub elided_ranges: Vec<(u32, u32)>,
}

/// A single candidate edit replacing, inserting after, or deleting one 0-based line.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum LineEditKind {
    /// Replace line `line_idx` (0-based) with `new_line_no_nl` (preserving original `\n`).
    Replace(String),
    /// Insert a new line `new_line_no_nl` immediately AFTER `line_idx` (0-based).
    InsertAfter(String),
    /// Delete line `line_idx` (0-based) entirely (used for `No goals to be solved`).
    Delete,
}

/// A concrete repair candidate to test on a warm LSP worker.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RepairCandidate {
    pub line_idx: usize,
    pub edit: LineEditKind,
    /// Human-readable description of the repair (e.g. `` `nlinarith` `` or `prune redundant tactic`).
    pub label: String,
    /// True if this candidate runs `exact?` / `apply?` and requires extracting the `Try this:`
    /// info diagnostic to produce the final concrete tactic.
    pub is_try_this_oracle: bool,
}

/// A kernel-verified line edit ready to commit atomically to disk.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VerifiedLineEdit {
    pub line_idx: usize,
    pub edit: LineEditKind,
    pub summary: String,
}
