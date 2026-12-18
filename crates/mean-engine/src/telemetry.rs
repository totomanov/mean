//! Silent JSONL telemetry flywheel and `mean stats` aggregator.
//!
//! Records every intercepted `lean` / `lake` / `mean` check as a single JSON line without
//! ever failing a build on I/O errors, then aggregates path latencies, error distributions,
//! fallback reasons, and estimated developer time saved.

use anyhow::{Context, Result};
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, HashMap};
use std::ffi::OsStr;
use std::fmt::Write as _;
use std::fs::{self, File, OpenOptions};
use std::io::{BufRead, BufReader, ErrorKind, Write};
use std::path::{Path, PathBuf};

const DEFAULT_COLD_BASELINE_MS: f64 = 4000.0;
const TOP_ITEMS_LIMIT: usize = 10;

/// Single JSONL telemetry record emitted per intercepted check.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct TelemetryEvent {
    pub ts_ms: u64,
    pub tool: String,
    pub project: String,
    pub file: Option<String>,
    pub path: String,
    pub total_ms: f64,
    pub lean_ms: f64,
    pub enrich_ms: f64,
    pub exit_code: i32,
    pub fallback_reason: Option<String>,
    pub hints_count: usize,
    pub error_kinds: Vec<String>,
    /// Compact normalized first `error:` line (capped to 160 chars) for error-classifier coverage.
    #[serde(default)]
    pub first_error: Option<String>,
    /// Whether speculative `[mean autofix]` found a closing single-line tactic on this check.
    #[serde(default)]
    pub autofix_hit: bool,
    /// Deterministic hash of an emitted `mean brief` / shim `sorry` API dossier for deduplication.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub dossier_hash: Option<String>,
}

/// Latency statistics for a single execution path (e.g. `cache_hit`, `warm_lsp`, `cold_lean`).
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct PathStats {
    pub count: u64,
    pub avg_ms: f64,
    pub p50_ms: f64,
    pub total_ms: f64,
}

/// Aggregated summary backing `mean stats`.
#[derive(Clone, Debug, Default, Serialize, Deserialize)]
pub struct TelemetrySummary {
    pub log_path: String,
    pub total_calls: u64,
    pub ok_calls: u64,
    pub err_calls: u64,
    pub total_ms: f64,
    pub total_hints: u64,
    #[serde(default)]
    pub autofix_hits: u64,
    pub by_path: BTreeMap<String, PathStats>,
    pub top_errors: Vec<(String, u64)>,
    pub top_fallbacks: Vec<(String, u64)>,
    #[serde(default)]
    pub top_unclassified_errors: Vec<(String, u64)>,
    pub estimated_saved_ms: f64,
}

/// Resolve the default telemetry JSONL path:
/// 1. `MEAN_TELEMETRY_PATH` env var (if set and non-empty)
/// 2. `$XDG_CACHE_HOME/mean/telemetry.jsonl`
/// 3. `$HOME/.cache/mean/telemetry.jsonl`
/// 4. `<temp_dir>/mean/telemetry.jsonl` fallback
#[must_use]
pub fn default_telemetry_path() -> PathBuf {
    resolve_telemetry_path(
        std::env::var_os("MEAN_TELEMETRY_PATH").as_deref(),
        std::env::var_os("XDG_CACHE_HOME").as_deref(),
        std::env::var_os("HOME").as_deref(),
    )
}

fn resolve_telemetry_path(
    override_path: Option<&OsStr>,
    xdg_cache: Option<&OsStr>,
    home: Option<&OsStr>,
) -> PathBuf {
    if let Some(p) = override_path.filter(|v| !v.is_empty()) {
        return PathBuf::from(p);
    }
    let cache_root = xdg_cache
        .filter(|v| !v.is_empty())
        .map(PathBuf::from)
        .or_else(|| {
            home.filter(|v| !v.is_empty())
                .map(|h| PathBuf::from(h).join(".cache"))
        })
        .unwrap_or_else(std::env::temp_dir)
        .join("mean");

    cache_root.join("telemetry.jsonl")
}

/// Append a single [`TelemetryEvent`] as one JSON line to [`default_telemetry_path`].
///
/// Silently ignores all I/O and serialization errors so telemetry can never break builds.
pub fn record_event(ev: &TelemetryEvent) {
    let path = default_telemetry_path();
    record_event_to(&path, ev);
}

fn record_event_to(path: &Path, ev: &TelemetryEvent) {
    let Ok(mut line) = serde_json::to_string(ev) else {
        return;
    };
    line.push('\n');

    if let Some(parent) = path.parent()
        && !parent.as_os_str().is_empty()
        && fs::create_dir_all(parent).is_err()
    {
        return;
    }

    if let Ok(mut file) = OpenOptions::new().create(true).append(true).open(path) {
        let _ = file.write_all(line.as_bytes());
    }
}

/// Count how many consecutive recent checks of `target_file` failed (`exit_code != 0`)
/// at the tail of the telemetry log (reads at most the last 24 KiB for `<0.2ms` overhead).
#[must_use]
pub fn recent_consecutive_file_failures(path: Option<&Path>, target_file: &str) -> usize {
    use std::io::{Read as _, Seek as _, SeekFrom};

    let log_path = path.map_or_else(default_telemetry_path, Path::to_path_buf);
    let Ok(mut file) = File::open(&log_path) else {
        return 0;
    };
    let Ok(meta) = file.metadata() else {
        return 0;
    };
    let tail_bytes: u64 = 24 * 1024;
    let start = meta.len().saturating_sub(tail_bytes);
    if start > 0 && file.seek(SeekFrom::Start(start)).is_err() {
        return 0;
    }
    let mut buf = String::new();
    if file.read_to_string(&mut buf).is_err() {
        return 0;
    }
    let mut streak = 0usize;
    for line in buf.lines().rev() {
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let Ok(ev) = serde_json::from_str::<TelemetryEvent>(trimmed) else {
            continue;
        };
        if ev.file.as_deref() != Some(target_file) {
            continue;
        }
        if ev.exit_code == 0 {
            break;
        }
        streak += 1;
    }
    streak
}

/// Returns `true` if `target_file` appears in the recent telemetry tail (last 24 KiB).
#[must_use]
pub fn has_recent_file_check(path: Option<&Path>, target_file: &str) -> bool {
    use std::io::{Read as _, Seek as _, SeekFrom};

    let log_path = path.map_or_else(default_telemetry_path, Path::to_path_buf);
    let Ok(mut file) = File::open(&log_path) else {
        return false;
    };
    let Ok(meta) = file.metadata() else {
        return false;
    };
    let tail_bytes: u64 = 24 * 1024;
    let start = meta.len().saturating_sub(tail_bytes);
    if start > 0 && file.seek(SeekFrom::Start(start)).is_err() {
        return false;
    }
    let mut buf = String::new();
    if file.read_to_string(&mut buf).is_err() {
        return false;
    }
    buf.lines().rev().any(|line| {
        serde_json::from_str::<TelemetryEvent>(line.trim())
            .is_ok_and(|ev| ev.file.as_deref() == Some(target_file))
    })
}

/// Returns `true` if a `sorry` API dossier with `dossier_hash` was already emitted anywhere
/// in the telemetry log (UTF-8 boundary safe; checks comma-separated multi-target hashes too).
#[must_use]
pub fn has_seen_dossier_hash(path: Option<&Path>, dossier_hash: &str) -> bool {
    let log_path = path.map_or_else(default_telemetry_path, Path::to_path_buf);
    let Ok(file) = File::open(&log_path) else {
        return false;
    };
    let mut reader = BufReader::new(file);
    let mut raw_line = Vec::with_capacity(512);
    loop {
        raw_line.clear();
        let Ok(n) = reader.read_until(b'\n', &mut raw_line) else {
            break;
        };
        if n == 0 {
            break;
        }
        let line = String::from_utf8_lossy(&raw_line);
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        if serde_json::from_str::<TelemetryEvent>(trimmed).is_ok_and(|ev| {
            ev.dossier_hash
                .as_deref()
                .is_some_and(|h| h.split(',').any(|part| part == dossier_hash))
        }) {
            return true;
        }
    }
    false
}

/// Load and aggregate the telemetry JSONL file at `path` (or [`default_telemetry_path`]).
pub fn load_summary(path: Option<&Path>) -> Result<TelemetrySummary> {
    let log_path = path.map_or_else(default_telemetry_path, Path::to_path_buf);
    let log_path_str = log_path.to_string_lossy().into_owned();

    if !log_path.exists() {
        return Ok(TelemetrySummary {
            log_path: log_path_str,
            ..TelemetrySummary::default()
        });
    }

    let file = File::open(&log_path)
        .with_context(|| format!("failed to open telemetry log {}", log_path.display()))?;
    let reader = BufReader::new(file);

    let mut total_calls: u64 = 0;
    let mut ok_calls: u64 = 0;
    let mut err_calls: u64 = 0;
    let mut total_ms: f64 = 0.0;
    let mut total_hints: u64 = 0;
    let mut autofix_hits: u64 = 0;

    let mut path_latencies: BTreeMap<String, Vec<f64>> = BTreeMap::new();
    let mut error_counts: HashMap<String, u64> = HashMap::new();
    let mut fallback_counts: HashMap<String, u64> = HashMap::new();
    let mut unclassified_counts: HashMap<String, u64> = HashMap::new();
    let mut fast_latencies: Vec<f64> = Vec::new();

    for line_res in reader.lines() {
        let Ok(line) = line_res else {
            continue;
        };
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let Ok(ev) = serde_json::from_str::<TelemetryEvent>(trimmed) else {
            continue;
        };

        total_calls += 1;
        if ev.exit_code == 0 {
            ok_calls += 1;
        } else {
            err_calls += 1;
        }
        total_ms += ev.total_ms;
        total_hints += ev.hints_count as u64;
        if ev.autofix_hit {
            autofix_hits += 1;
        }

        if ev.path == "cache_hit" || ev.path == "warm_lsp" {
            fast_latencies.push(ev.total_ms);
        }
        path_latencies.entry(ev.path).or_default().push(ev.total_ms);

        let has_classified_error = ev.error_kinds.iter().any(|k| !k.is_empty());
        for kind in ev.error_kinds {
            if !kind.is_empty() {
                *error_counts.entry(kind).or_insert(0) += 1;
            }
        }
        if ev.exit_code != 0
            && !has_classified_error
            && let Some(first_err) = ev.first_error
        {
            let trimmed_err = first_err.trim();
            if !trimmed_err.is_empty() {
                *unclassified_counts
                    .entry(trimmed_err.to_string())
                    .or_insert(0) += 1;
            }
        }
        if let Some(reason) = ev.fallback_reason {
            let trimmed_reason = reason.trim();
            if !trimmed_reason.is_empty() {
                *fallback_counts
                    .entry(trimmed_reason.to_string())
                    .or_insert(0) += 1;
            }
        }
    }

    let mut by_path: BTreeMap<String, PathStats> = BTreeMap::new();
    for (p, mut lats) in path_latencies {
        lats.sort_by(f64::total_cmp);
        let count = lats.len() as u64;
        let sum: f64 = lats.iter().sum();
        let avg_ms = if count > 0 { sum / count as f64 } else { 0.0 };
        let p50_ms = compute_p50(&lats);
        by_path.insert(
            p,
            PathStats {
                count,
                avg_ms,
                p50_ms,
                total_ms: sum,
            },
        );
    }

    let cold_baseline_ms = compute_cold_baseline_ms(&by_path);
    let estimated_saved_ms: f64 = fast_latencies
        .into_iter()
        .map(|lat| (cold_baseline_ms - lat).max(0.0))
        .sum();

    let top_errors = top_counts(error_counts, TOP_ITEMS_LIMIT);
    let top_fallbacks = top_counts(fallback_counts, TOP_ITEMS_LIMIT);
    let top_unclassified_errors = top_counts(unclassified_counts, TOP_ITEMS_LIMIT);

    Ok(TelemetrySummary {
        log_path: log_path_str,
        total_calls,
        ok_calls,
        err_calls,
        total_ms,
        total_hints,
        autofix_hits,
        by_path,
        top_errors,
        top_fallbacks,
        top_unclassified_errors,
        estimated_saved_ms,
    })
}

/// Remove the telemetry JSONL file at `path` (or [`default_telemetry_path`]).
pub fn reset_telemetry(path: Option<&Path>) -> Result<()> {
    let log_path = path.map_or_else(default_telemetry_path, Path::to_path_buf);
    match fs::remove_file(&log_path) {
        Ok(()) => Ok(()),
        Err(e) if e.kind() == ErrorKind::NotFound => Ok(()),
        Err(e) => {
            Err(e).with_context(|| format!("failed to remove telemetry log {}", log_path.display()))
        }
    }
}

/// Format a [`TelemetrySummary`] into a crisp, scannable report for `mean stats`.
pub fn format_summary(s: &TelemetrySummary) -> String {
    if s.total_calls == 0 {
        return format!("No telemetry recorded yet ({}).", s.log_path);
    }

    let mut out = String::new();
    let _ = writeln!(out, "MEAN Telemetry ({})", s.log_path);
    let _ = writeln!(
        out,
        "  Calls: {} total ({} ok, {} err)",
        s.total_calls, s.ok_calls, s.err_calls
    );
    let autofix_suffix = if s.autofix_hits > 0 {
        format!(" | {} autofixes", s.autofix_hits)
    } else {
        String::new()
    };
    let _ = writeln!(
        out,
        "  Time:  {} spent | ~{} saved | {} hints emitted{}",
        format_duration_ms(s.total_ms),
        format_duration_ms(s.estimated_saved_ms),
        s.total_hints,
        autofix_suffix
    );

    if !s.by_path.is_empty() {
        out.push_str("\nBy path:\n");
        let name_width = s
            .by_path
            .keys()
            .map(String::len)
            .max()
            .unwrap_or(10)
            .max(10);
        let _ = writeln!(
            out,
            "  {:<width$}  {:>6}  {:>9}  {:>9}  {:>10}",
            "path",
            "calls",
            "avg",
            "p50",
            "total",
            width = name_width
        );
        for (name, st) in &s.by_path {
            let _ = writeln!(
                out,
                "  {:<width$}  {:>6}  {:>9}  {:>9}  {:>10}",
                name,
                st.count,
                format_duration_ms(st.avg_ms),
                format_duration_ms(st.p50_ms),
                format_duration_ms(st.total_ms),
                width = name_width
            );
        }
    }

    if !s.top_errors.is_empty() {
        out.push_str("\nTop error kinds:\n");
        for (kind, count) in &s.top_errors {
            let _ = writeln!(out, "  {kind}: {count}");
        }
    }

    if !s.top_fallbacks.is_empty() {
        out.push_str("\nTop fallback reasons:\n");
        for (reason, count) in &s.top_fallbacks {
            let _ = writeln!(out, "  {reason}: {count}");
        }
    }

    if !s.top_unclassified_errors.is_empty() {
        out.push_str("\nTop unclassified errors:\n");
        for (err, count) in &s.top_unclassified_errors {
            let _ = writeln!(out, "  ({count}x) {err}");
        }
    }

    out.trim_end().to_string()
}

fn compute_p50(sorted: &[f64]) -> f64 {
    let n = sorted.len();
    if n == 0 {
        return 0.0;
    }
    if n % 2 == 1 {
        sorted[n / 2]
    } else {
        f64::midpoint(sorted[n / 2 - 1], sorted[n / 2])
    }
}

fn compute_cold_baseline_ms(by_path: &BTreeMap<String, PathStats>) -> f64 {
    let mut cold_count = 0u64;
    let mut cold_total_ms = 0.0f64;
    for key in ["cold_lsp", "cold_lean"] {
        if let Some(st) = by_path.get(key) {
            cold_count += st.count;
            cold_total_ms += st.total_ms;
        }
    }
    if cold_count > 0 {
        cold_total_ms / cold_count as f64
    } else {
        DEFAULT_COLD_BASELINE_MS
    }
}

fn top_counts(map: HashMap<String, u64>, limit: usize) -> Vec<(String, u64)> {
    let mut items: Vec<(String, u64)> = map.into_iter().collect();
    items.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    items.truncate(limit);
    items
}

fn format_duration_ms(ms: f64) -> String {
    if ms >= 60_000.0 {
        format!("{:.1}m", ms / 60_000.0)
    } else if ms >= 1000.0 {
        format!("{:.2}s", ms / 1000.0)
    } else {
        format!("{ms:.1}ms")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn unique_tmp_log(label: &str) -> PathBuf {
        let dir =
            std::env::temp_dir().join(format!("mean-telemetry-{label}-{}", std::process::id()));
        let _ = fs::remove_dir_all(&dir);
        dir.join("nested").join("telemetry.jsonl")
    }

    fn sample_event(
        path: &str,
        total_ms: f64,
        exit_code: i32,
        hints_count: usize,
        error_kinds: &[&str],
        fallback_reason: Option<&str>,
    ) -> TelemetryEvent {
        TelemetryEvent {
            ts_ms: 1_700_000_000_000,
            tool: "lean".to_string(),
            project: "/tmp/demo".to_string(),
            file: Some("Main.lean".to_string()),
            path: path.to_string(),
            total_ms,
            lean_ms: total_ms,
            enrich_ms: 1.5,
            exit_code,
            fallback_reason: fallback_reason.map(String::from),
            hints_count,
            error_kinds: error_kinds.iter().map(|s| (*s).to_string()).collect(),
            first_error: None,
            autofix_hit: false,
            dossier_hash: None,
        }
    }

    #[test]
    fn resolves_default_path_precedence() {
        assert_eq!(
            resolve_telemetry_path(
                Some(OsStr::new("/custom/log.jsonl")),
                Some(OsStr::new("/xdg")),
                Some(OsStr::new("/home/u")),
            ),
            PathBuf::from("/custom/log.jsonl")
        );
        assert_eq!(
            resolve_telemetry_path(None, Some(OsStr::new("/xdg")), Some(OsStr::new("/home/u"))),
            PathBuf::from("/xdg/mean/telemetry.jsonl")
        );
        assert_eq!(
            resolve_telemetry_path(None, None, Some(OsStr::new("/home/u"))),
            PathBuf::from("/home/u/.cache/mean/telemetry.jsonl")
        );
    }

    #[test]
    fn append_load_summary_format_and_reset_roundtrip() {
        let log = unique_tmp_log("roundtrip");

        // Missing file loads cleanly as empty summary.
        let empty = load_summary(Some(&log)).unwrap();
        assert_eq!(empty.total_calls, 0);
        assert!(format_summary(&empty).contains("No telemetry recorded yet"));

        // Append events: 2 cold calls (avg = 3000ms), 2 cache_hit, 1 warm_lsp.
        record_event_to(
            &log,
            &sample_event("cold_lean", 2500.0, 0, 0, &[], Some("daemon_offline")),
        );
        record_event_to(
            &log,
            &sample_event(
                "cold_lsp",
                3500.0,
                1,
                3,
                &["unknown_ident", "type_mismatch"],
                Some("cold_start"),
            ),
        );
        record_event_to(&log, &sample_event("cache_hit", 10.0, 0, 0, &[], None));
        record_event_to(&log, &sample_event("cache_hit", 30.0, 0, 0, &[], None));
        record_event_to(
            &log,
            &sample_event("warm_lsp", 200.0, 1, 2, &["unknown_ident"], None),
        );

        let summary = load_summary(Some(&log)).unwrap();
        assert_eq!(summary.total_calls, 5);
        assert_eq!(summary.ok_calls, 3);
        assert_eq!(summary.err_calls, 2);
        assert_eq!(summary.total_hints, 5);
        assert!((summary.total_ms - 6240.0).abs() < 1e-6);

        let cache = summary.by_path.get("cache_hit").unwrap();
        assert_eq!(cache.count, 2);
        assert!((cache.avg_ms - 20.0).abs() < 1e-6);
        assert!((cache.p50_ms - 20.0).abs() < 1e-6);

        // Cold avg is (2500 + 3500) / 2 = 3000ms.
        // Saved = (3000 - 10) + (3000 - 30) + (3000 - 200) = 2990 + 2970 + 2800 = 8760ms.
        assert!((summary.estimated_saved_ms - 8760.0).abs() < 1e-6);
        assert_eq!(
            summary.top_errors,
            vec![
                ("unknown_ident".to_string(), 2),
                ("type_mismatch".to_string(), 1),
            ]
        );
        assert_eq!(
            summary.top_fallbacks,
            vec![
                ("cold_start".to_string(), 1),
                ("daemon_offline".to_string(), 1),
            ]
        );

        let report = format_summary(&summary);
        assert!(report.contains("MEAN Telemetry"));
        assert!(report.contains("5 total (3 ok, 2 err)"));
        assert!(report.contains("cache_hit"));
        assert!(report.contains("unknown_ident: 2"));
        assert!(report.contains("daemon_offline: 1"));

        reset_telemetry(Some(&log)).unwrap();
        assert!(!log.exists());
        // Reset on already-missing file is idempotent.
        reset_telemetry(Some(&log)).unwrap();

        if let Some(root) = log.parent().and_then(Path::parent) {
            let _ = fs::remove_dir_all(root);
        }
    }

    #[test]
    fn fallback_baseline_used_when_no_cold_calls_recorded() {
        let log = unique_tmp_log("fallback_baseline");
        record_event_to(&log, &sample_event("cache_hit", 50.0, 0, 0, &[], None));

        let summary = load_summary(Some(&log)).unwrap();
        // Default 4000ms baseline - 50ms = 3950ms saved.
        assert!((summary.estimated_saved_ms - 3950.0).abs() < 1e-6);

        if let Some(root) = log.parent().and_then(Path::parent) {
            let _ = fs::remove_dir_all(root);
        }
    }

    #[test]
    fn tracks_autofix_hits_and_unclassified_first_errors() {
        let log = unique_tmp_log("autofix_unclassified");

        let mut ev1 = sample_event("warm_lsp", 250.0, 1, 2, &["tactic_failed"], None);
        ev1.autofix_hit = true;
        ev1.first_error = Some("linarith failed".to_string());
        record_event_to(&log, &ev1);

        let mut ev2 = sample_event("warm_lsp", 300.0, 1, 0, &[], None);
        ev2.first_error = Some("mystery elaborator error".to_string());
        record_event_to(&log, &ev2);
        record_event_to(&log, &ev2);

        let summary = load_summary(Some(&log)).unwrap();
        assert_eq!(summary.autofix_hits, 1);
        assert_eq!(
            summary.top_unclassified_errors,
            vec![("mystery elaborator error".to_string(), 2)]
        );
        let report = format_summary(&summary);
        assert!(report.contains("1 autofixes"));
        assert!(report.contains("Top unclassified errors:"));
        assert!(report.contains("(2x) mystery elaborator error"));

        if let Some(root) = log.parent().and_then(Path::parent) {
            let _ = fs::remove_dir_all(root);
        }
    }

    #[test]
    fn dossier_hash_dedupe_tracks_emitted_hashes() {
        let log = unique_tmp_log("dossier_dedupe");
        assert!(!has_seen_dossier_hash(Some(&log), "deadbeef01234567"));

        let mut ev = sample_event("warm_lsp", 180.0, 0, 8, &[], None);
        ev.dossier_hash = Some("deadbeef01234567,cafebabe89abcdef".to_string());
        record_event_to(&log, &ev);

        // Append >70 KiB of UTF-8 events after it to ensure no tail truncation or UTF-8 break.
        let mut pad = sample_event("warm_lsp", 50.0, 0, 0, &[], None);
        pad.first_error = Some("∀ n : ℕ, x ∈ ℝ → ⊢ True".repeat(12));
        for _ in 0..250 {
            record_event_to(&log, &pad);
        }

        assert!(has_seen_dossier_hash(Some(&log), "deadbeef01234567"));
        assert!(has_seen_dossier_hash(Some(&log), "cafebabe89abcdef"));
        assert!(!has_seen_dossier_hash(Some(&log), "0000000000000000"));

        if let Some(root) = log.parent().and_then(Path::parent) {
            let _ = fs::remove_dir_all(root);
        }
    }
}
