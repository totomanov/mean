//! Blueprint-first proving (`mean skeleton`) and parallel multi-plan triage (`mean race`).
//!
//! Validates a short `have ... := by sorry` proof skeleton against the warm Lean 4 LSP pool:
//! 1. Verifies blueprint type-wiring (0 errors).
//! 2. Auto-closes trivial `sorry` steps in parallel (`grind`/`omega`/`linarith`/`ring`/`aesop`/etc.).
//! 3. Probes remaining open `have` statements with kernel-checked negation refutation
//!    (`¬ P` via `decide | norm_num | omega | linarith | nlinarith`) to catch false subgoals
//!    before spending turns proving them.
//! 4. Attaches symbol-index bridge-theorem radar to every surviving mathematical crux.

use super::repair::find_sorry_lines;
use crate::lean_pool::{check_content_via_pool, check_file_via_pool_with_options};
use crate::search::{RadarReport, SearchHit, ensure_search_index, radar_for_source};
use anyhow::{Context, Result, bail};
use serde::{Deserialize, Serialize};
use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};
use std::time::Instant;

const MAX_REFUTE_PROBES: usize = 6;

static TEMP_SEQ: AtomicU64 = AtomicU64::new(1);

struct TempFileGuard(PathBuf);

impl Drop for TempFileGuard {
    fn drop(&mut self) {
        let _ = fs::remove_file(&self.0);
    }
}

/// Triage status of a single `sorry` site inside a proof skeleton.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum SubgoalStatus {
    /// Remaining mathematical crux (compiles, not trivially auto-closed, not falsified).
    OpenCrux,
    /// Kernel-proved false (`¬ P` verified by Lean's kernel!).
    Falsified,
}

/// Per-subgoal triage entry for remaining open `sorry` sites.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SkeletonSubgoal {
    pub line: u32,
    pub label: String,
    pub status: SubgoalStatus,
    pub note: Option<String>,
    pub bridge_score: f64,
    pub bridges: Vec<SearchHit>,
}

/// Complete blueprint analysis for a single `.lean` proof skeleton.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SkeletonReport {
    pub file: String,
    pub compiles: bool,
    pub error_count: usize,
    pub first_error: Option<String>,
    pub initial_sorries: usize,
    pub auto_closed: Vec<String>,
    pub remaining_sorries: usize,
    pub falsified_count: usize,
    pub avg_bridge_score: f64,
    pub line_count: usize,
    pub score: f64,
    pub elapsed_ms: f64,
    pub applied_to_disk: bool,
    pub subgoals: Vec<SkeletonSubgoal>,
    pub sparse_carriers: Vec<String>,
}

/// Ranked comparison across multiple candidate proof skeletons (`mean race`).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct RaceReport {
    pub elapsed_ms: f64,
    pub winner: Option<String>,
    pub plans: Vec<SkeletonReport>,
}

/// Extracted `have <name> : <type> := by` statement immediately preceding a `sorry` line.
#[derive(Clone, Debug, PartialEq, Eq)]
struct HaveHeader {
    label: String,
    prop_type: Option<String>,
    indent: String,
}

/// Fast kernel-checked negation refutation over open `have <name> : <P> := by sorry` subgoals
/// inside `source`. Returns `(line_1_based, label, prop_type)` for every subgoal where Lean's
/// kernel proved `¬(<P>)` — zero false positives.
#[must_use]
pub fn probe_false_have_subgoals(
    project_root: &Path,
    source: &str,
    real_lake: &Path,
    real_lean: &Path,
    max_probes: usize,
    timeout_secs: u64,
) -> Vec<(u32, String, String)> {
    let sorry_lines = find_sorry_lines(source);
    let mut falsified = Vec::new();
    let mut probed = 0usize;

    for sorry_idx_0 in sorry_lines {
        if probed >= max_probes {
            break;
        }
        let hdr = extract_enclosing_have_header(source, sorry_idx_0);
        let Some(prop_ty) = hdr.prop_type.as_deref() else {
            continue;
        };
        if !looks_refutable_prop(prop_ty) {
            continue;
        }
        let Some(probe_src) =
            build_negation_refute_probe(source, sorry_idx_0, &hdr.indent, prop_ty)
        else {
            continue;
        };
        probed += 1;
        if let Ok(probe_res) = check_content_via_pool(
            project_root,
            &probe_src,
            "<mean-refute>",
            real_lake,
            real_lean,
            timeout_secs.min(10),
        ) && probe_res.exit_code == 0
        {
            let line_1 = u32::try_from(sorry_idx_0 + 1).unwrap_or(u32::MAX);
            falsified.push((line_1, hdr.label, prop_ty.to_string()));
        }
    }

    falsified
}

/// Analyze a proof skeleton file through the warm Lean 4 LSP pool + bridge-theorem radar.
#[allow(clippy::too_many_arguments)]
pub fn analyze_skeleton(
    project_root: &Path,
    file: &Path,
    real_lake: &Path,
    real_lean: &Path,
    apply_fills: bool,
    radar_limit: usize,
    timeout_secs: u64,
) -> Result<SkeletonReport> {
    let t0 = Instant::now();
    let display_path = file.to_string_lossy().into_owned();
    let orig_text =
        fs::read_to_string(file).with_context(|| format!("failed to read {}", file.display()))?;
    let initial_sorries = find_sorry_lines(&orig_text).len();

    // When `apply_fills` is false, run `fill_sorries` against a disposable temp copy so
    // read-only triage and `mean race` never mutate candidate files on disk.
    let (_guard, target_path) = if apply_fills {
        (None, file.to_path_buf())
    } else {
        let seq = TEMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let stem = file
            .file_stem()
            .and_then(|s| s.to_str())
            .unwrap_or("skeleton");
        let tmp = std::env::temp_dir().join(format!(
            "mean-skel-{}-{seq}-{stem}.lean",
            std::process::id()
        ));
        fs::write(&tmp, &orig_text)
            .with_context(|| format!("failed to create skeleton probe {}", tmp.display()))?;
        (Some(TempFileGuard(tmp.clone())), tmp)
    };

    let check_res = check_file_via_pool_with_options(
        project_root,
        &target_path,
        &display_path,
        real_lake,
        real_lean,
        timeout_secs,
        true,
        initial_sorries > 0,
    )?;

    let post_text = fs::read_to_string(&target_path).unwrap_or(orig_text);
    let remaining_lines = find_sorry_lines(&post_text);
    let compiles = check_res.exit_code == 0;
    let error_count = count_error_lines(&check_res.stdout, &check_res.stderr);
    let first_error = crate::enrich::extract_first_error(&check_res.stdout, &check_res.stderr);

    // Build radar once on the post-fill text (reusing cached symbol index).
    let radar_opt: Option<RadarReport> = ensure_search_index(project_root)
        .ok()
        .and_then(|idx| radar_for_source(&post_text, &display_path, &idx, radar_limit, t0).ok());

    let sparse_carriers: Vec<String> = radar_opt
        .as_ref()
        .map(|r| {
            r.carriers
                .iter()
                .filter(|c| c.sparse)
                .map(|c| format!("{} ({})", c.carrier, c.theorem_count))
                .collect()
        })
        .unwrap_or_default();

    // Triage each remaining open `sorry` line: check kernel negation refutation + attach radar.
    let mut subgoals: Vec<SkeletonSubgoal> = Vec::with_capacity(remaining_lines.len());
    let mut falsified_count = 0usize;

    for (probe_idx, &sorry_idx_0) in remaining_lines.iter().enumerate() {
        let line_1 = u32::try_from(sorry_idx_0 + 1).unwrap_or(u32::MAX);
        let hdr = extract_enclosing_have_header(&post_text, sorry_idx_0);

        let mut status = SubgoalStatus::OpenCrux;
        let mut note: Option<String> = None;

        if compiles
            && probe_idx < MAX_REFUTE_PROBES
            && let Some(prop_ty) = hdr.prop_type.as_deref()
            && looks_refutable_prop(prop_ty)
            && let Some(probe_src) =
                build_negation_refute_probe(&post_text, sorry_idx_0, &hdr.indent, prop_ty)
            && let Ok(probe_res) = check_content_via_pool(
                project_root,
                &probe_src,
                "<mean-refute>",
                real_lake,
                real_lean,
                timeout_secs.min(15),
            )
            && probe_res.exit_code == 0
        {
            status = SubgoalStatus::Falsified;
            falsified_count += 1;
            note = Some(format!(
                "kernel PROVED ¬({prop_ty}) — this subgoal is FALSE!"
            ));
        }

        let (bridge_score, bridges) = match_radar_for_line(radar_opt.as_ref(), line_1, &hdr.label);
        subgoals.push(SkeletonSubgoal {
            line: line_1,
            label: hdr.label,
            status,
            note,
            bridge_score,
            bridges,
        });
    }

    let avg_bridge_score = if subgoals.is_empty() {
        radar_opt
            .as_ref()
            .and_then(|r| {
                if r.targets.is_empty() {
                    None
                } else {
                    Some(
                        r.targets.iter().map(|t| t.bridge_strength).sum::<f64>()
                            / (r.targets.len() as f64),
                    )
                }
            })
            .unwrap_or(0.0)
    } else {
        subgoals.iter().map(|s| s.bridge_score).sum::<f64>() / (subgoals.len() as f64)
    };

    let line_count = post_text.lines().count();
    let score = compute_plan_score(
        compiles,
        error_count,
        initial_sorries,
        check_res.applied_fixes.len(),
        remaining_lines.len(),
        falsified_count,
        avg_bridge_score,
        line_count,
    );

    Ok(SkeletonReport {
        file: display_path,
        compiles,
        error_count,
        first_error,
        initial_sorries,
        auto_closed: check_res.applied_fixes,
        remaining_sorries: remaining_lines.len(),
        falsified_count,
        avg_bridge_score,
        line_count,
        score,
        elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
        applied_to_disk: apply_fills,
        subgoals,
        sparse_carriers,
    })
}

/// Score and rank 2+ candidate proof skeletons in parallel across the warm Lean 4 LSP pool.
pub fn race_plans(
    project_root: &Path,
    files: &[PathBuf],
    real_lake: &Path,
    real_lean: &Path,
    radar_limit: usize,
    timeout_secs: u64,
) -> Result<RaceReport> {
    if files.is_empty() {
        bail!("mean race requires at least one candidate .lean file");
    }
    let t0 = Instant::now();

    // Ensure the symbol index cache is built once before fanning out threads.
    let _ = ensure_search_index(project_root);

    let mut reports: Vec<SkeletonReport> = std::thread::scope(|s| {
        let handles: Vec<_> = files
            .iter()
            .map(|f| {
                s.spawn(move || {
                    analyze_skeleton(
                        project_root,
                        f,
                        real_lake,
                        real_lean,
                        false,
                        radar_limit,
                        timeout_secs,
                    )
                })
            })
            .collect();

        let mut out = Vec::with_capacity(handles.len());
        for h in handles {
            if let Ok(Ok(rep)) = h.join() {
                out.push(rep);
            }
        }
        out
    });

    if reports.is_empty() {
        bail!("all candidate plans failed to analyze");
    }

    reports.sort_by(|a, b| {
        (a.falsified_count > 0)
            .cmp(&(b.falsified_count > 0))
            .then_with(|| (!a.compiles).cmp(&(!b.compiles)))
            .then_with(|| b.score.total_cmp(&a.score))
            .then_with(|| a.remaining_sorries.cmp(&b.remaining_sorries))
            .then_with(|| a.line_count.cmp(&b.line_count))
    });

    let winner = reports
        .first()
        .filter(|r| r.compiles && r.falsified_count == 0)
        .map(|r| r.file.clone());

    Ok(RaceReport {
        elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
        winner,
        plans: reports,
    })
}

#[allow(clippy::too_many_arguments)]
fn compute_plan_score(
    compiles: bool,
    error_count: usize,
    initial_sorries: usize,
    auto_closed: usize,
    remaining_sorries: usize,
    falsified_count: usize,
    avg_bridge_score: f64,
    line_count: usize,
) -> f64 {
    if falsified_count > 0 {
        return -100.0 * (falsified_count as f64);
    }
    if !compiles {
        return -20.0 * (error_count.max(1) as f64);
    }
    let close_ratio = if initial_sorries == 0 {
        1.0
    } else {
        (auto_closed as f64) / (initial_sorries as f64)
    };
    let mut score = 40.0 + 30.0 * close_ratio + (avg_bridge_score / 4.0).min(25.0);
    if remaining_sorries == 0 {
        score += 20.0;
    } else {
        score -= (remaining_sorries as f64 * 2.5).min(20.0);
    }
    score -= ((line_count as f64) / 60.0).min(10.0);
    (score * 10.0).round() / 10.0
}

fn match_radar_for_line(
    radar: Option<&RadarReport>,
    line_1: u32,
    label: &str,
) -> (f64, Vec<SearchHit>) {
    let Some(r) = radar else {
        return (0.0, Vec::new());
    };
    if let Some(t) = r.targets.iter().find(|t| t.name == label) {
        return (t.bridge_strength, t.bridges.clone());
    }
    if let Some(t) = r
        .targets
        .iter()
        .filter(|t| t.line <= line_1)
        .max_by_key(|t| t.line)
    {
        return (t.bridge_strength, t.bridges.clone());
    }
    (0.0, Vec::new())
}

fn count_error_lines(stdout: &str, stderr: &str) -> usize {
    stdout
        .lines()
        .chain(stderr.lines())
        .filter(|l| l.contains(": error:") || l.trim_start().starts_with("error:"))
        .count()
}

/// Extract the enclosing `have <name> : <type> := by` (or `theorem`/`lemma`) header
/// for a 0-based `sorry` line.
fn extract_enclosing_have_header(text: &str, sorry_line: usize) -> HaveHeader {
    let lines: Vec<&str> = text.lines().collect();
    let indent = lines
        .get(sorry_line)
        .map(|l| {
            let trimmed_len = l.trim_start().len();
            l[..l.len() - trimmed_len].to_string()
        })
        .unwrap_or_default();

    // Scan upward up to 6 lines for `have <name> : <type> :=` or `theorem`/`lemma`.
    let start = sorry_line.saturating_sub(6);
    for idx in (start..=sorry_line).rev() {
        let trimmed = lines[idx].trim();
        if let Some(rest) = trimmed.strip_prefix("have ") {
            let joined = lines[idx..=sorry_line]
                .iter()
                .map(|l| l.trim())
                .collect::<Vec<_>>()
                .join(" ");
            let after_have = joined.strip_prefix("have ").unwrap_or(rest);
            if let Some((lhs, _)) = after_have.split_once(":=")
                && let Some((name_raw, ty_raw)) = lhs.split_once(':')
            {
                let label = name_raw
                    .split_whitespace()
                    .next()
                    .unwrap_or("have")
                    .to_string();
                let prop = ty_raw.trim();
                let prop_type = if prop.is_empty() {
                    None
                } else {
                    Some(prop.to_string())
                };
                return HaveHeader {
                    label,
                    prop_type,
                    indent,
                };
            }
            let label = rest
                .split(|c: char| c.is_whitespace() || c == ':')
                .next()
                .unwrap_or("have")
                .to_string();
            return HaveHeader {
                label,
                prop_type: None,
                indent,
            };
        }
        let decl_rest = trimmed
            .strip_prefix("theorem ")
            .or_else(|| trimmed.strip_prefix("lemma "));
        if let Some(r) = decl_rest {
            let label = r
                .split(|c: char| c.is_whitespace() || matches!(c, '(' | '{' | '[' | ':'))
                .next()
                .unwrap_or("theorem")
                .to_string();
            return HaveHeader {
                label,
                prop_type: None,
                indent,
            };
        }
    }

    HaveHeader {
        label: format!("sorry@L{}", sorry_line + 1),
        prop_type: None,
        indent,
    }
}

/// Filter to propositions where Lean's arithmetic/decidable negation tactics have a realistic
/// chance of refuting false statements quickly without blowing timeouts on heavy analysis terms.
fn looks_refutable_prop(prop_ty: &str) -> bool {
    if prop_ty.len() > 220 {
        return false;
    }
    let has_rel = prop_ty.contains('=')
        || prop_ty.contains('≠')
        || prop_ty.contains('<')
        || prop_ty.contains('>')
        || prop_ty.contains('≤')
        || prop_ty.contains('≥')
        || prop_ty.contains('∣')
        || prop_ty.contains("Odd")
        || prop_ty.contains("Even");
    let has_heavy_analysis = prop_ty.contains('∫')
        || prop_ty.contains("Tendsto")
        || prop_ty.contains("ContDiff")
        || prop_ty.contains("ContinuousOn")
        || prop_ty.contains("MeasureTheory")
        || prop_ty.contains("fderiv");
    has_rel && !has_heavy_analysis
}

/// Build an in-memory probe replacing `sorry` at `sorry_line` with a kernel-checked negation proof.
fn build_negation_refute_probe(
    text: &str,
    sorry_line: usize,
    indent: &str,
    prop_ty: &str,
) -> Option<String> {
    let lines: Vec<&str> = text.split_inclusive('\n').collect();
    let target = lines.get(sorry_line)?;
    let trimmed = target.trim();
    if trimmed != "sorry" && !trimmed.ends_with(":= by sorry") && !trimmed.ends_with(":= sorry") {
        return None;
    }

    let mut out = String::with_capacity(text.len() + 160);
    for (idx, &line) in lines.iter().enumerate() {
        if idx == sorry_line {
            if trimmed == "sorry" {
                let _ = writeln!(
                    out,
                    "{indent}have _mean_refute : ¬ ({prop_ty}) := by first | decide | norm_num | omega | linarith | nlinarith"
                );
                let _ = writeln!(out, "{indent}sorry");
            } else if let Some(prefix) = line.strip_suffix("sorry\n") {
                let base_indent = line
                    .chars()
                    .take_while(|c| c.is_whitespace())
                    .collect::<String>();
                let _ = writeln!(out, "{prefix}");
                let _ = writeln!(
                    out,
                    "{base_indent}  have _mean_refute : ¬ ({prop_ty}) := by first | decide | norm_num | omega | linarith | nlinarith"
                );
                let _ = writeln!(out, "{base_indent}  sorry");
            } else {
                out.push_str(line);
            }
        } else {
            out.push_str(line);
        }
    }
    Some(out)
}

/// Format a [`SkeletonReport`] for terminal and agent output.
#[must_use]
pub fn format_skeleton_report(rep: &SkeletonReport) -> String {
    let mut out = String::new();
    let status = if rep.falsified_count > 0 {
        format!("FALSIFIED ({} false subgoal(s)!)", rep.falsified_count)
    } else if !rep.compiles {
        format!("BROKEN ({} error(s))", rep.error_count)
    } else if rep.remaining_sorries == 0 {
        "COMPLETE (0 sorries)".to_string()
    } else {
        format!("VALID BLUEPRINT ({} open crux(es))", rep.remaining_sorries)
    };

    let _ = writeln!(
        out,
        "[mean skeleton] {} — {status} | score={:.1} | auto-closed {}/{} | {:.0}ms",
        rep.file,
        rep.score,
        rep.auto_closed.len(),
        rep.initial_sorries,
        rep.elapsed_ms
    );

    if let Some(err) = &rep.first_error {
        let _ = writeln!(out, "  first error: {err}");
    }
    if !rep.sparse_carriers.is_empty() {
        let _ = writeln!(out, "  sparse carriers: {}", rep.sparse_carriers.join(", "));
    }
    if !rep.auto_closed.is_empty() {
        let applied_tag = if rep.applied_to_disk {
            "written to disk"
        } else {
            "pass --apply to write"
        };
        let _ = writeln!(out, "  auto-closed ({applied_tag}):");
        for fix in &rep.auto_closed {
            let _ = writeln!(out, "    + {fix}");
        }
    }
    for sg in &rep.subgoals {
        let tag = match sg.status {
            SubgoalStatus::Falsified => "FALSIFIED",
            SubgoalStatus::OpenCrux => "OPEN CRUX",
        };
        let _ = writeln!(
            out,
            "  [{tag}] {} (line {}, bridge_score={:.0})",
            sg.label, sg.line, sg.bridge_score
        );
        if let Some(n) = &sg.note {
            let _ = writeln!(out, "    ! {n}");
        }
        for hit in sg.bridges.iter().take(4) {
            let _ = writeln!(out, "    - {} : {}", hit.name, hit.signature);
        }
    }
    out
}

/// Format a [`RaceReport`] scoreboard ranking candidate proof plans.
#[must_use]
pub fn format_race_report(race: &RaceReport) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "[mean race] Evaluated {} candidate plan(s) in {:.0}ms:",
        race.plans.len(),
        race.elapsed_ms
    );
    for (rank, p) in race.plans.iter().enumerate() {
        let verdict = if p.falsified_count > 0 {
            format!("REJECT (falsified={})", p.falsified_count)
        } else if !p.compiles {
            format!("BROKEN (errors={})", p.error_count)
        } else {
            format!(
                "OK (closed {}/{}, open={}, bridge={:.0})",
                p.auto_closed.len(),
                p.initial_sorries,
                p.remaining_sorries,
                p.avg_bridge_score
            )
        };
        let _ = writeln!(
            out,
            "  #{:<2} {:<32} score={:>6.1} | {} | {} lines",
            rank + 1,
            p.file,
            p.score,
            verdict,
            p.line_count
        );
        for sg in p
            .subgoals
            .iter()
            .filter(|s| s.status == SubgoalStatus::Falsified)
        {
            if let Some(n) = &sg.note {
                let _ = writeln!(out, "       ! line {} ({}): {n}", sg.line, sg.label);
            }
        }
    }
    match &race.winner {
        Some(w) => {
            let _ = writeln!(out, "\nRecommended winner: {w}");
        }
        None => {
            let _ = writeln!(
                out,
                "\nNo clean winning blueprint yet — fix errors or falsified subgoals above."
            );
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn extracts_enclosing_have_header_and_builds_refute_probe() {
        let src = "\
theorem demo (n : ℕ) : n = n := by
  have h_bad : n + 1 ≤ n := by
    sorry
  rfl
";
        let hdr = extract_enclosing_have_header(src, 2);
        assert_eq!(hdr.label, "h_bad");
        assert_eq!(hdr.prop_type.as_deref(), Some("n + 1 ≤ n"));
        assert!(looks_refutable_prop("n + 1 ≤ n"));

        let probe = build_negation_refute_probe(src, 2, &hdr.indent, "n + 1 ≤ n")
            .expect("probe should build");
        assert!(probe.contains("have _mean_refute : ¬ (n + 1 ≤ n)"));
    }

    #[test]
    fn plan_scoring_penalizes_falsified_and_broken_plans() {
        let good = compute_plan_score(true, 0, 4, 2, 2, 0, 60.0, 40);
        let sparse = compute_plan_score(true, 0, 4, 0, 4, 0, 10.0, 90);
        let broken = compute_plan_score(false, 2, 4, 0, 4, 0, 60.0, 40);
        let false_sub = compute_plan_score(true, 0, 4, 3, 1, 1, 80.0, 30);

        assert!(good > sparse);
        assert!(sparse > broken);
        assert!(broken > false_sub);
    }
}
