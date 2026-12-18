//! Transparent drop-in `lean` and `lake` shim.
//!
//! When invoked as `lean` or `lake` (via symlink on `PATH`), single-file checks
//! and `--stdin` probes are routed through the warm Lean 4 LSP worker pool with
//! diagnostic enrichment and JSONL telemetry. All other invocations (`lake build`,
//! `lean --make`, `lean --version`, etc.) pass directly through to the real
//! toolchain binary.

mod args;
mod commands;
#[cfg(test)]
mod tests;
mod warmer;

pub(crate) use args::{
    extract_single_lean_file, is_lake_env_single_lean, is_lake_env_stdin_lean, is_lean_stdin_check,
};
pub(crate) use commands::{
    install_shims, print_shim_status, run_check_cmd, run_fix_or_fill_cmd, run_pool_serve_cmd,
    run_stats_cmd, stop_shims, uninstall_shims,
};

use anyhow::{Context, Result};
use args::{
    DEFAULT_POOL_TIMEOUT_SECS, build_lake_env_lean_args, has_lakefile, is_autofix_write_mode,
    is_noisy_lean_passthrough, is_shim_bypass_set, now_unix_ms, passthrough_exec, run_capturing,
    run_capturing_with_stdin, write_hint_block,
};
use mean_engine::enrich::{
    EnrichmentResult, enrich_lean_output, enrich_lean_output_with_goal, extract_first_error,
};
use mean_engine::lean_pool::{
    LeanCheckResult, check_content_via_pool, check_file_via_pool_with_options,
};
use mean_engine::proof_ops::probe_false_have_subgoals;
use mean_engine::search::{
    brief_for_source_with_key, compute_sorry_dossier_hashes, format_shim_dossier, radar_for_source,
    search_index_cache_path,
};
use mean_engine::telemetry::{
    TelemetryEvent, has_recent_file_check, has_seen_dossier_hash, recent_consecutive_file_failures,
    record_event,
};
use mean_engine::{find_project_root, find_real_binary};
use std::ffi::OsStr;
use std::fmt::Write as _;
use std::fs;
use std::io::{self, Read, Write};
use std::path::{Path, PathBuf};
use std::time::Instant;
use warmer::spawn_background_index_warmer;

pub(crate) fn maybe_dispatch_shim() -> Option<Result<i32>> {
    let args: Vec<String> = std::env::args().collect();
    let argv0 = args.first()?;
    let basename = Path::new(argv0).file_name().and_then(OsStr::to_str)?;
    match basename {
        "lean" => Some(run_lean_shim(&args[1..])),
        "lake" => Some(run_lake_shim(&args[1..])),
        _ => None,
    }
}

pub(crate) fn run_single_file_check(
    tool: &str,
    file_arg: &str,
    lean_args: &[String],
    real_lean: &Path,
    fallback_lake: Option<&Path>,
) -> Result<i32> {
    let write_mode = is_autofix_write_mode();
    run_single_file_check_with_options(
        tool,
        file_arg,
        lean_args,
        real_lean,
        fallback_lake,
        write_mode,
        write_mode,
    )
}

pub(crate) fn run_single_file_check_with_options(
    tool: &str,
    file_arg: &str,
    lean_args: &[String],
    real_lean: &Path,
    fallback_lake: Option<&Path>,
    auto_heal: bool,
    fill_sorries: bool,
) -> Result<i32> {
    let t_total = Instant::now();

    let Ok(abs_file) = fs::canonicalize(file_arg) else {
        return match fallback_lake {
            Some(real_lake) => {
                let full_args = build_lake_env_lean_args(real_lean, lean_args);
                passthrough_exec(real_lake, &full_args)
            }
            None => passthrough_exec(real_lean, lean_args),
        };
    };

    let file_root = find_project_root(&abs_file);
    let project_root = if has_lakefile(&file_root) {
        file_root
    } else if let Ok(cwd) = std::env::current_dir() {
        let cwd_root = find_project_root(&cwd);
        if has_lakefile(&cwd_root) {
            cwd_root
        } else {
            file_root
        }
    } else {
        file_root
    };

    if has_lakefile(&project_root) && !search_index_cache_path(&project_root).is_file() {
        spawn_background_index_warmer(&project_root);
    }

    let pool_attempt: std::result::Result<LeanCheckResult, String> = if has_lakefile(&project_root)
    {
        let lake_res = match fallback_lake {
            Some(l) => Ok(l.to_path_buf()),
            None => find_real_binary("lake"),
        };
        match lake_res {
            Ok(real_lake) => check_file_via_pool_with_options(
                &project_root,
                &abs_file,
                file_arg,
                &real_lake,
                real_lean,
                DEFAULT_POOL_TIMEOUT_SECS,
                auto_heal,
                fill_sorries,
            )
            .map_err(|e| format!("{e:#}")),
            Err(e) => Err(format!("lake_not_found: {e}")),
        }
    } else {
        Err("no_lakefile".to_string())
    };

    let (
        exit_code,
        stdout,
        stderr,
        path,
        lean_ms,
        fallback_reason,
        error_goal,
        autofix_hints,
        applied_fixes,
    ) = match pool_attempt {
        Ok(res) => {
            let _ = io::stdout().write_all(res.stdout.as_bytes());
            let _ = io::stdout().flush();
            let _ = io::stderr().write_all(res.stderr.as_bytes());
            let _ = io::stderr().flush();

            let hints = if res.autofix_hints.is_empty() {
                res.autofix_hint.into_iter().collect()
            } else {
                res.autofix_hints
            };

            (
                res.exit_code,
                res.stdout,
                res.stderr,
                res.path,
                res.elapsed_ms,
                res.fallback_reason,
                res.error_goal,
                hints,
                res.applied_fixes,
            )
        }
        Err(reason) => {
            let t_cold = Instant::now();
            let (code, out, err) = match fallback_lake {
                Some(real_lake) => {
                    let full_args = build_lake_env_lean_args(real_lean, lean_args);
                    run_capturing(real_lake, &full_args)?
                }
                None => run_capturing(real_lean, lean_args)?,
            };
            let lean_ms = t_cold.elapsed().as_secs_f64() * 1000.0;
            (
                code,
                out,
                err,
                "cold_lean".to_string(),
                lean_ms,
                Some(reason),
                None,
                Vec::new(),
                Vec::new(),
            )
        }
    };

    let autofix_hit = !applied_fixes.is_empty() || !autofix_hints.is_empty();
    let mut extra_hints = 0usize;
    let mut dossier_ms = 0.0f64;
    let mut emitted_dossier_hash: Option<String> = None;
    let mut combined_block = String::new();
    let file_src_after = fs::read_to_string(&abs_file).ok();

    if path == "cold_lsp" && lean_ms >= 3000.0 {
        combined_block.push_str(
            "[mean] Warm Lean worker ready (subsequent checks run in ~0.5–1.5s without re-importing Mathlib).",
        );
    }

    if !applied_fixes.is_empty() {
        if !combined_block.is_empty() {
            combined_block.push('\n');
        }
        let status_note = if exit_code == 0 {
            "0 errors remaining — file verified!"
        } else {
            "remaining diagnostics above"
        };
        let _ = write!(
            combined_block,
            "[mean autofixed] Applied {} verified proof fix(es) to {file_arg} ({status_note}):",
            applied_fixes.len()
        );
        for fix in &applied_fixes {
            combined_block.push_str("\n  - ");
            combined_block.push_str(fix);
            extra_hints += 1;
        }
    }

    let enrichment: Option<EnrichmentResult> = if exit_code != 0 {
        for fix in &autofix_hints {
            if !combined_block.is_empty() {
                combined_block.push('\n');
            }
            combined_block.push_str("[mean autofix] ");
            combined_block.push_str(fix);
            extra_hints += 1;
        }
        if let Some(goal) = &error_goal
            && !stdout.contains('⊢')
            && !stderr.contains('⊢')
        {
            if !combined_block.is_empty() {
                combined_block.push('\n');
            }
            combined_block.push_str("[mean goal] Active goal at first error:\n");
            for line in goal.lines() {
                combined_block.push_str("  ");
                combined_block.push_str(line);
                combined_block.push('\n');
            }
            combined_block.truncate(combined_block.trim_end_matches('\n').len());
            extra_hints += 1;
        }

        let enr = enrich_lean_output_with_goal(
            &project_root,
            Some(&abs_file),
            &stdout,
            &stderr,
            exit_code,
            error_goal.as_deref(),
        );
        if !enr.hint_block.is_empty() {
            if !combined_block.is_empty() {
                combined_block.push('\n');
            }
            combined_block.push_str(&enr.hint_block);
        }
        if enr.index_cache_missing {
            spawn_background_index_warmer(&project_root);
        }

        // Strategy-alert thrash detector: after 4+ consecutive failed checks on the same file,
        // surface sparse-carrier warnings and top symbol-index bridge theorems directly inline.
        let abs_str = abs_file.to_string_lossy();
        let prior_failures = recent_consecutive_file_failures(None, &abs_str);
        if prior_failures >= 3 {
            let streak = prior_failures + 1;
            if !combined_block.is_empty() {
                combined_block.push('\n');
            }
            let _ = write!(
                combined_block,
                "[mean strategy-alert] {streak} consecutive failed checks on {file_arg}. Consider stepping back to check if a simpler proof route or helper lemma avoids this wall."
            );
            let idx_path = search_index_cache_path(&project_root);
            if idx_path.is_file()
                && let Ok(src) = fs::read_to_string(&abs_file)
                && let Ok(rep) = radar_for_source(&src, file_arg, &idx_path, 3, Instant::now())
            {
                append_compact_radar(&mut combined_block, &rep, 1, 3);
            }
            extra_hints += 1;
        }
        Some(enr)
    } else {
        // Transparent zero-friction interception on `exit_code == 0` when open `sorry`s remain:
        // 1. Kernel-checked negation refutation (`¬ P`) on open `have ... := by sorry` subgoals.
        // 2. Clean upstream local lemmas on multi-file projects (first check).
        let has_sorry_warn = stdout.contains("declaration uses 'sorry'")
            || stderr.contains("declaration uses 'sorry'")
            || stdout.contains("declaration uses `sorry`")
            || stderr.contains("declaration uses `sorry`");
        if has_sorry_warn
            && has_lakefile(&project_root)
            && let Some(src) = file_src_after.as_deref()
        {
            if let Ok(real_lake) = fallback_lake
                .map(Path::to_path_buf)
                .ok_or(())
                .or_else(|()| find_real_binary("lake"))
            {
                let falsified =
                    probe_false_have_subgoals(&project_root, src, &real_lake, real_lean, 3, 8);
                for (line_1, label, prop_ty) in falsified {
                    if !combined_block.is_empty() {
                        combined_block.push('\n');
                    }
                    let _ = write!(
                        combined_block,
                        "[mean false-subgoal] line {line_1} (`{label}`): kernel PROVED ¬({prop_ty}) — this `have` statement is FALSE!"
                    );
                    extra_hints += 1;
                }
            }

            let abs_str = abs_file.to_string_lossy();
            let is_first_check = !has_recent_file_check(None, &abs_str);

            // On first check of a file with open `sorry`s in a multi-file project, surface
            // clean visible upstream project lemmas for custom local symbols in open `sorry` targets.
            if is_first_check
                && mean_engine::search::LocalHypergraph::may_have_local_context(&abs_file)
            {
                let hg = mean_engine::search::LocalHypergraph::build(&project_root);
                if hg.module_files.len() > 1 {
                    let mut prioritized_src = String::new();
                    let src_lines: Vec<&str> = src.lines().collect();
                    for (idx, line) in src_lines.iter().enumerate() {
                        if line.contains("sorry") {
                            let start = idx.saturating_sub(18);
                            for l in &src_lines[start..=idx] {
                                prioritized_src.push_str(l);
                                prioritized_src.push('\n');
                            }
                        }
                    }
                    for (tok, uses) in hg.find_visible_uses_for_text(
                        &project_root,
                        &abs_file,
                        u32::MAX,
                        &prioritized_src,
                        4,
                        3,
                    ) {
                        if !combined_block.is_empty() {
                            combined_block.push('\n');
                        }
                        let _ = write!(
                            combined_block,
                            "[mean local-uses] Clean upstream lemmas for `{tok}`:"
                        );
                        for u in uses {
                            let _ = write!(
                                combined_block,
                                "\n  - {} ({}:{}) : {}",
                                u.name, u.file, u.line, u.signature
                            );
                            extra_hints += 1;
                        }
                    }
                }
            }
        }
        None
    };

    // Zero-mention `sorry`-file API dossier: when `mean`'s shim sees a file with an open
    // top-level `sorry` target for the first time (deduped per file/theorem hash), auto-append
    // a compact deterministic `<100ms` MEANIDX4 Mathlib API dossier.
    if has_lakefile(&project_root)
        && let Some(src) = file_src_after.as_deref()
    {
        let unseen_hashes: Vec<String> = compute_sorry_dossier_hashes(&abs_file, src)
            .into_iter()
            .filter(|h| !has_seen_dossier_hash(None, h))
            .collect();
        if !unseen_hashes.is_empty() {
            let idx_path = search_index_cache_path(&project_root);
            if idx_path.is_file()
                && let Ok(rep) = brief_for_source_with_key(
                    src,
                    file_arg,
                    &abs_file,
                    &idx_path,
                    10,
                    Instant::now(),
                )
            {
                dossier_ms = rep.elapsed_ms;
                let dossier = format_shim_dossier(&rep, 10);
                if !dossier.is_empty() {
                    if !combined_block.is_empty() {
                        combined_block.push('\n');
                    }
                    combined_block.push_str(&dossier);
                    extra_hints += rep.apis.len().max(1);
                    emitted_dossier_hash = Some(unseen_hashes.join(","));
                }
            }
        }
    }

    if !combined_block.is_empty() {
        write_hint_block(&stderr, &combined_block);
    }

    let (enrich_ms, hints_count, error_kinds) = match enrichment {
        Some(enr) => (
            enr.elapsed_ms + dossier_ms,
            enr.hints_count + extra_hints,
            enr.error_kinds,
        ),
        None => (dossier_ms, extra_hints, Vec::new()),
    };
    let first_error = if exit_code != 0 {
        extract_first_error(&stdout, &stderr)
    } else {
        None
    };

    record_event(&TelemetryEvent {
        ts_ms: now_unix_ms(),
        tool: tool.to_string(),
        project: project_root.to_string_lossy().into_owned(),
        file: Some(abs_file.to_string_lossy().into_owned()),
        path,
        total_ms: t_total.elapsed().as_secs_f64() * 1000.0,
        lean_ms,
        enrich_ms,
        exit_code,
        fallback_reason,
        hints_count,
        error_kinds,
        first_error,
        autofix_hit,
        dossier_hash: emitted_dossier_hash,
    });

    Ok(exit_code)
}

fn append_compact_radar(
    out: &mut String,
    rep: &mean_engine::search::RadarReport,
    max_targets: usize,
    max_hits: usize,
) {
    let sparse: Vec<String> = rep
        .carriers
        .iter()
        .filter(|c| c.sparse)
        .take(3)
        .map(|c| format!("{} ({} thms)", c.carrier, c.theorem_count))
        .collect();
    if !sparse.is_empty() {
        let _ = write!(
            out,
            "\n  Sparse carriers (consider lifting to a denser type): {}",
            sparse.join(", ")
        );
    }
    // Prefer open `have` subgoals first when present, then open top-level theorems.
    let mut ordered: Vec<&mean_engine::search::TargetRadar> = rep
        .targets
        .iter()
        .filter(|t| t.kind == "have" && !t.bridges.is_empty())
        .collect();
    for t in &rep.targets {
        if t.kind != "have" && !t.bridges.is_empty() {
            ordered.push(t);
        }
    }
    for target in ordered.into_iter().take(max_targets) {
        let _ = write!(
            out,
            "\n  Bridge theorems for `{}` (line {}):",
            target.name, target.line
        );
        for hit in target.bridges.iter().take(max_hits) {
            let sig: String = hit.signature.chars().take(105).collect();
            let _ = write!(out, "\n    - {} : {sig}", hit.name);
        }
    }
}

fn run_stdin_check(
    tool: &str,
    lean_args: &[String],
    real_lean: &Path,
    fallback_lake: Option<&Path>,
) -> Result<i32> {
    let t_total = Instant::now();
    let mut content = String::new();
    io::stdin()
        .read_to_string(&mut content)
        .context("failed to read Lean source from stdin")?;

    let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
    let project_root = find_project_root(&cwd);

    let pool_attempt: std::result::Result<LeanCheckResult, String> = if has_lakefile(&project_root)
    {
        let lake_res = match fallback_lake {
            Some(l) => Ok(l.to_path_buf()),
            None => find_real_binary("lake"),
        };
        match lake_res {
            Ok(real_lake) => check_content_via_pool(
                &project_root,
                &content,
                "<stdin>",
                &real_lake,
                real_lean,
                DEFAULT_POOL_TIMEOUT_SECS,
            )
            .map_err(|e| format!("{e:#}")),
            Err(e) => Err(format!("lake_not_found: {e}")),
        }
    } else {
        Err("no_lakefile".to_string())
    };

    let (exit_code, stdout, stderr, path, lean_ms, fallback_reason, error_goal) = match pool_attempt
    {
        Ok(res) => {
            let _ = io::stdout().write_all(res.stdout.as_bytes());
            let _ = io::stdout().flush();
            let _ = io::stderr().write_all(res.stderr.as_bytes());
            let _ = io::stderr().flush();
            (
                res.exit_code,
                res.stdout,
                res.stderr,
                res.path,
                res.elapsed_ms,
                res.fallback_reason,
                res.error_goal,
            )
        }
        Err(reason) => {
            let t_cold = Instant::now();
            let (code, out, err) = match fallback_lake {
                Some(real_lake) => {
                    let full_args = build_lake_env_lean_args(real_lean, lean_args);
                    run_capturing_with_stdin(real_lake, &full_args, &content)?
                }
                None => run_capturing_with_stdin(real_lean, lean_args, &content)?,
            };
            let lean_ms = t_cold.elapsed().as_secs_f64() * 1000.0;
            (
                code,
                out,
                err,
                "cold_lean".to_string(),
                lean_ms,
                Some(reason),
                None,
            )
        }
    };

    let mut extra_hints = 0usize;
    let mut combined_block = String::new();
    let enrichment: Option<EnrichmentResult> = if exit_code != 0 {
        if let Some(goal) = &error_goal
            && !stdout.contains('⊢')
            && !stderr.contains('⊢')
        {
            combined_block.push_str("[mean goal] Active goal at first error:\n");
            for line in goal.lines() {
                combined_block.push_str("  ");
                combined_block.push_str(line);
                combined_block.push('\n');
            }
            combined_block.truncate(combined_block.trim_end_matches('\n').len());
            extra_hints += 1;
        }
        let enr = enrich_lean_output_with_goal(
            &project_root,
            None,
            &stdout,
            &stderr,
            exit_code,
            error_goal.as_deref(),
        );
        if !enr.hint_block.is_empty() {
            if !combined_block.is_empty() {
                combined_block.push('\n');
            }
            combined_block.push_str(&enr.hint_block);
        }
        Some(enr)
    } else {
        // If an agent probes an `example ... := by sorry` on `--stdin`, surface top matching
        // Mathlib theorems automatically (turning a standard Lean probe into type-directed search).
        let has_sorry_warn = stdout.contains("declaration uses 'sorry'")
            || stderr.contains("declaration uses 'sorry'")
            || stdout.contains("declaration uses `sorry`")
            || stderr.contains("declaration uses `sorry`");
        if has_sorry_warn {
            let idx_path = search_index_cache_path(&project_root);
            if idx_path.is_file()
                && let Ok(rep) = radar_for_source(&content, "<stdin>", &idx_path, 4, Instant::now())
                && rep.targets.iter().any(|t| !t.bridges.is_empty())
            {
                let _ = write!(
                    combined_block,
                    "[mean radar] Type-matched Mathlib theorems for your probe:"
                );
                append_compact_radar(&mut combined_block, &rep, 1, 4);
                extra_hints += 1;
            }
        }
        None
    };

    if !combined_block.is_empty() {
        write_hint_block(&stderr, &combined_block);
    }

    let (enrich_ms, hints_count, error_kinds) = match enrichment {
        Some(enr) => (
            enr.elapsed_ms,
            enr.hints_count + extra_hints,
            enr.error_kinds,
        ),
        None => (0.0, extra_hints, Vec::new()),
    };
    let first_error = if exit_code != 0 {
        extract_first_error(&stdout, &stderr)
    } else {
        None
    };

    record_event(&TelemetryEvent {
        ts_ms: now_unix_ms(),
        tool: format!("{tool} --stdin"),
        project: project_root.to_string_lossy().into_owned(),
        file: Some("<stdin>".to_string()),
        path,
        total_ms: t_total.elapsed().as_secs_f64() * 1000.0,
        lean_ms,
        enrich_ms,
        exit_code,
        fallback_reason,
        hints_count,
        error_kinds,
        first_error,
        autofix_hit: false,
        dossier_hash: None,
    });

    Ok(exit_code)
}

fn run_lean_shim(args: &[String]) -> Result<i32> {
    let real_lean = find_real_binary("lean")?;
    if is_shim_bypass_set() {
        return passthrough_exec(&real_lean, args);
    }

    if let Some(file_arg) = extract_single_lean_file(args) {
        return run_single_file_check("lean", file_arg, args, &real_lean, None);
    }
    if is_lean_stdin_check(args) {
        return run_stdin_check("lean", args, &real_lean, None);
    }

    let t0 = Instant::now();
    let exit_code = passthrough_exec(&real_lean, args)?;
    if !is_noisy_lean_passthrough(args) {
        let elapsed_ms = t0.elapsed().as_secs_f64() * 1000.0;
        let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
        let project = find_project_root(&cwd);
        record_event(&TelemetryEvent {
            ts_ms: now_unix_ms(),
            tool: "lean".to_string(),
            project: project.to_string_lossy().into_owned(),
            file: None,
            path: "passthrough".to_string(),
            total_ms: elapsed_ms,
            lean_ms: elapsed_ms,
            enrich_ms: 0.0,
            exit_code,
            fallback_reason: None,
            hints_count: 0,
            error_kinds: Vec::new(),
            first_error: None,
            autofix_hit: false,
            dossier_hash: None,
        });
    }
    Ok(exit_code)
}

fn run_lake_shim(args: &[String]) -> Result<i32> {
    let real_lake = find_real_binary("lake")?;
    if is_shim_bypass_set() {
        return passthrough_exec(&real_lake, args);
    }

    // Case A: `lake env lean <single_file.lean>` or `lake env lean --stdin`
    if let Some(file_arg) = is_lake_env_single_lean(args)
        && let Ok(real_lean) = find_real_binary("lean")
    {
        return run_single_file_check(
            "lake env lean",
            file_arg,
            &args[2..],
            &real_lean,
            Some(&real_lake),
        );
    }
    if is_lake_env_stdin_lean(args)
        && let Ok(real_lean) = find_real_binary("lean")
    {
        return run_stdin_check("lake env lean", &args[2..], &real_lean, Some(&real_lake));
    }

    // Case B: `lake build ...`
    if args.first().map(String::as_str) == Some("build") {
        let t_total = Instant::now();
        let (exit_code, stdout, stderr) = run_capturing(&real_lake, args)?;
        let lean_ms = t_total.elapsed().as_secs_f64() * 1000.0;

        let cwd = std::env::current_dir().unwrap_or_else(|_| PathBuf::from("."));
        let cwd_root = find_project_root(&cwd);

        let enrichment: Option<EnrichmentResult> = if exit_code != 0 {
            let enr = enrich_lean_output(&cwd_root, None, &stdout, &stderr, exit_code);
            if !enr.hint_block.is_empty() {
                write_hint_block(&stderr, &enr.hint_block);
            }
            if enr.index_cache_missing {
                spawn_background_index_warmer(&cwd_root);
            }
            Some(enr)
        } else {
            None
        };

        let (enrich_ms, hints_count, error_kinds) = match enrichment {
            Some(enr) => (enr.elapsed_ms, enr.hints_count, enr.error_kinds),
            None => (0.0, 0, Vec::new()),
        };

        let first_error = if exit_code != 0 {
            extract_first_error(&stdout, &stderr)
        } else {
            None
        };

        record_event(&TelemetryEvent {
            ts_ms: now_unix_ms(),
            tool: "lake build".to_string(),
            project: cwd_root.to_string_lossy().into_owned(),
            file: None,
            path: "cold_lake_build".to_string(),
            total_ms: t_total.elapsed().as_secs_f64() * 1000.0,
            lean_ms,
            enrich_ms,
            exit_code,
            fallback_reason: None,
            hints_count,
            error_kinds,
            first_error,
            autofix_hit: false,
            dossier_hash: None,
        });

        return Ok(exit_code);
    }

    // Case C: Everything else (`lake serve`, `lake update`, `lake exe`, `lake --version`, etc.)
    passthrough_exec(&real_lake, args)
}
