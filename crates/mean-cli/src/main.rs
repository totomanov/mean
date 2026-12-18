//! `mean` — Local Lean 4 accelerator CLI, drop-in `lean`/`lake` shim,
//! memory-mapped `.olean` symbol index, verified single-line proof repair,
//! and stdio MCP server.

mod shim;
mod verify;

use anyhow::Result;
use clap::{Parser, Subcommand};
use mean_engine::proof_ops::{
    analyze_skeleton, format_race_report, format_skeleton_report, race_plans,
};
use mean_engine::search::{
    brief_for_file, format_brief_report, format_radar_report, radar_for_file,
    search_with_mmap_cache,
};
use mean_engine::telemetry::{TelemetryEvent, record_event};
use mean_engine::{find_project_root, find_real_binary};
use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::time::{SystemTime, UNIX_EPOCH};
use verify::VerifyOptions;

#[derive(Parser, Debug)]
#[command(
    name = "mean",
    version,
    about = "Local Lean 4 accelerator, drop-in lean/lake shim, and .olean symbol index"
)]
struct Cli {
    #[command(subcommand)]
    command: Commands,
}

#[derive(Subcommand, Debug)]
enum Commands {
    /// Check a single `.lean` file through the warm Lean 4 LSP worker pool.
    Check {
        /// Path to the `.lean` file to check.
        file: PathBuf,
        /// Apply verified single-line tactic repairs in place (never alters theorem statements).
        #[arg(long)]
        auto_heal: bool,
    },

    /// Apply verified single-line tactic repairs in place on a `.lean` file.
    Fix {
        /// Path to the `.lean` file to repair.
        file: PathBuf,
    },

    /// Attempt verified single-line tactic fills for `sorry` placeholders in place.
    Fill {
        /// Path to the `.lean` file containing `sorry` placeholders.
        file: PathBuf,
    },

    /// Search the memory-mapped `.olean` symbol index and local workspace declarations.
    Search {
        /// Symbol name, comma-separated tokens (`Finset.sum, pow`), or arrow type query (`Matrix.charpoly -> det`).
        query: String,
        /// Project root (auto-detected from the current working directory if omitted).
        #[arg(default_value = ".")]
        project: PathBuf,
        /// Maximum number of ranked hits to display.
        #[arg(long, default_value_t = 15)]
        limit: usize,
        /// Emit machine-readable JSON output.
        #[arg(long)]
        json: bool,
    },

    /// Find Mathlib bridge theorems and flag sparse carrier types for a `.lean` file.
    Radar {
        /// Path to the `.lean` file to analyze.
        file: PathBuf,
        /// Maximum bridge theorems per target declaration.
        #[arg(long, default_value_t = 8)]
        limit: usize,
        /// Emit machine-readable JSON output.
        #[arg(long)]
        json: bool,
    },

    /// Show relevant Mathlib declarations, local helpers, and goal structure for a `.lean` file.
    Brief {
        /// Path to the `.lean` file to brief.
        file: PathBuf,
        /// Maximum Mathlib declarations to display.
        #[arg(long, default_value_t = 12)]
        limit: usize,
        /// Emit machine-readable JSON output.
        #[arg(long)]
        json: bool,
    },

    /// Validate a proof skeleton (`have ... := by sorry`): type-wire check, auto-close easy steps,
    /// kernel-negation false-subgoal probe, and per-crux bridge radar.
    Skeleton {
        /// Path to the `.lean` blueprint file.
        file: PathBuf,
        /// Write verified auto-closed `sorry` fills directly back to disk.
        #[arg(long)]
        apply: bool,
        /// Maximum bridge theorems per surviving open crux.
        #[arg(long, default_value_t = 5)]
        limit: usize,
        /// Emit machine-readable JSON output.
        #[arg(long)]
        json: bool,
    },

    /// Score and rank 2+ candidate proof skeletons in parallel across the warm LSP pool.
    Race {
        /// Paths to candidate `.lean` skeleton files to evaluate in parallel.
        #[arg(required = true)]
        files: Vec<PathBuf>,
        /// Maximum bridge theorems per surviving open crux.
        #[arg(long, default_value_t = 4)]
        limit: usize,
        /// Emit machine-readable JSON output.
        #[arg(long)]
        json: bool,
    },

    /// Verify a `.lean` file (or Lake module) with a clean raw `lake env lean` / `lake build`
    /// invocation (bypassing the shim) and reject forbidden proof escape hatches.
    Verify {
        /// Path to the `.lean` file or Lake module name to verify.
        target: String,
        /// Allow `sorry` / `admit` in the file (default: fail if present).
        #[arg(long)]
        allow_sorry: bool,
        /// Optional maximum line count for non-generated files (or set `MEAN_MAX_FILE_LINES`).
        #[arg(long)]
        max_file_lines: Option<usize>,
        /// Optional maximum line count per `theorem`/`lemma` (or set `MEAN_MAX_PROOF_LINES`).
        #[arg(long)]
        max_proof_lines: Option<usize>,
        /// Skip style/modularity line caps even when `MEAN_MAX_*` env vars are set.
        #[arg(long)]
        no_style: bool,
    },

    /// Show aggregated JSONL telemetry (`cache_hit`, `warm_lsp`, autofixes, top errors).
    Stats {
        /// Clear the telemetry log file.
        #[arg(long)]
        reset: bool,
        /// Emit machine-readable JSON output.
        #[arg(long)]
        json: bool,
    },

    /// Manage the drop-in `lean` / `lake` shims and warm LSP pool daemons.
    Shim {
        #[command(subcommand)]
        action: ShimAction,
    },

    /// Start the Model Context Protocol (MCP) server over stdio.
    Mcp {
        /// Default Lean project root (auto-detected from `.` if omitted).
        #[arg(default_value = ".")]
        project: PathBuf,
    },
}

#[derive(Subcommand, Debug)]
enum ShimAction {
    /// Install `lean` and `lake` symlinks pointing to `mean`.
    Install {
        /// Target bin directory (defaults to `~/.local/share/mean/shims`).
        #[arg(long)]
        dir: Option<PathBuf>,
    },
    /// Remove `lean` and `lake` symlinks installed by `mean`.
    Uninstall {
        /// Target bin directory (defaults to `~/.local/share/mean/shims`).
        #[arg(long)]
        dir: Option<PathBuf>,
    },
    /// Show shim installation status and active warm LSP pool daemons.
    Status {
        /// Target bin directory (defaults to `~/.local/share/mean/shims`).
        #[arg(long)]
        dir: Option<PathBuf>,
    },
    /// Stop one project's pool daemon (or all running pool daemons if omitted).
    Stop {
        /// Specific Lean project root to stop.
        project: Option<PathBuf>,
    },
    /// Internal entry point for the detached warm LSP pool daemon.
    #[command(hide = true)]
    PoolServe {
        /// Project root directory.
        #[arg(long)]
        project: PathBuf,
        /// Path to the real `lake` binary.
        #[arg(long)]
        real_lake: PathBuf,
        /// Path to the real `lean` binary.
        #[arg(long)]
        real_lean: PathBuf,
        /// Idle shutdown timeout in seconds (`0` disables idle shutdown).
        #[arg(long, default_value_t = 1800)]
        idle_secs: u64,
    },
}

fn main() -> ExitCode {
    if let Some(res) = shim::maybe_dispatch_shim() {
        return finish(res);
    }

    let cli = Cli::parse();
    let result = dispatch(cli.command);
    finish(result)
}

fn finish(res: Result<i32>) -> ExitCode {
    match res {
        Ok(code) => ExitCode::from(u8::try_from(code.clamp(0, 255)).unwrap_or(1)),
        Err(err) => {
            eprintln!("error: {err:#}");
            ExitCode::FAILURE
        }
    }
}

fn dispatch(cmd: Commands) -> Result<i32> {
    match cmd {
        Commands::Check { file, auto_heal } => shim::run_check_cmd(&file, auto_heal),
        Commands::Fix { file } => shim::run_fix_or_fill_cmd(&file, false),
        Commands::Fill { file } => shim::run_fix_or_fill_cmd(&file, true),
        Commands::Search {
            query,
            project,
            limit,
            json,
        } => run_search_cmd(&query, &project, limit, json),
        Commands::Radar { file, limit, json } => run_radar_cmd(&file, limit, json),
        Commands::Brief { file, limit, json } => run_brief_cmd(&file, limit, json),
        Commands::Skeleton {
            file,
            apply,
            limit,
            json,
        } => run_skeleton_cmd(&file, apply, limit, json),
        Commands::Race { files, limit, json } => run_race_cmd(&files, limit, json),
        Commands::Verify {
            target,
            allow_sorry,
            max_file_lines,
            max_proof_lines,
            no_style,
        } => verify::run_verify_cmd(
            &target,
            VerifyOptions {
                allow_sorry,
                max_file_lines,
                max_proof_lines,
                no_style,
            },
        ),
        Commands::Stats { reset, json } => shim::run_stats_cmd(reset, json),
        Commands::Shim { action } => match action {
            ShimAction::Install { dir } => shim::install_shims(dir),
            ShimAction::Uninstall { dir } => shim::uninstall_shims(dir),
            ShimAction::Status { dir } => Ok(shim::print_shim_status(dir)),
            ShimAction::Stop { project } => Ok(shim::stop_shims(project)),
            ShimAction::PoolServe {
                project,
                real_lake,
                real_lean,
                idle_secs,
            } => shim::run_pool_serve_cmd(&project, &real_lake, &real_lean, idle_secs),
        },
        Commands::Mcp { project } => {
            mean_engine::mcp::run_mcp_stdio(&project)?;
            Ok(0)
        }
    }
}

fn run_search_cmd(query: &str, project: &Path, limit: usize, as_json: bool) -> Result<i32> {
    let root = find_project_root(project);
    let (resp, source) = search_with_mmap_cache(&root, query, limit)?;

    if as_json {
        println!("{}", serde_json::to_string_pretty(&resp)?);
        return Ok(0);
    }

    println!(
        "Searched {} symbols in {:.1}ms ({source}) — {} hit(s):",
        resp.total_searched,
        resp.elapsed_ms,
        resp.hits.len()
    );
    for hit in &resp.hits {
        let loc = match (&hit.file, hit.line) {
            (Some(f), Some(l)) => format!(" [{f}:{l}]"),
            _ => String::new(),
        };
        if hit.signature.is_empty() {
            println!("  {} {}{loc}", hit.kind, hit.name);
        } else {
            println!("  {} {}{loc} : {}", hit.kind, hit.name, hit.signature);
        }
    }
    Ok(0)
}

fn run_radar_cmd(file: &Path, limit: usize, as_json: bool) -> Result<i32> {
    let root = resolve_project_for_file(file);
    let report = radar_for_file(&root, file, limit)?;
    if as_json {
        println!("{}", serde_json::to_string_pretty(&report)?);
    } else {
        print!("{}", format_radar_report(&report));
    }
    Ok(0)
}

fn run_brief_cmd(file: &Path, limit: usize, as_json: bool) -> Result<i32> {
    let root = resolve_project_for_file(file);
    let report = brief_for_file(&root, file, limit)?;
    if as_json {
        println!("{}", serde_json::to_string_pretty(&report)?);
    } else {
        print!("{}", format_brief_report(&report));
    }
    let abs_file = std::fs::canonicalize(file).unwrap_or_else(|_| file.to_path_buf());
    let ts_ms = SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_millis() as u64);
    record_event(&TelemetryEvent {
        ts_ms,
        tool: "mean brief".to_string(),
        project: root.to_string_lossy().into_owned(),
        file: Some(abs_file.to_string_lossy().into_owned()),
        path: "brief".to_string(),
        total_ms: report.elapsed_ms,
        lean_ms: 0.0,
        enrich_ms: report.elapsed_ms,
        exit_code: 0,
        fallback_reason: None,
        hints_count: report.apis.len(),
        error_kinds: Vec::new(),
        first_error: None,
        autofix_hit: false,
        dossier_hash: report.dossier_hash,
    });
    Ok(0)
}

fn run_skeleton_cmd(file: &Path, apply: bool, limit: usize, as_json: bool) -> Result<i32> {
    let root = resolve_project_for_file(file);
    let real_lake = find_real_binary("lake")?;
    let real_lean = find_real_binary("lean")?;
    let report = analyze_skeleton(&root, file, &real_lake, &real_lean, apply, limit, 90)?;
    if as_json {
        println!("{}", serde_json::to_string_pretty(&report)?);
    } else {
        print!("{}", format_skeleton_report(&report));
    }
    Ok(i32::from(!report.compiles || report.falsified_count > 0))
}

fn run_race_cmd(files: &[PathBuf], limit: usize, as_json: bool) -> Result<i32> {
    let first = files
        .first()
        .map_or_else(|| Path::new("."), PathBuf::as_path);
    let root = resolve_project_for_file(first);
    let real_lake = find_real_binary("lake")?;
    let real_lean = find_real_binary("lean")?;
    let report = race_plans(&root, files, &real_lake, &real_lean, limit, 90)?;
    if as_json {
        println!("{}", serde_json::to_string_pretty(&report)?);
    } else {
        print!("{}", format_race_report(&report));
    }
    Ok(i32::from(report.winner.is_none()))
}

fn resolve_project_for_file(file: &Path) -> PathBuf {
    let file_root = find_project_root(file);
    if file_root.join("lakefile.lean").is_file() || file_root.join("lakefile.toml").is_file() {
        return file_root;
    }
    if let Ok(cwd) = std::env::current_dir() {
        let cwd_root = find_project_root(&cwd);
        if cwd_root.join("lakefile.lean").is_file() || cwd_root.join("lakefile.toml").is_file() {
            return cwd_root;
        }
    }
    file_root
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn parses_internal_pool_serve_and_warmer_invocations() {
        let pool_cli = Cli::try_parse_from([
            "mean",
            "shim",
            "pool-serve",
            "--project",
            "/tmp/proj",
            "--real-lake",
            "/usr/bin/lake",
            "--real-lean",
            "/usr/bin/lean",
        ])
        .expect("pool-serve internal CLI contract must parse");
        assert!(matches!(
            pool_cli.command,
            Commands::Shim {
                action: ShimAction::PoolServe { .. }
            }
        ));

        let warm_cli = Cli::try_parse_from(["mean", "search", "", "/tmp/proj", "--limit", "1"])
            .expect("background index warmer CLI contract must parse");
        assert!(matches!(warm_cli.command, Commands::Search { .. }));

        let brief_cli = Cli::try_parse_from(["mean", "brief", "src/Demo.lean", "--limit", "10"])
            .expect("brief subcommand must parse");
        assert!(matches!(
            brief_cli.command,
            Commands::Brief {
                limit: 10,
                json: false,
                ..
            }
        ));
    }
}
