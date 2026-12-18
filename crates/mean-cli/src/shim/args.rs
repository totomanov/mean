//! Argument classification, passthrough execution, and helper utilities for
//! the transparent `lean` / `lake` shim.

use anyhow::{Context, Result};
use std::ffi::OsStr;
use std::io::{self, Write};
use std::path::Path;
use std::process::{Command, ExitStatus, Stdio};
use std::time::{SystemTime, UNIX_EPOCH};

pub(super) const SHIM_BYPASS_ENV: &str = "MEAN_SHIM_BYPASS";
pub(super) const AUTOFIX_MODE_ENV: &str = "MEAN_AUTOFIX";
pub(super) const DEFAULT_POOL_TIMEOUT_SECS: u64 = 60;
pub(super) const INDEX_WARM_LOCK_TTL_SECS: u64 = 900;

/// Flags that disqualify a `lean` invocation from single-file warm-pool checking.
pub(super) const DISQUALIFYING_LEAN_FLAGS: &[&str] = &[
    "--server",
    "--worker",
    "--stdin",
    "--version",
    "-v",
    "-h",
    "--help",
    "-o",
    "-c",
    "-i",
    "-b",
    "--run",
    "--deps",
    "--json",
    "-E",
    "--setup",
    "--bc",
    "--c",
    "--olean",
    "--ilean",
];

/// Non-disqualifying `lean` flags that consume the immediately following argument as a value.
const VALUE_TAKING_LEAN_FLAGS: &[&str] = &[
    "-j",
    "--threads",
    "-M",
    "--memory",
    "-T",
    "--timeout",
    "-s",
    "--tstack",
    "-R",
    "--root",
    "-D",
];

pub(super) fn is_shim_bypass_set() -> bool {
    std::env::var_os(SHIM_BYPASS_ENV).as_deref() == Some(OsStr::new("1"))
}

pub(super) fn is_disqualifying_flag(arg: &str) -> bool {
    if arg == "-" {
        return true;
    }
    if DISQUALIFYING_LEAN_FLAGS.contains(&arg) {
        return true;
    }
    if let Some((prefix, _)) = arg.split_once('=')
        && prefix.starts_with("--")
        && DISQUALIFYING_LEAN_FLAGS.contains(&prefix)
    {
        return true;
    }
    false
}

/// Classify `lean` CLI arguments as a single-file check.
///
/// Returns `Some(file_arg)` only when `args` contains exactly one `.lean` positional file
/// argument, no disqualifying flags (`--server`, `--worker`, `--stdin`, `-o`, `--run`, `--json`,
/// etc.), and no extraneous non-`.lean` positional arguments.
pub(crate) fn extract_single_lean_file(args: &[String]) -> Option<&str> {
    let mut found: Option<&str> = None;
    let mut after_double_dash = false;
    let mut skip_next_value = false;

    for arg in args {
        if skip_next_value {
            skip_next_value = false;
            continue;
        }

        if !after_double_dash {
            if arg == "--" {
                after_double_dash = true;
                continue;
            }
            if is_disqualifying_flag(arg) {
                return None;
            }
            if VALUE_TAKING_LEAN_FLAGS.contains(&arg.as_str()) {
                skip_next_value = true;
                continue;
            }
            if arg.starts_with('-') {
                continue;
            }
        }

        if Path::new(arg)
            .extension()
            .is_some_and(|ext| ext.eq_ignore_ascii_case("lean"))
        {
            if found.is_some() {
                return None;
            }
            found = Some(arg.as_str());
        } else {
            return None;
        }
    }

    if skip_next_value {
        return None;
    }

    found
}

/// Detect `lake env lean <single_file.lean>` invocations and return the single `.lean` file path.
pub(crate) fn is_lake_env_single_lean(args: &[String]) -> Option<&str> {
    if args.len() >= 3 && args[0] == "env" && args[1] == "lean" {
        extract_single_lean_file(&args[2..])
    } else {
        None
    }
}

/// Detect `lean --stdin` (with only benign flags, no positional files, no disqualifying flags).
pub(crate) fn is_lean_stdin_check(args: &[String]) -> bool {
    let mut saw_stdin = false;
    let mut skip_next_value = false;

    for arg in args {
        if skip_next_value {
            skip_next_value = false;
            continue;
        }
        if arg == "--stdin" {
            saw_stdin = true;
            continue;
        }
        if is_disqualifying_flag(arg) || arg == "--" {
            return false;
        }
        if VALUE_TAKING_LEAN_FLAGS.contains(&arg.as_str()) {
            skip_next_value = true;
            continue;
        }
        if arg.starts_with('-') {
            continue;
        }
        // Any positional file argument alongside `--stdin` falls back to real lean.
        return false;
    }

    saw_stdin && !skip_next_value
}

/// Detect `lake env lean --stdin` invocations eligible for warm-pool checking.
pub(crate) fn is_lake_env_stdin_lean(args: &[String]) -> bool {
    args.len() >= 3 && args[0] == "env" && args[1] == "lean" && is_lean_stdin_check(&args[2..])
}

pub(super) fn is_noisy_lean_passthrough(args: &[String]) -> bool {
    args.iter()
        .any(|a| matches!(a.as_str(), "--server" | "--worker" | "--version" | "-v"))
}

pub(super) fn has_lakefile(project_root: &Path) -> bool {
    project_root.join("lakefile.lean").is_file() || project_root.join("lakefile.toml").is_file()
}

pub(super) fn exit_code_from_status(status: ExitStatus) -> i32 {
    if let Some(code) = status.code() {
        return code;
    }
    #[cfg(unix)]
    {
        use std::os::unix::process::ExitStatusExt;
        if let Some(sig) = status.signal() {
            return 128 + sig;
        }
    }
    1
}

pub(super) fn now_unix_ms() -> u64 {
    SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_millis() as u64)
}

pub(super) fn passthrough_exec(real_bin: &Path, args: &[String]) -> Result<i32> {
    let status = Command::new(real_bin)
        .args(args)
        .env(SHIM_BYPASS_ENV, "1")
        .stdin(Stdio::inherit())
        .stdout(Stdio::inherit())
        .stderr(Stdio::inherit())
        .status()
        .with_context(|| format!("failed to execute {}", real_bin.display()))?;
    Ok(exit_code_from_status(status))
}

pub(super) fn run_capturing(real_bin: &Path, args: &[String]) -> Result<(i32, String, String)> {
    let output = Command::new(real_bin)
        .args(args)
        .env(SHIM_BYPASS_ENV, "1")
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .output()
        .with_context(|| format!("failed to execute {}", real_bin.display()))?;

    let _ = io::stdout().write_all(&output.stdout);
    let _ = io::stdout().flush();
    let _ = io::stderr().write_all(&output.stderr);
    let _ = io::stderr().flush();

    let exit_code = exit_code_from_status(output.status);
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    Ok((exit_code, stdout, stderr))
}

pub(super) fn write_hint_block(stderr_so_far: &str, hint_block: &str) {
    if hint_block.is_empty() {
        return;
    }
    let mut err = io::stderr().lock();
    if !stderr_so_far.is_empty() && !stderr_so_far.ends_with('\n') {
        let _ = err.write_all(b"\n");
    }
    let _ = err.write_all(hint_block.as_bytes());
    if !hint_block.ends_with('\n') {
        let _ = err.write_all(b"\n");
    }
    let _ = err.flush();
}

pub(super) fn build_lake_env_lean_args(real_lean: &Path, lean_args: &[String]) -> Vec<String> {
    let mut full = Vec::with_capacity(lean_args.len() + 2);
    full.push("env".to_string());
    full.push(real_lean.to_string_lossy().into_owned());
    full.extend(lean_args.iter().cloned());
    full
}

pub(super) fn is_autofix_write_mode() -> bool {
    std::env::var(AUTOFIX_MODE_ENV).is_ok_and(|v| v.eq_ignore_ascii_case("write") || v == "1")
}

pub(super) fn run_capturing_with_stdin(
    real_bin: &Path,
    args: &[String],
    stdin_data: &str,
) -> Result<(i32, String, String)> {
    let mut child = Command::new(real_bin)
        .args(args)
        .env(SHIM_BYPASS_ENV, "1")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .with_context(|| format!("failed to execute {}", real_bin.display()))?;

    if let Some(mut stdin) = child.stdin.take() {
        let _ = stdin.write_all(stdin_data.as_bytes());
    }
    let output = child
        .wait_with_output()
        .with_context(|| format!("failed to wait for {}", real_bin.display()))?;

    let _ = io::stdout().write_all(&output.stdout);
    let _ = io::stdout().flush();
    let _ = io::stderr().write_all(&output.stderr);
    let _ = io::stderr().flush();

    let exit_code = exit_code_from_status(output.status);
    let stdout = String::from_utf8_lossy(&output.stdout).into_owned();
    let stderr = String::from_utf8_lossy(&output.stderr).into_owned();
    Ok((exit_code, stdout, stderr))
}
