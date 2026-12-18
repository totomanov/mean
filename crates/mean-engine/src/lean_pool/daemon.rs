//! Unix-socket pool daemon server loop and client RPC entry points.

use super::pool::PoolState;
use super::sys::{install_termination_handlers, poll_fd_readable};
use super::{
    DAEMON_START_TIMEOUT, DEFAULT_CHECK_TIMEOUT_SECS, InFlightGuard, LeanCheckResult, PoolRequest,
    PoolResponse, PoolStatus, SocketGuard,
};
use anyhow::{Context, anyhow};
use std::io::{BufRead, BufReader, Write};
use std::os::fd::AsRawFd;
use std::os::unix::net::{UnixListener, UnixStream};
use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::Arc;
use std::sync::atomic::{AtomicBool, Ordering};
use std::thread::JoinHandle;
use std::time::{Duration, Instant};
use xxhash_rust::xxh3::xxh3_64;

#[must_use]
pub fn pool_socket_path(project_root: &Path) -> PathBuf {
    let canonical =
        std::fs::canonicalize(project_root).unwrap_or_else(|_| project_root.to_path_buf());
    let hash = xxh3_64(canonical.to_string_lossy().as_bytes());
    PathBuf::from(format!("/tmp/mean-lean-pool-{hash:016x}.sock"))
}

/// Run the persistent header-sharing Lean 4 LSP worker pool daemon for `project_root`.
///
/// Binds [`pool_socket_path`] (cleaning up stale sockets), serves concurrent `Check`, `Status`,
/// and `Shutdown` RPC requests across up to 4 parallel `lake serve` workers, and exits cleanly
/// after `idle_secs` of inactivity (or on `Shutdown` / `SIGINT` / `SIGTERM`), terminating all
/// child `lake serve` processes and unlinking the socket.
pub fn run_pool_daemon(
    project_root: &Path,
    real_lake: &Path,
    real_lean: &Path,
    idle_secs: u64,
) -> anyhow::Result<()> {
    let canon_root =
        std::fs::canonicalize(project_root).unwrap_or_else(|_| project_root.to_path_buf());
    let sock_path = pool_socket_path(&canon_root);

    if sock_path.exists() {
        if UnixStream::connect(&sock_path).is_ok() {
            return Err(anyhow!(
                "mean lean-pool daemon is already running for {} (socket {})",
                canon_root.display(),
                sock_path.display()
            ));
        }
        let _ = std::fs::remove_file(&sock_path);
    }

    let listener = UnixListener::bind(&sock_path)
        .with_context(|| format!("failed to bind lean-pool socket at {}", sock_path.display()))?;
    let _socket_guard = SocketGuard {
        path: sock_path.clone(),
    };

    let shutdown = Arc::new(AtomicBool::new(false));
    install_termination_handlers();

    let state = Arc::new(PoolState::new(
        canon_root,
        real_lake.to_path_buf(),
        real_lean.to_path_buf(),
        sock_path,
        Arc::clone(&shutdown),
    ));

    let listener_fd = listener.as_raw_fd();
    let mut conn_handles: Vec<JoinHandle<()>> = Vec::new();

    while !is_shutting_down(&shutdown) {
        if idle_secs > 0 && state.in_flight.load(Ordering::Acquire) == 0 {
            let now_secs = state.daemon_start.elapsed().as_secs();
            let last_secs = state.last_activity_secs.load(Ordering::Acquire);
            if now_secs.saturating_sub(last_secs) >= idle_secs {
                break;
            }
        }

        // Reap finished connection threads so long-lived daemons stay O(active_conns).
        conn_handles.retain(|h| !h.is_finished());

        if !poll_fd_readable(listener_fd, 200) {
            continue;
        }

        if is_shutting_down(&shutdown) {
            break;
        }

        match listener.accept() {
            Ok((stream, _addr)) => {
                if is_shutting_down(&shutdown) {
                    break;
                }
                state.touch_activity();
                state.in_flight.fetch_add(1, Ordering::AcqRel);
                let pool = Arc::clone(&state);
                let handle = std::thread::spawn(move || {
                    let _guard = InFlightGuard {
                        counter: Arc::clone(&pool.in_flight),
                        daemon_start: pool.daemon_start,
                        last_activity_secs: Arc::clone(&pool.last_activity_secs),
                    };
                    handle_pool_connection(stream, &pool);
                });
                conn_handles.push(handle);
            }
            Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
            Err(e) => {
                if !is_shutting_down(&shutdown) {
                    shutdown.store(true, Ordering::SeqCst);
                    state.slot_cv.notify_all();
                    for h in conn_handles {
                        let _ = h.join();
                    }
                    state.shutdown_all_workers();
                    return Err(anyhow!("lean-pool UnixListener accept error: {e}"));
                }
                break;
            }
        }
    }

    shutdown.store(true, Ordering::SeqCst);
    state.slot_cv.notify_all();
    for h in conn_handles {
        let _ = h.join();
    }
    state.shutdown_all_workers();

    Ok(())
}

fn is_shutting_down(shutdown: &AtomicBool) -> bool {
    shutdown.load(Ordering::SeqCst) || super::sys::SIGNAL_SHUTDOWN.load(Ordering::SeqCst)
}

fn handle_pool_connection(stream: UnixStream, pool: &Arc<PoolState>) {
    let Ok(mut writer) = stream.try_clone() else {
        return;
    };
    let mut reader = BufReader::new(stream);
    let mut line = String::new();

    loop {
        line.clear();
        let bytes = match reader.read_line(&mut line) {
            Ok(0) | Err(_) => break,
            Ok(n) => n,
        };
        if bytes == 0 {
            break;
        }
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }

        pool.touch_activity();

        let (resp, should_shutdown) = match serde_json::from_str::<PoolRequest>(trimmed) {
            Ok(PoolRequest::Check {
                file,
                display_path,
                timeout_secs,
                auto_heal,
                fill_sorries,
            }) => match pool.check_file(
                Path::new(&file),
                &display_path,
                timeout_secs,
                auto_heal,
                fill_sorries,
            ) {
                Ok(res) => (PoolResponse::Check(res), false),
                Err(e) => (
                    PoolResponse::Err {
                        message: format!("{e:#}"),
                    },
                    false,
                ),
            },
            Ok(PoolRequest::CheckContent {
                content,
                display_path,
                timeout_secs,
            }) => match pool.check_content(&content, &display_path, timeout_secs) {
                Ok(res) => (PoolResponse::Check(res), false),
                Err(e) => (
                    PoolResponse::Err {
                        message: format!("{e:#}"),
                    },
                    false,
                ),
            },
            Ok(PoolRequest::Status) => (PoolResponse::Status(pool.status()), false),
            Ok(PoolRequest::Shutdown) => (PoolResponse::Ok, true),
            Err(e) => (
                PoolResponse::Err {
                    message: format!("invalid pool RPC request: {e}"),
                },
                false,
            ),
        };

        if let Ok(json_line) = serde_json::to_string(&resp)
            && (writer.write_all(json_line.as_bytes()).is_err()
                || writer.write_all(b"\n").is_err()
                || writer.flush().is_err())
        {
            break;
        }

        if should_shutdown {
            pool.shutdown.store(true, Ordering::SeqCst);
            pool.slot_cv.notify_all();
            let _ = UnixStream::connect(&pool.sock_path);
            break;
        }
    }
}

/// Check `file` via the project's warm Lean 4 LSP pool daemon, auto-spawning the detached
/// daemon if it is not yet running.
pub fn check_file_via_pool(
    project_root: &Path,
    file: &Path,
    display_path: &str,
    real_lake: &Path,
    real_lean: &Path,
    timeout_secs: u64,
) -> anyhow::Result<LeanCheckResult> {
    check_file_via_pool_with_options(
        project_root,
        file,
        display_path,
        real_lake,
        real_lean,
        timeout_secs,
        false,
        false,
    )
}

/// Like [`check_file_via_pool`], with optional autonomous in-place error healing (`auto_heal`)
/// and `sorry` auto-filling (`fill_sorries`).
#[allow(clippy::too_many_arguments)]
pub fn check_file_via_pool_with_options(
    project_root: &Path,
    file: &Path,
    display_path: &str,
    real_lake: &Path,
    real_lean: &Path,
    timeout_secs: u64,
    auto_heal: bool,
    fill_sorries: bool,
) -> anyhow::Result<LeanCheckResult> {
    let canon_root =
        std::fs::canonicalize(project_root).unwrap_or_else(|_| project_root.to_path_buf());
    let sock_path = pool_socket_path(&canon_root);

    let stream = if let Ok(s) = UnixStream::connect(&sock_path) {
        s
    } else {
        spawn_detached_pool_daemon(&canon_root, real_lake, real_lean)?;
        wait_for_pool_socket(&sock_path, DAEMON_START_TIMEOUT)?
    };

    let abs_file = if file.is_absolute() {
        file.to_path_buf()
    } else {
        std::env::current_dir().map_or_else(|_| canon_root.join(file), |cwd| cwd.join(file))
    };

    let eff_timeout = if timeout_secs == 0 {
        DEFAULT_CHECK_TIMEOUT_SECS
    } else {
        timeout_secs
    };
    let rpc_timeout = Duration::from_secs(eff_timeout.saturating_add(30));

    let req = PoolRequest::Check {
        file: abs_file.to_string_lossy().into_owned(),
        display_path: display_path.to_string(),
        timeout_secs,
        auto_heal,
        fill_sorries,
    };

    match send_pool_rpc(stream, &req, rpc_timeout)? {
        PoolResponse::Check(res) => Ok(res),
        PoolResponse::Err { message } => Err(anyhow!("{message}")),
        other => Err(anyhow!("unexpected lean-pool response: {other:?}")),
    }
}

/// Check in-memory Lean source (`lean --stdin` / `lake env lean --stdin`) via the project's
/// warm Lean 4 LSP pool daemon.
pub fn check_content_via_pool(
    project_root: &Path,
    content: &str,
    display_path: &str,
    real_lake: &Path,
    real_lean: &Path,
    timeout_secs: u64,
) -> anyhow::Result<LeanCheckResult> {
    let canon_root =
        std::fs::canonicalize(project_root).unwrap_or_else(|_| project_root.to_path_buf());
    let sock_path = pool_socket_path(&canon_root);

    let stream = if let Ok(s) = UnixStream::connect(&sock_path) {
        s
    } else {
        spawn_detached_pool_daemon(&canon_root, real_lake, real_lean)?;
        wait_for_pool_socket(&sock_path, DAEMON_START_TIMEOUT)?
    };

    let eff_timeout = if timeout_secs == 0 {
        DEFAULT_CHECK_TIMEOUT_SECS
    } else {
        timeout_secs
    };
    let rpc_timeout = Duration::from_secs(eff_timeout.saturating_add(30));

    let req = PoolRequest::CheckContent {
        content: content.to_string(),
        display_path: display_path.to_string(),
        timeout_secs,
    };

    match send_pool_rpc(stream, &req, rpc_timeout)? {
        PoolResponse::Check(res) => Ok(res),
        PoolResponse::Err { message } => Err(anyhow!("{message}")),
        other => Err(anyhow!("unexpected lean-pool response: {other:?}")),
    }
}

fn spawn_detached_pool_daemon(
    canon_root: &Path,
    real_lake: &Path,
    real_lean: &Path,
) -> anyhow::Result<()> {
    let exe = std::env::current_exe().context("failed to determine current executable path")?;
    let mut cmd = Command::new(exe);
    cmd.args([
        "shim",
        "pool-serve",
        "--project",
        &canon_root.to_string_lossy(),
        "--real-lake",
        &real_lake.to_string_lossy(),
        "--real-lean",
        &real_lean.to_string_lossy(),
    ])
    .env("MEAN_SHIM_BYPASS", "1")
    .stdin(Stdio::null())
    .stdout(Stdio::null())
    .stderr(Stdio::null());

    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        cmd.process_group(0);
    }

    let _child = cmd
        .spawn()
        .context("failed to auto-spawn detached lean-pool daemon")?;
    Ok(())
}

pub(super) fn wait_for_pool_socket(
    sock_path: &Path,
    max_wait: Duration,
) -> anyhow::Result<UnixStream> {
    let deadline = Instant::now() + max_wait;
    loop {
        if let Ok(stream) = UnixStream::connect(sock_path) {
            return Ok(stream);
        }
        if Instant::now() >= deadline {
            return Err(anyhow!(
                "timed out waiting for lean-pool daemon socket {} to become ready",
                sock_path.display()
            ));
        }
        std::thread::sleep(Duration::from_millis(25));
    }
}

fn send_pool_rpc(
    mut stream: UnixStream,
    req: &PoolRequest,
    timeout: Duration,
) -> anyhow::Result<PoolResponse> {
    let _ = stream.set_read_timeout(Some(timeout));
    let _ = stream.set_write_timeout(Some(Duration::from_secs(5)));

    let line = serde_json::to_string(req)?;
    stream
        .write_all(line.as_bytes())
        .context("failed to write request to lean-pool socket")?;
    stream
        .write_all(b"\n")
        .context("failed to write newline to lean-pool socket")?;
    stream.flush().context("failed to flush lean-pool socket")?;

    let mut reader = BufReader::new(stream);
    let mut resp_line = String::new();
    let n = reader
        .read_line(&mut resp_line)
        .context("failed to read response from lean-pool socket")?;
    if n == 0 {
        return Err(anyhow!("lean-pool daemon closed connection without reply"));
    }
    serde_json::from_str(resp_line.trim()).context("invalid JSON response from lean-pool daemon")
}

/// Stop the running pool daemon for `project_root`. Returns `true` if a live daemon was stopped.
#[must_use]
pub fn stop_pool_daemon(project_root: &Path) -> bool {
    let sock_path = pool_socket_path(project_root);
    stop_pool_socket(&sock_path)
}

fn stop_pool_socket(sock_path: &Path) -> bool {
    if let Ok(stream) = UnixStream::connect(sock_path) {
        let _ = send_pool_rpc(stream, &PoolRequest::Shutdown, Duration::from_secs(5));
        true
    } else {
        if sock_path.exists() {
            let _ = std::fs::remove_file(sock_path);
        }
        false
    }
}

/// Query live status from the pool daemon for `project_root`, returning `None` if not running.
#[must_use]
pub fn pool_status(project_root: &Path) -> Option<PoolStatus> {
    let sock_path = pool_socket_path(project_root);
    let stream = UnixStream::connect(&sock_path).ok()?;
    match send_pool_rpc(stream, &PoolRequest::Status, Duration::from_secs(5)).ok()? {
        PoolResponse::Status(st) => Some(st),
        _ => None,
    }
}

/// Scan `/tmp/mean-lean-pool-*.sock`, send `Shutdown` to every live daemon, and unlink stale
/// sockets. Returns the number of live daemons stopped.
pub fn stop_all_pool_daemons() -> usize {
    let Ok(entries) = std::fs::read_dir("/tmp") else {
        return 0;
    };
    let mut stopped = 0usize;
    for entry in entries.filter_map(Result::ok) {
        let name = entry.file_name();
        let name_str = name.to_string_lossy();
        if name_str.starts_with("mean-lean-pool-")
            && name_str.ends_with(".sock")
            && stop_pool_socket(&entry.path())
        {
            stopped += 1;
        }
    }
    stopped
}
