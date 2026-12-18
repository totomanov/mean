//! Encapsulated POSIX process-group, signal, and socket-poll helpers.
//!
//! Every `unsafe` block performs a single FFI call with explicit safety
//! invariants.

use std::sync::atomic::{AtomicBool, Ordering};

pub(super) static SIGNAL_SHUTDOWN: AtomicBool = AtomicBool::new(false);

#[cfg(unix)]
mod ffi {
    use std::ffi::c_int;

    pub(super) const SIGINT: c_int = 2;
    pub(super) const SIGKILL: c_int = 9;
    pub(super) const SIGTERM: c_int = 15;
    pub(super) const POLLIN: i16 = 0x0001;

    #[repr(C)]
    pub(super) struct PollFd {
        pub(super) fd: c_int,
        pub(super) events: i16,
        pub(super) revents: i16,
    }

    unsafe extern "C" {
        pub(super) fn signal(sig: c_int, handler: extern "C" fn(c_int)) -> usize;
        pub(super) fn poll(fds: *mut PollFd, nfds: usize, timeout: c_int) -> c_int;
        pub(super) fn kill(pid: c_int, sig: c_int) -> c_int;
    }
}

#[cfg(unix)]
extern "C" fn handle_termination_signal(_sig: std::ffi::c_int) {
    SIGNAL_SHUTDOWN.store(true, Ordering::SeqCst);
}

/// Register async-signal-safe `SIGINT` and `SIGTERM` shutdown handlers.
pub(super) fn install_termination_handlers() {
    SIGNAL_SHUTDOWN.store(false, Ordering::SeqCst);
    #[cfg(unix)]
    {
        // SAFETY: `handle_termination_signal` is an `extern "C"` function that
        // only performs an async-signal-safe atomic store.
        unsafe {
            ffi::signal(ffi::SIGINT, handle_termination_signal);
        }
        // SAFETY: `handle_termination_signal` is an `extern "C"` function that
        // only performs an async-signal-safe atomic store.
        unsafe {
            ffi::signal(ffi::SIGTERM, handle_termination_signal);
        }
    }
}

/// Terminate an entire child process group (`-pid`) spawned with `process_group(0)`.
pub(super) fn kill_process_group(pid: u32) {
    #[cfg(unix)]
    if let Ok(pgid) = i32::try_from(pid)
        && pgid > 0
    {
        // SAFETY: `pgid` is a positive process-group leader id spawned via
        // `process_group(0)` and has not yet been reaped via `child.wait()`.
        unsafe {
            ffi::kill(-pgid, ffi::SIGKILL);
        }
    }
}

/// Wait up to `timeout_ms` for `fd` to become readable.
pub(super) fn poll_fd_readable(fd: i32, timeout_ms: i32) -> bool {
    #[cfg(unix)]
    {
        let mut pfd = ffi::PollFd {
            fd,
            events: ffi::POLLIN,
            revents: 0,
        };
        // SAFETY: `pfd` points to a valid stack-allocated `PollFd` for an open
        // file descriptor (`nfds == 1`).
        let rc = unsafe { ffi::poll(&raw mut pfd, 1, timeout_ms) };
        rc > 0
    }
    #[cfg(not(unix))]
    {
        let _ = (fd, timeout_ms);
        true
    }
}
