//! Persistent `lake serve` Lean 4 LSP worker lifecycle and incremental document
//! synchronization (`didOpen`, `didChange`, `didClose`, `$/lean/plainGoal`).

use super::LeanDiag;
use super::format::{compute_incremental_change, parse_lsp_diagnostics, parse_plain_goal_result};
use crate::jsonrpc::{path_to_uri, read_message_with_buf, write_message};
use crate::proof_ops::{
    LineEditKind, VerifiedLineEdit, apply_single_line_edit, elide_below_for_probe,
    extract_try_this_tactic, maybe_elide_downstream_proofs, repair_candidates_in_file,
};
use anyhow::{Context, anyhow};
use serde_json::{Value, json};
use std::io::{BufReader, BufWriter};
use std::path::{Path, PathBuf};
use std::process::{Child, ChildStdin, Command, Stdio};
use std::sync::mpsc;
use std::thread::JoinHandle;
use std::time::{Duration, Instant};

pub(super) enum LspReadEvent {
    Message(Value),
    Eof,
    Error(String),
}

pub(super) struct LspWorker {
    child: Child,
    stdin: BufWriter<ChildStdin>,
    rx: mpsc::Receiver<LspReadEvent>,
    _reader_thread: JoinHandle<()>,
    pub(super) uri: String,
    pub(super) version: i64,
    next_req_id: i64,
    header_text: String,
    local_olean_sig: u64,
    /// Exact document text currently synchronized inside `lake serve`.
    current_text: String,
    /// Exact last full un-elided disk text checked on this worker.
    pub(super) last_full_text: String,
    pub(super) last_file: Option<PathBuf>,
    last_diags: Vec<LeanDiag>,
}

impl Drop for LspWorker {
    fn drop(&mut self) {
        let pid = self.child.id();
        super::sys::kill_process_group(pid);
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

impl LspWorker {
    /// Spawn a fresh `lake serve` process and complete the LSP `initialize` / `initialized` handshake.
    pub(super) fn spawn(
        canon_root: &Path,
        real_lake: &Path,
        deadline: Instant,
    ) -> anyhow::Result<Self> {
        let mut cmd = Command::new(real_lake);
        cmd.arg("serve")
            .current_dir(canon_root)
            .env("MEAN_SHIM_BYPASS", "1")
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null());

        #[cfg(unix)]
        {
            use std::os::unix::process::CommandExt;
            cmd.process_group(0);
        }

        let mut child = cmd
            .spawn()
            .with_context(|| format!("failed to spawn `{} serve`", real_lake.display()))?;

        let stdin = child
            .stdin
            .take()
            .ok_or_else(|| anyhow!("`lake serve` child missing stdin pipe"))?;
        let stdout = child
            .stdout
            .take()
            .ok_or_else(|| anyhow!("`lake serve` child missing stdout pipe"))?;

        let (tx, rx) = mpsc::channel::<LspReadEvent>();
        let reader_thread = std::thread::Builder::new()
            .name("mean-lean-lsp-reader".to_string())
            .spawn(move || {
                let mut reader = BufReader::new(stdout);
                let mut line_buf = String::with_capacity(64);
                loop {
                    match read_message_with_buf(&mut reader, &mut line_buf) {
                        Ok(Some(msg)) => {
                            if tx.send(LspReadEvent::Message(msg)).is_err() {
                                break;
                            }
                        }
                        Ok(None) => {
                            let _ = tx.send(LspReadEvent::Eof);
                            break;
                        }
                        Err(e) => {
                            let _ = tx.send(LspReadEvent::Error(format!("{e:#}")));
                            break;
                        }
                    }
                }
            })
            .context("failed to spawn Lean LSP reader thread")?;

        let mut worker = Self {
            child,
            stdin: BufWriter::new(stdin),
            rx,
            _reader_thread: reader_thread,
            uri: String::new(),
            version: 0,
            next_req_id: 2,
            header_text: String::new(),
            local_olean_sig: 0,
            current_text: String::new(),
            last_full_text: String::new(),
            last_file: None,
            last_diags: Vec::new(),
        };

        let root_uri = path_to_uri(canon_root);
        let init_req = json!({
            "jsonrpc": "2.0",
            "id": 1,
            "method": "initialize",
            "params": {
                "processId": std::process::id(),
                "rootUri": root_uri,
                "capabilities": {}
            }
        });
        worker.send(&init_req)?;

        loop {
            let msg = worker.recv_until(deadline)?;
            if msg.get("id").and_then(Value::as_i64) == Some(1) {
                if let Some(err) = msg.get("error") {
                    return Err(anyhow!("Lean LSP initialize failed: {err}"));
                }
                break;
            }
            worker.maybe_reply_server_request(&msg)?;
        }

        let initialized_notif = json!({
            "jsonrpc": "2.0",
            "method": "initialized",
            "params": {}
        });
        worker.send(&initialized_notif)?;

        Ok(worker)
    }

    pub(super) fn is_alive(&mut self) -> bool {
        matches!(self.child.try_wait(), Ok(None))
    }

    pub(super) fn matches(&self, header_text: &str, local_olean_sig: u64) -> bool {
        self.local_olean_sig == local_olean_sig && self.header_text == header_text
    }

    fn send(&mut self, msg: &Value) -> anyhow::Result<()> {
        write_message(&mut self.stdin, msg).context("failed to write LSP message to `lake serve`")
    }

    fn recv_until(&self, deadline: Instant) -> anyhow::Result<Value> {
        let now = Instant::now();
        let remaining = deadline
            .checked_duration_since(now)
            .ok_or_else(|| anyhow!("Lean LSP worker timed out"))?;
        match self.rx.recv_timeout(remaining) {
            Ok(LspReadEvent::Message(msg)) => Ok(msg),
            Ok(LspReadEvent::Eof) => Err(anyhow!("Lean LSP worker closed stdout unexpectedly")),
            Ok(LspReadEvent::Error(e)) => Err(anyhow!("Lean LSP worker read error: {e}")),
            Err(mpsc::RecvTimeoutError::Timeout) => Err(anyhow!("Lean LSP worker timed out")),
            Err(mpsc::RecvTimeoutError::Disconnected) => {
                Err(anyhow!("Lean LSP worker reader thread disconnected"))
            }
        }
    }

    fn try_recv_until(&self, deadline: Instant) -> anyhow::Result<Option<Value>> {
        let now = Instant::now();
        let Some(remaining) = deadline.checked_duration_since(now) else {
            return Ok(None);
        };
        match self.rx.recv_timeout(remaining) {
            Ok(LspReadEvent::Message(msg)) => Ok(Some(msg)),
            Ok(LspReadEvent::Eof) => Err(anyhow!("Lean LSP worker closed stdout unexpectedly")),
            Ok(LspReadEvent::Error(e)) => Err(anyhow!("Lean LSP worker read error: {e}")),
            Err(mpsc::RecvTimeoutError::Timeout) => Ok(None),
            Err(mpsc::RecvTimeoutError::Disconnected) => {
                Err(anyhow!("Lean LSP worker reader thread disconnected"))
            }
        }
    }

    /// Reply `null` to any server-initiated JSON-RPC request so `lake serve` can never block.
    fn maybe_reply_server_request(&mut self, msg: &Value) -> anyhow::Result<()> {
        if msg.get("method").is_some()
            && let Some(id) = msg.get("id")
            && !id.is_null()
        {
            let reply = json!({
                "jsonrpc": "2.0",
                "id": id,
                "result": Value::Null
            });
            self.send(&reply)?;
        }
        Ok(())
    }

    /// Send a minimal incremental `textDocument/didChange` transforming `self.current_text`
    /// into `new_text` (returning `false` if both texts are already identical).
    fn send_incremental_change(
        &mut self,
        new_text: &str,
        min_prefix_lines: usize,
    ) -> anyhow::Result<bool> {
        let Some((start_line, start_char, end_line, end_char, replacement)) =
            compute_incremental_change(&self.current_text, new_text, min_prefix_lines)
        else {
            return Ok(false);
        };

        self.version += 1;
        let change_notif = json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didChange",
            "params": {
                "textDocument": {
                    "uri": self.uri,
                    "version": self.version
                },
                "contentChanges": [
                    {
                        "range": {
                            "start": { "line": start_line, "character": start_char },
                            "end": { "line": end_line, "character": end_char }
                        },
                        "text": replacement
                    }
                ]
            }
        });
        self.send(&change_notif)?;
        self.current_text = new_text.to_string();
        Ok(true)
    }

    /// Query Lean 4's live `$/lean/plainGoal` at `(line_1, col_0)` on the warm worker (<5ms).
    pub(super) fn query_plain_goal(
        &mut self,
        line_1: u32,
        col_0: u32,
        timeout: Duration,
    ) -> Option<String> {
        let req_id = self.next_req_id;
        self.next_req_id += 1;

        let req = json!({
            "jsonrpc": "2.0",
            "id": req_id,
            "method": "$/lean/plainGoal",
            "params": {
                "textDocument": { "uri": self.uri },
                "position": {
                    "line": line_1.saturating_sub(1),
                    "character": col_0
                }
            }
        });
        if self.send(&req).is_err() {
            return None;
        }

        let end = Instant::now() + timeout;
        while let Ok(Some(msg)) = self.try_recv_until(end) {
            let _ = self.maybe_reply_server_request(&msg);
            if msg.get("id").and_then(Value::as_i64) == Some(req_id) {
                if msg.get("error").is_some() {
                    return None;
                }
                return msg.get("result").and_then(parse_plain_goal_result);
            }
        }
        None
    }

    /// Probe one failing line (or `sorry` line when `diag` is `None`) on this warm worker
    /// using isolated unrelated-block elision, returning a kernel-verified [`VerifiedLineEdit`].
    /// Always restores `self.current_text` to the pre-probe text before returning.
    /// Probe one failing line (or `sorry` line when `diag` is `None`) on this warm worker
    /// using adaptive timeouts and clean buffer restore. Returns `(Option<VerifiedLineEdit>, bool /* worker_healthy */)`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn probe_single_target(
        &mut self,
        full_text: &str,
        target_line_idx: usize,
        diag: Option<&LeanDiag>,
        project_root: &Path,
        header_line_count: usize,
        base_error_goal: Option<&str>,
        allow_oracle: bool,
        keep_winner_buffer: bool,
        cand_timeout: Duration,
        target_deadline: Instant,
    ) -> (Option<VerifiedLineEdit>, bool) {
        let full_lines: Vec<&str> = full_text.split_inclusive('\n').collect();
        if target_line_idx >= full_lines.len() {
            return (None, true);
        }
        let target_line_1 = (target_line_idx as u32).saturating_add(1);

        let mut candidates = repair_candidates_in_file(
            &full_lines,
            target_line_idx,
            target_line_idx,
            diag,
            base_error_goal,
            Some(project_root),
            allow_oracle,
        );
        if candidates.is_empty() {
            return (None, true);
        }
        candidates.truncate(if diag.is_none() { 5 } else { 3 });

        let max_edit_line = candidates
            .iter()
            .map(|c| c.line_idx)
            .max()
            .unwrap_or(target_line_idx)
            .max(target_line_idx);
        let probe_base = elide_below_for_probe(full_text, max_edit_line)
            .unwrap_or_else(|| full_text.to_string());
        let is_elided_below = probe_base != full_text;

        let orig_worker_text = self.current_text.clone();
        let orig_worker_diags = self.last_diags.clone();

        let base_diags = if self.current_text == probe_base {
            self.last_diags.clone()
        } else {
            if self
                .send_incremental_change(&probe_base, header_line_count)
                .is_err()
            {
                return (None, false);
            }
            let sync_dl = target_deadline.min(Instant::now() + cand_timeout);
            if let Ok(d) = self.wait_for_diagnostics_barrier(sync_dl) {
                d
            } else {
                let healthy = self
                    .send_incremental_change(&orig_worker_text, header_line_count)
                    .is_ok()
                    && self.is_alive();
                self.last_diags = orig_worker_diags;
                return (None, healthy);
            }
        };

        let base_err_count = base_diags.iter().filter(|d| d.severity == 1).count();
        let mut winner: Option<VerifiedLineEdit> = None;
        let mut winner_diags: Option<Vec<LeanDiag>> = None;
        let mut hit_timeout = false;

        for cand in candidates {
            if Instant::now() >= target_deadline {
                break;
            }
            let Some(cand_text) = apply_single_line_edit(&probe_base, cand.line_idx, &cand.edit)
            else {
                continue;
            };
            if self
                .send_incremental_change(&cand_text, header_line_count)
                .is_err()
            {
                return (None, false);
            }

            let per_timeout = if cand.is_try_this_oracle {
                cand_timeout.max(Duration::from_millis(900))
            } else {
                cand_timeout
            };
            let cand_dl = target_deadline.min(Instant::now() + per_timeout);
            let Ok(cand_diags) = self.wait_for_diagnostics_barrier(cand_dl) else {
                hit_timeout = true;
                break;
            };

            let cand_err_count = cand_diags.iter().filter(|d| d.severity == 1).count();
            let edit_line_1 = (cand.line_idx as u32).saturating_add(1);
            let inserted_line_1 = match cand.edit {
                LineEditKind::InsertAfter(_) => edit_line_1.saturating_add(1),
                _ => edit_line_1,
            };
            let line_clean = !cand_diags.iter().any(|d| {
                d.severity == 1
                    && (d.line == target_line_1
                        || d.line == edit_line_1
                        || d.line == inserted_line_1)
            });

            let succeeded = if diag.is_some() {
                match cand.edit {
                    LineEditKind::Delete => cand_err_count < base_err_count,
                    LineEditKind::Replace(_) | LineEditKind::InsertAfter(_) => {
                        cand_err_count < base_err_count && line_clean
                    }
                }
            } else {
                cand_err_count <= base_err_count && line_clean
            };

            if !succeeded {
                continue;
            }

            if cand.is_try_this_oracle {
                let oracle_line_1 = match cand.edit {
                    LineEditKind::InsertAfter(_) => inserted_line_1,
                    _ => edit_line_1,
                };
                let Some(concrete) = extract_try_this_tactic(&cand_diags, oracle_line_1) else {
                    continue;
                };
                let concrete_edit = match &cand.edit {
                    LineEditKind::Replace(oracle_line) => {
                        let replaced = if oracle_line.contains("exact?") {
                            oracle_line.replacen("exact?", &concrete, 1)
                        } else {
                            oracle_line.replacen("apply?", &concrete, 1)
                        };
                        LineEditKind::Replace(replaced)
                    }
                    LineEditKind::InsertAfter(oracle_line) => {
                        let replaced = if oracle_line.contains("exact?") {
                            oracle_line.replacen("exact?", &concrete, 1)
                        } else {
                            oracle_line.replacen("apply?", &concrete, 1)
                        };
                        LineEditKind::InsertAfter(replaced)
                    }
                    LineEditKind::Delete => continue,
                };
                let Some(verify_text) =
                    apply_single_line_edit(&probe_base, cand.line_idx, &concrete_edit)
                else {
                    continue;
                };
                if self
                    .send_incremental_change(&verify_text, header_line_count)
                    .is_err()
                {
                    return (None, false);
                }
                let verify_dl = target_deadline.min(Instant::now() + cand_timeout);
                let Ok(v_diags) = self.wait_for_diagnostics_barrier(verify_dl) else {
                    hit_timeout = true;
                    break;
                };
                let v_errs = v_diags.iter().filter(|d| d.severity == 1).count();
                let v_clean = !v_diags.iter().any(|d| {
                    d.severity == 1
                        && (d.line == target_line_1
                            || d.line == edit_line_1
                            || d.line == inserted_line_1)
                });
                let v_ok = if diag.is_some() {
                    v_errs < base_err_count && v_clean
                } else {
                    v_errs <= base_err_count && v_clean
                };
                if v_ok {
                    winner = Some(VerifiedLineEdit {
                        line_idx: cand.line_idx,
                        edit: concrete_edit,
                        summary: format!("Line {oracle_line_1}: `{concrete}` (via exact?)"),
                    });
                    winner_diags = Some(v_diags);
                    break;
                }
            } else {
                let summary = if diag.is_none() {
                    format!("Line {target_line_1} (`sorry`): filled with {}", cand.label)
                } else if cand_err_count == 0 && !is_elided_below {
                    format!("Line {target_line_1} fixes the file with: {}", cand.label)
                } else {
                    format!("Line {target_line_1} closes cleanly with: {}", cand.label)
                };
                winner = Some(VerifiedLineEdit {
                    line_idx: cand.line_idx,
                    edit: cand.edit,
                    summary,
                });
                winner_diags = Some(cand_diags);
                break;
            }
        }

        let healthy = if !hit_timeout
            && keep_winner_buffer
            && !is_elided_below
            && let Some(w_diags) = winner_diags
        {
            // Buffer already holds the verified winning full-file edit; keep it warm so
            // `run_text_on_lease(&patched_text)` hits the 0ms no-op path.
            self.last_diags = w_diags;
            true
        } else {
            // Restore original text asynchronously (incrementing LSP document version cancels
            // any in-flight probe elaboration in Lean 4 without killing the warm worker!).
            if self.current_text != orig_worker_text
                && self
                    .send_incremental_change(&orig_worker_text, header_line_count)
                    .is_err()
            {
                return (winner, false);
            }
            self.last_diags = orig_worker_diags;
            self.is_alive()
        };
        (winner, healthy)
    }

    /// Cold path on a fresh worker: send `textDocument/didOpen` (version 1) and wait for diagnostics.
    pub(super) fn open_and_check_raw(
        &mut self,
        abs_file: PathBuf,
        uri: String,
        content: &str,
        header_text: &str,
        local_olean_sig: u64,
        deadline: Instant,
    ) -> anyhow::Result<Vec<LeanDiag>> {
        self.uri = uri;
        self.version = 1;
        self.header_text = header_text.to_string();
        self.local_olean_sig = local_olean_sig;
        self.current_text = content.to_string();
        self.last_full_text = content.to_string();
        self.last_file = Some(abs_file);

        let open_notif = json!({
            "jsonrpc": "2.0",
            "method": "textDocument/didOpen",
            "params": {
                "textDocument": {
                    "uri": self.uri,
                    "languageId": "lean4",
                    "version": self.version,
                    "text": content
                }
            }
        });
        self.send(&open_notif)?;
        let diags = self.wait_for_diagnostics_barrier(deadline)?;
        self.last_diags.clone_from(&diags);
        Ok(diags)
    }

    /// Warm check of arbitrary text via minimal incremental `didChange`.
    pub(super) fn check_raw_warm(
        &mut self,
        abs_file: PathBuf,
        header_line_count: usize,
        text: &str,
        update_last_full: bool,
        deadline: Instant,
    ) -> anyhow::Result<Vec<LeanDiag>> {
        let changed = self.send_incremental_change(text, header_line_count)?;
        if update_last_full {
            self.last_full_text = text.to_string();
        }
        self.last_file = Some(abs_file);
        if changed {
            let d = self.wait_for_diagnostics_barrier(deadline)?;
            self.last_diags.clone_from(&d);
            Ok(d)
        } else {
            Ok(self.last_diags.clone())
        }
    }

    /// Try fast-fail downstream `theorem`/`have` elision on a same-file edit.
    ///
    /// Returns `Ok(Some(diags))` ONLY when the edited upper region itself contains >= 1 error
    /// (`severity == 1`), skipping elaboration of all downstream proof bodies. Returns `Ok(None)`
    /// whenever elision does not apply or the upper region passed cleanly (caller must then run
    /// full or parallel-sharded verification).
    pub(super) fn try_fast_fail_elided(
        &mut self,
        abs_file: &Path,
        header_line_count: usize,
        full_content: &str,
        deadline: Instant,
    ) -> anyhow::Result<Option<(Vec<LeanDiag>, u32)>> {
        let elision_enabled =
            std::env::var_os("MEAN_NO_ELISION").as_deref() != Some(std::ffi::OsStr::new("1"));
        if !elision_enabled
            || self.last_file.as_deref() != Some(abs_file)
            || self.last_full_text.is_empty()
        {
            return Ok(None);
        }
        let Some((elided_text, cutoff_line)) =
            maybe_elide_downstream_proofs(&self.last_full_text, full_content)
        else {
            return Ok(None);
        };

        let changed = self.send_incremental_change(&elided_text, header_line_count)?;
        let mut elided_diags = if changed {
            self.wait_for_diagnostics_barrier(deadline)?
        } else {
            self.last_diags.clone()
        };
        elided_diags.retain(|d| d.line < cutoff_line);
        if elided_diags.iter().any(|d| d.severity == 1) {
            self.last_full_text = full_content.to_string();
            self.last_file = Some(abs_file.to_path_buf());
            self.last_diags.clone_from(&elided_diags);
            Ok(Some((elided_diags, cutoff_line)))
        } else {
            Ok(None)
        }
    }

    /// Zero-stall, race-free diagnostic barrier:
    /// 1. Collect `textDocument/publishDiagnostics` matching `(uri, version)` until
    ///    `$/lean/fileProgress` reports `processing: []` for `(uri, version)`.
    /// 2. Avoid `textDocument/waitForDiagnostics` (which stalls ~5s on Lean 4's idle debounce
    ///    timer after elaboration finishes); instead wait briefly (up to 120ms if no diagnostic
    ///    packet arrived yet, plus a 15ms quiet-window drain) so any trailing `publishDiagnostics`
    ///    arriving 1-5ms after `fileProgress: []` is always captured.
    fn wait_for_diagnostics_barrier(&mut self, deadline: Instant) -> anyhow::Result<Vec<LeanDiag>> {
        let mut latest_diags: Vec<LeanDiag> = Vec::new();
        let mut saw_diag_for_version = false;
        let target_uri = self.uri.clone();
        let target_version = self.version;

        'outer: loop {
            // Step 1: Wait until Lean reports `$/lean/fileProgress` with empty `processing` array.
            loop {
                let msg = self.recv_until(deadline)?;
                self.maybe_reply_server_request(&msg)?;
                let method = msg.get("method").and_then(Value::as_str).unwrap_or("");
                if method == "textDocument/publishDiagnostics" {
                    if update_matching_diagnostics(
                        &msg,
                        &target_uri,
                        target_version,
                        &mut latest_diags,
                    ) {
                        saw_diag_for_version = true;
                    }
                } else if method == "$/lean/fileProgress"
                    && is_file_progress_done(&msg, &target_uri, target_version)
                {
                    break;
                }
            }

            // Step 2: If no `publishDiagnostics` arrived yet for this version, wait up to 120ms
            // for Lean's post-progress diagnostic flush (typically arrives in 1-5ms).
            if !saw_diag_for_version {
                let wait_end = deadline.min(Instant::now() + Duration::from_millis(120));
                while let Some(msg) = self.try_recv_until(wait_end)? {
                    self.maybe_reply_server_request(&msg)?;
                    let method = msg.get("method").and_then(Value::as_str).unwrap_or("");
                    if method == "textDocument/publishDiagnostics" {
                        if update_matching_diagnostics(
                            &msg,
                            &target_uri,
                            target_version,
                            &mut latest_diags,
                        ) {
                            saw_diag_for_version = true;
                            break;
                        }
                    } else if method == "$/lean/fileProgress"
                        && is_file_progress_active(&msg, &target_uri, target_version)
                    {
                        continue 'outer;
                    }
                }
            }

            // Step 3: 15ms quiet-window drain to absorb any final diagnostic batch.
            let drain_end = deadline.min(Instant::now() + Duration::from_millis(15));
            while let Some(msg) = self.try_recv_until(drain_end)? {
                self.maybe_reply_server_request(&msg)?;
                let method = msg.get("method").and_then(Value::as_str).unwrap_or("");
                if method == "textDocument/publishDiagnostics" {
                    let _ = update_matching_diagnostics(
                        &msg,
                        &target_uri,
                        target_version,
                        &mut latest_diags,
                    );
                } else if method == "$/lean/fileProgress"
                    && is_file_progress_active(&msg, &target_uri, target_version)
                {
                    continue 'outer;
                }
            }

            break;
        }

        Ok(latest_diags)
    }
}

fn is_file_progress_active(msg: &Value, target_uri: &str, target_version: i64) -> bool {
    let Some(params) = msg.get("params") else {
        return false;
    };
    let Some(td) = params.get("textDocument") else {
        return false;
    };
    if td.get("uri").and_then(Value::as_str) != Some(target_uri) {
        return false;
    }
    if let Some(ver) = td.get("version").and_then(Value::as_i64)
        && ver != target_version
    {
        return false;
    }
    params
        .get("processing")
        .and_then(Value::as_array)
        .is_some_and(|arr| !arr.is_empty())
}

fn update_matching_diagnostics(
    msg: &Value,
    target_uri: &str,
    target_version: i64,
    latest_diags: &mut Vec<LeanDiag>,
) -> bool {
    let Some(params) = msg.get("params") else {
        return false;
    };
    if params.get("uri").and_then(Value::as_str) != Some(target_uri) {
        return false;
    }
    if let Some(ver) = params.get("version").and_then(Value::as_i64)
        && ver != target_version
    {
        return false;
    }
    if let Some(arr) = params.get("diagnostics").and_then(Value::as_array) {
        *latest_diags = parse_lsp_diagnostics(arr);
        return true;
    }
    false
}

fn is_file_progress_done(msg: &Value, target_uri: &str, target_version: i64) -> bool {
    let Some(params) = msg.get("params") else {
        return false;
    };
    let Some(doc) = params.get("textDocument") else {
        return false;
    };
    if doc.get("uri").and_then(Value::as_str) != Some(target_uri) {
        return false;
    }
    if doc.get("version").and_then(Value::as_i64) != Some(target_version) {
        return false;
    }
    params
        .get("processing")
        .and_then(Value::as_array)
        .is_some_and(Vec::is_empty)
}
