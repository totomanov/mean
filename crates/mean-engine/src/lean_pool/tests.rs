use super::cache::{CachedCheck, ContentCache};
use super::daemon::wait_for_pool_socket;
use super::format::*;
use super::pool::{PoolState, SlotMeta, select_slot_index};
use super::*;
use serde_json::{Value, json};
use std::path::Path;
use std::process::{Command, Stdio};
use std::sync::atomic::AtomicBool;
use std::time::Instant;
use xxhash_rust::xxh3::xxh3_64;

#[test]
fn split_import_header_basic_and_preserves_exact_content() {
    let src = "import Mathlib.Tactic\nimport Mathlib.Data.Nat.Basic\n\ntheorem a : 1 + 1 = 2 := by\n  omega\n";
    let (lines, header, body) = split_import_header(src);
    assert_eq!(lines, 3);
    assert_eq!(
        header,
        "import Mathlib.Tactic\nimport Mathlib.Data.Nat.Basic\n\n"
    );
    assert_eq!(body, "theorem a : 1 + 1 = 2 := by\n  omega\n");
    assert_eq!(format!("{header}{body}"), src);
}

#[test]
fn split_import_header_leading_blanks_and_crlf() {
    let src = "\r\n  \r\nimport Mathlib\r\n\r\ndef x := 42\r\n";
    let (lines, header, body) = split_import_header(src);
    assert_eq!(lines, 4);
    assert_eq!(header, "\r\n  \r\nimport Mathlib\r\n\r\n");
    assert_eq!(body, "def x := 42\r\n");
    assert_eq!(format!("{header}{body}"), src);
}

#[test]
fn split_import_header_no_imports_and_non_import_prefix() {
    let src = "def import_helper : Nat := 1\ntheorem ok : True := trivial\n";
    let (lines, header, body) = split_import_header(src);
    assert_eq!(lines, 0);
    assert_eq!(header, "");
    assert_eq!(body, src);

    let with_comment = "-- leading comment\nimport Mathlib\ntheorem t : True := trivial\n";
    let (c_lines, c_header, c_body) = split_import_header(with_comment);
    assert_eq!(c_lines, 0);
    assert_eq!(c_header, "");
    assert_eq!(c_body, with_comment);
}

#[test]
fn diagnostic_parsing_sorting_and_cli_formatting() {
    let raw = vec![
        json!({
            "range": { "start": { "line": 10, "character": 4 }, "end": { "line": 10, "character": 9 } },
            "severity": 2,
            "message": "declaration uses 'sorry'\n"
        }),
        json!({
            "range": { "start": { "line": 2, "character": 0 }, "end": { "line": 2, "character": 5 } },
            "severity": 1,
            "message": "unknown identifier 'foo'"
        }),
        json!({
            "range": { "start": { "line": 2, "character": 8 }, "end": { "line": 2, "character": 12 } },
            "severity": 3,
            "message": "Nat"
        }),
    ];

    let diags = parse_lsp_diagnostics(&raw);
    assert_eq!(diags.len(), 3);
    // Sorted by (line, col), 0-based LSP line -> 1-based CLI line, 0-based col preserved.
    assert_eq!(
        diags[0],
        LeanDiag {
            severity: 1,
            line: 3,
            col: 0,
            message: "unknown identifier 'foo'".to_string(),
        }
    );
    assert_eq!(
        diags[1],
        LeanDiag {
            severity: 3,
            line: 3,
            col: 8,
            message: "Nat".to_string(),
        }
    );
    assert_eq!(
        diags[2],
        LeanDiag {
            severity: 2,
            line: 11,
            col: 4,
            message: "declaration uses 'sorry'".to_string(),
        }
    );

    assert_eq!(exit_code_for_diags(&diags), 1);
    assert_eq!(exit_code_for_diags(&diags[1..]), 0);

    let formatted = format_diagnostics("Foo/Bar.lean", &diags);
    assert_eq!(
        formatted,
        "Foo/Bar.lean:3:0: error: unknown identifier 'foo'\n\
             Foo/Bar.lean:3:8: info: Nat\n\
             Foo/Bar.lean:11:4: warning: declaration uses 'sorry'\n"
    );

    // Cache hit display_path remapping.
    let remapped = format_diagnostics("Other/Path.lean", &diags);
    assert!(remapped.starts_with("Other/Path.lean:3:0: error:"));
}

#[test]
fn content_cache_key_and_local_olean_sig_behavior() {
    let dir = std::env::temp_dir().join(format!("mean-lean-pool-test-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(dir.join(".lake/build/lib/lean/LocalMod")).unwrap();
    std::fs::create_dir_all(dir.join("LocalMod")).unwrap();
    std::fs::write(dir.join("LocalMod/Helper.lean"), "def h := 1\n").unwrap();
    let olean = dir.join(".lake/build/lib/lean/LocalMod/Helper.olean");
    std::fs::write(&olean, b"olean-v1").unwrap();

    // Pure external import (e.g. Mathlib) => local_olean_sig must be 0.
    let pure_mathlib = "import Mathlib.Tactic\n\ntheorem t : True := trivial\n";
    let (_, mathlib_hdr, _) = split_import_header(pure_mathlib);
    assert_eq!(compute_local_olean_sig(&dir, mathlib_hdr), 0);

    // Local workspace import => non-zero sig that changes when local .olean changes.
    let with_local = "import LocalMod.Helper\n\ntheorem t : True := trivial\n";
    let (_, local_hdr, _) = split_import_header(with_local);
    let sig1 = compute_local_olean_sig(&dir, local_hdr);
    assert_ne!(sig1, 0);

    let k1 = content_cache_key(with_local, sig1);
    let k2 = content_cache_key(with_local, sig1);
    assert_eq!(k1, k2);

    // Changing content changes cache key.
    let k_diff_content = content_cache_key(
        "import LocalMod.Helper\n\ntheorem t2 : True := trivial\n",
        sig1,
    );
    assert_ne!(k1, k_diff_content);

    // Changing local .olean length/content changes local_olean_sig and cache key.
    std::fs::write(&olean, b"olean-v2-longer").unwrap();
    let sig2 = compute_local_olean_sig(&dir, local_hdr);
    assert_ne!(sig1, sig2);
    assert_ne!(k1, content_cache_key(with_local, sig2));

    // Pure Mathlib sig remains 0 even after local .olean changed.
    assert_eq!(compute_local_olean_sig(&dir, mathlib_hdr), 0);

    // ContentCache lookup & eviction sanity.
    let mut cache = ContentCache::new();
    assert_eq!(cache.len(), 0);
    cache.insert(
        k1,
        CachedCheck {
            exit_code: 0,
            diagnostics: Vec::new(),
            error_goal: None,
            autofix_hint: None,
            autofix_hints: Vec::new(),
        },
    );
    assert_eq!(cache.len(), 1);
    assert_eq!(cache.get(k1).map(|c| c.exit_code), Some(0));

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn pool_socket_path_is_deterministic_and_formatted() {
    let p = Path::new("/tmp/mean-lean-pool-nonexistent-demo-proj");
    let s1 = pool_socket_path(p);
    let s2 = pool_socket_path(p);
    assert_eq!(s1, s2);
    let s_str = s1.to_string_lossy();
    assert!(s_str.starts_with("/tmp/mean-lean-pool-"));
    assert!(s_str.ends_with(".sock"));
}

#[cfg(unix)]
#[test]
fn daemon_cold_cache_warm_status_and_shutdown_with_mock_lsp() {
    use std::os::unix::fs::PermissionsExt;

    // Skip gracefully if python3 is unavailable in the test environment.
    if Command::new("python3")
        .arg("--version")
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .status()
        .is_err()
    {
        return;
    }

    let dir = std::env::temp_dir().join(format!("mean-lean-pool-e2e-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();

    let fake_lake = dir.join("fake-lake");
    let script = r#"#!/usr/bin/env python3
import json, sys

def read_msg():
    cl = None
    while True:
        line = sys.stdin.buffer.readline()
        if not line:
            return None
        s = line.decode("utf-8").strip()
        if not s:
            if cl is not None:
                break
            continue
        if s.lower().startswith("content-length:"):
            cl = int(s.split(":", 1)[1].strip())
    body = sys.stdin.buffer.read(cl)
    return json.loads(body.decode("utf-8"))

def send_msg(obj):
    data = json.dumps(obj).encode("utf-8")
    sys.stdout.buffer.write(f"Content-Length: {len(data)}\r\n\r\n".encode("utf-8") + data)
    sys.stdout.buffer.flush()

def pos_to_offset(text, line, char):
    lines = text.splitlines(keepends=True)
    if line == len(lines):
        return len(text)
    offset = sum(len(l) for l in lines[:line])
    target_line = lines[line]
    u16 = 0
    for idx, ch in enumerate(target_line):
        if u16 == char:
            return offset + idx
        u16 += len(ch.encode("utf-16-le")) // 2
    return offset + len(target_line)

doc_text = ""
doc_uri = ""
doc_ver = 0

while True:
    msg = read_msg()
    if msg is None:
        break
    method = msg.get("method")
    if method == "initialize":
        send_msg({"jsonrpc": "2.0", "id": msg["id"], "result": {"capabilities": {}}})
    elif method == "textDocument/didOpen":
        td = msg["params"]["textDocument"]
        doc_uri = td["uri"]
        doc_ver = td["version"]
        doc_text = td["text"]
        diags = []
        if "BAD_SYM" in doc_text:
            for idx, ln in enumerate(doc_text.splitlines()):
                if "BAD_SYM" in ln:
                    diags.append({
                        "range": {"start": {"line": idx, "character": ln.index("BAD_SYM")}, "end": {"line": idx, "character": ln.index("BAD_SYM") + 7}},
                        "severity": 1,
                        "message": "unknown identifier 'BAD_SYM'"
                    })
        send_msg({"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics",
                  "params": {"uri": doc_uri, "version": doc_ver, "diagnostics": diags}})
        send_msg({"jsonrpc": "2.0", "method": "$/lean/fileProgress",
                  "params": {"textDocument": {"uri": doc_uri, "version": doc_ver}, "processing": []}})
    elif method == "textDocument/didChange":
        td = msg["params"]["textDocument"]
        doc_ver = td["version"]
        ch = msg["params"]["contentChanges"][0]
        rng = ch["range"]
        s_off = pos_to_offset(doc_text, rng["start"]["line"], rng["start"]["character"])
        e_off = pos_to_offset(doc_text, rng["end"]["line"], rng["end"]["character"])
        doc_text = doc_text[:s_off] + ch["text"] + doc_text[e_off:]
        diags = []
        if "BAD_SYM" in doc_text:
            for idx, ln in enumerate(doc_text.splitlines()):
                if "BAD_SYM" in ln:
                    diags.append({
                        "range": {"start": {"line": idx, "character": ln.index("BAD_SYM")}, "end": {"line": idx, "character": ln.index("BAD_SYM") + 7}},
                        "severity": 1,
                        "message": "unknown identifier 'BAD_SYM'"
                    })
        send_msg({"jsonrpc": "2.0", "method": "textDocument/publishDiagnostics",
                  "params": {"uri": doc_uri, "version": doc_ver, "diagnostics": diags}})
        send_msg({"jsonrpc": "2.0", "method": "$/lean/fileProgress",
                  "params": {"textDocument": {"uri": doc_uri, "version": doc_ver}, "processing": []}})
    elif method == "textDocument/waitForDiagnostics":
        send_msg({"jsonrpc": "2.0", "id": msg["id"], "result": {}})
"#;
    std::fs::write(&fake_lake, script).unwrap();
    let mut perms = std::fs::metadata(&fake_lake).unwrap().permissions();
    perms.set_mode(0o755);
    std::fs::set_permissions(&fake_lake, perms).unwrap();

    let file_a = dir.join("A.lean");
    let file_b = dir.join("B.lean");
    std::fs::write(&file_a, "import Mathlib\n\ntheorem ok : True := trivial\n").unwrap();
    std::fs::write(&file_b, "import Mathlib\n\ntheorem bad := BAD_SYM\n").unwrap();

    let d_root = dir.clone();
    let d_lake = fake_lake.clone();
    let d_lean = fake_lake.clone();
    let handle = std::thread::spawn(move || run_pool_daemon(&d_root, &d_lake, &d_lean, 60));

    let sock = pool_socket_path(&dir);
    let _ = wait_for_pool_socket(&sock, Duration::from_secs(3)).unwrap();

    // 1. Cold check on A.lean.
    let r1 = check_file_via_pool(&dir, &file_a, "A.lean", &fake_lake, &fake_lake, 15).unwrap();
    assert_eq!(r1.path, "cold_lsp");
    assert_eq!(r1.exit_code, 0);
    assert_eq!(r1.stdout, "");

    // 2. Cache hit on identical content with remapped display_path.
    let r2 =
        check_file_via_pool(&dir, &file_a, "Alias/A.lean", &fake_lake, &fake_lake, 15).unwrap();
    assert_eq!(r2.path, "cache_hit");
    assert_eq!(r2.exit_code, 0);

    // 3. Warm header-sharing check on B.lean (identical `import Mathlib\n\n` header).
    let r3 = check_file_via_pool(&dir, &file_b, "B.lean", &fake_lake, &fake_lake, 15).unwrap();
    assert_eq!(r3.path, "warm_lsp");
    assert_eq!(r3.exit_code, 1);
    assert_eq!(r3.diagnostics.len(), 1);
    assert_eq!(r3.diagnostics[0].line, 3);
    assert_eq!(r3.diagnostics[0].col, 15);
    assert_eq!(
        r3.stdout,
        "B.lean:3:15: error: unknown identifier 'BAD_SYM'\n"
    );

    // 4. Cache hit on B.lean remaps display_path in formatted stdout.
    let r4 =
        check_file_via_pool(&dir, &file_b, "Renamed/B.lean", &fake_lake, &fake_lake, 15).unwrap();
    assert_eq!(r4.path, "cache_hit");
    assert_eq!(r4.exit_code, 1);
    assert_eq!(
        r4.stdout,
        "Renamed/B.lean:3:15: error: unknown identifier 'BAD_SYM'\n"
    );

    // 5. Status check.
    let st = pool_status(&dir).expect("expected live pool status");
    assert_eq!(st.workers, 1);
    assert_eq!(st.cache_entries, 2);
    assert_eq!(st.checks_served, 4);
    assert_eq!(st.warm_hits, 1);
    assert_eq!(st.cache_hits, 2);

    // 6. Clean shutdown unlinks socket.
    assert!(stop_pool_daemon(&dir));
    handle.join().unwrap().unwrap();
    assert!(!sock.exists());
    assert!(pool_status(&dir).is_none());

    let _ = std::fs::remove_dir_all(&dir);
}

/// Reference LSP incremental edit applier (0-based lines, UTF-16 code-unit columns).
/// Panics if either `(line, character)` position is out of bounds or splits a UTF-16 pair.
fn lsp_pos_to_byte_offset(text: &str, line: u32, character: u32) -> usize {
    let lines: Vec<&str> = text.split_inclusive('\n').collect();
    let line_idx = line as usize;
    if line_idx == lines.len() {
        assert_eq!(
            character, 0,
            "EOF line {line} must have character 0, got {character}"
        );
        assert!(
            text.is_empty() || text.ends_with('\n'),
            "line {line} == lines.len() is only valid for empty text or text ending with '\\n'"
        );
        return text.len();
    }
    assert!(
        line_idx < lines.len(),
        "line {line} out of bounds for {} lines",
        lines.len()
    );
    let line_start_byte: usize = lines[..line_idx].iter().map(|l| l.len()).sum();
    let line_body = lines[line_idx].trim_end_matches('\n');
    let mut u16_col = 0u32;
    for (byte_idx, ch) in line_body.char_indices() {
        if u16_col == character {
            return line_start_byte + byte_idx;
        }
        u16_col += ch.len_utf16() as u32;
    }
    assert_eq!(
        u16_col, character,
        "character {character} out of bounds (or mid-surrogate) for line {line} (utf16 len {u16_col})"
    );
    line_start_byte + line_body.len()
}

fn apply_lsp_edit(
    old: &str,
    start_l: u32,
    start_c: u32,
    end_l: u32,
    end_c: u32,
    text: &str,
) -> String {
    let start_byte = lsp_pos_to_byte_offset(old, start_l, start_c);
    let end_byte = lsp_pos_to_byte_offset(old, end_l, end_c);
    assert!(
        start_byte <= end_byte,
        "invalid LSP range: start ({start_l},{start_c}) -> {start_byte} > end ({end_l},{end_c}) -> {end_byte}"
    );
    let mut out = String::with_capacity(old.len() - (end_byte - start_byte) + text.len());
    out.push_str(&old[..start_byte]);
    out.push_str(text);
    out.push_str(&old[end_byte..]);
    out
}

fn assert_incremental_roundtrip(
    old: &str,
    new: &str,
    min_prefix: usize,
) -> (u32, u32, u32, u32, String) {
    let edit = compute_incremental_change(old, new, min_prefix)
        .expect("expected Some incremental edit for differing texts");
    let applied = apply_lsp_edit(old, edit.0, edit.1, edit.2, edit.3, &edit.4);
    assert_eq!(
        applied, new,
        "apply_lsp_edit mismatch for edit {edit:?}\nold: {old:?}\nnew: {new:?}"
    );
    edit
}

#[test]
fn incremental_change_identical_returns_none() {
    assert_eq!(compute_incremental_change("", "", 0), None);
    assert_eq!(
        compute_incremental_change(
            "import Mathlib\n\ndef x := 1\n",
            "import Mathlib\n\ndef x := 1\n",
            2
        ),
        None
    );
    assert_eq!(
        compute_incremental_change(
            "import Mathlib\ndef x := 1",
            "import Mathlib\ndef x := 1",
            1
        ),
        None
    );
}

#[test]
fn incremental_change_single_line_middle_of_50_line_file() {
    let mut old_lines = vec!["import Mathlib\n".to_string(), "\n".to_string()];
    for i in 0..48 {
        old_lines.push(format!("theorem t_{i} : {i} = {i} := rfl\n"));
    }
    let mut new_lines = old_lines.clone();
    // Edit line 37 (0-based) well below header_line_count == 2.
    new_lines[37] = "theorem t_35 : 35 + 0 = 35 := by omega\n".to_string();

    let old = old_lines.concat();
    let new = new_lines.concat();
    let (sl, sc, el, ec, rep) = assert_incremental_roundtrip(&old, &new, 2);

    // Must start at the exact edited line (37), NOT header_line_count (2)!
    assert_eq!(sl, 37);
    assert_eq!(sc, 0);
    assert_eq!(el, 38);
    assert_eq!(ec, 0);
    assert_eq!(rep, "theorem t_35 : 35 + 0 = 35 := by omega\n");
}

#[test]
fn incremental_change_end_of_file_with_and_without_trailing_newline() {
    // With trailing '\n'.
    let old_nl = "import Mathlib\n\ntheorem a : True := trivial\ntheorem b : True := trivial\n";
    let new_nl = "import Mathlib\n\ntheorem a : True := trivial\ntheorem b : True := by trivial\n";
    let (sl, sc, el, ec, rep) = assert_incremental_roundtrip(old_nl, new_nl, 2);
    assert_eq!((sl, sc, el, ec), (3, 0, 4, 0));
    assert_eq!(rep, "theorem b : True := by trivial\n");

    // Without trailing '\n'.
    let old_no_nl = "import Mathlib\n\ntheorem a : True := trivial\ntheorem b : True := trivial";
    let new_no_nl = "import Mathlib\n\ntheorem a : True := trivial\ntheorem b : True := by trivial";
    let (sl, sc, el, ec, rep) = assert_incremental_roundtrip(old_no_nl, new_no_nl, 2);
    assert_eq!(sl, 3);
    assert_eq!(sc, 0);
    assert_eq!(el, 3);
    assert_eq!(
        ec,
        "theorem b : True := trivial".encode_utf16().count() as u32
    );
    assert_eq!(rep, "theorem b : True := by trivial");

    // Adding / removing trailing newline on final line.
    let _ = assert_incremental_roundtrip(old_no_nl, old_nl, 2);
    let _ = assert_incremental_roundtrip(old_nl, old_no_nl, 2);

    // Appending lines when old_text has no trailing '\n' (including duplicate last line).
    let _ = assert_incremental_roundtrip("L0\nL1", "L0\nL1\nL2", 0);
    let _ = assert_incremental_roundtrip("L0\nL1", "L0\nL1\nL1", 0);
    let _ = assert_incremental_roundtrip("L0\nL1\n", "L0\nL1\nL2", 0);
}

#[test]
fn incremental_change_multiline_insertion_deletion_and_empty_edges() {
    let base = "import Mathlib\n\ndef a := 1\ndef b := 2\ndef c := 3\n";
    let inserted =
        "import Mathlib\n\ndef a := 1\ndef b1 := 10\ndef b2 := 20\ndef b := 2\ndef c := 3\n";
    let (sl, sc, el, ec, rep) = assert_incremental_roundtrip(base, inserted, 2);
    assert_eq!((sl, sc, el, ec), (3, 0, 3, 0));
    assert_eq!(rep, "def b1 := 10\ndef b2 := 20\n");

    let deleted = "import Mathlib\n\ndef a := 1\ndef c := 3\n";
    let (sl, sc, el, ec, rep) = assert_incremental_roundtrip(inserted, deleted, 2);
    assert_eq!((sl, sc, el, ec), (3, 0, 6, 0));
    assert_eq!(rep, "");

    // Empty <-> non-empty transitions.
    let _ = assert_incremental_roundtrip("", "def x := 1\n", 0);
    let _ = assert_incremental_roundtrip("def x := 1\n", "", 0);
    let _ = assert_incremental_roundtrip("def x := 1", "", 0);
    let _ = assert_incremental_roundtrip("L0\nL1", "L0\n", 0);
}

#[test]
fn incremental_change_unicode_math_last_line_without_trailing_newline() {
    // BMP math symbols (3 UTF-8 bytes, 1 UTF-16 unit each) plus astral double-struck `𝕏`
    // (4 UTF-8 bytes, 2 UTF-16 code units) on the last line with NO trailing '\n'.
    let old_last = "theorem sum_le : ∀ (f : ℕ → ℝ), ∑ i ∈ {0}, f i ≤ f 0 -- 𝕏";
    let new_last = "theorem sum_le : ∀ (f : ℕ → ℝ), ∑ i ∈ {0}, f i ≤ f 0 := by simp -- 𝕏";
    let old = format!("import Mathlib\n\n{old_last}");
    let new = format!("import Mathlib\n\n{new_last}");

    let (sl, sc, el, ec, rep) = assert_incremental_roundtrip(&old, &new, 2);
    assert_eq!(sl, 2);
    assert_eq!(sc, 0);
    assert_eq!(el, 2);
    let expected_u16 = old_last.encode_utf16().count() as u32;
    assert_ne!(
        expected_u16 as usize,
        old_last.len(),
        "test line must have multi-byte UTF-8"
    );
    assert_ne!(
        expected_u16 as usize,
        old_last.chars().count(),
        "test line must include a UTF-16 surrogate pair"
    );
    assert_eq!(ec, expected_u16);
    assert_eq!(rep, new_last);
}

#[test]
fn incremental_change_cross_file_swap_starts_at_header_line_count() {
    let old = "import Mathlib\n\ntheorem alpha : 1 + 1 = 2 := rfl\n";
    let new = "import Mathlib\n\ntheorem beta : 2 + 2 = 4 := by omega\n";
    let (header_line_count, old_hdr, _) = split_import_header(old);
    let (new_hdr_lines, new_hdr, _) = split_import_header(new);
    assert_eq!(header_line_count, 2);
    assert_eq!(new_hdr_lines, 2);
    assert_eq!(old_hdr, new_hdr);

    let (sl, sc, el, ec, rep) = assert_incremental_roundtrip(old, new, header_line_count);
    assert_eq!(sl, header_line_count as u32);
    assert_eq!(sc, 0);
    assert_eq!(el, 3);
    assert_eq!(ec, 0);
    assert_eq!(rep, "theorem beta : 2 + 2 = 4 := by omega\n");
}

#[test]
fn same_file_worker_affinity_slot_selection_and_lease_updates() {
    let hdr_mathlib = "import Mathlib\n\n";
    let hash_mathlib = xxh3_64(hdr_mathlib.as_bytes());
    let hdr_other = "import Init\n\n";
    let hash_other = xxh3_64(hdr_other.as_bytes());

    let file_a = PathBuf::from("/proj/A.lean");
    let file_b = PathBuf::from("/proj/B.lean");
    let file_c = PathBuf::from("/proj/C.lean");

    let metas = vec![
        SlotMeta {
            in_use: false,
            occupied: true,
            header_hash: hash_mathlib,
            header_text: hdr_mathlib.to_string(),
            local_olean_sig: 0,
            last_file: Some(file_a.clone()),
            last_file_lines: 200,
            last_used_seq: 1,
        },
        SlotMeta {
            in_use: false,
            occupied: true,
            header_hash: hash_mathlib,
            header_text: hdr_mathlib.to_string(),
            local_olean_sig: 0,
            last_file: Some(file_b.clone()),
            last_file_lines: 250,
            last_used_seq: 10,
        },
        SlotMeta::default(), // empty slot
        SlotMeta {
            in_use: false,
            occupied: true,
            header_hash: hash_other,
            header_text: hdr_other.to_string(),
            local_olean_sig: 0,
            last_file: Some(file_c.clone()),
            last_file_lines: 100,
            last_used_seq: 5,
        },
    ];

    // Priority 1: A.lean prefers slot 0 (same file) even though slot 1 is more recently used.
    assert_eq!(
        select_slot_index(&metas, &file_a, 200, false, hash_mathlib, hdr_mathlib, 0),
        Some(0)
    );
    // Priority 1: B.lean picks slot 1.
    assert_eq!(
        select_slot_index(&metas, &file_b, 250, false, hash_mathlib, hdr_mathlib, 0),
        Some(1)
    );
    // Priority 3 (sticky protection): Unseen substantial file C.lean (180 lines) prefers empty
    // slot 2 instead of wiping A.lean or B.lean's warm tactic snapshots!
    assert_eq!(
        select_slot_index(&metas, &file_c, 180, false, hash_mathlib, hdr_mathlib, 0),
        Some(2)
    );
    // Tiny file (20 lines) or scratch (`--stdin`) reuses LRU matching-header slot 0 (NOT MRU slot 1!).
    assert_eq!(
        select_slot_index(&metas, &file_c, 20, false, hash_mathlib, hdr_mathlib, 0),
        Some(0)
    );
    assert_eq!(
        select_slot_index(&metas, &file_c, 0, true, hash_mathlib, hdr_mathlib, 0),
        Some(0)
    );
    // Pre-warmed spare (`last_file: None`) in slot 2 wins Priority 2 for BOTH new files and `--stdin`!
    let mut with_spare = metas.clone();
    with_spare[2] = SlotMeta {
        in_use: false,
        occupied: true,
        header_hash: hash_mathlib,
        header_text: hdr_mathlib.to_string(),
        local_olean_sig: 0,
        last_file: None,
        last_file_lines: 0,
        last_used_seq: 3,
    };
    assert_eq!(
        select_slot_index(
            &with_spare,
            &file_c,
            180,
            false,
            hash_mathlib,
            hdr_mathlib,
            0
        ),
        Some(2)
    );
    assert_eq!(
        select_slot_index(&with_spare, &file_c, 0, true, hash_mathlib, hdr_mathlib, 0),
        Some(2)
    );
    // Mismatched local_olean_sig cannot reuse slot 0 even for same file; picks empty slot 2.
    assert_eq!(
        select_slot_index(&metas, &file_a, 200, false, hash_mathlib, hdr_mathlib, 999),
        Some(2)
    );

    // When slot 0 (same file) is busy, A.lean falls back to empty slot 2 (sticky) or idle slot 1 if tiny.
    let mut busy_metas = metas.clone();
    busy_metas[0].in_use = true;
    assert_eq!(
        select_slot_index(
            &busy_metas,
            &file_a,
            20,
            false,
            hash_mathlib,
            hdr_mathlib,
            0
        ),
        Some(1)
    );

    // Priority 5b: When all slots are occupied with non-matching headers, evicts LRU idle slot.
    let mut full_metas = metas;
    full_metas[2] = SlotMeta {
        in_use: false,
        occupied: true,
        header_hash: hash_other,
        header_text: hdr_other.to_string(),
        local_olean_sig: 42,
        last_file: Some(PathBuf::from("/proj/D.lean")),
        last_file_lines: 100,
        last_used_seq: 20,
    };
    let hdr_fresh = "import Std\n\n";
    let hash_fresh = xxh3_64(hdr_fresh.as_bytes());
    assert_eq!(
        select_slot_index(&full_metas, &file_c, 100, false, hash_fresh, hdr_fresh, 0),
        Some(0) // last_used_seq == 1 is the oldest idle slot
    );

    // Exercise PoolState::acquire_slot + SlotLease Drop persistence of `last_file`.
    let pool = PoolState::new(
        PathBuf::from("/proj"),
        PathBuf::from("/usr/bin/lake"),
        PathBuf::from("/usr/bin/lean"),
        PathBuf::from("/tmp/test-affinity.sock"),
        Arc::new(AtomicBool::new(false)),
    );
    let deadline = Instant::now() + Duration::from_secs(5);

    // Occupy slot 0 with A.lean and slot 1 with B.lean concurrently so both slots get populated.
    let mut lease_a = pool
        .acquire_slot(&file_a, 200, false, hash_mathlib, hdr_mathlib, 0, deadline)
        .unwrap();
    let mut lease_b = pool
        .acquire_slot(&file_b, 200, false, hash_mathlib, hdr_mathlib, 0, deadline)
        .unwrap();
    assert_ne!(lease_a.slot_idx, lease_b.slot_idx);
    let slot_a = lease_a.slot_idx;
    let slot_b = lease_b.slot_idx;

    lease_a.set_worker_meta(
        hash_mathlib,
        hdr_mathlib.to_string(),
        0,
        Some(file_a.clone()),
        200,
    );
    drop(lease_a);
    lease_b.set_worker_meta(
        hash_mathlib,
        hdr_mathlib.to_string(),
        0,
        Some(file_b.clone()),
        200,
    );
    drop(lease_b);

    // Now B.lean was released most recently, yet re-acquiring for A.lean must pick `slot_a`.
    let reacquired_a = pool
        .acquire_slot(&file_a, 200, false, hash_mathlib, hdr_mathlib, 0, deadline)
        .unwrap();
    assert_eq!(reacquired_a.slot_idx, slot_a);
    drop(reacquired_a);

    // Re-acquiring for B.lean must pick `slot_b`.
    let reacquired_b = pool
        .acquire_slot(&file_b, 200, false, hash_mathlib, hdr_mathlib, 0, deadline)
        .unwrap();
    assert_eq!(reacquired_b.slot_idx, slot_b);
    drop(reacquired_b);
}

#[test]
fn plain_goal_parsing_and_truncation() {
    assert_eq!(parse_plain_goal_result(&Value::Null), None);
    assert_eq!(
        parse_plain_goal_result(&json!({ "rendered": "no goals" })),
        None
    );

    let goals_val = json!({
        "goals": ["x y : ℝ\nh : x ≤ y\n⊢ x ^ 2 + y ^ 2 ≥ 0"],
        "rendered": "```lean\nignored\n```"
    });
    assert_eq!(
        parse_plain_goal_result(&goals_val).as_deref(),
        Some("x y : ℝ\nh : x ≤ y\n⊢ x ^ 2 + y ^ 2 ≥ 0")
    );

    let rendered_only = json!({
        "rendered": "```lean\nn : ℕ\n⊢ n + 0 = n\n```"
    });
    assert_eq!(
        parse_plain_goal_result(&rendered_only).as_deref(),
        Some("n : ℕ\n⊢ n + 0 = n")
    );

    // Long goal truncated cleanly at PLAIN_GOAL_MAX_LINES.
    let many_lines = (0..25)
        .map(|i| format!("h{i} : ℕ"))
        .collect::<Vec<_>>()
        .join("\n");
    let parsed = parse_plain_goal_result(&json!({ "goals": [many_lines] })).unwrap();
    assert!(parsed.lines().count() <= PLAIN_GOAL_MAX_LINES + 1);
    assert!(parsed.ends_with("..."));
}
