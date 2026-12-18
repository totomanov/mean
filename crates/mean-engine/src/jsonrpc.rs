//! `Content-Length` framed JSON-RPC 2.0 transport helpers shared by the Lean
//! LSP pool and the stdio MCP server.

use anyhow::Result;
use serde_json::Value;
use std::io::{BufRead, Write};
use std::path::Path;

/// Read a single `Content-Length`-framed JSON-RPC 2.0 message from `reader`.
///
/// Returns `Ok(None)` on clean EOF before a message body begins.
pub fn read_message<R: BufRead>(reader: &mut R) -> Result<Option<Value>> {
    let mut line_buf = String::with_capacity(64);
    read_message_with_buf(reader, &mut line_buf)
}

/// Read a single `Content-Length`-framed JSON-RPC 2.0 message, reusing
/// `line_buf` across calls to avoid per-header heap allocations.
pub fn read_message_with_buf<R: BufRead>(
    reader: &mut R,
    line_buf: &mut String,
) -> Result<Option<Value>> {
    let mut content_length: Option<usize> = None;

    loop {
        line_buf.clear();
        let n = reader.read_line(line_buf)?;
        if n == 0 {
            return Ok(None);
        }
        let trimmed = line_buf.trim();
        if trimmed.is_empty() {
            if content_length.is_some() {
                break;
            }
            continue;
        }
        if let Some((k, v)) = trimmed.split_once(':')
            && k.trim().eq_ignore_ascii_case("Content-Length")
            && let Ok(len) = v.trim().parse::<usize>()
        {
            content_length = Some(len);
        }
    }

    let len = content_length.unwrap_or(0);
    if len == 0 {
        return Ok(None);
    }
    let mut body = vec![0u8; len];
    reader.read_exact(&mut body)?;
    let val: Value = serde_json::from_slice(&body)?;
    Ok(Some(val))
}

/// Write a single `Content-Length`-framed JSON-RPC 2.0 message and flush.
pub fn write_message<W: Write>(writer: &mut W, msg: &Value) -> Result<()> {
    let payload = serde_json::to_string(msg)?;
    write!(
        writer,
        "Content-Length: {}\r\n\r\n{}",
        payload.len(),
        payload
    )?;
    writer.flush()?;
    Ok(())
}

/// Convert a filesystem path to a canonical `file://` URI for Lean's LSP server.
#[must_use]
pub fn path_to_uri(path: &Path) -> String {
    let abs = std::fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
    format!("file://{}", abs.to_string_lossy().replace(' ', "%20"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use serde_json::json;
    use std::io::Cursor;

    #[test]
    fn roundtrip_framed_message() {
        let mut wire = Vec::new();
        let msg = json!({"jsonrpc": "2.0", "id": 1, "method": "ping"});
        write_message(&mut wire, &msg).expect("write");

        let mut cursor = Cursor::new(wire);
        let decoded = read_message(&mut cursor).expect("read").expect("some");
        assert_eq!(decoded, msg);
        assert!(read_message(&mut cursor).expect("eof").is_none());
    }
}
