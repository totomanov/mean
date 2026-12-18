//! Stdio MCP server with 11 tools for Lean checks, proof repair, search, and
//! telemetry. Accepts NDJSON and `Content-Length` framing.

use crate::enrich::enrich_lean_output_with_goal;
use crate::jsonrpc::write_message;
use crate::lean_pool::{check_content_via_pool, check_file_via_pool_with_options};
use crate::proof_ops::{analyze_skeleton, race_plans};
use crate::search::{LocalHypergraph, radar_for_file, search_with_mmap_cache};
use crate::telemetry::load_summary;
use crate::{find_project_root, find_real_binary};
use serde_json::{Value, json};
use std::io::{self, BufRead, Write};
use std::path::{Path, PathBuf};

const MCP_PROTOCOL_VERSION: &str = "2024-11-05";

/// In-process MCP server state machine.
#[derive(Debug)]
pub struct McpServer {
    default_project: PathBuf,
    shutdown: bool,
}

impl McpServer {
    /// Create a new MCP server rooted at `project_root`.
    #[must_use]
    pub fn new(project_root: &Path) -> Self {
        let root = find_project_root(project_root);
        Self {
            default_project: root,
            shutdown: false,
        }
    }

    /// Handle one JSON-RPC 2.0 request and return an optional response.
    pub fn handle_message(&mut self, msg: &Value) -> Option<Value> {
        let method = msg.get("method").and_then(Value::as_str).unwrap_or("");
        let id = msg.get("id").cloned();
        let params = msg.get("params").cloned().unwrap_or(Value::Null);

        match method {
            "initialize" => Some(jsonrpc_ok(
                id,
                &json!({
                    "protocolVersion": MCP_PROTOCOL_VERSION,
                    "capabilities": { "tools": {} },
                    "serverInfo": {
                        "name": "mean",
                        "version": env!("CARGO_PKG_VERSION")
                    }
                }),
            )),
            "notifications/initialized" | "initialized" => None,
            "ping" => Some(jsonrpc_ok(id, &json!({}))),
            "shutdown" => {
                self.shutdown = true;
                Some(jsonrpc_ok(id, &Value::Null))
            }
            "tools/list" => Some(jsonrpc_ok(id, &json!({ "tools": tool_definitions() }))),
            "tools/call" => Some(self.handle_tool_call(id, &params)),
            _ => id.map(|req_id| {
                jsonrpc_err(Some(req_id), -32601, &format!("method not found: {method}"))
            }),
        }
    }

    fn resolve_project(&self, args: &Value, file: Option<&Path>) -> PathBuf {
        if let Some(p) = args.get("project").and_then(Value::as_str) {
            return find_project_root(Path::new(p));
        }
        if let Some(f) = file {
            return find_project_root(f);
        }
        self.default_project.clone()
    }

    fn handle_tool_call(&self, id: Option<Value>, params: &Value) -> Value {
        let name = params.get("name").and_then(Value::as_str).unwrap_or("");
        let args = params
            .get("arguments")
            .cloned()
            .unwrap_or_else(|| json!({}));

        let result = match name {
            "lean_check" => self.tool_check(&args),
            "lean_check_stdin" => self.tool_check_stdin(&args),
            "lean_fix" => self.tool_fix_or_fill(&args, false),
            "lean_fill" => self.tool_fix_or_fill(&args, true),
            "lean_search" => self.tool_search(&args),
            "lean_radar" => self.tool_radar(&args),
            "lean_skeleton" => self.tool_skeleton(&args),
            "lean_race" => self.tool_race(&args),
            "lean_find_uses" => self.tool_find_uses(&args),
            "lean_expand_cone" => self.tool_expand_cone(&args),
            "lean_stats" => self.tool_stats(),
            other => Err(anyhow::anyhow!("unknown tool `{other}`")),
        };

        match result {
            Ok(payload) => jsonrpc_ok(
                id,
                &json!({
                    "content": [{
                        "type": "text",
                        "text": serde_json::to_string_pretty(&payload).unwrap_or_default()
                    }],
                    "isError": false
                }),
            ),
            Err(err) => jsonrpc_ok(
                id,
                &json!({
                    "content": [{
                        "type": "text",
                        "text": format!("error: {err:#}")
                    }],
                    "isError": true
                }),
            ),
        }
    }

    fn tool_check(&self, args: &Value) -> anyhow::Result<Value> {
        let file_s = args
            .get("file")
            .and_then(Value::as_str)
            .ok_or_else(|| anyhow::anyhow!("missing required argument `file`"))?;
        let file = PathBuf::from(file_s);
        let project = self.resolve_project(args, Some(&file));
        let auto_heal = args
            .get("auto_heal")
            .and_then(Value::as_bool)
            .unwrap_or(false);
        let real_lake = find_real_binary("lake")?;
        let real_lean = find_real_binary("lean")?;
        let res = check_file_via_pool_with_options(
            &project, &file, file_s, &real_lake, &real_lean, 60, auto_heal, false,
        )?;
        let enrich = enrich_lean_output_with_goal(
            &project,
            Some(&file),
            &res.stdout,
            &res.stderr,
            res.exit_code,
            res.error_goal.as_deref(),
        );
        Ok(json!({
            "exit_code": res.exit_code,
            "path": res.path,
            "elapsed_ms": res.elapsed_ms,
            "stdout": res.stdout,
            "stderr": res.stderr,
            "hints": enrich.hint_block,
            "autofix_hint": res.autofix_hint,
            "autofix_hints": res.autofix_hints,
            "applied_fixes": res.applied_fixes,
        }))
    }

    fn tool_check_stdin(&self, args: &Value) -> anyhow::Result<Value> {
        let content = args
            .get("content")
            .and_then(Value::as_str)
            .ok_or_else(|| anyhow::anyhow!("missing required argument `content`"))?;
        let project = self.resolve_project(args, None);
        let real_lake = find_real_binary("lake")?;
        let real_lean = find_real_binary("lean")?;
        let res = check_content_via_pool(&project, content, "<stdin>", &real_lake, &real_lean, 60)?;
        Ok(json!({
            "exit_code": res.exit_code,
            "path": res.path,
            "elapsed_ms": res.elapsed_ms,
            "stdout": res.stdout,
            "stderr": res.stderr,
        }))
    }

    fn tool_fix_or_fill(&self, args: &Value, fill_sorries: bool) -> anyhow::Result<Value> {
        let file_s = args
            .get("file")
            .and_then(Value::as_str)
            .ok_or_else(|| anyhow::anyhow!("missing required argument `file`"))?;
        let file = PathBuf::from(file_s);
        let project = self.resolve_project(args, Some(&file));
        let real_lake = find_real_binary("lake")?;
        let real_lean = find_real_binary("lean")?;
        let res = check_file_via_pool_with_options(
            &project,
            &file,
            file_s,
            &real_lake,
            &real_lean,
            90,
            true,
            fill_sorries,
        )?;
        Ok(json!({
            "exit_code": res.exit_code,
            "path": res.path,
            "elapsed_ms": res.elapsed_ms,
            "applied_fixes": res.applied_fixes,
            "autofix_hints": res.autofix_hints,
            "stdout": res.stdout,
            "stderr": res.stderr,
        }))
    }

    fn tool_search(&self, args: &Value) -> anyhow::Result<Value> {
        let query = args
            .get("query")
            .and_then(Value::as_str)
            .ok_or_else(|| anyhow::anyhow!("missing required argument `query`"))?;
        let limit = args
            .get("limit")
            .and_then(Value::as_u64)
            .map_or(15, |n| usize::try_from(n).unwrap_or(15));
        let project = self.resolve_project(args, None);
        let (resp, source) = search_with_mmap_cache(&project, query, limit)?;
        Ok(json!({
            "source": source,
            "query": resp.query,
            "total_searched": resp.total_searched,
            "elapsed_ms": resp.elapsed_ms,
            "hits": resp.hits,
        }))
    }

    fn tool_radar(&self, args: &Value) -> anyhow::Result<Value> {
        let file_s = args
            .get("file")
            .and_then(Value::as_str)
            .ok_or_else(|| anyhow::anyhow!("missing required argument `file`"))?;
        let file = PathBuf::from(file_s);
        let limit = args
            .get("limit")
            .and_then(Value::as_u64)
            .map_or(8, |n| usize::try_from(n).unwrap_or(8));
        let project = self.resolve_project(args, Some(&file));
        let report = radar_for_file(&project, &file, limit)?;
        Ok(serde_json::to_value(report)?)
    }

    fn tool_skeleton(&self, args: &Value) -> anyhow::Result<Value> {
        let file_s = args
            .get("file")
            .and_then(Value::as_str)
            .ok_or_else(|| anyhow::anyhow!("missing required argument `file`"))?;
        let file = PathBuf::from(file_s);
        let apply = args.get("apply").and_then(Value::as_bool).unwrap_or(false);
        let limit = args
            .get("limit")
            .and_then(Value::as_u64)
            .map_or(5, |n| usize::try_from(n).unwrap_or(5));
        let project = self.resolve_project(args, Some(&file));
        let real_lake = find_real_binary("lake")?;
        let real_lean = find_real_binary("lean")?;
        let report = analyze_skeleton(&project, &file, &real_lake, &real_lean, apply, limit, 90)?;
        Ok(serde_json::to_value(report)?)
    }

    fn tool_race(&self, args: &Value) -> anyhow::Result<Value> {
        let files: Vec<PathBuf> = args
            .get("files")
            .and_then(Value::as_array)
            .ok_or_else(|| anyhow::anyhow!("missing required argument `files`"))?
            .iter()
            .filter_map(Value::as_str)
            .map(PathBuf::from)
            .collect();
        if files.is_empty() {
            return Err(anyhow::anyhow!(
                "`files` must contain at least one .lean path"
            ));
        }
        let limit = args
            .get("limit")
            .and_then(Value::as_u64)
            .map_or(4, |n| usize::try_from(n).unwrap_or(4));
        let project = self.resolve_project(args, files.first().map(PathBuf::as_path));
        let real_lake = find_real_binary("lake")?;
        let real_lean = find_real_binary("lean")?;
        let report = race_plans(&project, &files, &real_lake, &real_lean, limit, 90)?;
        Ok(serde_json::to_value(report)?)
    }

    fn tool_find_uses(&self, args: &Value) -> anyhow::Result<Value> {
        let symbol = args
            .get("symbol")
            .and_then(Value::as_str)
            .ok_or_else(|| anyhow::anyhow!("missing required argument `symbol`"))?;
        let file_s = args
            .get("file")
            .and_then(Value::as_str)
            .ok_or_else(|| anyhow::anyhow!("missing required argument `file`"))?;
        let file = PathBuf::from(file_s);
        let line = args
            .get("line")
            .and_then(Value::as_u64)
            .map_or(u32::MAX, |n| u32::try_from(n).unwrap_or(u32::MAX));
        let limit = args
            .get("limit")
            .and_then(Value::as_u64)
            .map_or(8, |n| usize::try_from(n).unwrap_or(8));
        let project = self.resolve_project(args, Some(&file));
        let hg = LocalHypergraph::build(&project);
        let hits = hg.find_visible_uses(&project, &file, line, symbol, limit);
        Ok(json!({ "symbol": symbol, "hits": hits }))
    }

    fn tool_expand_cone(&self, args: &Value) -> anyhow::Result<Value> {
        let decl = args
            .get("decl")
            .and_then(Value::as_str)
            .ok_or_else(|| anyhow::anyhow!("missing required argument `decl`"))?;
        let file_s = args
            .get("file")
            .and_then(Value::as_str)
            .ok_or_else(|| anyhow::anyhow!("missing required argument `file`"))?;
        let file = PathBuf::from(file_s);
        let line = args
            .get("line")
            .and_then(Value::as_u64)
            .map_or(u32::MAX, |n| u32::try_from(n).unwrap_or(u32::MAX));
        let depth = args
            .get("depth")
            .and_then(Value::as_u64)
            .map_or(2, |n| usize::try_from(n).unwrap_or(2).clamp(1, 4));
        let limit = args
            .get("limit")
            .and_then(Value::as_u64)
            .map_or(10, |n| usize::try_from(n).unwrap_or(10));
        let project = self.resolve_project(args, Some(&file));
        let hg = LocalHypergraph::build(&project);
        let hits = hg.expand_visible_cone(&project, &file, line, decl, depth, limit);
        Ok(json!({ "decl": decl, "depth": depth, "cone": hits }))
    }

    #[allow(clippy::unused_self)]
    fn tool_stats(&self) -> anyhow::Result<Value> {
        let summary = load_summary(None)?;
        Ok(serde_json::to_value(summary)?)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Framing {
    Ndjson,
    ContentLength,
}

fn read_mcp_message<R: BufRead>(
    reader: &mut R,
    line_buf: &mut String,
) -> anyhow::Result<Option<(Value, Framing)>> {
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
        if content_length.is_none() && trimmed.starts_with('{') {
            let val: Value = serde_json::from_str(trimmed)?;
            return Ok(Some((val, Framing::Ndjson)));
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
    Ok(Some((val, Framing::ContentLength)))
}

fn write_mcp_message<W: Write>(
    writer: &mut W,
    msg: &Value,
    framing: Framing,
) -> anyhow::Result<()> {
    match framing {
        Framing::Ndjson => {
            serde_json::to_writer(&mut *writer, msg)?;
            writer.write_all(b"\n")?;
            writer.flush()?;
            Ok(())
        }
        Framing::ContentLength => write_message(writer, msg),
    }
}

/// Run the blocking stdio MCP server until EOF or `shutdown`.
///
/// Automatically speaks standard MCP newline-delimited JSON (NDJSON) or
/// `Content-Length` framing to match each incoming request.
pub fn run_mcp_stdio(project_root: &Path) -> anyhow::Result<()> {
    let stdin = io::stdin();
    let stdout = io::stdout();
    let mut reader = stdin.lock();
    let mut writer = stdout.lock();
    let mut server = McpServer::new(project_root);
    let mut line_buf = String::with_capacity(256);

    while let Some((msg, framing)) = read_mcp_message(&mut reader, &mut line_buf)? {
        if let Some(resp) = server.handle_message(&msg) {
            write_mcp_message(&mut writer, &resp, framing)?;
        }
        if server.shutdown {
            break;
        }
    }
    Ok(())
}

fn jsonrpc_ok(id: Option<Value>, result: &Value) -> Value {
    json!({
        "jsonrpc": "2.0",
        "id": id.unwrap_or(Value::Null),
        "result": result
    })
}

fn jsonrpc_err(id: Option<Value>, code: i64, message: &str) -> Value {
    json!({
        "jsonrpc": "2.0",
        "id": id.unwrap_or(Value::Null),
        "error": { "code": code, "message": message }
    })
}

fn tool_definitions() -> Value {
    json!([
        {
            "name": "lean_check",
            "description": "Check a Lean 4 file through the warm Lean 4 LSP worker pool and return diagnostics plus enriched hints.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "file": { "type": "string", "description": "Path to the .lean file to check" },
                    "project": { "type": "string", "description": "Optional Lean project root" },
                    "auto_heal": { "type": "boolean", "description": "Apply verified single-line proof repairs in place (default: false)" }
                },
                "required": ["file"]
            }
        },
        {
            "name": "lean_check_stdin",
            "description": "Check an inline Lean 4 snippet (e.g. #check, #print, or a lemma) using a warm pooled Lean 4 worker.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "content": { "type": "string", "description": "Full Lean 4 source content" },
                    "project": { "type": "string", "description": "Optional Lean project root" }
                },
                "required": ["content"]
            }
        },
        {
            "name": "lean_fix",
            "description": "Run verified single-line tactic repair in place on a Lean 4 file (never modifies theorem statements).",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "file": { "type": "string", "description": "Path to the .lean file" },
                    "project": { "type": "string", "description": "Optional Lean project root" }
                },
                "required": ["file"]
            }
        },
        {
            "name": "lean_fill",
            "description": "Attempt verified single-line tactic fills for sorry placeholders in a Lean 4 file.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "file": { "type": "string", "description": "Path to the .lean file" },
                    "project": { "type": "string", "description": "Optional Lean project root" }
                },
                "required": ["file"]
            }
        },
        {
            "name": "lean_search",
            "description": "Search the memory-mapped .olean symbol index and local workspace declarations by name, comma tokens, or arrow type query (`hyp -> concl`).",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "query": { "type": "string", "description": "Name, comma-separated tokens, or type-shape query (`Matrix.charpoly -> det`)" },
                    "limit": { "type": "integer", "description": "Maximum number of hits (default: 15)" },
                    "project": { "type": "string", "description": "Optional Lean project root" }
                },
                "required": ["query"]
            }
        },
        {
            "name": "lean_radar",
            "description": "Find top Mathlib bridge theorems matching context -> goal and flag sparse carrier types before committing to a proof plan.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "file": { "type": "string", "description": "Path to the .lean file to analyze" },
                    "limit": { "type": "integer", "description": "Max bridge theorems per target (default: 8)" },
                    "project": { "type": "string", "description": "Optional Lean project root" }
                },
                "required": ["file"]
            }
        },
        {
            "name": "lean_skeleton",
            "description": "Validate a proof skeleton (have ... := by sorry): checks type wiring, auto-closes trivial steps, runs kernel-checked negation refutation on open have subgoals, and attaches bridge radar to remaining cruxes.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "file": { "type": "string", "description": "Path to the .lean skeleton file" },
                    "apply": { "type": "boolean", "description": "Write verified auto-closed sorry fills back to disk (default: false)" },
                    "limit": { "type": "integer", "description": "Max bridge theorems per open crux (default: 5)" },
                    "project": { "type": "string", "description": "Optional Lean project root" }
                },
                "required": ["file"]
            }
        },
        {
            "name": "lean_race",
            "description": "Evaluate and rank 2+ candidate proof skeletons in parallel across the warm Lean 4 LSP pool, flagging falsified subgoals and scoring auto-close ratio and Mathlib bridge density.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "files": { "type": "array", "items": { "type": "string" }, "description": "Candidate .lean skeleton file paths" },
                    "limit": { "type": "integer", "description": "Max bridge theorems per open crux (default: 4)" },
                    "project": { "type": "string", "description": "Optional Lean project root" }
                },
                "required": ["files"]
            }
        },
        {
            "name": "lean_find_uses",
            "description": "Find clean (untainted) visible upstream theorems/lemmas in the project import DAG that use a given definition or lemma, with 1-line proof idiom snippets.",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "symbol": { "type": "string", "description": "Local/upstream declaration name to find uses of" },
                    "file": { "type": "string", "description": "Current .lean file (enforces import visibility)" },
                    "line": { "type": "integer", "description": "Optional 1-based line number (only returns earlier decls in same file)" },
                    "limit": { "type": "integer", "description": "Maximum hits (default: 8)" },
                    "project": { "type": "string", "description": "Optional Lean project root" }
                },
                "required": ["symbol", "file"]
            }
        },
        {
            "name": "lean_expand_cone",
            "description": "Expand 1-to-2 hop upstream AND-cone premises for a visible local declaration across the project's import DAG (filtering out sorry/axiom-tainted paths).",
            "inputSchema": {
                "type": "object",
                "properties": {
                    "decl": { "type": "string", "description": "Visible declaration name to expand upstream" },
                    "file": { "type": "string", "description": "Current .lean file (enforces import visibility)" },
                    "line": { "type": "integer", "description": "Optional 1-based line number" },
                    "depth": { "type": "integer", "description": "Upstream hop depth 1..4 (default: 2)" },
                    "limit": { "type": "integer", "description": "Maximum upstream nodes (default: 10)" },
                    "project": { "type": "string", "description": "Optional Lean project root" }
                },
                "required": ["decl", "file"]
            }
        },
        {
            "name": "lean_stats",
            "description": "Return aggregated mean telemetry (path latencies, cache hits, autofixes, error counts).",
            "inputSchema": {
                "type": "object",
                "properties": {}
            }
        }
    ])
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mcp_initialize_and_list_tools() {
        let mut srv = McpServer::new(Path::new("."));
        let init = srv
            .handle_message(&json!({"jsonrpc": "2.0", "id": 1, "method": "initialize"}))
            .expect("init response");
        assert_eq!(init["result"]["serverInfo"]["name"], "mean");

        let list = srv
            .handle_message(&json!({"jsonrpc": "2.0", "id": 2, "method": "tools/list"}))
            .expect("tools/list response");
        let tools = list["result"]["tools"].as_array().expect("tools array");
        assert_eq!(tools.len(), 11);
    }
}
