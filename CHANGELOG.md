# Changelog

## 0.1.0 - 2026-12-19

- feat: add persistent `lake serve` LSP worker pool with sticky header affinity, RAM-aware scaling, and spare pre-warming
- feat: add `lean` and `lake` shims (`mean shim install`, `uninstall`, `status`, `stop`) with Lake build passthrough
- feat: add sound prefix truncation, parallel proof-block sharding, and per-block verification caching
- feat: add verified in-place proof repair (`mean fix`, `mean fill`, `mean check --auto-heal`, `MEAN_AUTOFIX=write`) with statement-immutability and banned-token gates
- feat: add memory-mapped `.olean` v2/v4 reader and `MEANIDX4` symbol index with type-shape and α-normalized canonical statement queries
- feat: add deterministic `mean brief` CLI and deduplicated `sorry`-file declaration summaries
- feat: add workspace declaration and dependency index for upstream lemma lookup and best-effort taint checks
- feat: add bridge-theorem lookup (`mean radar`), unfinished proof-plan checks with kernel negation refutation (`mean skeleton`), and parallel plan ranking (`mean race`)
- feat: add raw-kernel verification gate (`mean verify`) and local JSONL telemetry (`mean stats`)
- feat: add stdio MCP server (`mean mcp`) exposing 11 tools with automatic `Content-Length` and NDJSON framing
