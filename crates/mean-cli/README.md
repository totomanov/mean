# CLI Reference

## Commands

```bash
# Warm LSP pool checks and verified proof repair
mean check src/Main.lean [--auto-heal]
mean fix src/Main.lean
mean fill src/Main.lean

# Symbol search, relevant declarations, bridge lookup, and unfinished proof plans
mean search "Finset.sum_range" [project] [--limit 15] [--json]
mean search "ContinuousOn, Real.sin" --limit 10
mean search "Matrix.charpoly -> det"
mean brief src/Main.lean [--limit 12] [--json]
mean radar src/Main.lean [--limit 8] [--json]
mean skeleton src/Main.lean [--apply] [--limit 5] [--json]
mean race planA.lean planB.lean [--limit 4] [--json]

# Raw-kernel verification (bypasses shim) and workspace dependency check
mean verify src/Main.lean [--allow-sorry] [--max-file-lines N] [--max-proof-lines N] [--no-style]
mean verify MyPkg.MyMod

# Shim lifecycle, local telemetry, and MCP server
mean shim install [--dir PATH]
mean shim status [--dir PATH]
mean shim stop [project]
mean shim uninstall [--dir PATH]
mean stats [--json] [--reset]
mean mcp [project]
```

## Environment Variables

The persistent pool daemon inherits worker and probe settings at startup. Run `mean shim stop` before changing them.

| Variable | Effect |
|---|---|
| `MEAN_SHIM_BYPASS=1` | Route `lean` and `lake` directly to the real toolchain binary. |
| `MEAN_AUTOFIX=write` | Apply verified tactic repairs in place during shimmed checks. |
| `MEAN_NO_AUTOFIX=1` | Disable speculative repair probes during pool checks. |
| `MEAN_NO_ELISION=1` | Disable fast-fail downstream proof truncation. |
| `MEAN_NO_SHARD=1` | Disable parallel multi-worker proof sharding. |
| `MEAN_NO_PREWARM=1` | Disable background spare-worker pre-warming for heavy import headers. |
| `MEAN_POOL_WORKERS=N` | Override the RAM-detected worker cap (clamped to `1..=6`). |
| `MEAN_MAX_FILE_LINES=N` | Opt-in maximum line cap enforced by `mean verify` (`--no-style` to skip). |
| `MEAN_MAX_PROOF_LINES=N` | Opt-in maximum single-proof line cap enforced by `mean verify`. |
| `MEAN_TELEMETRY_PATH` | Override the JSONL telemetry file path (default: `$XDG_CACHE_HOME/mean/telemetry.jsonl`, or `$HOME/.cache/mean/telemetry.jsonl` when `XDG_CACHE_HOME` is unset). |

## MCP Server

`mean mcp [project]` serves 11 tools over stdio, auto-detecting `Content-Length` and NDJSON framing:

`lean_check`, `lean_check_stdin`, `lean_fix`, `lean_fill`, `lean_search`, `lean_radar`, `lean_skeleton`, `lean_race`, `lean_find_uses`, `lean_expand_cone`, `lean_stats`.
