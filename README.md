# mean

[![Rust 1.88+](https://img.shields.io/badge/rust-1.88%2B-1f6feb?style=flat)](Cargo.toml)
[![Lean 4](https://img.shields.io/badge/lean-4-4c566a?style=flat)](crates/mean-core/)
[![CI](https://github.com/totomanov/mean/actions/workflows/ci.yml/badge.svg)](https://github.com/totomanov/mean/actions/workflows/ci.yml)

[Benchmarks](bench/) | [CLI](crates/mean-cli/) | [Security](SECURITY.md) | [Contributing](CONTRIBUTING.md)

mean speeds up repeated Lean 4 checks by keeping the project's imports loaded between edits. It ships as a single Rust binary with `lean` and `lake` shims, symbol search, proof repair, and a stdio MCP server. Every type check, proof repair, and verification runs against the project's real Lean 4 toolchain.

## Benchmarks

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="assets/benchmarks-dark.svg">
  <img alt="mean check-loop speedups vs raw lake env lean on Mathlib v4.37.0" src="assets/benchmarks-light.svg" width="100%">
</picture>

On Lean 4.37.0 with Mathlib v4.37.0, median single-file rechecks fell from 3.76 s to 224 ms (16.8×), and inline `--stdin` probes under `import Mathlib` fell from 17–38 s to 228 ms (≈75–167×). Searching ~495,000 Mathlib symbols took 28–67 ms after a one-time ~31 s index build.

In autonomous proving runs, raw Lean and the mean shim both solved all 10 PutnamBench problems and all 6 ADMM targets, while wall-clock time fell by 28.5% and 46.1%, respectively. Lake builds do not use the warm worker pool. [Full results and methodology](bench/).

## Scope

mean is built for interactive proof development and autonomous proving loops on Mathlib-scale and multi-file Lean 4 repositories, where cold `.olean` import reloads and lemma lookup dominate iteration time.

- Single-file checks and `--stdin` probes reuse warm `lake serve` workers; Lake still performs all builds.
- Indexes `.olean` v2/v4 artifacts and local workspace declarations for symbol search, relevant declarations and local helpers (`brief`), bridge-theorem lookup (`radar`), checking unfinished proof plans (`skeleton`, `race`), and stdio MCP tooling.
- Repairs individual tactic lines and fills `sorry` placeholders inside theorem and lemma proofs (`fix`, `fill`, `check --auto-heal`, `MEAN_AUTOFIX=write`); never modifies declarations, imports, or theorem statements.
- Requires Unix domain sockets and POSIX process groups (Linux and macOS); Windows is not supported.
- Builds with Rust 1.88+ (edition 2024) and zero C, C++, or SMT solver dependencies, against an existing Lean 4 and `lake` installation.

## Usage

Install the binary and enable the `lean` and `lake` shims:

```bash
cargo install --path crates/mean-cli
mean shim install
export PATH="$HOME/.local/share/mean/shims:$PATH"
```

Run commands directly or bypass the shim per invocation:

```bash
mean check src/Main.lean --auto-heal
mean brief src/Main.lean
mean search "Matrix.charpoly -> det"
mean verify src/Main.lean
mean mcp .
MEAN_SHIM_BYPASS=1 lake env lean src/Main.lean
```

See the [CLI reference](crates/mean-cli/) for commands, environment variables, and MCP tools.

## Soundness

mean never replaces the Lean 4 kernel.

- Lean checks the proofs. mean adds diagnostic hints and reads `.olean` files without modifying them directly.
- Lean checks each proposed repair before mean writes it. mean verifies that the non-proof declaration skeleton is unchanged byte-for-byte and that the edit contains no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, or `skipKernelTC`. A repair may leave other errors in the file; run `mean verify` on the finished proof.
- `mean verify file.lean` runs Lean outside the shim, scans the file for those tokens plus `sorryAx` and `ofReduceBool`, and runs a best-effort dependency scan over the local workspace. See [Security](SECURITY.md) for the exact scope and limits.
- Real binary discovery canonicalizes executable paths so shim dispatch cannot recurse.

mean executes your local Lean toolchain and lakefile metaprograms; treat untrusted repositories with the same isolation as `lake build`. Dual-licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE).
