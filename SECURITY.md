# Security Policy

## Threat Model

`mean` speeds up local Lean 4 checking and proof search without replacing the Lean 4 kernel.

- **Soundness boundary:** Lean checks the proofs. `mean` adds diagnostic hints and reads `.olean` files without modifying them directly. Automated edits never modify theorem statements, imports, or declarations outside tactic proof bodies.
- **Execution boundary:** `mean` invokes your local `lake` and `lean` toolchain, which can run arbitrary Lean metaprograms and `lakefile.lean` code. Treat untrusted Lean repositories with the same isolation as `lake build`.

## Soundness Invariants and Limits

- **Kernel-checked repairs:** Lean checks each proposed repair before `mean` writes it. A repair is accepted when it reduces errors in the checked region or removes a `sorry` with zero errors, so a repair may leave other errors elsewhere in the file. Run `mean verify` on the finished proof.
- **Statement immutability:** In-place repairs (`mean fix`, `mean fill`, `mean check --auto-heal`, `MEAN_AUTOFIX=write`) extract the non-proof declaration skeleton before and after patching and abort the write unless both match byte-for-byte.
- **Repair token gate:** Automated edits reject `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, and `skipKernelTC`.
- **Verification gate (`mean verify`):**
  - `mean verify file.lean` runs Lean outside the shim (`MEAN_SHIM_BYPASS=1`), scans the file for `sorry`, `sorryAx`, `admit`, `axiom`, `native_decide`, `implemented_by`, `skipKernelTC`, and `ofReduceBool`, and runs a best-effort dependency scan over the local workspace.
  - The workspace dependency scan indexes up to 600 `.lean` files of at most 512 KiB each, excludes dependencies under `.lake`, propagates tainted declarations up to 16 hops, and does not check `ofReduceBool` transitively.
  - Passing `--allow-sorry` permits `sorry`, `sorryAx`, and `admit` in the target file and disables the workspace dependency scan.
  - `mean verify MyPkg.MyMod` runs `lake build` outside the shim and checks the module source file when available, but skips the workspace dependency scan.
- **No direct `.olean` writes:** `mean` never writes or mutates `.olean` artifacts itself (`lake build` under module verification may write them as usual).
- **Recursion guard:** Real binary discovery canonicalizes candidate paths and skips any symlink or binary resolving to the running `mean` executable; spawned child processes also receive `MEAN_SHIM_BYPASS=1`.

## Unsafe Boundary

The workspace denies `undocumented_unsafe_blocks`, `missing_safety_doc`, `multiple_unsafe_ops_per_block`, and `unsafe_op_in_unsafe_fn`. Only three files contain `unsafe` code:

- `crates/mean-core/src/olean/mod.rs`: read-only `memmap2::Mmap::map` of immutable `.olean` build artifacts.
- `crates/mean-engine/src/search/index.rs`: read-only `memmap2::Mmap::map` of atomically renamed `MEANIDX4` index files.
- `crates/mean-engine/src/lean_pool/sys.rs`: isolated POSIX FFI calls (`signal`, `poll`, `kill`) for daemon shutdown, non-blocking socket polling, and child process-group teardown.

## Operational Caveats

- Pool Unix sockets (`/tmp/mean-lean-pool-*.sock`) and background index-warmer lock files live in `/tmp` on Unix hosts and are intended for single-user workstations or isolated CI environments.
- Passing `MEAN_SHIM_BYPASS=1` bypasses all shim routing and invokes the real `lean` or `lake` binary directly.

## Reporting a Vulnerability

Report suspected soundness bypasses (such as an auto-heal edit modifying a theorem statement or introducing a banned token) or security bugs privately via GitHub Security Advisories on `totomanov/mean`, including a minimal `.lean` reproducer and the exact `mean` command used.
