# Contributing

Keep changes focused, minimal, and backed by tests.

## Requirements

- Rust toolchain matching the workspace MSRV (`1.88`, edition `2024`).
- Lean 4 and `lake` via `elan` if running integration checks against live `.olean` files.

## Checks

Run the full suite before opening a pull request (or run `make check`):

```bash
cargo fmt --all -- --check
cargo clippy --workspace --all-targets -- -D warnings
cargo test --workspace --release
RUSTDOCFLAGS="-D warnings" cargo doc --workspace --no-deps
```

## Standards

- Keep the workspace pure Rust with no C, C++, or external SMT solver dependencies.
- Respect the workspace lints (`clippy::pedantic`, `undocumented_unsafe_blocks = "deny"`, `multiple_unsafe_ops_per_block = "deny"`, `missing_safety_doc = "deny"`, `unsafe_op_in_unsafe_fn = "deny"`). Avoid broad `#[allow(...)]` attributes.
- Preserve statement immutability, banned-token rejection, and real Lean 4 kernel authority in any change touching `proof_ops`, `lean_pool`, or `verify`.
- Prefer deterministic unit tests with synthetic inputs or mock LSP servers.

## License

Contributions are dual-licensed under [MIT](LICENSE-MIT) or [Apache-2.0](LICENSE-APACHE).
