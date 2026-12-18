.PHONY: build test lint doc check install clean

build:
	cargo build --release --bin mean

test:
	cargo test --workspace --release

lint:
	cargo fmt --all -- --check
	cargo clippy --workspace --all-targets -- -D warnings

doc:
	RUSTDOCFLAGS="-D warnings" cargo doc --workspace --no-deps

check: lint test doc

install:
	cargo install --path crates/mean-cli

clean:
	cargo clean
