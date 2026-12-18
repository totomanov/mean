//! Memory-mapped Lean 4 `.olean` binary reader.
//!
//! Decodes both Lean 4.35 (`ver == 2`) and Lean 4.37 (`ver == 4`) `.olean` files
//! directly into [`crate::Environment`], with optional proof-erasure and
//! parallel multi-module loading via `rayon`.

pub mod decode;
pub mod header;
pub mod parallel;
pub mod paths;
pub mod raw;

pub use decode::{DecodedModule, LoadOptions, LoadedModule, load_olean_file};
pub use header::{OleanHeader, parse_header};
pub use parallel::{LoadSummary, load_olean_tree_parallel};
pub use paths::{discover_lean_search_paths, read_olean_imports, resolve_module_path};

use anyhow::Context;
use memmap2::Mmap;
use std::fs::File;
use std::path::Path;
use thiserror::Error;

/// Errors that can occur while parsing or decoding a Lean 4 `.olean` file.
#[derive(Debug, Error)]
pub enum OleanError {
    #[error("file too small ({len} bytes) to contain a valid .olean header")]
    FileTooSmall { len: usize },

    #[error("file too large ({len} bytes); exceeds 4 GiB compacted region limit")]
    FileTooLarge { len: usize },

    #[error("invalid .olean magic bytes (expected b\"olean\")")]
    InvalidMagic,

    #[error("unsupported .olean format version {version} (expected 2 or 4)")]
    UnsupportedVersion { version: u8 },

    #[error("pointer {ptr:#x} out of bounds for base {base:#x} (file len {len})")]
    PointerOutOfBounds { ptr: u64, base: u64, len: usize },

    #[error("offset {offset} (+{needed} bytes) out of bounds for file len {len}")]
    OffsetOutOfBounds {
        offset: usize,
        needed: usize,
        len: usize,
    },

    #[error("unexpected object tag {actual} at offset {offset} (expected {expected})")]
    UnexpectedTag {
        offset: usize,
        expected: &'static str,
        actual: u8,
    },

    #[error("unexpected scalar value {value} where {expected} was required")]
    UnexpectedScalar { expected: &'static str, value: u64 },

    #[error(
        "constructor at offset {offset} has {actual} object fields, expected at least {needed}"
    )]
    TooFewFields {
        offset: usize,
        needed: usize,
        actual: usize,
    },

    #[error("invalid UTF-8 in LeanString at offset {offset}: {source}")]
    InvalidUtf8 {
        offset: usize,
        #[source]
        source: std::str::Utf8Error,
    },

    #[error("module `{module}` not found in any configured search path")]
    ModuleNotFound { module: String },
}

/// Memory-map an `.olean` artifact and parse its header.
pub(crate) fn mmap_olean(path: &Path) -> anyhow::Result<(Mmap, OleanHeader)> {
    let file = File::open(path)
        .with_context(|| format!("failed to open .olean file {}", path.display()))?;
    // SAFETY: `.olean` files are immutable build artifacts written atomically by Lean/Lake
    // before being read; we only read bytes through bounded slice indexing for the lifetime of `mmap`.
    let mmap = unsafe {
        Mmap::map(&file)
            .with_context(|| format!("failed to mmap .olean file {}", path.display()))?
    };
    let header = parse_header(&mmap)
        .with_context(|| format!("failed to parse .olean header in {}", path.display()))?;
    Ok((mmap, header))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{ConstantInfo, Environment};
    use std::path::PathBuf;

    fn installed_toolchains() -> Vec<PathBuf> {
        let Some(elan) = paths::elan_home() else {
            return Vec::new();
        };
        let Ok(entries) = std::fs::read_dir(elan.join("toolchains")) else {
            return Vec::new();
        };
        let mut libs: Vec<_> = entries
            .filter_map(std::result::Result::ok)
            .filter_map(|de| {
                let name = de.file_name().to_string_lossy().into_owned();
                let lib = de.path().join("lib/lean");
                (name.starts_with("leanprover--lean4---v4.")
                    && lib.join("Init/Prelude.olean").is_file())
                .then_some((name, lib))
            })
            .collect();
        libs.sort_by(|a, b| b.0.cmp(&a.0));
        libs.into_iter().map(|(_, p)| p).collect()
    }

    #[test]
    fn invalid_headers_rejected() {
        assert!(matches!(
            parse_header(&[0u8; 10]),
            Err(OleanError::FileTooSmall { .. })
        ));
        let mut buf = [0u8; 104];
        buf[0..5].copy_from_slice(b"nope!");
        assert!(matches!(parse_header(&buf), Err(OleanError::InvalidMagic)));
        buf[0..5].copy_from_slice(b"olean");
        buf[5] = 99;
        assert!(matches!(
            parse_header(&buf),
            Err(OleanError::UnsupportedVersion { version: 99 })
        ));
    }

    #[test]
    fn load_prelude_and_erasure() {
        let toolchains = installed_toolchains();
        let Some(lib_dir) = toolchains.first() else {
            return;
        };
        for lib in &toolchains {
            let (_, hdr) = mmap_olean(&lib.join("Init/Prelude.olean")).expect("header");
            assert!(matches!(hdr.version, 2 | 4) && hdr.lean_version.starts_with("4."));
        }
        let (mut env, opts) = (Environment::new(), LoadOptions::default());
        let loaded = load_olean_file(&lib_dir.join("Init/Prelude.olean"), &mut env, &opts)
            .expect("load Init.Prelude");
        assert!(loaded.num_constants > 2000 && loaded.lean_version.starts_with("4."));
        for req in ["Nat", "Bool", "Eq", "Nat.add"] {
            assert!(env.lookup_dotted(req).is_some(), "missing `{req}`");
        }

        let small = lib_dir.join("Init/ByCases.olean");
        if small.is_file() {
            let (mut erased, mut full) = (Environment::new(), Environment::new());
            load_olean_file(&small, &mut erased, &opts).expect("load erased");
            let full_opts = LoadOptions {
                erase_theorem_bodies: false,
                load_def_values: true,
            };
            load_olean_file(&small, &mut full, &full_opts).expect("load full");
            let mut saw_thm = false;
            for c in erased.constants.values() {
                if let ConstantInfo::Theorem { val, .. } = c {
                    saw_thm = true;
                    assert!(val.is_none());
                }
            }
            for c in full.constants.values() {
                if let ConstantInfo::Theorem { val, .. } = c {
                    assert!(val.is_some());
                }
            }
            assert!(saw_thm && full.terms.len() >= erased.terms.len());
        }
    }

    #[test]
    fn parallel_small_tree_and_missing_root() {
        let opts = LoadOptions::default();
        let bad = [PathBuf::from("/nonexistent/lean/dir")];
        assert!(
            load_olean_tree_parallel(
                &bad,
                &["Does.Not.Exist".into()],
                &mut Environment::new(),
                &opts
            )
            .is_err()
        );
        let Some(lib_dir) = installed_toolchains().into_iter().next() else {
            return;
        };
        let (dirs, roots, mut env) = (
            vec![lib_dir],
            vec!["Init.SizeOf".into()],
            Environment::new(),
        );
        let s1 = load_olean_tree_parallel(&dirs, &roots, &mut env, &opts).expect("load tree");
        assert!(s1.modules_loaded >= 3 && s1.missing_imports.is_empty());
        assert!(env.lookup_dotted("Nat.add").is_some());
        let s2 = load_olean_tree_parallel(&dirs, &roots, &mut env, &opts).expect("reload dedup");
        assert_eq!(s2.modules_loaded, 0);
    }

    #[test]
    #[ignore = "full 500+ module Init benchmark; run with `cargo test --release -- --ignored`"]
    fn bench_full_init_tree() {
        let Some(lib_dir) = installed_toolchains().into_iter().next() else {
            return;
        };
        let mut env = Environment::new();
        let s = load_olean_tree_parallel(
            &[lib_dir],
            &["Init".into()],
            &mut env,
            &LoadOptions::default(),
        )
        .expect("load full Init");
        assert!(s.modules_loaded > 20 && s.constants_loaded > 10_000);
    }
}
