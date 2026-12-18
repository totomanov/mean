//! Binary `MEANIDX4` multi-view α-normalized + type-shaped index writer and
//! parallel memory-mapped query engine.

use super::canon::{VIEW_SEP, canonicalize_goal_text, extract_canonical_views};
use super::pretty::{is_internal_search_noise, pretty_search_sig};
use super::shape::extract_type_shape;
use super::{SearchHit, SearchResponse};
use anyhow::{Context, Result, bail};
use mean_core::olean::discover_lean_search_paths;
use mean_core::{ConstantInfo, Environment, NameId};
use memmap2::Mmap;
use rayon::prelude::*;
use std::fs::{self, File};
use std::io::{BufWriter, Write};
use std::path::{Path, PathBuf};
use std::time::Instant;
use xxhash_rust::xxh3::Xxh3;

const MAGIC: &[u8; 8] = b"MEANIDX4";
const HEADER_LEN: usize = 16;
/// Fixed-width 40-byte entry layout in `MEANIDX4`:
/// - `0..4`:   `name_off: u32`
/// - `4..8`:   `name_len: u32`
/// - `8..12`:  `sig_off: u32`
/// - `12..16`: `sig_len: u32`
/// - `16..20`: `hyp_off: u32`
/// - `20..22`: `hyp_len: u16`
/// - `22..24`: `concl_len: u16`
/// - `24..28`: `concl_off: u32`
/// - `28..32`: `canon_off: u32`
/// - `32..34`: `canon_len: u16`
/// - `34`:     `kind_tag: u8`
/// - `35..40`: reserved padding (`0`)
const ENTRY_LEN: usize = 40;

fn kind_to_tag(info: &ConstantInfo) -> u8 {
    match info {
        ConstantInfo::Theorem { .. } => 0,
        ConstantInfo::Definition { .. } => 1,
        ConstantInfo::Inductive { .. } => 2,
        ConstantInfo::Constructor { .. } => 3,
        ConstantInfo::Axiom { .. } => 4,
        _ => 5,
    }
}

fn tag_to_kind(tag: u8) -> &'static str {
    match tag {
        0 => "theorem",
        1 => "def",
        2 => "inductive",
        3 => "ctor",
        4 => "axiom",
        _ => "decl",
    }
}

/// Compute the deterministic on-disk cache path for `project_root`'s `.olean` environment.
#[must_use]
pub fn search_index_cache_path(project_root: &Path) -> PathBuf {
    let mut h = Xxh3::new();
    h.update(MAGIC);
    for fname in ["lean-toolchain", "lake-manifest.json"] {
        h.update(fname.as_bytes());
        if let Ok(bytes) = fs::read(project_root.join(fname)) {
            h.update(&bytes);
        }
    }
    let local_build_dirs = [
        fs::canonicalize(project_root.join(".lake/build/lib/lean")).ok(),
        fs::canonicalize(project_root.join("build/lib/lean")).ok(),
    ];
    let mut dirs = discover_lean_search_paths(project_root);
    dirs.sort();
    dirs.dedup();
    for d in &dirs {
        let canon = fs::canonicalize(d).unwrap_or_else(|_| d.clone());
        if local_build_dirs
            .iter()
            .any(|ld| ld.as_ref() == Some(&canon))
        {
            continue;
        }
        h.update(canon.to_string_lossy().as_bytes());
        h.update(&[0]);
    }
    let key = format!("{:016x}", h.digest());

    let cache_root = std::env::var_os("XDG_CACHE_HOME")
        .map(PathBuf::from)
        .or_else(|| std::env::var_os("HOME").map(|home| PathBuf::from(home).join(".cache")))
        .unwrap_or_else(std::env::temp_dir)
        .join("mean");

    cache_root.join(format!("search-{key}.idx"))
}

/// Build and atomically persist a `MEANIDX4` binary index from a hydrated [`Environment`].
pub fn save_search_index(env: &Environment, path: &Path) -> Result<usize> {
    if let Some(parent) = path.parent() {
        fs::create_dir_all(parent)
            .with_context(|| format!("failed to create cache dir {}", parent.display()))?;
    }

    let raw_entries: Vec<(&NameId, &ConstantInfo)> = env.constants.iter().collect();
    let formatted: Vec<(String, String, String, String, String, u8)> = raw_entries
        .into_par_iter()
        .filter_map(|(&cid, info)| {
            if is_internal_search_noise(&env.names, cid) {
                return None;
            }
            let name = env.names.format(cid);
            if name.is_empty() {
                return None;
            }
            let sig = pretty_search_sig(&env.terms, &env.names, info.ty());
            let shape = extract_type_shape(&env.terms, &env.names, info.ty());
            let canon = extract_canonical_views(&env.terms, &env.names, info.ty());
            Some((
                name,
                sig,
                shape.hyp_heads,
                shape.concl_heads,
                canon,
                kind_to_tag(info),
            ))
        })
        .collect();

    let count = formatted.len();
    let count_u32 = u32::try_from(count).context("symbol count exceeds u32")?;

    let mut string_pool: Vec<u8> = Vec::with_capacity(count * 256);
    let mut table: Vec<u8> = Vec::with_capacity(count * ENTRY_LEN);

    for (name, sig, hyp_heads, concl_heads, canon_views, kind_tag) in &formatted {
        let name_off = u32::try_from(string_pool.len()).context("index pool > 4 GiB")?;
        let name_len = u32::try_from(name.len()).context("symbol name > 4 GiB")?;
        string_pool.extend_from_slice(name.as_bytes());

        let sig_off = u32::try_from(string_pool.len()).context("index pool > 4 GiB")?;
        let sig_len = u32::try_from(sig.len()).context("signature > 4 GiB")?;
        string_pool.extend_from_slice(sig.as_bytes());

        let hyp_off = u32::try_from(string_pool.len()).context("index pool > 4 GiB")?;
        let hyp_len = u16::try_from(hyp_heads.len()).unwrap_or(u16::MAX);
        string_pool.extend_from_slice(&hyp_heads.as_bytes()[..usize::from(hyp_len)]);

        let concl_off = u32::try_from(string_pool.len()).context("index pool > 4 GiB")?;
        let concl_len = u16::try_from(concl_heads.len()).unwrap_or(u16::MAX);
        string_pool.extend_from_slice(&concl_heads.as_bytes()[..usize::from(concl_len)]);

        let canon_off = u32::try_from(string_pool.len()).context("index pool > 4 GiB")?;
        let canon_len = u16::try_from(canon_views.len()).unwrap_or(u16::MAX);
        string_pool.extend_from_slice(&canon_views.as_bytes()[..usize::from(canon_len)]);

        table.extend_from_slice(&name_off.to_le_bytes());
        table.extend_from_slice(&name_len.to_le_bytes());
        table.extend_from_slice(&sig_off.to_le_bytes());
        table.extend_from_slice(&sig_len.to_le_bytes());
        table.extend_from_slice(&hyp_off.to_le_bytes());
        table.extend_from_slice(&hyp_len.to_le_bytes());
        table.extend_from_slice(&concl_len.to_le_bytes());
        table.extend_from_slice(&concl_off.to_le_bytes());
        table.extend_from_slice(&canon_off.to_le_bytes());
        table.extend_from_slice(&canon_len.to_le_bytes());
        table.push(*kind_tag);
        table.extend_from_slice(&[0u8; 5]);
    }

    let tmp_path = path.with_extension(format!("idx.tmp.{}", std::process::id()));
    {
        let file = File::create(&tmp_path)
            .with_context(|| format!("failed to create {}", tmp_path.display()))?;
        let mut w = BufWriter::with_capacity(1 << 20, file);
        w.write_all(MAGIC)?;
        w.write_all(&count_u32.to_le_bytes())?;
        w.write_all(&0u32.to_le_bytes())?;
        w.write_all(&table)?;
        w.write_all(&string_pool)?;
        w.flush()?;
    }
    fs::rename(&tmp_path, path)
        .with_context(|| format!("failed to finalize index {}", path.display()))?;
    Ok(count)
}

#[inline]
fn read_u16_le(bytes: &[u8], off: usize) -> u16 {
    u16::from_le_bytes([bytes[off], bytes[off + 1]])
}

#[inline]
fn read_u32_le(bytes: &[u8], off: usize) -> u32 {
    u32::from_le_bytes([bytes[off], bytes[off + 1], bytes[off + 2], bytes[off + 3]])
}

/// Zero-allocation ASCII case-insensitive substring search returning the start offset.
#[inline]
pub(super) fn find_ascii_ci(haystack: &str, needle_lower: &str) -> Option<usize> {
    let h = haystack.as_bytes();
    let n = needle_lower.as_bytes();
    if n.is_empty() {
        return Some(0);
    }
    if n.len() > h.len() {
        return None;
    }
    let first = n[0];
    let limit = h.len() - n.len();
    let mut i = 0;
    while i <= limit {
        if h[i].to_ascii_lowercase() == first {
            let mut j = 1;
            while j < n.len() && h[i + j].to_ascii_lowercase() == n[j] {
                j += 1;
            }
            if j == n.len() {
                return Some(i);
            }
        }
        i += 1;
    }
    None
}

#[inline]
pub(super) fn contains_ascii_ci(haystack: &str, needle_lower: &str) -> bool {
    find_ascii_ci(haystack, needle_lower).is_some()
}

#[inline]
pub(super) fn starts_with_ascii_ci(haystack: &str, needle_lower: &str) -> bool {
    let h = haystack.as_bytes();
    let n = needle_lower.as_bytes();
    if n.len() > h.len() {
        return false;
    }
    h[..n.len()]
        .iter()
        .zip(n.iter())
        .all(|(a, b)| a.to_ascii_lowercase() == *b)
}

/// Zero-allocation ordered segment match across ASCII case-folded bytes.
pub(super) fn segments_match_ordered(short: &str, q_segs: &[&str]) -> bool {
    let mut rest = short;
    for seg in q_segs {
        let Some(found) = find_ascii_ci(rest, seg) else {
            return false;
        };
        rest = &rest[found + seg.len()..];
    }
    true
}

/// Order-independent subword Jaccard match (`mul_sum_le` ↔ `sum_mul_le`).
///
/// Returns `Some(jaccard)` when `q_segs.len() >= 2` and at least two query segments appear
/// anywhere in `short` with Jaccard overlap `>= 0.55` (or 100% of query segments matched).
pub(super) fn segments_jaccard_match(short: &str, q_segs: &[&str]) -> Option<f64> {
    if q_segs.len() < 2 {
        return None;
    }
    let mut matched = 0usize;
    for &seg in q_segs {
        if seg.len() >= 2 && contains_ascii_ci(short, seg) {
            matched += 1;
        }
    }
    if matched < 2 {
        return None;
    }
    let short_segs = short
        .split('_')
        .filter(|s| !s.is_empty())
        .count()
        .max(matched);
    let union = short_segs + q_segs.len() - matched;
    let jacc = (matched as f64) / (union.max(1) as f64);
    if matched == q_segs.len() || jacc >= 0.55 {
        Some(jacc)
    } else {
        None
    }
}

/// Score a single `(name, sig, kind_tag)` entry against a single-term name query.
pub(super) fn score_name_query(
    name: &str,
    trimmed: &str,
    q_lower: &str,
    q_has_dot: bool,
    q_segs: &[&str],
    is_thm_or_axiom: bool,
) -> Option<f64> {
    let short = name.rsplit('.').next().unwrap_or(name);
    let mut sc = if q_has_dot {
        if name == trimmed {
            100.0
        } else if name.ends_with(trimmed)
            && name
                .as_bytes()
                .get(name.len().saturating_sub(trimmed.len() + 1))
                == Some(&b'.')
        {
            94.0
        } else if name.eq_ignore_ascii_case(trimmed) {
            92.0
        } else if starts_with_ascii_ci(name, q_lower) {
            82.0
        } else if contains_ascii_ci(name, q_lower) {
            68.0
        } else {
            return None;
        }
    } else if short == trimmed {
        if name == trimmed { 100.0 } else { 95.0 }
    } else if short.eq_ignore_ascii_case(trimmed) {
        90.0
    } else if short.starts_with(trimmed) {
        84.0 + (trimmed.len() as f64 / short.len().max(1) as f64) * 4.0
    } else if starts_with_ascii_ci(short, q_lower) {
        80.0 + (q_lower.len() as f64 / short.len().max(1) as f64) * 4.0
    } else if q_segs.len() >= 2 && segments_match_ordered(short, q_segs) {
        72.0 + (q_lower.len() as f64 / short.len().max(1) as f64) * 4.0
    } else if let Some(jacc) = segments_jaccard_match(short, q_segs) {
        66.0 + jacc * 5.0
    } else if contains_ascii_ci(short, q_lower) {
        60.0 + (q_lower.len() as f64 / short.len().max(1) as f64) * 6.0
    } else if contains_ascii_ci(name, q_lower) {
        48.0
    } else {
        return None;
    };
    if is_thm_or_axiom {
        sc += 1.5;
    }
    Some(sc)
}

struct MappedIndex {
    mmap: Mmap,
    count: usize,
    pool_start: usize,
}

impl MappedIndex {
    fn open(path: &Path) -> Result<Self> {
        let file = File::open(path)?;
        // SAFETY: index files are written atomically via temp-file rename and never mutated in place.
        let mmap = unsafe { Mmap::map(&file)? };
        let data = &mmap[..];
        if data.len() < HEADER_LEN || &data[..8] != MAGIC {
            bail!("corrupt or unsupported MEAN search index header");
        }
        let count = read_u32_le(data, 8) as usize;
        let pool_start = HEADER_LEN + count * ENTRY_LEN;
        if pool_start > data.len() {
            bail!("truncated MEAN search index table");
        }
        Ok(Self {
            mmap,
            count,
            pool_start,
        })
    }

    #[inline]
    fn entry(&self, idx: usize) -> Option<(&str, &str, &str, &str, u8)> {
        let (name, sig, hyp, concl, _canon, kind_tag) = self.entry_full(idx)?;
        Some((name, sig, hyp, concl, kind_tag))
    }

    /// Lightweight zero-allocation view for hot-loop scanning that skips UTF-8 validation
    /// of `sig` and `canon` until final top-K materialization.
    #[inline]
    fn entry_fast(&self, idx: usize) -> Option<(&str, &str, &str, usize, u8)> {
        let data = &self.mmap[..];
        let pool = &data[self.pool_start..];
        let base = HEADER_LEN + idx * ENTRY_LEN;
        let name_off = read_u32_le(data, base) as usize;
        let name_len = read_u32_le(data, base + 4) as usize;
        let sig_len = read_u32_le(data, base + 12) as usize;
        let hyp_off = read_u32_le(data, base + 16) as usize;
        let hyp_len = usize::from(read_u16_le(data, base + 20));
        let concl_len = usize::from(read_u16_le(data, base + 22));
        let concl_off = read_u32_le(data, base + 24) as usize;
        let kind_tag = data[base + 34];

        let name = std::str::from_utf8(pool.get(name_off..name_off + name_len)?).ok()?;
        let hyp = std::str::from_utf8(pool.get(hyp_off..hyp_off + hyp_len)?).ok()?;
        let concl = std::str::from_utf8(pool.get(concl_off..concl_off + concl_len)?).ok()?;
        Some((name, hyp, concl, sig_len, kind_tag))
    }

    #[inline]
    fn entry_full(&self, idx: usize) -> Option<(&str, &str, &str, &str, &str, u8)> {
        let data = &self.mmap[..];
        let pool = &data[self.pool_start..];
        let base = HEADER_LEN + idx * ENTRY_LEN;
        let name_off = read_u32_le(data, base) as usize;
        let name_len = read_u32_le(data, base + 4) as usize;
        let sig_off = read_u32_le(data, base + 8) as usize;
        let sig_len = read_u32_le(data, base + 12) as usize;
        let hyp_off = read_u32_le(data, base + 16) as usize;
        let hyp_len = usize::from(read_u16_le(data, base + 20));
        let concl_len = usize::from(read_u16_le(data, base + 22));
        let concl_off = read_u32_le(data, base + 24) as usize;
        let canon_off = read_u32_le(data, base + 28) as usize;
        let canon_len = usize::from(read_u16_le(data, base + 32));
        let kind_tag = data[base + 34];

        let name = std::str::from_utf8(pool.get(name_off..name_off + name_len)?).ok()?;
        let sig = std::str::from_utf8(pool.get(sig_off..sig_off + sig_len)?).ok()?;
        let hyp = std::str::from_utf8(pool.get(hyp_off..hyp_off + hyp_len)?).ok()?;
        let concl = std::str::from_utf8(pool.get(concl_off..concl_off + concl_len)?).ok()?;
        let canon = std::str::from_utf8(pool.get(canon_off..canon_off + canon_len)?).ok()?;
        Some((name, sig, hyp, concl, canon, kind_tag))
    }
}

/// Split an arrow type-directed query (`"hyp1, hyp2 -> concl1, concl2"` or `"hyp ⊢ concl"`).
fn split_arrow_query(trimmed: &str) -> Option<(Vec<String>, Vec<String>)> {
    let (lhs, rhs) = trimmed
        .split_once("->")
        .or_else(|| trimmed.split_once('→'))
        .or_else(|| trimmed.split_once('⊢'))?;
    let parse_side = |s: &str| -> Vec<String> {
        s.split(|c: char| c == ',' || c.is_whitespace() || matches!(c, '(' | ')' | '_'))
            .map(|t| t.trim().to_ascii_lowercase())
            .filter(|t| !t.is_empty() && t != "->" && t != "→" && t != "⊢")
            .collect()
    };
    let h = parse_side(lhs);
    let c = parse_side(rhs);
    if h.is_empty() && c.is_empty() {
        None
    } else {
        Some((h, c))
    }
}

#[inline]
fn shape_contains_token(shape_bag: &str, tok_lower: &str) -> bool {
    if shape_bag.is_empty() || tok_lower.is_empty() {
        return false;
    }
    shape_bag.split(' ').any(|head| {
        if head.eq_ignore_ascii_case(tok_lower) {
            return true;
        }
        let short = head.rsplit('.').next().unwrap_or(head);
        short.eq_ignore_ascii_case(tok_lower)
            || (tok_lower.len() >= 4 && contains_ascii_ci(head, tok_lower))
    })
}

/// Query an existing memory-mapped binary symbol index file in parallel.
pub fn query_mmap_search_index(
    path: &Path,
    query: &str,
    max_results: usize,
) -> Result<SearchResponse> {
    let t0 = Instant::now();
    let index = MappedIndex::open(path)?;
    let count = index.count;
    let limit = max_results.max(1);
    let trimmed = query.trim();

    if trimmed.is_empty() {
        let mut hits = Vec::with_capacity(limit.min(count));
        for idx in 0..limit.min(count) {
            if let Some((name, sig, _, _, kind_tag)) = index.entry(idx) {
                hits.push(SearchHit {
                    name: name.to_string(),
                    kind: tag_to_kind(kind_tag).to_string(),
                    file: None,
                    line: None,
                    signature: sig.to_string(),
                    score: 1.0,
                });
            }
        }
        return Ok(SearchResponse {
            query: query.to_string(),
            total_searched: count,
            hits,
            elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
        });
    }

    let arrow_parts = split_arrow_query(trimmed);
    let is_comma = arrow_parts.is_none() && trimmed.contains(',');
    let is_pattern = arrow_parts.is_none()
        && !is_comma
        && (trimmed.contains('≤')
            || trimmed.contains('≥')
            || trimmed.contains('=')
            || trimmed.contains('∣')
            || trimmed.contains('∈')
            || trimmed.contains(' '));

    let mut scored: Vec<(f64, usize)> = if let Some((hyp_toks, concl_toks)) = arrow_parts {
        (0..count)
            .into_par_iter()
            .filter_map(|idx| {
                let (name, sig, hyp, concl, kind_tag) = index.entry(idx)?;
                let mut total = 0.0f64;
                for tok in &concl_toks {
                    if shape_contains_token(concl, tok) {
                        total += 48.0;
                    } else if contains_ascii_ci(name, tok) {
                        total += 28.0;
                    } else if contains_ascii_ci(sig, tok) {
                        total += 16.0;
                    } else {
                        return None;
                    }
                }
                for tok in &hyp_toks {
                    if shape_contains_token(hyp, tok) {
                        total += 34.0;
                    } else if contains_ascii_ci(sig, tok) || contains_ascii_ci(name, tok) {
                        total += 18.0;
                    } else {
                        return None;
                    }
                }
                if kind_tag == 0 || kind_tag == 4 {
                    total += 6.0;
                }
                // Slightly prefer concise signatures over massive multi-clause theorems.
                total -= (sig.len() as f64 / 240.0).min(2.0);
                Some((total, idx))
            })
            .collect()
    } else if is_comma {
        let tokens: Vec<String> = trimmed
            .split(',')
            .map(|s| s.trim().to_ascii_lowercase())
            .filter(|s| !s.is_empty())
            .collect();
        (0..count)
            .into_par_iter()
            .filter_map(|idx| {
                let (name, sig, hyp, concl, kind_tag) = index.entry(idx)?;
                let mut total = 0.0f64;
                for tok in &tokens {
                    let in_name = contains_ascii_ci(name, tok);
                    let in_sig = contains_ascii_ci(sig, tok);
                    let in_shape =
                        shape_contains_token(concl, tok) || shape_contains_token(hyp, tok);
                    if !in_name && !in_sig && !in_shape {
                        return None;
                    }
                    total += match (in_name, in_sig, in_shape) {
                        (true, _, true) => 42.0,
                        (true, true, false) => 35.0,
                        (false, _, true) => 30.0,
                        (true, false, false) => 25.0,
                        (false, true, false) => 20.0,
                        (false, false, false) => 0.0,
                    };
                }
                if kind_tag == 0 || kind_tag == 4 {
                    total += 3.0;
                }
                Some((total, idx))
            })
            .collect()
    } else if is_pattern {
        let tokens: Vec<String> = trimmed
            .split(|c: char| c.is_whitespace() || matches!(c, '_' | '(' | ')' | ','))
            .map(|s| s.trim().to_ascii_lowercase())
            .filter(|s| !s.is_empty())
            .collect();
        (0..count)
            .into_par_iter()
            .filter_map(|idx| {
                let (name, sig, hyp, concl, kind_tag) = index.entry(idx)?;
                if tokens.is_empty() {
                    return None;
                }
                let mut sc = 50.0f64;
                for tok in &tokens {
                    let in_shape =
                        shape_contains_token(concl, tok) || shape_contains_token(hyp, tok);
                    if !in_shape && !contains_ascii_ci(sig, tok) && !contains_ascii_ci(name, tok) {
                        return None;
                    }
                    if in_shape {
                        sc += 8.0;
                    }
                }
                if kind_tag == 0 || kind_tag == 4 {
                    sc += 4.0;
                }
                Some((sc, idx))
            })
            .collect()
    } else {
        let q_lower = trimmed.to_ascii_lowercase();
        let q_has_dot = trimmed.contains('.');
        let q_segs: Vec<&str> = q_lower
            .split(['_', '.'])
            .filter(|s| !s.is_empty())
            .collect();

        (0..count)
            .into_par_iter()
            .filter_map(|idx| {
                let (name, _sig, _hyp, _concl, kind_tag) = index.entry(idx)?;
                let sc = score_name_query(
                    name,
                    trimmed,
                    &q_lower,
                    q_has_dot,
                    &q_segs,
                    kind_tag == 0 || kind_tag == 4,
                )?;
                Some((sc, idx))
            })
            .collect()
    };

    scored.sort_by(|a, b| {
        b.0.total_cmp(&a.0).then_with(|| {
            let la = index
                .entry(a.1)
                .map_or(usize::MAX, |(n, _, _, _, _)| n.len());
            let lb = index
                .entry(b.1)
                .map_or(usize::MAX, |(n, _, _, _, _)| n.len());
            la.cmp(&lb).then_with(|| a.1.cmp(&b.1))
        })
    });
    scored.truncate(limit);

    let hits = scored
        .into_iter()
        .filter_map(|(score, idx)| {
            let (name, sig, _, _, kind_tag) = index.entry(idx)?;
            Some(SearchHit {
                name: name.to_string(),
                kind: tag_to_kind(kind_tag).to_string(),
                file: None,
                line: None,
                signature: sig.to_string(),
                score,
            })
        })
        .collect();

    Ok(SearchResponse {
        query: query.to_string(),
        total_searched: count,
        hits,
        elapsed_ms: t0.elapsed().as_secs_f64() * 1000.0,
    })
}

/// Rank Mathlib/project theorems that bridge a set of context hypothesis tokens (`hyp_terms`)
/// to a target goal's conclusion tokens (`concl_terms`) in a single parallel pass over the symbol index.
pub fn query_radar_bridges(
    path: &Path,
    hyp_terms: &[String],
    concl_terms: &[String],
    max_results: usize,
) -> Result<Vec<SearchHit>> {
    let index = MappedIndex::open(path)?;
    let limit = max_results.max(1);
    let concl_lower: Vec<String> = concl_terms
        .iter()
        .map(|s| s.to_ascii_lowercase())
        .filter(|s| !s.is_empty())
        .collect();
    let hyp_lower: Vec<String> = hyp_terms
        .iter()
        .map(|s| s.to_ascii_lowercase())
        .filter(|s| !s.is_empty())
        .collect();

    if concl_lower.is_empty() && hyp_lower.is_empty() {
        return Ok(Vec::new());
    }

    let is_generic_rel = |t: &str| {
        matches!(
            t,
            "eq" | "ne"
                | "le"
                | "lt"
                | "iff"
                | "and"
                | "or"
                | "not"
                | "exists"
                | "mem"
                | "eval"
                | "map"
                | "fin"
                | "nat"
                | "int"
                | "real"
                | "rat"
                | "complex"
        )
    };
    let has_specific_concl = concl_lower.iter().any(|t| !is_generic_rel(t));

    let specialist_ns: &[(&str, &str)] = &[
        ("manifold.", "manifold"),
        ("modelwithcorners", "manifold"),
        ("extchartat", "chart"),
        ("categorytheory.", "category"),
        ("algebraicgeometry.", "scheme"),
        ("scheme.", "scheme"),
        ("topcat.", "topcat"),
        ("condensed.", "condensed"),
        ("wittvector.", "witt"),
        ("modularform.", "modular"),
    ];
    let active_specialist: Vec<&str> = specialist_ns
        .iter()
        .filter(|&&(prefix, kw)| {
            hyp_lower
                .iter()
                .chain(concl_lower.iter())
                .any(|t| t.contains(kw) || t.contains(prefix))
        })
        .map(|&(prefix, _)| prefix)
        .collect();

    let mut scored: Vec<(f64, usize)> = (0..index.count)
        .into_par_iter()
        .filter_map(|idx| {
            let (name, sig, hyp, concl, kind_tag) = index.entry(idx)?;
            // Radar surfaces theorems/axioms first (and key defs only if very high overlap).
            if kind_tag != 0 && kind_tag != 4 {
                return None;
            }

            let mut concl_hits = 0usize;
            let mut specific_concl_hits = 0usize;
            let mut score = 0.0f64;

            // Penalize heavy specialist namespaces unless the target theorem actually lives there.
            for &(prefix, _) in specialist_ns {
                if !active_specialist.contains(&prefix)
                    && (contains_ascii_ci(name, prefix) || contains_ascii_ci(sig, prefix))
                {
                    score -= 42.0;
                    break;
                }
            }

            for tok in &concl_lower {
                let generic = is_generic_rel(tok);
                if shape_contains_token(concl, tok) {
                    concl_hits += 1;
                    if generic {
                        score += 8.0;
                    } else {
                        specific_concl_hits += 1;
                        score += 36.0;
                    }
                } else if !generic && contains_ascii_ci(name, tok) {
                    concl_hits += 1;
                    specific_concl_hits += 1;
                    score += 20.0;
                }
            }

            if has_specific_concl && specific_concl_hits == 0 {
                return None;
            }
            if !concl_lower.is_empty() && concl_hits == 0 {
                return None;
            }

            let mut hyp_hits = 0usize;
            for tok in &hyp_lower {
                if shape_contains_token(hyp, tok) {
                    hyp_hits += 1;
                    score += 24.0;
                } else if shape_contains_token(concl, tok) {
                    hyp_hits += 1;
                    score += 14.0;
                } else if tok.len() >= 4 && contains_ascii_ci(name, tok) {
                    hyp_hits += 1;
                    score += 10.0;
                }
            }

            // Require actual bridge signal when both sides are present.
            if !hyp_lower.is_empty() && hyp_hits == 0 && specific_concl_hits < 2 {
                return None;
            }

            // Reward genuine cross-side bridges (matching both hyp and concl) & concise signatures.
            if specific_concl_hits > 0 && hyp_hits > 0 {
                score += 18.0;
            }
            let hyp_count = hyp.split_whitespace().count();
            if hyp_count > 6 {
                score -= ((hyp_count - 6) as f64 * 1.5).min(12.0);
            }
            score -= (sig.len() as f64 / 240.0).min(3.0);

            Some((score, idx))
        })
        .collect();

    scored.sort_by(|a, b| {
        b.0.total_cmp(&a.0).then_with(|| {
            let la = index
                .entry(a.1)
                .map_or(usize::MAX, |(n, _, _, _, _)| n.len());
            let lb = index
                .entry(b.1)
                .map_or(usize::MAX, |(n, _, _, _, _)| n.len());
            la.cmp(&lb).then_with(|| a.1.cmp(&b.1))
        })
    });
    scored.truncate(limit);

    Ok(scored
        .into_iter()
        .filter_map(|(score, idx)| {
            let (name, sig, _, _, kind_tag) = index.entry(idx)?;
            Some(SearchHit {
                name: name.to_string(),
                kind: tag_to_kind(kind_tag).to_string(),
                file: None,
                line: None,
                signature: sig.to_string(),
                score,
            })
        })
        .collect())
}

/// Query `MEANIDX4`'s multi-view α-normalized statement index against a live Lean goal conclusion.
///
/// Matches exact, symmetric (`.symm`), inequality-flipped, and biconditional (`.mp`/`.mpr`)
/// canonical views in parallel across all indexed theorems in `<15ms`.
pub fn query_statement_views(
    path: &Path,
    goal_concl: &str,
    max_results: usize,
) -> Result<Vec<(SearchHit, &'static str)>> {
    let goal_views = canonicalize_goal_text(goal_concl);
    if goal_views.is_empty() {
        return Ok(Vec::new());
    }
    let index = MappedIndex::open(path)?;
    let limit = max_results.max(1);

    let mut scored: Vec<(f64, &'static str, usize)> = (0..index.count)
        .into_par_iter()
        .filter_map(|idx| {
            let (name, sig, _hyp, _concl, canon, kind_tag) = index.entry_full(idx)?;
            if (kind_tag != 0 && kind_tag != 4) || canon.is_empty() {
                return None;
            }
            let mut best: Option<(f64, &'static str)> = None;
            for entry_view in canon.split(VIEW_SEP) {
                let Some((tag, body)) = entry_view.split_once(':') else {
                    continue;
                };
                for (gi, g_view) in goal_views.iter().enumerate() {
                    if body == g_view {
                        let (base_sc, mode) = match (tag, gi) {
                            ("p", 0) => (120.0, "exact"),
                            ("s" | "p", _) => (114.0, "symm"),
                            ("r", _) => (110.0, "flipped"),
                            ("m", _) => (108.0, "iff.mp/mpr"),
                            _ => (100.0, "match"),
                        };
                        let sc = base_sc
                            - (sig.len() as f64 / 300.0).min(4.0)
                            - (name.len() as f64 / 120.0).min(2.0);
                        if best.is_none_or(|(b, _)| sc > b) {
                            best = Some((sc, mode));
                        }
                    }
                }
            }
            best.map(|(sc, mode)| (sc, mode, idx))
        })
        .collect();

    scored.sort_by(|a, b| b.0.total_cmp(&a.0).then_with(|| a.2.cmp(&b.2)));
    scored.truncate(limit);

    Ok(scored
        .into_iter()
        .filter_map(|(score, mode, idx)| {
            let (name, sig, _, _, kind_tag) = index.entry(idx)?;
            Some((
                SearchHit {
                    name: name.to_string(),
                    kind: tag_to_kind(kind_tag).to_string(),
                    file: None,
                    line: None,
                    signature: sig.to_string(),
                    score,
                },
                mode,
            ))
        })
        .collect())
}

/// Count how many indexed theorems reference each carrier/type symbol in a single parallel pass.
pub fn count_carrier_density(path: &Path, carriers: &[String]) -> Result<Vec<(String, usize)>> {
    if carriers.is_empty() {
        return Ok(Vec::new());
    }
    let index = MappedIndex::open(path)?;
    let lowered: Vec<String> = carriers.iter().map(|c| c.to_ascii_lowercase()).collect();
    let n = lowered.len();

    let counts = (0..index.count)
        .into_par_iter()
        .fold(
            || vec![0usize; n],
            |mut acc, idx| {
                if let Some((name, _sig, hyp, concl, kind_tag)) = index.entry(idx)
                    && (kind_tag == 0 || kind_tag == 4)
                {
                    for (i, tok) in lowered.iter().enumerate() {
                        if shape_contains_token(concl, tok)
                            || shape_contains_token(hyp, tok)
                            || starts_with_ascii_ci(name, tok)
                        {
                            acc[i] += 1;
                        }
                    }
                }
                acc
            },
        )
        .reduce(
            || vec![0usize; n],
            |mut a, b| {
                for (x, y) in a.iter_mut().zip(b) {
                    *x += y;
                }
                a
            },
        );

    Ok(carriers.iter().cloned().zip(counts).collect())
}

/// A single mathematical anchor constant extracted from a target theorem or local def.
#[derive(Clone, Debug)]
pub struct BriefAnchor {
    pub token: String,
    pub weight: f64,
}

/// Structured query for a single-pass `MEANIDX4` API dossier (`mean brief` and shim dossier).
#[derive(Clone, Debug, Default)]
pub struct BriefQuery {
    pub anchors: Vec<BriefAnchor>,
    pub context_tokens: Vec<String>,
    pub hyp_tokens: Vec<String>,
    pub concl_tokens: Vec<String>,
    pub goal_head: Option<String>,
    pub scalar_types: Vec<String>,
    pub active_domains: Vec<String>,
    pub import_keywords: Vec<String>,
    pub imports_full_mathlib: bool,
    pub exclude_names: Vec<String>,
}

/// Single ranked Mathlib declaration returned in a `mean brief` / shim API dossier.
#[derive(Clone, Debug, serde::Serialize, serde::Deserialize)]
pub struct BriefApiHit {
    pub name: String,
    pub kind: String,
    pub signature: String,
    pub anchor: String,
    pub score: f64,
}

/// Zero-allocation check whether `seg_lower` appears as a whole `_`-delimited segment
/// inside `leaf` (ASCII case-insensitive), or matches an exact prefix followed by `_`.
#[inline]
fn has_ident_segment_ci(leaf: &str, seg_lower: &str) -> bool {
    if seg_lower.is_empty() {
        return false;
    }
    leaf.split('_')
        .any(|part| !part.is_empty() && part.eq_ignore_ascii_case(seg_lower))
}

#[inline]
fn is_dossier_noise_name(name: &str) -> bool {
    if name.contains("._") || name.contains("Private") {
        return true;
    }
    let leaf = name.rsplit('.').next().unwrap_or(name);
    leaf.starts_with("inst")
        || leaf.ends_with("_aux")
        || leaf.ends_with("_def")
        || leaf.ends_with("Aux")
        || matches!(
            leaf,
            "congr" | "congrArg" | "cast_eq" | "mk_inj" | "toFun" | "coe_mk" | "rfl"
        )
}

#[inline]
fn is_generic_dossier_rel(t: &str) -> bool {
    matches!(
        t,
        "eq" | "ne"
            | "le"
            | "lt"
            | "iff"
            | "and"
            | "or"
            | "not"
            | "exists"
            | "mem"
            | "eval"
            | "map"
            | "fin"
            | "nat"
            | "int"
            | "real"
            | "rat"
            | "complex"
    )
}

const DOSSIER_DOMAIN_PREFIXES: &[(&str, &str)] = &[
    ("complex", "complex."),
    ("ordinal", "ordinal."),
    ("cardinal", "cardinal."),
    ("pnat", "pnat."),
    ("enat", "enat."),
    ("nnreal", "nnreal."),
    ("ennreal", "ennreal."),
    ("zmod", "zmod."),
    ("padic", "padic"),
    ("mvpolynomial", "mvpolynomial."),
    ("laurentpolynomial", "laurentpolynomial."),
    ("powerseries", "powerseries."),
    ("mvpowerseries", "mvpowerseries."),
    ("manifold", "manifold."),
    ("modelwithcorners", "modelwithcorners"),
    ("categorytheory", "categorytheory."),
    ("algebraicgeometry", "algebraicgeometry."),
    ("scheme", "scheme."),
    ("condensed", "condensed."),
    ("wittvector", "wittvector."),
    ("modularform", "modularform."),
    ("measuretheory", "measuretheory."),
    ("probabilitytheory", "probabilitytheory."),
    ("metric", "metric."),
    ("uniformspace", "uniformspace."),
    ("filter", "filter."),
    ("topology", "topology."),
    ("matrix", "matrix."),
    ("polynomial", "polynomial."),
    ("multiset", "multiset."),
    ("finsupp", "finsupp."),
    ("linearmap", "linearmap."),
    ("submodule", "submodule."),
    ("ideal", "ideal."),
    ("galois", "galois"),
    ("simplegraph", "simplegraph."),
];

struct PrepAnchor {
    raw: String,
    lower: String,
    ns_dot: Option<String>,
    leaf_lower: String,
    prefix_dot: String,
    prefix_under: String,
    weight: f64,
}

const DOSSIER_CORE_NAMESPACES: &[&str] = &[
    "nat", "int", "real", "rat", "fin", "finset", "set", "list", "array", "vector", "option",
    "prod", "sum", "function", "equiv", "order", "eq", "ne", "le", "lt", "iff", "and", "or", "not",
    "exists", "dvd", "pow", "add", "mul", "sub", "div", "inv", "abs", "norm", "max", "min",
    "bitvec", "char", "string", "bool",
];

/// Retrieve a diverse, high-signal API dossier from `MEANIDX4` in a single parallel pass.
///
/// Allocates results across each extracted anchor constant plus cross-side bridge theorems,
/// avoiding exotic unimported namespaces and keeping hot-loop scanning zero-allocation.
pub fn query_brief_dossier(
    path: &Path,
    query: &BriefQuery,
    max_results: usize,
) -> Result<Vec<BriefApiHit>> {
    let index = MappedIndex::open(path)?;
    let limit = max_results.clamp(1, 32);
    if query.anchors.is_empty() && query.concl_tokens.is_empty() && query.hyp_tokens.is_empty() {
        return Ok(Vec::new());
    }

    let prep_anchors: Vec<PrepAnchor> = query
        .anchors
        .iter()
        .take(6)
        .filter(|a| !a.token.trim().is_empty())
        .map(|a| {
            let lower = a.token.to_ascii_lowercase();
            let (ns_dot, leaf_lower) = match lower.rsplit_once('.') {
                Some((ns, leaf)) => (Some(format!("{ns}.")), leaf.to_string()),
                None => (None, lower.clone()),
            };
            let prefix_dot = format!("{lower}.");
            let prefix_under = format!("{lower}_");
            PrepAnchor {
                raw: a.token.clone(),
                lower,
                ns_dot,
                leaf_lower,
                prefix_dot,
                prefix_under,
                weight: a.weight,
            }
        })
        .collect();

    let context_lower: Vec<String> = query
        .context_tokens
        .iter()
        .map(|s| s.to_ascii_lowercase())
        .filter(|s| s.len() >= 2)
        .collect();
    let hyp_lower: Vec<String> = query
        .hyp_tokens
        .iter()
        .map(|s| s.to_ascii_lowercase())
        .filter(|s| !s.is_empty())
        .collect();
    let concl_lower: Vec<String> = query
        .concl_tokens
        .iter()
        .map(|s| s.to_ascii_lowercase())
        .filter(|s| !s.is_empty())
        .collect();
    let goal_head_lower = query.goal_head.as_deref().map(str::to_ascii_lowercase);
    let import_kw_lower: Vec<String> = query
        .import_keywords
        .iter()
        .map(|s| s.to_ascii_lowercase())
        .filter(|s| s.len() >= 3)
        .collect();
    let exclude_lower: Vec<String> = query
        .exclude_names
        .iter()
        .map(|s| s.to_ascii_lowercase())
        .collect();

    let has_nat = query.scalar_types.iter().any(|s| s == "Nat");
    let has_int = query.scalar_types.iter().any(|s| s == "Int");
    let has_real = query.scalar_types.iter().any(|s| s == "Real");
    let has_rational = query.scalar_types.iter().any(|s| s == "Rat");
    let has_complex = query.scalar_types.iter().any(|s| s == "Complex");
    let nat_only = has_nat && !has_int && !has_real && !has_rational && !has_complex;

    let active_domains_lower: Vec<String> = query
        .active_domains
        .iter()
        .map(|s| s.to_ascii_lowercase())
        .collect();
    let inactive_domains: Vec<&str> = DOSSIER_DOMAIN_PREFIXES
        .iter()
        .filter(|&&(dom, _)| !active_domains_lower.iter().any(|a| a == dom))
        .map(|&(_, pat)| pat)
        .collect();

    let has_specific_concl = concl_lower.iter().any(|t| !is_generic_dossier_rel(t));
    let num_anchors = prep_anchors.len();
    let bridge_bucket = num_anchors;
    let total_buckets = num_anchors + 1;
    let bucket_cap = limit.clamp(6, 16);

    let push_topk = |buf: &mut Vec<(f64, usize)>, score: f64, idx: usize, cap: usize| {
        if buf.len() < cap {
            buf.push((score, idx));
            if buf.len() == cap {
                buf.sort_by(|a, b| b.0.total_cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
            }
        } else if let Some(last) = buf.last()
            && score > last.0
        {
            buf.pop();
            buf.push((score, idx));
            buf.sort_by(|a, b| b.0.total_cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        }
    };

    let buckets = (0..index.count)
        .into_par_iter()
        .fold(
            || vec![Vec::<(f64, usize)>::with_capacity(bucket_cap); total_buckets],
            |mut acc, idx| {
                let Some((name, hyp, concl, sig_len, kind_tag)) = index.entry_fast(idx) else {
                    return acc;
                };
                if (kind_tag != 0 && kind_tag != 4) || sig_len == 0 || is_dossier_noise_name(name) {
                    return acc;
                }
                if !exclude_lower.is_empty()
                    && exclude_lower.iter().any(|ex| name.eq_ignore_ascii_case(ex))
                {
                    return acc;
                }

                let leaf = name.rsplit('.').next().unwrap_or(name);
                let top_ns = name.split('.').next().unwrap_or(name);
                let hyp_count = hyp.split_whitespace().count();

                // Lazily evaluate exotic-domain & shared context bonuses ONLY for entries that
                // match at least one anchor or the bridge bucket (keeps full 470k scan <50ms!).
                let mut shared_bonus: Option<Option<f64>> = None;
                let mut compute_shared = || -> Option<f64> {
                    if let Some(cached) = shared_bonus {
                        return cached;
                    }
                    for &pat in &inactive_domains {
                        if contains_ascii_ci(name, pat)
                            || contains_ascii_ci(concl, pat)
                            || contains_ascii_ci(hyp, pat)
                        {
                            shared_bonus = Some(None);
                            return None;
                        }
                    }

                    let mut bonus = 0.0f64;
                    if nat_only
                        && (starts_with_ascii_ci(name, "int.")
                            || starts_with_ascii_ci(name, "real.")
                            || starts_with_ascii_ci(name, "rat."))
                    {
                        bonus -= 24.0;
                    } else if (has_nat && starts_with_ascii_ci(name, "nat."))
                        || (has_real && starts_with_ascii_ci(name, "real."))
                        || (has_int && starts_with_ascii_ci(name, "int."))
                    {
                        bonus += 6.0;
                    }

                    // Mild penalty for specialist/niche top-level namespaces not present in core,
                    // active domains, anchors, or file imports (e.g. Pell.*, LucasLehmer.*).
                    if name.contains('.')
                        && !DOSSIER_CORE_NAMESPACES
                            .iter()
                            .any(|c| top_ns.eq_ignore_ascii_case(c))
                        && !active_domains_lower
                            .iter()
                            .any(|d| top_ns.eq_ignore_ascii_case(d))
                        && !prep_anchors.iter().any(|a| {
                            a.lower == top_ns.to_ascii_lowercase()
                                || a.ns_dot
                                    .as_deref()
                                    .is_some_and(|ns| starts_with_ascii_ci(name, ns))
                        })
                        && !import_kw_lower
                            .iter()
                            .any(|kw| top_ns.eq_ignore_ascii_case(kw))
                    {
                        bonus -= 18.0;
                    }

                    // Prefer foundational, concise API lemmas over long niche multi-hypothesis ones.
                    let seg_count = leaf.split('_').count();
                    let complexity_pen = (name.len() as f64 / 22.0).min(8.0)
                        + (sig_len as f64 / 80.0).min(5.0)
                        + if seg_count > 4 {
                            ((seg_count - 4) as f64 * 2.5).min(10.0)
                        } else {
                            0.0
                        }
                        + if hyp_count > 4 {
                            ((hyp_count - 4) as f64 * 3.0).min(16.0)
                        } else {
                            0.0
                        };
                    bonus -= complexity_pen;
                    if hyp_count <= 2 && seg_count <= 3 {
                        bonus += 5.0;
                    }

                    let mut ctx_sum = 0.0f64;
                    for tok in &context_lower {
                        if has_ident_segment_ci(leaf, tok)
                            || shape_contains_token(concl, tok)
                            || shape_contains_token(hyp, tok)
                        {
                            ctx_sum += 7.0;
                            if ctx_sum >= 21.0 {
                                break;
                            }
                        }
                    }
                    bonus += ctx_sum;
                    if let Some(gh) = goal_head_lower.as_deref()
                        && shape_contains_token(concl, gh)
                    {
                        bonus += 8.0;
                    }
                    if !query.imports_full_mathlib {
                        for kw in &import_kw_lower {
                            if starts_with_ascii_ci(name, kw) || has_ident_segment_ci(leaf, kw) {
                                bonus += 11.0;
                                break;
                            }
                        }
                    }
                    shared_bonus = Some(Some(bonus));
                    Some(bonus)
                };

                // 1. Score against each anchor bucket.
                for (ai, anchor) in prep_anchors.iter().enumerate() {
                    let base = if starts_with_ascii_ci(name, &anchor.prefix_dot)
                        || starts_with_ascii_ci(name, &anchor.prefix_under)
                    {
                        58.0
                    } else if let Some(ns_dot) = &anchor.ns_dot {
                        if starts_with_ascii_ci(name, ns_dot)
                            && has_ident_segment_ci(leaf, &anchor.leaf_lower)
                        {
                            53.0
                        } else if !is_generic_dossier_rel(&anchor.lower)
                            && shape_contains_token(concl, &anchor.lower)
                        {
                            38.0
                        } else {
                            continue;
                        }
                    } else if starts_with_ascii_ci(leaf, &anchor.prefix_under)
                        || leaf.eq_ignore_ascii_case(&anchor.leaf_lower)
                    {
                        58.0
                    } else if anchor.leaf_lower.len() >= 4
                        && has_ident_segment_ci(leaf, &anchor.leaf_lower)
                    {
                        46.0
                    } else if !is_generic_dossier_rel(&anchor.lower)
                        && shape_contains_token(concl, &anchor.lower)
                    {
                        36.0
                    } else {
                        continue;
                    };

                    let Some(shared) = compute_shared() else {
                        return acc;
                    };
                    let total = base * anchor.weight + shared;
                    if total >= 28.0 {
                        push_topk(&mut acc[ai], total, idx, bucket_cap);
                    }
                }

                // 2. Score against cross-side bridge bucket when both hyp and concl tokens exist.
                if !concl_lower.is_empty() && !hyp_lower.is_empty() {
                    let mut concl_hits = 0usize;
                    let mut spec_concl = 0usize;
                    let mut bscore = 0.0f64;
                    for tok in &concl_lower {
                        let is_generic = is_generic_dossier_rel(tok);
                        if shape_contains_token(concl, tok) {
                            concl_hits += 1;
                            if is_generic {
                                bscore += 8.0;
                            } else {
                                spec_concl += 1;
                                bscore += 34.0;
                            }
                        } else if !is_generic && contains_ascii_ci(name, tok) {
                            concl_hits += 1;
                            spec_concl += 1;
                            bscore += 18.0;
                        }
                    }
                    if concl_hits > 0 && (!has_specific_concl || spec_concl > 0) {
                        let mut hyp_hits = 0usize;
                        for tok in &hyp_lower {
                            if shape_contains_token(hyp, tok) {
                                hyp_hits += 1;
                                bscore += 22.0;
                            } else if shape_contains_token(concl, tok) {
                                hyp_hits += 1;
                                bscore += 12.0;
                            }
                        }
                        if hyp_hits > 0 {
                            let Some(shared) = compute_shared() else {
                                return acc;
                            };
                            let total = bscore + 16.0 + shared;
                            if total >= 46.0 {
                                push_topk(&mut acc[bridge_bucket], total, idx, bucket_cap);
                            }
                        }
                    }
                }

                acc
            },
        )
        .reduce(
            || vec![Vec::<(f64, usize)>::new(); total_buckets],
            |mut a, b| {
                for (va, vb) in a.iter_mut().zip(b) {
                    va.extend(vb);
                    va.sort_by(|x, y| y.0.total_cmp(&x.0).then_with(|| x.1.cmp(&y.1)));
                    va.truncate(bucket_cap);
                }
                a
            },
        );

    // Diversity-first round-robin selection across anchors, then fill from bridges & remaining top hits.
    let mut picked: Vec<(f64, usize, String)> = Vec::with_capacity(limit);
    let mut seen_idx = rustc_hash::FxHashSet::default();

    let per_anchor_quota = if num_anchors == 0 {
        0
    } else {
        (limit / num_anchors.max(1)).clamp(2, 4)
    };

    for round in 0..per_anchor_quota {
        for (ai, bucket) in buckets.iter().take(num_anchors).enumerate() {
            if picked.len() >= limit {
                break;
            }
            if let Some(&(score, idx)) = bucket.get(round)
                && seen_idx.insert(idx)
            {
                picked.push((score, idx, prep_anchors[ai].raw.clone()));
            }
        }
    }

    // Add up to 3 top cross-side bridges.
    for &(score, idx) in buckets[bridge_bucket].iter().take(3) {
        if picked.len() >= limit {
            break;
        }
        if seen_idx.insert(idx) {
            picked.push((score, idx, "bridge".to_string()));
        }
    }

    // Fill any remaining slots with best leftover candidates across all buckets.
    if picked.len() < limit {
        let mut leftovers: Vec<(f64, usize, String)> = Vec::new();
        for (bi, bucket) in buckets.iter().enumerate() {
            let label = if bi < num_anchors {
                prep_anchors[bi].raw.clone()
            } else {
                "bridge".to_string()
            };
            for &(score, idx) in bucket {
                if !seen_idx.contains(&idx) {
                    leftovers.push((score, idx, label.clone()));
                }
            }
        }
        leftovers.sort_by(|a, b| b.0.total_cmp(&a.0).then_with(|| a.1.cmp(&b.1)));
        for (score, idx, label) in leftovers {
            if picked.len() >= limit {
                break;
            }
            if seen_idx.insert(idx) {
                picked.push((score, idx, label));
            }
        }
    }

    // Materialize signatures ONLY for final winners.
    Ok(picked
        .into_iter()
        .filter_map(|(score, idx, anchor)| {
            let (name, sig, _, _, kind_tag) = index.entry(idx)?;
            Some(BriefApiHit {
                name: name.to_string(),
                kind: tag_to_kind(kind_tag).to_string(),
                signature: sig.to_string(),
                anchor,
                score,
            })
        })
        .collect())
}

#[cfg(test)]
mod tests {
    use super::*;
    use mean_core::{BinderInfo, ConstantInfo, LevelId};

    #[test]
    fn mmap_index_roundtrip_name_and_comma_queries() {
        let mut env = Environment::new();
        let nat = env.names.intern_dotted("Nat");
        let nat_t = env.terms.mk_const(nat, vec![]);
        let ty = env
            .terms
            .mk_forall(NameId::ANON, BinderInfo::Default, nat_t, nat_t);
        let thm_name = env.names.intern_dotted("Nat.divisors_sum_eq");
        env.constants.insert(
            thm_name,
            ConstantInfo::Theorem {
                name: thm_name,
                level_params: vec![],
                ty,
                val: None,
            },
        );
        let noise = env.names.intern_dotted("Nat.divisors._proof_1");
        env.constants.insert(
            noise,
            ConstantInfo::Theorem {
                name: noise,
                level_params: vec![],
                ty: env.terms.mk_sort(LevelId::ZERO),
                val: None,
            },
        );

        let tmp = std::env::temp_dir().join(format!("mean-idx-test-{}.idx", std::process::id()));
        let saved = save_search_index(&env, &tmp).expect("save index");
        assert_eq!(saved, 1, "compiler _proof_1 noise must be filtered out");

        let r1 = query_mmap_search_index(&tmp, "divisors_sum", 5).expect("query name");
        assert_eq!(r1.hits.len(), 1);
        assert_eq!(r1.hits[0].name, "Nat.divisors_sum_eq");

        let r2 = query_mmap_search_index(&tmp, "divisors, ℕ", 5).expect("query comma");
        assert_eq!(r2.hits.len(), 1);
        assert_eq!(r2.hits[0].name, "Nat.divisors_sum_eq");

        let r3 = query_mmap_search_index(&tmp, "Nat -> Nat", 5).expect("query arrow");
        assert_eq!(r3.hits.len(), 1);
        assert_eq!(r3.hits[0].name, "Nat.divisors_sum_eq");

        let _ = fs::remove_file(&tmp);
    }

    #[test]
    fn zero_alloc_ordered_segments_match() {
        assert!(segments_match_ordered("divisors_sum_eq", &["div", "sum"]));
        assert!(segments_match_ordered("NatAddComm", &["add", "comm"]));
        assert!(!segments_match_ordered("sum_divisors", &["div", "sum"]));
    }
}
