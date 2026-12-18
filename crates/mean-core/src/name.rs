use crate::id::NameId;
use rustc_hash::{FxBuildHasher, FxHashMap};
use serde::{Deserialize, Serialize};
use smallvec::SmallVec;
use std::borrow::Cow;
use std::collections::hash_map::Entry;

const DEFAULT_NAME_CAPACITY: usize = 2_048;

/// Hierarchical Lean `Name` node.
#[derive(Clone, Eq, PartialEq, Hash, Debug, Serialize, Deserialize)]
pub enum NameData {
    Anonymous,
    Str(NameId, String),
    Num(NameId, u64),
}

/// Interned hierarchical Lean `Name` table.
/// `NameId::ANON` (0) is always `NameData::Anonymous`.
#[derive(Clone, Debug)]
pub struct NameInterner {
    entries: Vec<NameData>,
    dedup: FxHashMap<NameData, NameId>,
    dotted_cache: FxHashMap<String, NameId>,
}

impl Default for NameInterner {
    fn default() -> Self {
        Self::new()
    }
}

impl NameInterner {
    #[must_use]
    pub fn new() -> Self {
        Self::with_capacity(DEFAULT_NAME_CAPACITY)
    }

    #[must_use]
    pub fn with_capacity(capacity: usize) -> Self {
        let mut s = Self {
            entries: Vec::with_capacity(capacity),
            dedup: FxHashMap::with_capacity_and_hasher(capacity, FxBuildHasher),
            dotted_cache: FxHashMap::with_capacity_and_hasher(capacity / 4, FxBuildHasher),
        };
        s.entries.push(NameData::Anonymous);
        s.dedup.insert(NameData::Anonymous, NameId::ANON);
        s
    }

    /// Reserve capacity for at least `additional` more interned names.
    pub fn reserve(&mut self, additional: usize) {
        self.entries.reserve(additional);
        self.dedup.reserve(additional);
    }

    pub fn intern(&mut self, data: NameData) -> NameId {
        match self.dedup.entry(data) {
            Entry::Occupied(entry) => *entry.get(),
            Entry::Vacant(entry) => {
                let id = NameId(self.entries.len() as u32);
                self.entries.push(entry.key().clone());
                entry.insert(id);
                id
            }
        }
    }

    pub fn mk_str(&mut self, parent: NameId, seg: impl Into<String>) -> NameId {
        self.intern(NameData::Str(parent, seg.into()))
    }

    pub fn mk_num(&mut self, parent: NameId, n: u64) -> NameId {
        self.intern(NameData::Num(parent, n))
    }

    pub fn intern_dotted(&mut self, path: &str) -> NameId {
        if path.is_empty() {
            return NameId::ANON;
        }
        if let Some(&id) = self.dotted_cache.get(path) {
            return id;
        }
        let mut cur = NameId::ANON;
        for part in path.split('.') {
            if part.is_empty() {
                continue;
            }
            cur = self.mk_str(cur, part);
        }
        self.dotted_cache.insert(path.to_string(), cur);
        cur
    }

    #[must_use]
    pub fn get(&self, id: NameId) -> &NameData {
        &self.entries[id.idx()]
    }

    #[must_use]
    pub fn is_anonymous(&self, id: NameId) -> bool {
        id == NameId::ANON
    }

    #[must_use]
    pub fn parent(&self, id: NameId) -> NameId {
        match &self.entries[id.idx()] {
            NameData::Anonymous => NameId::ANON,
            NameData::Str(p, _) | NameData::Num(p, _) => *p,
        }
    }

    #[must_use]
    pub fn last_segment(&self, id: NameId) -> Option<&str> {
        match &self.entries[id.idx()] {
            NameData::Str(_, s) => Some(s.as_str()),
            _ => None,
        }
    }

    /// Format an interned name as a dotted string (e.g. `"Nat.add"`).
    #[must_use]
    pub fn format(&self, id: NameId) -> String {
        if id == NameId::ANON {
            return String::new();
        }
        let mut parts: SmallVec<[Cow<'_, str>; 6]> = SmallVec::new();
        let mut cur = id;
        while cur != NameId::ANON {
            match &self.entries[cur.idx()] {
                NameData::Anonymous => break,
                NameData::Str(p, s) => {
                    parts.push(Cow::Borrowed(s.as_str()));
                    cur = *p;
                }
                NameData::Num(p, n) => {
                    parts.push(Cow::Owned(n.to_string()));
                    cur = *p;
                }
            }
        }
        parts.reverse();
        parts.join(".")
    }

    /// Match all trailing segments of `id` against `dotted` right-to-left without allocating.
    ///
    /// Returns `Some(parent)` where `parent` is the remaining prefix [`NameId`] before `dotted`,
    /// or `None` if `id` does not end with the segment-aligned path `dotted`.
    #[inline]
    fn strip_dotted_suffix(&self, id: NameId, dotted: &str) -> Option<NameId> {
        if dotted.is_empty() {
            if id == NameId::ANON {
                return Some(NameId::ANON);
            }
            return match &self.entries[id.idx()] {
                NameData::Str(parent, seg) if seg.is_empty() => Some(*parent),
                _ => None,
            };
        }
        let mut cur = id;
        let mut rem = dotted.as_bytes();
        loop {
            if cur == NameId::ANON {
                return None;
            }
            match &self.entries[cur.idx()] {
                NameData::Anonymous => return None,
                NameData::Str(parent, seg) => {
                    rem = rem.strip_suffix(seg.as_bytes())?;
                    cur = *parent;
                }
                NameData::Num(parent, n) => {
                    let mut buf = [0u8; 20];
                    let num_bytes = format_u64_stack(*n, &mut buf);
                    rem = rem.strip_suffix(num_bytes)?;
                    cur = *parent;
                }
            }
            if rem.is_empty() {
                return Some(cur);
            }
            rem = rem.strip_suffix(b".")?;
            if rem.is_empty() {
                return match &self.entries[cur.idx()] {
                    NameData::Str(parent, seg) if seg.is_empty() => Some(*parent),
                    _ => None,
                };
            }
        }
    }

    /// Return `true` iff `id` formats identically to `dotted`, without allocating.
    #[inline]
    #[must_use]
    pub fn matches_dotted(&self, id: NameId, dotted: &str) -> bool {
        self.strip_dotted_suffix(id, dotted) == Some(NameId::ANON)
    }

    /// Return `true` iff `id` ends with the segment-aligned dotted path `suffix`, without allocating.
    #[inline]
    #[must_use]
    pub fn ends_with_dotted(&self, id: NameId, suffix: &str) -> bool {
        self.strip_dotted_suffix(id, suffix).is_some()
    }

    /// Return `true` iff `id` formats identically to `"{prefix}.{raw}"` (or `raw` when `prefix`
    /// is empty), without allocating.
    #[inline]
    #[must_use]
    pub fn matches_prefix_and_suffix(&self, id: NameId, prefix: &str, raw: &str) -> bool {
        if prefix.is_empty() {
            return self.matches_dotted(id, raw);
        }
        if raw.is_empty() {
            return false;
        }
        let Some(parent) = self.strip_dotted_suffix(id, raw) else {
            return false;
        };
        parent != NameId::ANON && self.matches_dotted(parent, prefix)
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.entries.len() <= 1
    }
}

#[inline]
fn format_u64_stack(mut n: u64, buf: &mut [u8; 20]) -> &[u8] {
    let mut i = buf.len();
    loop {
        i -= 1;
        buf[i] = b'0' + (n % 10) as u8;
        n /= 10;
        if n == 0 {
            break;
        }
    }
    &buf[i..]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn matches_dotted_covers_str_num_anon_and_edge_cases() {
        let mut names = NameInterner::new();
        let nat = names.mk_str(NameId::ANON, "Nat");
        let nat_add = names.mk_str(nat, "add");
        let deep = names.intern_dotted("Mathlib.Algebra.Ring.Basic.add_comm");
        let nat_0 = names.mk_num(nat, 0);
        let nat_0_aux = names.mk_str(nat_0, "aux");
        let nat_max = names.mk_num(nat, u64::MAX);
        let max_dotted = format!("Nat.{}", u64::MAX);

        assert!(names.matches_dotted(NameId::ANON, ""));
        assert!(!names.matches_dotted(NameId::ANON, "Nat"));
        assert!(!names.matches_dotted(NameId::ANON, "."));

        assert!(names.matches_dotted(nat, "Nat"));
        assert!(!names.matches_dotted(nat, ""));
        assert!(!names.matches_dotted(nat, "Nat."));
        assert!(!names.matches_dotted(nat, ".Nat"));

        assert!(names.matches_dotted(nat_add, "Nat.add"));
        assert!(!names.matches_dotted(nat_add, "add"));
        assert!(!names.matches_dotted(nat_add, "Init.Nat.add"));
        assert!(!names.matches_dotted(nat_add, "Nat..add"));
        assert!(!names.matches_dotted(nat_add, "Nat.add."));
        assert!(!names.matches_dotted(nat_add, ".Nat.add"));

        assert!(names.matches_dotted(deep, "Mathlib.Algebra.Ring.Basic.add_comm"));
        assert!(!names.matches_dotted(deep, "Algebra.Ring.Basic.add_comm"));

        assert!(names.matches_dotted(nat_0, "Nat.0"));
        assert!(!names.matches_dotted(nat_0, "Nat.00"));
        assert!(!names.matches_dotted(nat_0, "Nat.+0"));
        assert!(names.matches_dotted(nat_0_aux, "Nat.0.aux"));
        assert!(!names.matches_dotted(nat_0_aux, "Nat.00.aux"));
        assert!(names.matches_dotted(nat_max, &max_dotted));

        // Exhaustive equivalence with `format(id) == s` across test names and probes.
        let ids = [NameId::ANON, nat, nat_add, deep, nat_0, nat_0_aux, nat_max];
        let probes = [
            "",
            ".",
            "Nat",
            "add",
            "Nat.add",
            "Nat.0",
            "Nat.00",
            "Nat.0.aux",
            "Mathlib.Algebra.Ring.Basic.add_comm",
            "Ring.Basic.add_comm",
            max_dotted.as_str(),
        ];
        for id in ids {
            let formatted = names.format(id);
            for probe in probes {
                assert_eq!(
                    names.matches_dotted(id, probe),
                    formatted == probe,
                    "mismatch for formatted={formatted:?} vs probe={probe:?}"
                );
            }
        }
    }

    #[test]
    fn ends_with_dotted_enforces_segment_boundaries() {
        let mut names = NameInterner::new();
        let id = names.intern_dotted("A.B.C.foo");
        let ns = names.mk_str(NameId::ANON, "Ns");
        let num_parent = names.mk_num(ns, 42);
        let num_id = names.mk_str(num_parent, "bar");

        assert!(names.ends_with_dotted(id, "foo"));
        assert!(names.ends_with_dotted(id, "C.foo"));
        assert!(names.ends_with_dotted(id, "B.C.foo"));
        assert!(names.ends_with_dotted(id, "A.B.C.foo"));

        // Non-segment-boundary and mismatched suffixes must fail.
        assert!(!names.ends_with_dotted(id, "oo"));
        assert!(!names.ends_with_dotted(id, "xC.foo"));
        assert!(!names.ends_with_dotted(id, ".C.foo"));
        assert!(!names.ends_with_dotted(id, "X.A.B.C.foo"));
        assert!(!names.ends_with_dotted(id, ""));
        assert!(names.ends_with_dotted(NameId::ANON, ""));

        assert!(names.ends_with_dotted(num_id, "42.bar"));
        assert!(names.ends_with_dotted(num_id, "Ns.42.bar"));
        assert!(!names.ends_with_dotted(num_id, "2.bar"));
        assert!(!names.ends_with_dotted(num_id, "042.bar"));
    }

    #[test]
    fn matches_prefix_and_suffix_splits_namespaces_without_alloc() {
        let mut names = NameInterner::new();
        let id = names.intern_dotted("A.B.C.foo");
        let ns = names.mk_str(NameId::ANON, "Ns");
        let num_ns = names.mk_num(ns, 7);
        let num_id = names.mk_str(num_ns, "baz");

        assert!(names.matches_prefix_and_suffix(id, "A.B.C", "foo"));
        assert!(names.matches_prefix_and_suffix(id, "A.B", "C.foo"));
        assert!(names.matches_prefix_and_suffix(id, "A", "B.C.foo"));
        assert!(names.matches_prefix_and_suffix(id, "", "A.B.C.foo"));

        assert!(!names.matches_prefix_and_suffix(id, "A.B", "foo"));
        assert!(!names.matches_prefix_and_suffix(id, "X.A.B.C", "foo"));
        assert!(!names.matches_prefix_and_suffix(id, "B.C", "foo"));
        assert!(!names.matches_prefix_and_suffix(id, "A.B.C.foo", ""));
        assert!(!names.matches_prefix_and_suffix(id, "A.B", "xC.foo"));

        assert!(names.matches_prefix_and_suffix(num_id, "Ns.7", "baz"));
        assert!(names.matches_prefix_and_suffix(num_id, "Ns", "7.baz"));
        assert!(!names.matches_prefix_and_suffix(num_id, "Ns.07", "baz"));
    }
}
