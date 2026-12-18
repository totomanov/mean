//! Bounded in-RAM content-hash and verified proof-block caches.

use super::{LeanDiag, MAX_BLOCK_CACHE_ENTRIES, MAX_CACHE_ENTRIES};
use rustc_hash::FxHashMap;
use std::collections::VecDeque;

#[derive(Clone, Debug)]
pub(super) struct CachedCheck {
    pub(super) exit_code: i32,
    pub(super) diagnostics: Vec<LeanDiag>,
    pub(super) error_goal: Option<String>,
    pub(super) autofix_hint: Option<String>,
    pub(super) autofix_hints: Vec<String>,
}

pub(super) struct ContentCache {
    map: FxHashMap<(u64, u64), CachedCheck>,
    order: VecDeque<(u64, u64)>,
}

impl ContentCache {
    pub(super) fn new() -> Self {
        Self {
            map: FxHashMap::default(),
            order: VecDeque::new(),
        }
    }

    pub(super) fn len(&self) -> usize {
        self.map.len()
    }

    pub(super) fn get(&self, key: (u64, u64)) -> Option<CachedCheck> {
        self.map.get(&key).cloned()
    }

    pub(super) fn insert(&mut self, key: (u64, u64), value: CachedCheck) {
        if let Some(existing) = self.map.get_mut(&key) {
            *existing = value;
            return;
        }
        while self.map.len() >= MAX_CACHE_ENTRIES {
            let Some(oldest) = self.order.pop_front() else {
                break;
            };
            self.map.remove(&oldest);
        }
        self.order.push_back(key);
        self.map.insert(key, value);
    }
}

/// Bounded FIFO set of kernel-verified `(header_hash, local_olean_sig, prefix_skeleton_hash, body_hash)`
/// opaque proof blocks (`have ... : T := by` and top-level `theorem`/`lemma` bodies).
pub(super) struct BlockProofCache {
    set: rustc_hash::FxHashSet<(u64, u64, u64, u64)>,
    order: VecDeque<(u64, u64, u64, u64)>,
}

impl BlockProofCache {
    pub(super) fn new() -> Self {
        Self {
            set: rustc_hash::FxHashSet::default(),
            order: VecDeque::new(),
        }
    }

    pub(super) fn contains(&self, key: &(u64, u64, u64, u64)) -> bool {
        self.set.contains(key)
    }

    pub(super) fn insert(&mut self, key: (u64, u64, u64, u64)) {
        if self.set.contains(&key) {
            return;
        }
        while self.set.len() >= MAX_BLOCK_CACHE_ENTRIES {
            let Some(oldest) = self.order.pop_front() else {
                break;
            };
            self.set.remove(&oldest);
        }
        self.order.push_back(key);
        self.set.insert(key);
    }
}
