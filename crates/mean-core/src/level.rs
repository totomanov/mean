use crate::id::{LevelId, MVarId, NameId};
use rustc_hash::{FxBuildHasher, FxHashMap};
use serde::{Deserialize, Serialize};
use std::collections::hash_map::Entry;

const DEFAULT_LEVEL_CAPACITY: usize = 256;

/// Universe level expression node.
#[derive(Clone, Eq, PartialEq, Hash, Debug, Serialize, Deserialize)]
pub enum LevelData {
    Zero,
    Succ(LevelId),
    Max(LevelId, LevelId),
    IMax(LevelId, LevelId),
    Param(NameId),
    MVar(MVarId),
}

/// Hash-consed arena for universe levels (`LevelId::ZERO` and `LevelId::ONE` pre-interned).
#[derive(Clone, Debug)]
pub struct LevelArena {
    entries: Vec<LevelData>,
    dedup: FxHashMap<LevelData, LevelId>,
}

impl Default for LevelArena {
    fn default() -> Self {
        Self::new()
    }
}

impl LevelArena {
    #[must_use]
    pub fn new() -> Self {
        Self::with_capacity(DEFAULT_LEVEL_CAPACITY)
    }

    #[must_use]
    pub fn with_capacity(capacity: usize) -> Self {
        let mut a = Self {
            entries: Vec::with_capacity(capacity),
            dedup: FxHashMap::with_capacity_and_hasher(capacity, FxBuildHasher),
        };
        let z = a.intern(LevelData::Zero);
        debug_assert_eq!(z, LevelId::ZERO);
        let o = a.intern(LevelData::Succ(LevelId::ZERO));
        debug_assert_eq!(o, LevelId::ONE);
        a
    }

    /// Reserve capacity for at least `additional` more interned universe levels.
    pub fn reserve(&mut self, additional: usize) {
        self.entries.reserve(additional);
        self.dedup.reserve(additional);
    }

    pub fn intern(&mut self, data: LevelData) -> LevelId {
        match self.dedup.entry(data) {
            Entry::Occupied(entry) => *entry.get(),
            Entry::Vacant(entry) => {
                let id = LevelId(self.entries.len() as u32);
                self.entries.push(entry.key().clone());
                entry.insert(id);
                id
            }
        }
    }

    #[must_use]
    pub fn zero(&self) -> LevelId {
        LevelId::ZERO
    }

    #[must_use]
    pub fn one(&self) -> LevelId {
        LevelId::ONE
    }

    pub fn succ(&mut self, l: LevelId) -> LevelId {
        self.intern(LevelData::Succ(l))
    }

    pub fn max(&mut self, a: LevelId, b: LevelId) -> LevelId {
        if a == b {
            return a;
        }
        if a == LevelId::ZERO {
            return b;
        }
        if b == LevelId::ZERO {
            return a;
        }
        self.intern(LevelData::Max(a, b))
    }

    pub fn imax(&mut self, a: LevelId, b: LevelId) -> LevelId {
        if b == LevelId::ZERO {
            return LevelId::ZERO;
        }
        if matches!(self.get(b), LevelData::Succ(_)) {
            return self.max(a, b);
        }
        self.intern(LevelData::IMax(a, b))
    }

    pub fn param(&mut self, n: NameId) -> LevelId {
        self.intern(LevelData::Param(n))
    }

    pub fn mvar(&mut self, m: MVarId) -> LevelId {
        self.intern(LevelData::MVar(m))
    }

    #[must_use]
    pub fn get(&self, id: LevelId) -> &LevelData {
        &self.entries[id.idx()]
    }

    #[must_use]
    pub fn is_zero(&self, id: LevelId) -> bool {
        id == LevelId::ZERO
    }

    /// Normalize a universe level expression by simplifying `max` and `imax` identities:
    /// - `max 0 u -> u`, `max u 0 -> u`, `max u u -> u`
    /// - `max (succ a) (succ b) -> succ (max a b)`
    /// - `imax u 0 -> 0`, `imax 0 u -> u`, `imax u u -> u`
    /// - `imax u (succ v) -> max u (succ v)`
    pub fn normalize(&mut self, l: LevelId) -> LevelId {
        let tag = match self.get(l) {
            LevelData::Zero | LevelData::Param(_) | LevelData::MVar(_) => return l,
            LevelData::Succ(u) => (0u8, *u, LevelId::ZERO),
            LevelData::Max(a, b) => (1u8, *a, *b),
            LevelData::IMax(a, b) => (2u8, *a, *b),
        };
        match tag.0 {
            0 => {
                let nu = self.normalize(tag.1);
                if nu == tag.1 { l } else { self.succ(nu) }
            }
            1 => {
                let na = self.normalize(tag.1);
                let nb = self.normalize(tag.2);
                self.norm_max(na, nb)
            }
            _ => {
                let na = self.normalize(tag.1);
                let nb = self.normalize(tag.2);
                self.norm_imax(na, nb)
            }
        }
    }

    fn peel_succ(&self, mut l: LevelId) -> (LevelId, u32) {
        let mut offset = 0u32;
        while let LevelData::Succ(inner) = self.get(l) {
            l = *inner;
            offset = offset.saturating_add(1);
        }
        (l, offset)
    }

    fn norm_max(&mut self, a: LevelId, b: LevelId) -> LevelId {
        if a == b {
            return a;
        }
        if a == LevelId::ZERO {
            return b;
        }
        if b == LevelId::ZERO {
            return a;
        }
        if let (LevelData::Succ(a1), LevelData::Succ(b1)) = (self.get(a), self.get(b)) {
            let (a1, b1) = (*a1, *b1);
            let inner = self.norm_max(a1, b1);
            return self.succ(inner);
        }
        let (base_a, off_a) = self.peel_succ(a);
        let (base_b, off_b) = self.peel_succ(b);
        if base_a == base_b {
            return if off_a >= off_b { a } else { b };
        }
        if let LevelData::Max(x, y) = self.get(a)
            && (*x == b || *y == b)
        {
            return a;
        }
        if let LevelData::Max(x, y) = self.get(b)
            && (*x == a || *y == a)
        {
            return b;
        }
        self.max(a, b)
    }

    fn norm_imax(&mut self, a: LevelId, b: LevelId) -> LevelId {
        if b == LevelId::ZERO {
            return LevelId::ZERO;
        }
        if matches!(self.get(b), LevelData::Succ(_)) {
            return self.norm_max(a, b);
        }
        if a == LevelId::ZERO || a == b {
            return b;
        }
        self.imax(a, b)
    }
}

/// Metavariable substitution and unification state for universe levels.
#[derive(Clone, Default, Debug)]
pub struct LevelSubst {
    assignments: FxHashMap<MVarId, LevelId>,
}

impl LevelSubst {
    #[must_use]
    pub fn new() -> Self {
        Self::default()
    }

    /// Assign level metavariable `m := l`.
    pub fn assign(&mut self, m: MVarId, l: LevelId) {
        self.assignments.insert(m, l);
    }

    /// Look up the direct assignment of level metavariable `m`, if any.
    #[must_use]
    pub fn get(&self, m: MVarId) -> Option<LevelId> {
        self.assignments.get(&m).copied()
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.assignments.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.assignments.is_empty()
    }

    pub fn clear(&mut self) {
        self.assignments.clear();
    }

    /// Recursively apply all metavariable assignments in `self` to `l` and normalize the result.
    pub fn apply(&self, arena: &mut LevelArena, l: LevelId) -> LevelId {
        let substituted = self.apply_inner(arena, l, 0);
        arena.normalize(substituted)
    }

    fn apply_inner(&self, arena: &mut LevelArena, l: LevelId, depth: u32) -> LevelId {
        if depth > 64 {
            return l;
        }
        let kind = match arena.get(l) {
            LevelData::Zero | LevelData::Param(_) => return l,
            LevelData::MVar(m) => {
                let m = *m;
                return match self.assignments.get(&m) {
                    Some(&val) if val != l => self.apply_inner(arena, val, depth + 1),
                    _ => l,
                };
            }
            LevelData::Succ(u) => (0u8, *u, LevelId::ZERO),
            LevelData::Max(a, b) => (1u8, *a, *b),
            LevelData::IMax(a, b) => (2u8, *a, *b),
        };
        match kind.0 {
            0 => {
                let nu = self.apply_inner(arena, kind.1, depth + 1);
                if nu == kind.1 { l } else { arena.succ(nu) }
            }
            1 => {
                let na = self.apply_inner(arena, kind.1, depth + 1);
                let nb = self.apply_inner(arena, kind.2, depth + 1);
                if na == kind.1 && nb == kind.2 {
                    l
                } else {
                    arena.max(na, nb)
                }
            }
            _ => {
                let na = self.apply_inner(arena, kind.1, depth + 1);
                let nb = self.apply_inner(arena, kind.2, depth + 1);
                if na == kind.1 && nb == kind.2 {
                    l
                } else {
                    arena.imax(na, nb)
                }
            }
        }
    }

    /// Return `true` if `target` occurs anywhere in `l` (following existing assignments).
    fn occurs(&self, arena: &LevelArena, target: MVarId, l: LevelId, depth: u32) -> bool {
        if depth > 64 {
            return true;
        }
        match arena.get(l) {
            LevelData::Zero | LevelData::Param(_) => false,
            LevelData::MVar(m) => {
                if *m == target {
                    true
                } else if let Some(&val) = self.assignments.get(m) {
                    self.occurs(arena, target, val, depth + 1)
                } else {
                    false
                }
            }
            LevelData::Succ(u) => self.occurs(arena, target, *u, depth + 1),
            LevelData::Max(a, b) | LevelData::IMax(a, b) => {
                self.occurs(arena, target, *a, depth + 1)
                    || self.occurs(arena, target, *b, depth + 1)
            }
        }
    }

    /// Unify two universe levels, extending `self` with metavariable assignments on success.
    ///
    /// Handles `Zero`/`Succ` peeling, `MVar` assignment with occurs check, `Param`, `Max`, and
    /// `IMax`, rolling back partial assignments if a structural branch fails.
    pub fn unify(&mut self, arena: &mut LevelArena, a: LevelId, b: LevelId) -> bool {
        // Snapshot node shapes (all payload fields are Copy IDs).
        enum Shape {
            Zero,
            Succ(LevelId),
            Max(LevelId, LevelId),
            IMax(LevelId, LevelId),
            Param(NameId),
            MVar(MVarId),
        }

        let a = self.apply(arena, a);
        let b = self.apply(arena, b);
        if a == b {
            return true;
        }

        let shape = |id: LevelId| match arena.get(id) {
            LevelData::Zero => Shape::Zero,
            LevelData::Succ(u) => Shape::Succ(*u),
            LevelData::Max(x, y) => Shape::Max(*x, *y),
            LevelData::IMax(x, y) => Shape::IMax(*x, *y),
            LevelData::Param(n) => Shape::Param(*n),
            LevelData::MVar(m) => Shape::MVar(*m),
        };

        match (shape(a), shape(b)) {
            (Shape::MVar(m), _) => {
                if self.occurs(arena, m, b, 0) {
                    return false;
                }
                self.assignments.insert(m, b);
                true
            }
            (_, Shape::MVar(m)) => {
                if self.occurs(arena, m, a, 0) {
                    return false;
                }
                self.assignments.insert(m, a);
                true
            }
            (Shape::Succ(a1), Shape::Succ(b1)) => self.unify(arena, a1, b1),
            (Shape::Param(p1), Shape::Param(p2)) => p1 == p2,
            (Shape::Zero, Shape::Zero) => true,
            (Shape::Max(a1, a2), Shape::Max(b1, b2)) => {
                let snap = self.assignments.clone();
                if self.unify(arena, a1, b1) && self.unify(arena, a2, b2) {
                    return true;
                }
                self.assignments = snap.clone();
                if self.unify(arena, a1, b2) && self.unify(arena, a2, b1) {
                    return true;
                }
                self.assignments = snap;
                false
            }
            (Shape::Max(a1, a2), Shape::Zero) | (Shape::Zero, Shape::Max(a1, a2)) => {
                let snap = self.assignments.clone();
                if self.unify(arena, a1, LevelId::ZERO) && self.unify(arena, a2, LevelId::ZERO) {
                    return true;
                }
                self.assignments = snap;
                false
            }
            (Shape::Max(a1, a2), _) => {
                if a1 == b {
                    let snap = self.assignments.clone();
                    if self.unify(arena, a2, LevelId::ZERO) {
                        return true;
                    }
                    self.assignments = snap;
                }
                if a2 == b {
                    let snap = self.assignments.clone();
                    if self.unify(arena, a1, LevelId::ZERO) {
                        return true;
                    }
                    self.assignments = snap;
                }
                false
            }
            (_, Shape::Max(b1, b2)) => {
                if b1 == a {
                    let snap = self.assignments.clone();
                    if self.unify(arena, b2, LevelId::ZERO) {
                        return true;
                    }
                    self.assignments = snap;
                }
                if b2 == a {
                    let snap = self.assignments.clone();
                    if self.unify(arena, b1, LevelId::ZERO) {
                        return true;
                    }
                    self.assignments = snap;
                }
                false
            }
            (Shape::IMax(a1, a2), Shape::IMax(b1, b2)) => {
                let snap = self.assignments.clone();
                if self.unify(arena, a1, b1) && self.unify(arena, a2, b2) {
                    return true;
                }
                self.assignments = snap;
                false
            }
            (Shape::IMax(_, a2), Shape::Zero) | (Shape::Zero, Shape::IMax(_, a2)) => {
                self.unify(arena, a2, LevelId::ZERO)
            }
            _ => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::NameInterner;

    #[test]
    fn level_normalize_flattens_max_and_imax_identities() {
        let mut names = NameInterner::new();
        let mut arena = LevelArena::new();
        let u = arena.param(names.intern_dotted("u"));
        let v = arena.param(names.intern_dotted("v"));

        // Raw interned `max 0 u -> u` and `max u u -> u`
        let max_zero_u = arena.intern(LevelData::Max(LevelId::ZERO, u));
        assert_eq!(arena.normalize(max_zero_u), u);
        let max_same_u = arena.intern(LevelData::Max(u, u));
        assert_eq!(arena.normalize(max_same_u), u);

        // `imax u 0 -> 0` and `imax u (succ v) -> max u (succ v)`
        let raw_imax_0 = arena.intern(LevelData::IMax(u, LevelId::ZERO));
        assert_eq!(arena.normalize(raw_imax_0), LevelId::ZERO);
        let sv = arena.succ(v);
        let raw_imax_succ = arena.intern(LevelData::IMax(u, sv));
        assert_eq!(arena.normalize(raw_imax_succ), arena.max(u, sv));

        // `max (succ a) (succ b) -> succ (max a b)`
        let su = arena.succ(u);
        let max_su_sv = arena.intern(LevelData::Max(su, sv));
        let max_uv = arena.max(u, v);
        let expected = arena.succ(max_uv);
        assert_eq!(arena.normalize(max_su_sv), expected);

        // `max (succ u) u -> succ u`
        let max_su_u = arena.max(su, u);
        assert_eq!(arena.normalize(max_su_u), su);
    }

    #[test]
    fn level_subst_unify_succ_max_imax_and_occurs_check() {
        let mut names = NameInterner::new();
        let mut arena = LevelArena::new();
        let mut subst = LevelSubst::new();

        let u_param = arena.param(names.intern_dotted("u"));
        let v_param = arena.param(names.intern_dotted("v"));
        let m0 = MVarId(0);
        let m1 = MVarId(1);
        let m2 = MVarId(2);
        let mv0 = arena.mvar(m0);
        let mv1 = arena.mvar(m1);
        let mv2 = arena.mvar(m2);

        // `unify(succ ?u, succ (succ 0)) => ?u = succ 0`
        let lhs = arena.succ(mv0);
        let rhs = arena.succ(LevelId::ONE);
        assert!(subst.unify(&mut arena, lhs, rhs));
        assert_eq!(subst.get(m0), Some(LevelId::ONE));
        assert_eq!(subst.apply(&mut arena, lhs), rhs);

        // `unify(max 0 ?u1, param u) => ?u1 = param u`
        let max_0_mv1 = arena.intern(LevelData::Max(LevelId::ZERO, mv1));
        assert!(subst.unify(&mut arena, max_0_mv1, u_param));
        assert_eq!(subst.get(m1), Some(u_param));

        // Occurs-check rejection: `unify(?u2, succ ?u2)` fails and leaves `?u2` unassigned.
        let succ_mv2 = arena.succ(mv2);
        assert!(!subst.unify(&mut arena, mv2, succ_mv2));
        assert_eq!(subst.get(m2), None);

        // Commutative `max` unification + rollback on mismatch:
        // `unify(max ?u2 (param u), max (param u) (param v)) => ?u2 = param v`
        let max_a = arena.max(mv2, u_param);
        let max_b = arena.max(u_param, v_param);
        assert!(subst.unify(&mut arena, max_a, max_b));
        assert_eq!(subst.get(m2), Some(v_param));

        // `imax` with zero: `unify(imax (param u) ?u3, 0) => ?u3 = 0`
        let m3 = MVarId(3);
        let mv3 = arena.mvar(m3);
        let imax_u_mv3 = arena.imax(u_param, mv3);
        assert!(subst.unify(&mut arena, imax_u_mv3, LevelId::ZERO));
        assert_eq!(subst.get(m3), Some(LevelId::ZERO));

        // Conflicting concrete levels fail cleanly.
        assert!(!subst.unify(&mut arena, u_param, v_param));
        assert!(!subst.unify(&mut arena, LevelId::ZERO, LevelId::ONE));
    }
}
