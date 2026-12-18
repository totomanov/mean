use crate::id::{FVarId, LevelId, MVarId, NameId, TermId};
use crate::name::NameInterner;
use rustc_hash::{FxBuildHasher, FxHashMap};
use serde::{Deserialize, Serialize};
use smallvec::SmallVec;
use std::collections::hash_map::Entry;

const DEFAULT_TERM_CAPACITY: usize = 4_096;
const FLAG_HAS_FVAR: u8 = 1 << 0;
const FLAG_HAS_MVAR: u8 = 1 << 1;

/// Binder visibility annotation matching Lean 4's `BinderInfo`.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug, Serialize, Deserialize)]
pub enum BinderInfo {
    Default,
    Implicit,
    StrictImplicit,
    InstImplicit,
}

/// Primitive literal value stored in [`TermKind::Lit`].
#[derive(Clone, Eq, PartialEq, Hash, Debug, Serialize, Deserialize)]
pub enum Literal {
    Nat(u128),
    BigNat(String),
    Str(String),
}

/// Backend oracle that discharged a proof obligation in dev mode.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug, Serialize, Deserialize)]
pub enum OracleKind {
    SmtZ3,
    JitVm,
    EGraph,
    VcGen,
    BodyElided,
    Sorry,
    MacroShim,
}

/// Proof-erased 1-byte witness replacing LCF proof trees in dev mode.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug, Serialize, Deserialize)]
pub enum ProofStatus {
    Valid,
    Oracle(OracleKind),
    Sorry,
    Pending,
}

/// Core Lean 4 expression node stored inside [`TermArena`].
#[derive(Clone, Eq, PartialEq, Hash, Debug, Serialize, Deserialize)]
pub enum TermKind {
    BVar(u32),
    FVar(FVarId),
    MVar(MVarId),
    Sort(LevelId),
    Const(NameId, SmallVec<[LevelId; 2]>),
    App(TermId, TermId),
    Lam {
        name: NameId,
        binder_info: BinderInfo,
        ty: TermId,
        body: TermId,
    },
    Forall {
        name: NameId,
        binder_info: BinderInfo,
        ty: TermId,
        body: TermId,
    },
    Let {
        name: NameId,
        ty: TermId,
        val: TermId,
        body: TermId,
        non_dep: bool,
    },
    Lit(Literal),
    Proj {
        struct_name: NameId,
        field_idx: u32,
        expr: TermId,
    },
    MData(TermId),
    /// Dev-mode proof-erased witness token.
    ProofToken(ProofStatus),
}

/// Flat hash-consed arena storing all Lean expressions as compact 32-bit `TermId`s.
///
/// Parallel side-tables (`loose_bvar_bounds` and `has_fvar_or_mvar`) are kept in lockstep with
/// `kinds` (`SoA` layout) so O(1) closedness/fvar/mvar checks stay in L1 cache without touching
/// `TermKind` payloads.
#[derive(Clone, Debug)]
pub struct TermArena {
    kinds: Vec<TermKind>,
    loose_bvar_bounds: Vec<u32>,
    has_fvar_or_mvar: Vec<u8>,
    dedup: FxHashMap<TermKind, TermId>,
    /// Pre-interned `Sort 0` (Prop) and `Sort 1` (Type 0).
    pub prop_id: TermId,
    pub type0_id: TermId,
}

impl Default for TermArena {
    fn default() -> Self {
        Self::new()
    }
}

#[inline]
fn compute_term_meta(kind: &TermKind, bounds: &[u32], flags: &[u8]) -> (u32, u8) {
    match kind {
        TermKind::BVar(i) => (i.saturating_add(1), 0),
        TermKind::FVar(_) => (0, FLAG_HAS_FVAR),
        TermKind::MVar(_) => (0, FLAG_HAS_MVAR),
        TermKind::App(f, a) => (
            bounds[f.idx()].max(bounds[a.idx()]),
            flags[f.idx()] | flags[a.idx()],
        ),
        TermKind::Lam { ty, body, .. } | TermKind::Forall { ty, body, .. } => (
            bounds[ty.idx()].max(bounds[body.idx()].saturating_sub(1)),
            flags[ty.idx()] | flags[body.idx()],
        ),
        TermKind::Let { ty, val, body, .. } => (
            bounds[ty.idx()]
                .max(bounds[val.idx()])
                .max(bounds[body.idx()].saturating_sub(1)),
            flags[ty.idx()] | flags[val.idx()] | flags[body.idx()],
        ),
        TermKind::Proj { expr, .. } | TermKind::MData(expr) => {
            (bounds[expr.idx()], flags[expr.idx()])
        }
        TermKind::Sort(_) | TermKind::Const(_, _) | TermKind::Lit(_) | TermKind::ProofToken(_) => {
            (0, 0)
        }
    }
}

impl TermArena {
    #[must_use]
    pub fn new() -> Self {
        Self::with_capacity(DEFAULT_TERM_CAPACITY)
    }

    #[must_use]
    pub fn with_capacity(capacity: usize) -> Self {
        let mut arena = Self {
            kinds: Vec::with_capacity(capacity),
            loose_bvar_bounds: Vec::with_capacity(capacity),
            has_fvar_or_mvar: Vec::with_capacity(capacity),
            dedup: FxHashMap::with_capacity_and_hasher(capacity, FxBuildHasher),
            prop_id: TermId::INVALID,
            type0_id: TermId::INVALID,
        };
        arena.prop_id = arena.intern(TermKind::Sort(LevelId::ZERO));
        arena.type0_id = arena.intern(TermKind::Sort(LevelId::ONE));
        arena
    }

    /// Reserve capacity for at least `additional` more interned terms across all parallel tables.
    pub fn reserve(&mut self, additional: usize) {
        self.kinds.reserve(additional);
        self.loose_bvar_bounds.reserve(additional);
        self.has_fvar_or_mvar.reserve(additional);
        self.dedup.reserve(additional);
    }

    #[inline]
    pub fn intern(&mut self, kind: TermKind) -> TermId {
        match self.dedup.entry(kind) {
            Entry::Occupied(entry) => *entry.get(),
            Entry::Vacant(entry) => {
                let (bound, flags) =
                    compute_term_meta(entry.key(), &self.loose_bvar_bounds, &self.has_fvar_or_mvar);
                let id = TermId(self.kinds.len() as u32);
                self.kinds.push(entry.key().clone());
                self.loose_bvar_bounds.push(bound);
                self.has_fvar_or_mvar.push(flags);
                entry.insert(id);
                id
            }
        }
    }

    #[inline]
    #[must_use]
    pub fn get(&self, id: TermId) -> &TermKind {
        &self.kinds[id.idx()]
    }

    /// Exact strict upper bound on loose de Bruijn indices in `id` (`0` iff closed).
    #[inline]
    #[must_use]
    pub fn loose_bvar_bound(&self, id: TermId) -> u32 {
        self.loose_bvar_bounds[id.idx()]
    }

    /// Return `true` iff `id` contains any loose (unbound) de Bruijn variable.
    #[inline]
    #[must_use]
    pub fn has_loose_bvars(&self, id: TermId) -> bool {
        self.loose_bvar_bounds[id.idx()] > 0
    }

    /// Return `true` iff `id` contains any free variable (`TermKind::FVar`).
    #[inline]
    #[must_use]
    pub fn has_fvar(&self, id: TermId) -> bool {
        (self.has_fvar_or_mvar[id.idx()] & FLAG_HAS_FVAR) != 0
    }

    /// Return `true` iff `id` contains any metavariable (`TermKind::MVar`).
    #[inline]
    #[must_use]
    pub fn has_mvar(&self, id: TermId) -> bool {
        (self.has_fvar_or_mvar[id.idx()] & FLAG_HAS_MVAR) != 0
    }

    #[inline]
    #[must_use]
    pub fn len(&self) -> usize {
        self.kinds.len()
    }

    #[inline]
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.kinds.is_empty()
    }

    #[inline]
    pub fn mk_bvar(&mut self, idx: u32) -> TermId {
        self.intern(TermKind::BVar(idx))
    }

    #[inline]
    pub fn mk_fvar(&mut self, fvar: FVarId) -> TermId {
        self.intern(TermKind::FVar(fvar))
    }

    #[inline]
    pub fn mk_mvar(&mut self, mvar: MVarId) -> TermId {
        self.intern(TermKind::MVar(mvar))
    }

    #[inline]
    pub fn mk_sort(&mut self, level: LevelId) -> TermId {
        self.intern(TermKind::Sort(level))
    }

    #[inline]
    pub fn mk_const(&mut self, name: NameId, levels: impl Into<SmallVec<[LevelId; 2]>>) -> TermId {
        self.intern(TermKind::Const(name, levels.into()))
    }

    #[inline]
    pub fn mk_const0(&mut self, name: NameId) -> TermId {
        self.intern(TermKind::Const(name, SmallVec::new()))
    }

    #[inline]
    pub fn mk_app(&mut self, f: TermId, a: TermId) -> TermId {
        self.intern(TermKind::App(f, a))
    }

    pub fn mk_app_chain(&mut self, mut f: TermId, args: &[TermId]) -> TermId {
        for &a in args {
            f = self.mk_app(f, a);
        }
        f
    }

    pub fn mk_lam(
        &mut self,
        name: NameId,
        binder_info: BinderInfo,
        ty: TermId,
        body: TermId,
    ) -> TermId {
        self.intern(TermKind::Lam {
            name,
            binder_info,
            ty,
            body,
        })
    }

    pub fn mk_forall(
        &mut self,
        name: NameId,
        binder_info: BinderInfo,
        ty: TermId,
        body: TermId,
    ) -> TermId {
        self.intern(TermKind::Forall {
            name,
            binder_info,
            ty,
            body,
        })
    }

    pub fn mk_arrow(&mut self, domain: TermId, codomain: TermId) -> TermId {
        let shifted = self.lift_bvars(codomain, 0, 1);
        self.mk_forall(NameId::ANON, BinderInfo::Default, domain, shifted)
    }

    pub fn mk_let(
        &mut self,
        name: NameId,
        ty: TermId,
        val: TermId,
        body: TermId,
        non_dep: bool,
    ) -> TermId {
        self.intern(TermKind::Let {
            name,
            ty,
            val,
            body,
            non_dep,
        })
    }

    pub fn mk_nat(&mut self, n: u128) -> TermId {
        self.intern(TermKind::Lit(Literal::Nat(n)))
    }

    pub fn mk_str(&mut self, s: impl Into<String>) -> TermId {
        self.intern(TermKind::Lit(Literal::Str(s.into())))
    }

    pub fn mk_proj(&mut self, struct_name: NameId, field_idx: u32, expr: TermId) -> TermId {
        self.intern(TermKind::Proj {
            struct_name,
            field_idx,
            expr,
        })
    }

    pub fn mk_proof_token(&mut self, status: ProofStatus) -> TermId {
        self.intern(TermKind::ProofToken(status))
    }

    /// Unwrap nested `App` into `(head, [arg0, arg1, ...])`.
    #[must_use]
    pub fn collect_app(&self, mut id: TermId) -> (TermId, SmallVec<[TermId; 8]>) {
        let mut args = SmallVec::new();
        loop {
            match self.get(id) {
                TermKind::App(f, a) => {
                    args.push(*a);
                    id = *f;
                }
                TermKind::MData(inner) => id = *inner,
                _ => break,
            }
        }
        args.reverse();
        (id, args)
    }

    /// Shift all de Bruijn indices `>= cutoff` by `delta`.
    pub fn lift_bvars(&mut self, id: TermId, cutoff: u32, delta: i32) -> TermId {
        if delta == 0 || self.loose_bvar_bound(id) <= cutoff {
            return id;
        }
        match *self.get(id) {
            TermKind::BVar(i) => {
                if i >= cutoff {
                    let ni = (i64::from(i) + i64::from(delta)).max(0) as u32;
                    self.mk_bvar(ni)
                } else {
                    id
                }
            }
            TermKind::App(f, a) => {
                let nf = self.lift_bvars(f, cutoff, delta);
                let na = self.lift_bvars(a, cutoff, delta);
                if nf == f && na == a {
                    id
                } else {
                    self.mk_app(nf, na)
                }
            }
            TermKind::Lam {
                name,
                binder_info,
                ty,
                body,
            } => {
                let nty = self.lift_bvars(ty, cutoff, delta);
                let nbody = self.lift_bvars(body, cutoff + 1, delta);
                if nty == ty && nbody == body {
                    id
                } else {
                    self.mk_lam(name, binder_info, nty, nbody)
                }
            }
            TermKind::Forall {
                name,
                binder_info,
                ty,
                body,
            } => {
                let nty = self.lift_bvars(ty, cutoff, delta);
                let nbody = self.lift_bvars(body, cutoff + 1, delta);
                if nty == ty && nbody == body {
                    id
                } else {
                    self.mk_forall(name, binder_info, nty, nbody)
                }
            }
            TermKind::Let {
                name,
                ty,
                val,
                body,
                non_dep,
            } => {
                let nty = self.lift_bvars(ty, cutoff, delta);
                let nval = self.lift_bvars(val, cutoff, delta);
                let nbody = self.lift_bvars(body, cutoff + 1, delta);
                if nty == ty && nval == val && nbody == body {
                    id
                } else {
                    self.mk_let(name, nty, nval, nbody, non_dep)
                }
            }
            TermKind::Proj {
                struct_name,
                field_idx,
                expr,
            } => {
                let ne = self.lift_bvars(expr, cutoff, delta);
                if ne == expr {
                    id
                } else {
                    self.mk_proj(struct_name, field_idx, ne)
                }
            }
            TermKind::MData(inner) => {
                let ni = self.lift_bvars(inner, cutoff, delta);
                if ni == inner {
                    id
                } else {
                    self.intern(TermKind::MData(ni))
                }
            }
            TermKind::FVar(_)
            | TermKind::MVar(_)
            | TermKind::Sort(_)
            | TermKind::Const(_, _)
            | TermKind::Lit(_)
            | TermKind::ProofToken(_) => id,
        }
    }

    /// Substitute `BVar(0)` with `replacement` (adjusting outer bound indices).
    pub fn instantiate_bvar(&mut self, expr: TermId, replacement: TermId) -> TermId {
        self.instantiate_bvar_at(expr, replacement, 0)
    }

    fn instantiate_bvar_at(&mut self, expr: TermId, replacement: TermId, depth: u32) -> TermId {
        if self.loose_bvar_bound(expr) <= depth {
            return expr;
        }
        match *self.get(expr) {
            TermKind::BVar(i) => match i.cmp(&depth) {
                std::cmp::Ordering::Equal => self.lift_bvars(replacement, 0, depth as i32),
                std::cmp::Ordering::Greater => self.mk_bvar(i - 1),
                std::cmp::Ordering::Less => expr,
            },
            TermKind::App(f, a) => {
                let nf = self.instantiate_bvar_at(f, replacement, depth);
                let na = self.instantiate_bvar_at(a, replacement, depth);
                if nf == f && na == a {
                    expr
                } else {
                    self.mk_app(nf, na)
                }
            }
            TermKind::Lam {
                name,
                binder_info,
                ty,
                body,
            } => {
                let nty = self.instantiate_bvar_at(ty, replacement, depth);
                let nbody = self.instantiate_bvar_at(body, replacement, depth + 1);
                if nty == ty && nbody == body {
                    expr
                } else {
                    self.mk_lam(name, binder_info, nty, nbody)
                }
            }
            TermKind::Forall {
                name,
                binder_info,
                ty,
                body,
            } => {
                let nty = self.instantiate_bvar_at(ty, replacement, depth);
                let nbody = self.instantiate_bvar_at(body, replacement, depth + 1);
                if nty == ty && nbody == body {
                    expr
                } else {
                    self.mk_forall(name, binder_info, nty, nbody)
                }
            }
            TermKind::Let {
                name,
                ty,
                val,
                body,
                non_dep,
            } => {
                let nty = self.instantiate_bvar_at(ty, replacement, depth);
                let nval = self.instantiate_bvar_at(val, replacement, depth);
                let nbody = self.instantiate_bvar_at(body, replacement, depth + 1);
                if nty == ty && nval == val && nbody == body {
                    expr
                } else {
                    self.mk_let(name, nty, nval, nbody, non_dep)
                }
            }
            TermKind::Proj {
                struct_name,
                field_idx,
                expr: inner,
            } => {
                let ni = self.instantiate_bvar_at(inner, replacement, depth);
                if ni == inner {
                    expr
                } else {
                    self.mk_proj(struct_name, field_idx, ni)
                }
            }
            TermKind::MData(inner) => {
                let ni = self.instantiate_bvar_at(inner, replacement, depth);
                if ni == inner {
                    expr
                } else {
                    self.intern(TermKind::MData(ni))
                }
            }
            TermKind::FVar(_)
            | TermKind::MVar(_)
            | TermKind::Sort(_)
            | TermKind::Const(_, _)
            | TermKind::Lit(_)
            | TermKind::ProofToken(_) => expr,
        }
    }

    /// Return `true` if `BVar(target)` occurs free inside `expr`.
    /// Check whether `expr` contains a free occurrence of de Bruijn index `target`.
    ///
    /// Uses DAG-safe visited memoization once traversal exceeds 32 steps so shared `.olean`
    /// expression DAGs run in `O(|V|)` instead of exponential `O(2^depth)`.
    pub fn has_bvar(&self, expr: TermId, target: u32) -> bool {
        if self.loose_bvar_bound(expr) <= target {
            return false;
        }
        let mut stack: Vec<(TermId, u32)> = vec![(expr, target)];
        let mut visited: Option<rustc_hash::FxHashSet<(TermId, u32)>> = None;
        let mut steps = 0usize;

        while let Some((cur, tgt)) = stack.pop() {
            if self.loose_bvar_bound(cur) <= tgt {
                continue;
            }
            steps += 1;
            if steps > 32 {
                let set = visited.get_or_insert_with(rustc_hash::FxHashSet::default);
                if !set.insert((cur, tgt)) {
                    continue;
                }
            }
            match self.get(cur) {
                TermKind::BVar(i) => {
                    if *i == tgt {
                        return true;
                    }
                }
                TermKind::App(f, a) => {
                    stack.push((*a, tgt));
                    stack.push((*f, tgt));
                }
                TermKind::Lam { ty, body, .. } | TermKind::Forall { ty, body, .. } => {
                    stack.push((*body, tgt + 1));
                    stack.push((*ty, tgt));
                }
                TermKind::Let { ty, val, body, .. } => {
                    stack.push((*body, tgt + 1));
                    stack.push((*val, tgt));
                    stack.push((*ty, tgt));
                }
                TermKind::Proj { expr: inner, .. } | TermKind::MData(inner) => {
                    stack.push((*inner, tgt));
                }
                _ => {}
            }
        }
        false
    }

    /// Replace occurrences of `target` free variable with `replacement`.
    pub fn subst_fvar(&mut self, expr: TermId, target: FVarId, replacement: TermId) -> TermId {
        if !self.has_fvar(expr) {
            return expr;
        }
        match *self.get(expr) {
            TermKind::FVar(fv) if fv == target => replacement,
            TermKind::App(f, a) => {
                let nf = self.subst_fvar(f, target, replacement);
                let na = self.subst_fvar(a, target, replacement);
                if nf == f && na == a {
                    expr
                } else {
                    self.mk_app(nf, na)
                }
            }
            TermKind::Lam {
                name,
                binder_info,
                ty,
                body,
            } => {
                let nty = self.subst_fvar(ty, target, replacement);
                let nbody = if self.has_fvar(body) {
                    let lifted = self.lift_bvars(replacement, 0, 1);
                    self.subst_fvar(body, target, lifted)
                } else {
                    body
                };
                if nty == ty && nbody == body {
                    expr
                } else {
                    self.mk_lam(name, binder_info, nty, nbody)
                }
            }
            TermKind::Forall {
                name,
                binder_info,
                ty,
                body,
            } => {
                let nty = self.subst_fvar(ty, target, replacement);
                let nbody = if self.has_fvar(body) {
                    let lifted = self.lift_bvars(replacement, 0, 1);
                    self.subst_fvar(body, target, lifted)
                } else {
                    body
                };
                if nty == ty && nbody == body {
                    expr
                } else {
                    self.mk_forall(name, binder_info, nty, nbody)
                }
            }
            TermKind::Let {
                name,
                ty,
                val,
                body,
                non_dep,
            } => {
                let nty = self.subst_fvar(ty, target, replacement);
                let nval = self.subst_fvar(val, target, replacement);
                let nbody = if self.has_fvar(body) {
                    let lifted = self.lift_bvars(replacement, 0, 1);
                    self.subst_fvar(body, target, lifted)
                } else {
                    body
                };
                if nty == ty && nval == val && nbody == body {
                    expr
                } else {
                    self.mk_let(name, nty, nval, nbody, non_dep)
                }
            }
            TermKind::Proj {
                struct_name,
                field_idx,
                expr: inner,
            } => {
                let ni = self.subst_fvar(inner, target, replacement);
                if ni == inner {
                    expr
                } else {
                    self.mk_proj(struct_name, field_idx, ni)
                }
            }
            TermKind::MData(inner) => {
                let ni = self.subst_fvar(inner, target, replacement);
                if ni == inner {
                    expr
                } else {
                    self.intern(TermKind::MData(ni))
                }
            }
            _ => expr,
        }
    }

    /// Compact human-readable pretty printer for diagnostics & goals.
    #[must_use]
    pub fn pretty(&self, id: TermId, names: &NameInterner) -> String {
        let mut binders = Vec::new();
        self.pretty_depth(id, names, 0, &mut binders)
    }

    fn pretty_depth(
        &self,
        id: TermId,
        names: &NameInterner,
        depth: usize,
        binders: &mut Vec<String>,
    ) -> String {
        if depth > 48 {
            return "...".to_string();
        }
        match self.get(id) {
            TermKind::BVar(i) => {
                let idx = *i as usize;
                if idx < binders.len() {
                    binders[binders.len() - 1 - idx].clone()
                } else {
                    format!("#{i}")
                }
            }
            TermKind::FVar(fv) => format!("x{}", fv.0),
            TermKind::MVar(mv) => format!("?m{}", mv.0),
            TermKind::Sort(l) => {
                if *l == LevelId::ZERO {
                    "Prop".to_string()
                } else if *l == LevelId::ONE {
                    "Type".to_string()
                } else {
                    format!("Sort u{}", l.0)
                }
            }
            TermKind::Const(n, _) => names.format(*n),
            TermKind::Lit(Literal::Nat(n)) => n.to_string(),
            TermKind::Lit(Literal::BigNat(s)) => s.clone(),
            TermKind::Lit(Literal::Str(s)) => format!("{s:?}"),
            TermKind::ProofToken(st) => format!("⟨{st:?}⟩"),
            TermKind::MData(inner) => self.pretty_depth(*inner, names, depth + 1, binders),
            TermKind::Proj {
                struct_name,
                field_idx,
                expr,
            } => format!(
                "{}.{}.{}",
                self.pretty_depth(*expr, names, depth + 1, binders),
                names.format(*struct_name),
                field_idx
            ),
            TermKind::App(_, _) => {
                let (head, args) = self.collect_app(id);
                let head_s = self.pretty_depth(head, names, depth + 1, binders);
                if let TermKind::Const(n, _) = self.get(head) {
                    let fname = names.format(*n);
                    if args.len() == 3 && fname == "Eq" {
                        return format!(
                            "{} = {}",
                            self.pretty_depth(args[1], names, depth + 1, binders),
                            self.pretty_depth(args[2], names, depth + 1, binders)
                        );
                    }
                    if args.len() == 2 {
                        let op = match fname.as_str() {
                            "And" => Some("∧"),
                            "Or" => Some("∨"),
                            "Iff" => Some("↔"),
                            "Nat.add" | "Int.add" => Some("+"),
                            "Nat.sub" | "Int.sub" => Some("-"),
                            "Nat.mul" | "Int.mul" => Some("*"),
                            "Nat.div" | "Int.div" => Some("/"),
                            "Nat.mod" | "Int.mod" => Some("%"),
                            "Nat.le" | "LE.le" => Some("≤"),
                            "Nat.lt" | "LT.lt" => Some("<"),
                            _ => None,
                        };
                        if let Some(op) = op {
                            return format!(
                                "({} {} {})",
                                self.pretty_depth(args[0], names, depth + 1, binders),
                                op,
                                self.pretty_depth(args[1], names, depth + 1, binders)
                            );
                        }
                    }
                    if args.len() == 4 {
                        let op = match fname.as_str() {
                            "LE.le" => Some("≤"),
                            "LT.lt" => Some("<"),
                            "HAdd.hAdd" => Some("+"),
                            "HSub.hSub" => Some("-"),
                            "HMul.hMul" => Some("*"),
                            "HDiv.hDiv" => Some("/"),
                            "HMod.hMod" => Some("%"),
                            _ => None,
                        };
                        if let Some(op) = op {
                            return format!(
                                "({} {} {})",
                                self.pretty_depth(args[args.len() - 2], names, depth + 1, binders),
                                op,
                                self.pretty_depth(args[args.len() - 1], names, depth + 1, binders)
                            );
                        }
                    }
                }
                let args_s: Vec<String> = args
                    .iter()
                    .map(|a| self.pretty_depth(*a, names, depth + 1, binders))
                    .collect();
                format!("({head_s} {})", args_s.join(" "))
            }
            TermKind::Lam { name, ty, body, .. } => {
                let bname = if names.is_anonymous(*name) {
                    format!("x{}", binders.len())
                } else {
                    names.format(*name)
                };
                let ty_s = self.pretty_depth(*ty, names, depth + 1, binders);
                binders.push(bname.clone());
                let body_s = self.pretty_depth(*body, names, depth + 1, binders);
                binders.pop();
                format!("(fun {bname} : {ty_s} => {body_s})")
            }
            TermKind::Forall { name, ty, body, .. } => {
                let ty_s = self.pretty_depth(*ty, names, depth + 1, binders);
                if self.has_bvar(*body, 0) {
                    let bname = if names.is_anonymous(*name) {
                        format!("x{}", binders.len())
                    } else {
                        names.format(*name)
                    };
                    binders.push(bname.clone());
                    let body_s = self.pretty_depth(*body, names, depth + 1, binders);
                    binders.pop();
                    format!("(∀ {bname} : {ty_s}, {body_s})")
                } else {
                    binders.push("_".to_string());
                    let body_s = self.pretty_depth(*body, names, depth + 1, binders);
                    binders.pop();
                    format!("({ty_s} → {body_s})")
                }
            }
            TermKind::Let {
                name,
                ty,
                val,
                body,
                ..
            } => {
                let bname = if names.is_anonymous(*name) {
                    format!("v{}", binders.len())
                } else {
                    names.format(*name)
                };
                let ty_s = self.pretty_depth(*ty, names, depth + 1, binders);
                let val_s = self.pretty_depth(*val, names, depth + 1, binders);
                binders.push(bname.clone());
                let body_s = self.pretty_depth(*body, names, depth + 1, binders);
                binders.pop();
                format!("(let {bname} : {ty_s} := {val_s}; {body_s})")
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Environment;

    struct TestEnv {
        env: Environment,
    }

    impl TestEnv {
        fn new() -> Self {
            Self {
                env: Environment::new(),
            }
        }
        fn name(&mut self, s: &str) -> NameId {
            self.env.names.intern_dotted(s)
        }
        fn nat_ty(&mut self) -> TermId {
            let n = self.name("Nat");
            self.env.terms.mk_const(n, vec![])
        }
        fn nat(&mut self, v: u128) -> TermId {
            self.env.terms.mk_nat(v)
        }
        fn c(&mut self, s: &str) -> TermId {
            let n = self.name(s);
            self.env.terms.mk_const(n, vec![])
        }
        fn app2(&mut self, head: &str, a: TermId, b: TermId) -> TermId {
            let h = self.name(head);
            let hc = self.env.terms.mk_const(h, vec![]);
            let ha = self.env.terms.mk_app(hc, a);
            self.env.terms.mk_app(ha, b)
        }
        fn lam(&mut self, name: &str, ty: TermId, body: TermId) -> TermId {
            let n = self.name(name);
            self.env.terms.mk_lam(n, BinderInfo::Default, ty, body)
        }
        fn forall(&mut self, name: &str, ty: TermId, body: TermId) -> TermId {
            let n = self.name(name);
            self.env.terms.mk_forall(n, BinderInfo::Default, ty, body)
        }
    }

    #[test]
    fn arena_hash_cons_lift_beta_instantiate_and_pretty() {
        let mut t = TestEnv::new();
        let nat = t.nat_ty();
        let b0 = t.env.terms.mk_bvar(0);
        let b1 = t.env.terms.mk_bvar(1);
        let one = t.nat(1);
        // Hash-consing identity
        assert_eq!(t.nat(1), one);
        // Lift shifts bvars >= cutoff and leaves lower binders intact
        let add_bvars = t.app2("Nat.add", b1, b0);
        let inner_lam = t.lam("y", nat, add_bvars);
        let lifted = t.env.terms.lift_bvars(inner_lam, 0, 2);
        let b3 = t.env.terms.mk_bvar(3);
        let expected_body = t.app2("Nat.add", b3, b0);
        assert_eq!(lifted, t.lam("y", nat, expected_body));
        // Beta-instantiate `(fun x => fun y => x + y) 1` -> `fun y => 1 + y`
        let reduced = t.env.terms.instantiate_bvar(inner_lam, one);
        let add_1_y = t.app2("Nat.add", one, b0);
        assert_eq!(reduced, t.lam("y", nat, add_1_y));
        assert_eq!(
            t.env.terms.pretty(reduced, &t.env.names),
            "(fun y : Nat => (1 + y))"
        );
        let arrow = t.env.terms.mk_arrow(nat, nat);
        assert_eq!(t.env.terms.pretty(arrow, &t.env.names), "(Nat → Nat)");
    }

    #[test]
    fn loose_bvar_bound_exact_across_all_term_kinds() {
        let mut t = TestEnv::new();
        let nat = t.nat_ty();
        let one = t.nat(1);
        let fv = t.env.terms.mk_fvar(FVarId::new(7));
        let mv = t.env.terms.mk_mvar(MVarId::new(3));
        let tok = t.env.terms.mk_proof_token(ProofStatus::Valid);

        // Closed leaves
        for leaf in [
            t.env.terms.prop_id,
            t.env.terms.type0_id,
            nat,
            one,
            fv,
            mv,
            tok,
        ] {
            assert_eq!(t.env.terms.loose_bvar_bound(leaf), 0);
            assert!(!t.env.terms.has_loose_bvars(leaf));
        }

        // BVars (including saturation at u32::MAX)
        let b0 = t.env.terms.mk_bvar(0);
        let b1 = t.env.terms.mk_bvar(1);
        let b2 = t.env.terms.mk_bvar(2);
        let b5 = t.env.terms.mk_bvar(5);
        let bmax = t.env.terms.mk_bvar(u32::MAX);
        assert_eq!(t.env.terms.loose_bvar_bound(b0), 1);
        assert_eq!(t.env.terms.loose_bvar_bound(b1), 2);
        assert_eq!(t.env.terms.loose_bvar_bound(b2), 3);
        assert_eq!(t.env.terms.loose_bvar_bound(b5), 6);
        assert_eq!(t.env.terms.loose_bvar_bound(bmax), u32::MAX);
        assert!(t.env.terms.has_loose_bvars(b0));

        // App takes max of children
        let app_0_2 = t.env.terms.mk_app(b0, b2);
        assert_eq!(t.env.terms.loose_bvar_bound(app_0_2), 3);
        let app_closed = t.env.terms.mk_app(nat, one);
        assert_eq!(t.env.terms.loose_bvar_bound(app_closed), 0);

        // Lam / Forall: max(bound[ty], bound[body].saturating_sub(1))
        let id_lam = t.lam("x", nat, b0);
        assert_eq!(t.env.terms.loose_bvar_bound(id_lam), 0);
        assert!(!t.env.terms.has_loose_bvars(id_lam));

        let open_lam_body = t.lam("x", nat, app_0_2); // b2 under 1 binder -> loose b1 -> bound 2
        assert_eq!(t.env.terms.loose_bvar_bound(open_lam_body), 2);

        let open_lam_ty = t.lam("x", b2, b0); // ty has b2 (bound 3), body has b0 (0 after binder)
        assert_eq!(t.env.terms.loose_bvar_bound(open_lam_ty), 3);

        let closed_forall = t.forall("x", nat, b0);
        assert_eq!(t.env.terms.loose_bvar_bound(closed_forall), 0);
        let open_forall = t.forall("x", b1, b5); // max(2, 6 - 1) = 5
        assert_eq!(t.env.terms.loose_bvar_bound(open_forall), 5);

        // Nested binders: `fun _ : Nat => forall _ : Nat, #1` is closed!
        let inner_forall = t.forall("y", nat, b1);
        let nested_closed = t.lam("x", nat, inner_forall);
        assert_eq!(t.env.terms.loose_bvar_bound(nested_closed), 0);
        assert!(!t.env.terms.has_loose_bvars(nested_closed));

        // Let: max(bound[ty], bound[val], bound[body].saturating_sub(1))
        let x_name = t.name("x");
        let closed_let = t.env.terms.mk_let(x_name, nat, one, b0, false);
        assert_eq!(t.env.terms.loose_bvar_bound(closed_let), 0);
        let let_val_open = t.env.terms.mk_let(x_name, nat, b2, b0, false);
        assert_eq!(t.env.terms.loose_bvar_bound(let_val_open), 3);
        let let_ty_open = t.env.terms.mk_let(x_name, b5, one, b1, true);
        assert_eq!(t.env.terms.loose_bvar_bound(let_ty_open), 6);
        let let_body_open = t.env.terms.mk_let(x_name, nat, one, b5, false);
        assert_eq!(t.env.terms.loose_bvar_bound(let_body_open), 5);

        // Proj and MData forward inner bound unchanged
        let pair_name = t.name("Prod");
        let proj_open = t.env.terms.mk_proj(pair_name, 0, app_0_2);
        let mdata_open = t.env.terms.intern(TermKind::MData(proj_open));
        assert_eq!(t.env.terms.loose_bvar_bound(proj_open), 3);
        assert_eq!(t.env.terms.loose_bvar_bound(mdata_open), 3);
    }

    #[test]
    fn has_fvar_and_has_mvar_flags_propagate_exactly() {
        let mut t = TestEnv::new();
        let nat = t.nat_ty();
        let b0 = t.env.terms.mk_bvar(0);
        let fv0 = FVarId::new(0);
        let fv1 = FVarId::new(1);
        let mv0 = MVarId::new(0);
        let f0 = t.env.terms.mk_fvar(fv0);
        let f1 = t.env.terms.mk_fvar(fv1);
        let m0 = t.env.terms.mk_mvar(mv0);

        assert!(!t.env.terms.has_fvar(nat) && !t.env.terms.has_mvar(nat));
        assert!(!t.env.terms.has_fvar(b0) && !t.env.terms.has_mvar(b0));
        assert!(t.env.terms.has_fvar(f0) && !t.env.terms.has_mvar(f0));
        assert!(!t.env.terms.has_fvar(m0) && t.env.terms.has_mvar(m0));

        // App combinations
        let fvar_app = t.env.terms.mk_app(nat, f0);
        let mvar_app = t.env.terms.mk_app(m0, b0);
        let app_both = t.env.terms.mk_app(fvar_app, mvar_app);
        assert!(t.env.terms.has_fvar(fvar_app) && !t.env.terms.has_mvar(fvar_app));
        assert!(!t.env.terms.has_fvar(mvar_app) && t.env.terms.has_mvar(mvar_app));
        assert!(t.env.terms.has_fvar(app_both) && t.env.terms.has_mvar(app_both));

        // Lam / Forall / Let / Proj / MData propagation
        let lam_f = t.lam("x", f0, b0);
        assert!(t.env.terms.has_fvar(lam_f) && !t.env.terms.has_mvar(lam_f));
        let forall_m = t.forall("x", nat, m0);
        assert!(!t.env.terms.has_fvar(forall_m) && t.env.terms.has_mvar(forall_m));

        let x_name = t.name("x");
        let let_val_m = t.env.terms.mk_let(x_name, nat, m0, b0, false);
        assert!(!t.env.terms.has_fvar(let_val_m) && t.env.terms.has_mvar(let_val_m));
        let let_both = t.env.terms.mk_let(x_name, f1, m0, b0, false);
        assert!(t.env.terms.has_fvar(let_both) && t.env.terms.has_mvar(let_both));

        let prod = t.name("Prod");
        let proj_fm = t.env.terms.mk_proj(prod, 1, app_both);
        let mdata_fm = t.env.terms.intern(TermKind::MData(proj_fm));
        assert!(t.env.terms.has_fvar(proj_fm) && t.env.terms.has_mvar(proj_fm));
        assert!(t.env.terms.has_fvar(mdata_fm) && t.env.terms.has_mvar(mdata_fm));

        // Substituting away the sole FVar yields a term with `has_fvar == false`.
        let one = t.nat(1);
        let substituted = t.env.terms.subst_fvar(app_both, fv0, one);
        assert!(!t.env.terms.has_fvar(substituted));
        assert!(t.env.terms.has_mvar(substituted));

        // Substituting under Lam when only `ty` has FVar preserves closed body and avoids lifting `replacement`.
        let open_repl = t.env.terms.mk_bvar(4);
        let lam_ty_fvar = t.lam("y", f0, b0);
        let substituted_ty = t.env.terms.subst_fvar(lam_ty_fvar, fv0, open_repl);
        assert_eq!(substituted_ty, t.lam("y", open_repl, b0));
        assert!(!t.env.terms.has_fvar(substituted_ty));
        assert_eq!(t.env.terms.loose_bvar_bound(substituted_ty), 5);

        // Substituting inside binder body lifts replacement's loose bvars by 1.
        let body_app = t.env.terms.mk_app(f0, b0);
        let lam_body_fvar = t.lam("y", nat, body_app);
        let substituted_body = t.env.terms.subst_fvar(lam_body_fvar, fv0, open_repl);
        let b5 = t.env.terms.mk_bvar(5);
        let expected_body_app = t.env.terms.mk_app(b5, b0);
        assert_eq!(substituted_body, t.lam("y", nat, expected_body_app));
    }

    #[test]
    fn short_circuits_preserve_identity_and_skip_closed_subtrees() {
        let mut t = TestEnv::new();
        let nat = t.nat_ty();
        let b0 = t.env.terms.mk_bvar(0);
        let one = t.nat(1);
        let succ = t.c("Nat.succ");

        // Build a deep closed term (no loose bvars, no fvars, no mvars).
        let add_b0_one = t.app2("Nat.add", b0, one);
        let mut deep_closed = t.lam("x", nat, add_b0_one);
        for _ in 0..64 {
            deep_closed = t.env.terms.mk_app(succ, deep_closed);
        }
        assert_eq!(t.env.terms.loose_bvar_bound(deep_closed), 0);
        assert!(!t.env.terms.has_loose_bvars(deep_closed));
        assert!(!t.env.terms.has_fvar(deep_closed));
        assert!(!t.env.terms.has_mvar(deep_closed));

        let len_before = t.env.terms.len();

        // All four operations short-circuit in O(1) and intern zero new nodes.
        assert_eq!(t.env.terms.lift_bvars(deep_closed, 0, 5), deep_closed);
        assert_eq!(t.env.terms.lift_bvars(deep_closed, 3, -1), deep_closed);
        assert_eq!(t.env.terms.instantiate_bvar(deep_closed, one), deep_closed);
        assert!(!t.env.terms.has_bvar(deep_closed, 0));
        assert!(!t.env.terms.has_bvar(deep_closed, 7));
        assert_eq!(
            t.env.terms.subst_fvar(deep_closed, FVarId::new(0), one),
            deep_closed
        );
        assert_eq!(t.env.terms.len(), len_before);

        // Cutoff / target boundary checks on an open term with bound == 2 (contains BVar(1)).
        let b1 = t.env.terms.mk_bvar(1);
        let open_bound2 = t.env.terms.mk_app(succ, b1);
        assert_eq!(t.env.terms.loose_bvar_bound(open_bound2), 2);
        let len_open = t.env.terms.len();
        assert_eq!(t.env.terms.lift_bvars(open_bound2, 2, 10), open_bound2);
        assert!(!t.env.terms.has_bvar(open_bound2, 2));
        assert!(!t.env.terms.has_bvar(open_bound2, 0));
        assert!(t.env.terms.has_bvar(open_bound2, 1));
        assert_eq!(t.env.terms.len(), len_open);

        // Lifting at cutoff == 1 actually shifts BVar(1) -> BVar(4).
        let lifted = t.env.terms.lift_bvars(open_bound2, 1, 3);
        let b4 = t.env.terms.mk_bvar(4);
        assert_eq!(lifted, t.env.terms.mk_app(succ, b4));
        assert_eq!(t.env.terms.loose_bvar_bound(lifted), 5);
    }
}
