use crate::id::{NameId, TermId};
use crate::level::LevelArena;
use crate::name::NameInterner;
use crate::term::TermArena;
use rustc_hash::{FxBuildHasher, FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};

/// Unfolding hints controlling definitional equality reduction order.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug, Serialize, Deserialize)]
pub enum ReducibilityHints {
    Opaque,
    Abbrev,
    Regular(u32),
}

/// Safety classification of a Lean definition.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug, Serialize, Deserialize)]
pub enum DefinitionSafety {
    Safe,
    Unsafe,
    Partial,
}

/// Kind of built-in quotient declaration.
#[derive(Copy, Clone, Eq, PartialEq, Hash, Debug, Serialize, Deserialize)]
pub enum QuotKind {
    Type,
    Ctor,
    Lift,
    Ind,
}

/// Declaration decoded from a Lean `.olean` environment.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum ConstantInfo {
    Axiom {
        name: NameId,
        level_params: Vec<NameId>,
        ty: TermId,
        is_unsafe: bool,
    },
    Definition {
        name: NameId,
        level_params: Vec<NameId>,
        ty: TermId,
        val: Option<TermId>,
        hints: ReducibilityHints,
        safety: DefinitionSafety,
    },
    Theorem {
        name: NameId,
        level_params: Vec<NameId>,
        ty: TermId,
        val: Option<TermId>,
    },
    Opaque {
        name: NameId,
        level_params: Vec<NameId>,
        ty: TermId,
        val: Option<TermId>,
        is_unsafe: bool,
    },
    Quot {
        name: NameId,
        level_params: Vec<NameId>,
        ty: TermId,
        kind: QuotKind,
    },
    Inductive {
        name: NameId,
        level_params: Vec<NameId>,
        ty: TermId,
        num_params: u32,
        num_indices: u32,
        ctors: Vec<NameId>,
        is_rec: bool,
        is_unsafe: bool,
        is_reflexive: bool,
    },
    Constructor {
        name: NameId,
        level_params: Vec<NameId>,
        ty: TermId,
        induct: NameId,
        cidx: u32,
        num_params: u32,
        num_fields: u32,
    },
    Recursor {
        name: NameId,
        level_params: Vec<NameId>,
        ty: TermId,
        num_params: u32,
        num_indices: u32,
        num_motives: u32,
        num_minors: u32,
    },
}

impl ConstantInfo {
    /// Interned declaration name.
    #[must_use]
    pub fn name(&self) -> NameId {
        match self {
            Self::Axiom { name, .. }
            | Self::Definition { name, .. }
            | Self::Theorem { name, .. }
            | Self::Opaque { name, .. }
            | Self::Quot { name, .. }
            | Self::Inductive { name, .. }
            | Self::Constructor { name, .. }
            | Self::Recursor { name, .. } => *name,
        }
    }

    /// Type expression handle.
    #[must_use]
    pub fn ty(&self) -> TermId {
        match self {
            Self::Axiom { ty, .. }
            | Self::Definition { ty, .. }
            | Self::Theorem { ty, .. }
            | Self::Opaque { ty, .. }
            | Self::Quot { ty, .. }
            | Self::Inductive { ty, .. }
            | Self::Constructor { ty, .. }
            | Self::Recursor { ty, .. } => *ty,
        }
    }

    /// Optional body value handle (normally `None` for proof-erased theorems).
    #[must_use]
    pub fn value(&self) -> Option<TermId> {
        match self {
            Self::Definition { val, .. } | Self::Theorem { val, .. } | Self::Opaque { val, .. } => {
                *val
            }
            _ => None,
        }
    }

    /// Return `true` if this declaration is a theorem.
    #[must_use]
    pub fn is_theorem(&self) -> bool {
        matches!(self, Self::Theorem { .. })
    }
}

/// Compact in-RAM Lean environment backed by flat 32-bit arenas.
#[derive(Clone, Debug)]
pub struct Environment {
    pub names: NameInterner,
    pub levels: LevelArena,
    pub terms: TermArena,
    pub constants: FxHashMap<NameId, ConstantInfo>,
    pub loaded_modules: FxHashSet<NameId>,
}

impl Default for Environment {
    fn default() -> Self {
        Self::new()
    }
}

impl Environment {
    /// Create an empty environment with small default arena capacities.
    #[must_use]
    pub fn new() -> Self {
        Self::with_capacity(256)
    }

    /// Create an environment pre-sized for approximately `num_constants` declarations.
    #[must_use]
    pub fn with_capacity(num_constants: usize) -> Self {
        let term_cap = num_constants.saturating_mul(4).max(4_096);
        let name_cap = num_constants.saturating_mul(2).max(2_048);
        Self {
            names: NameInterner::with_capacity(name_cap),
            levels: LevelArena::new(),
            terms: TermArena::with_capacity(term_cap),
            constants: FxHashMap::with_capacity_and_hasher(num_constants, FxBuildHasher),
            loaded_modules: FxHashSet::with_capacity_and_hasher(32, FxBuildHasher),
        }
    }

    /// Reserve capacity for at least `additional_constants` more declarations.
    pub fn reserve(&mut self, additional_constants: usize) {
        self.constants.reserve(additional_constants);
    }

    /// Insert or replace a constant.
    pub fn add_constant(&mut self, info: ConstantInfo) {
        self.constants.insert(info.name(), info);
    }

    /// Look up a constant by interned [`NameId`].
    #[must_use]
    pub fn get_constant(&self, name: NameId) -> Option<&ConstantInfo> {
        self.constants.get(&name)
    }

    /// Look up a constant by exact dotted path (e.g. `"Nat.add"`).
    #[must_use]
    pub fn lookup_dotted(&self, path: &str) -> Option<(NameId, &ConstantInfo)> {
        self.constants
            .iter()
            .find(|&(&cid, _)| self.names.matches_dotted(cid, path))
            .map(|(&cid, info)| (cid, info))
    }

    /// Number of constants registered in the environment.
    #[must_use]
    pub fn num_constants(&self) -> usize {
        self.constants.len()
    }
}
