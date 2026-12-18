use serde::{Deserialize, Serialize};
use std::fmt;

macro_rules! define_id {
    ($(#[$meta:meta])* $name:ident) => {
        $(#[$meta])*
        #[derive(Copy, Clone, Eq, PartialEq, Hash, Ord, PartialOrd, Default, Serialize, Deserialize)]
        #[repr(transparent)]
        pub struct $name(pub u32);

        impl $name {
            /// Sentinel value representing an absent or uninitialized ID.
            pub const INVALID: Self = Self(u32::MAX);

            /// Construct an ID from a raw 32-bit index.
            #[inline]
            pub const fn new(v: u32) -> Self {
                Self(v)
            }

            /// Convert this ID to a slice index.
            #[inline]
            pub const fn idx(self) -> usize {
                self.0 as usize
            }

            /// Return `true` unless this ID equals [`Self::INVALID`].
            #[inline]
            pub const fn is_valid(self) -> bool {
                self.0 != u32::MAX
            }
        }

        impl fmt::Debug for $name {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(f, "{}({})", stringify!($name), self.0)
            }
        }
    };
}

define_id!(
    /// Interned hierarchical Lean `Name` handle.
    NameId
);
define_id!(
    /// Interned universe `Level` handle.
    LevelId
);
define_id!(
    /// Interned `TermKind` expression handle.
    TermId
);
define_id!(
    /// Source file handle in the workspace database.
    FileId
);
define_id!(
    /// Top-level declaration handle.
    DeclId
);
define_id!(
    /// Metavariable identifier.
    MVarId
);
define_id!(
    /// Free-variable identifier.
    FVarId
);

impl NameId {
    pub const ANON: Self = Self(0);
}

impl LevelId {
    pub const ZERO: Self = Self(0);
    pub const ONE: Self = Self(1);
}
