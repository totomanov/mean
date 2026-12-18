use super::OleanError;
use super::header::OleanHeader;
use super::mmap_olean;
use super::raw::Region;
use crate::{
    BinderInfo, ConstantInfo, DefinitionSafety, Environment, FVarId, LevelData, LevelId, Literal,
    MVarId, NameData, NameId, QuotKind, ReducibilityHints, TermId, TermKind,
};
use anyhow::Context;
use rustc_hash::{FxBuildHasher, FxHashMap};
use smallvec::SmallVec;
use std::path::Path;

/// Controls what parts of `.olean` constants are decoded.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LoadOptions {
    /// Skip decoding proof terms of `Theorem` constants (massive speed & RAM boost).
    pub erase_theorem_bodies: bool,
    /// Decode value bodies of `Definition` (and `Opaque`) constants.
    pub load_def_values: bool,
}

impl Default for LoadOptions {
    fn default() -> Self {
        Self {
            erase_theorem_bodies: true,
            load_def_values: true,
        }
    }
}

/// Summary metadata returned when loading a single `.olean` file.
#[derive(Clone, Debug)]
pub struct LoadedModule {
    pub imports: Vec<String>,
    pub num_constants: usize,
    pub lean_version: String,
}

/// Per-module decoded IR produced in parallel by worker threads before merging into `Environment`.
#[derive(Clone, Debug)]
pub struct DecodedModule {
    pub module_name: String,
    pub lean_version: String,
    pub imports: Vec<String>,
    pub file_bytes: u64,
    pub names: Vec<NameData>,
    pub levels: Vec<LevelData>,
    pub terms: Vec<TermKind>,
    pub constants: Vec<ConstantInfo>,
}

/// Abstract arena sink allowing the same zero-copy decoder to write either:
/// - directly into a `mean_core::Environment` (single-file load), or
/// - into lock-free thread-local flat `Vec`s (`DecodedModule`) for parallel tree loading.
trait DecodeSink {
    fn intern_name(&mut self, data: NameData) -> NameId;
    fn intern_level(&mut self, data: LevelData) -> LevelId;
    fn intern_term(&mut self, kind: TermKind) -> TermId;
    fn add_constant(&mut self, info: ConstantInfo);
}

impl DecodeSink for Environment {
    #[inline]
    fn intern_name(&mut self, data: NameData) -> NameId {
        self.names.intern(data)
    }

    #[inline]
    fn intern_level(&mut self, data: LevelData) -> LevelId {
        self.levels.intern(data)
    }

    #[inline]
    fn intern_term(&mut self, kind: TermKind) -> TermId {
        self.terms.intern(kind)
    }

    #[inline]
    fn add_constant(&mut self, info: ConstantInfo) {
        Environment::add_constant(self, info);
    }
}

/// Thread-local flat arenas (no structural hashing needed because `.olean` pointer memoization
/// already deduplicates shared sub-DAGs in O(1)).
struct LocalSink {
    names: Vec<NameData>,
    levels: Vec<LevelData>,
    terms: Vec<TermKind>,
    constants: Vec<ConstantInfo>,
}

impl LocalSink {
    fn with_capacity(num_consts: usize) -> Self {
        let mut names = Vec::with_capacity(num_consts * 4 + 32);
        names.push(NameData::Anonymous);
        let mut levels = Vec::with_capacity(64);
        levels.push(LevelData::Zero);
        levels.push(LevelData::Succ(LevelId::ZERO));
        Self {
            names,
            levels,
            terms: Vec::with_capacity(num_consts * 16 + 64),
            constants: Vec::with_capacity(num_consts),
        }
    }
}

impl DecodeSink for LocalSink {
    #[inline]
    fn intern_name(&mut self, data: NameData) -> NameId {
        if matches!(data, NameData::Anonymous) {
            return NameId::ANON;
        }
        let id = NameId(self.names.len() as u32);
        self.names.push(data);
        id
    }

    #[inline]
    fn intern_level(&mut self, data: LevelData) -> LevelId {
        match data {
            LevelData::Zero => LevelId::ZERO,
            LevelData::Succ(LevelId::ZERO) => LevelId::ONE,
            other => {
                let id = LevelId(self.levels.len() as u32);
                self.levels.push(other);
                id
            }
        }
    }

    #[inline]
    fn intern_term(&mut self, kind: TermKind) -> TermId {
        let id = TermId(self.terms.len() as u32);
        self.terms.push(kind);
        id
    }

    #[inline]
    fn add_constant(&mut self, info: ConstantInfo) {
        self.constants.push(info);
    }
}

/// Work item for iterative, stack-overflow-proof DAG decoding of Lean `Expr`s.
enum ExprWork {
    Visit(u64),
    FinishApp(u32),
    FinishLam(u32, NameId, BinderInfo),
    FinishForall(u32, NameId, BinderInfo),
    FinishLet(u32, NameId, bool),
    FinishMData(u32),
    FinishProj(u32, NameId, u32),
}

/// Work item for iterative DAG decoding of Lean `Level`s.
enum LevelWork {
    Visit(u64),
    FinishSucc(u32),
    FinishMax(u32),
    FinishIMax(u32),
}

/// Per-file stateful decoder with pointer-offset DAG memoization and reusable work stacks.
struct Decoder<'a, S: DecodeSink> {
    region: Region<'a>,
    sink: &'a mut S,
    opts: &'a LoadOptions,
    name_cache: FxHashMap<u32, NameId>,
    level_cache: FxHashMap<u32, LevelId>,
    expr_cache: FxHashMap<u32, TermId>,
    expr_work: Vec<ExprWork>,
    expr_vals: Vec<TermId>,
    level_work: Vec<LevelWork>,
    level_vals: Vec<LevelId>,
}

impl<'a, S: DecodeSink> Decoder<'a, S> {
    fn new(region: Region<'a>, sink: &'a mut S, opts: &'a LoadOptions, est_consts: usize) -> Self {
        Self {
            region,
            sink,
            opts,
            name_cache: FxHashMap::with_capacity_and_hasher(est_consts * 3 + 32, FxBuildHasher),
            level_cache: FxHashMap::with_capacity_and_hasher(64, FxBuildHasher),
            expr_cache: FxHashMap::with_capacity_and_hasher(est_consts * 8 + 64, FxBuildHasher),
            expr_work: Vec::with_capacity(256),
            expr_vals: Vec::with_capacity(256),
            level_work: Vec::with_capacity(32),
            level_vals: Vec::with_capacity(32),
        }
    }

    /// Decode a Lean `Name` into `NameId` (iterative to avoid deep-name stack overflow).
    fn decode_name(&mut self, ptr: u64) -> Result<NameId, OleanError> {
        enum NameSeg<'b> {
            Str(u32, &'b str),
            Num(u32, u64),
        }

        if Region::is_scalar(ptr) {
            return Ok(NameId::ANON);
        }
        let off = self.region.ptr_to_offset(ptr)? as u32;
        if let Some(&id) = self.name_cache.get(&off) {
            return Ok(id);
        }

        // Collect chain of uncached name segments from leaf up to first cached/anonymous parent.
        let mut chain: SmallVec<[NameSeg<'a>; 8]> = SmallVec::new();
        let mut cur = ptr;
        let mut base_id = NameId::ANON;

        while !Region::is_scalar(cur) {
            let co = self.region.ptr_to_offset(cur)? as u32;
            if let Some(&cached) = self.name_cache.get(&co) {
                base_id = cached;
                break;
            }
            let hdr = self.region.ctor_at(co as usize, 2)?;
            let parent = self.region.ctor_field(co as usize, 0)?;
            let seg = self.region.ctor_field(co as usize, 1)?;
            match hdr.tag {
                1 => {
                    let s = self.region.read_str(seg)?;
                    chain.push(NameSeg::Str(co, s));
                }
                2 => {
                    let n = self.region.read_nat_u64(seg)?;
                    chain.push(NameSeg::Num(co, n));
                }
                other => {
                    return Err(OleanError::UnexpectedTag {
                        offset: co as usize,
                        expected: "Name.str (1) or Name.num (2)",
                        actual: other,
                    });
                }
            }
            cur = parent;
        }

        let mut acc = base_id;
        for seg in chain.into_iter().rev() {
            match seg {
                NameSeg::Str(co, s) => {
                    acc = self.sink.intern_name(NameData::Str(acc, s.to_owned()));
                    self.name_cache.insert(co, acc);
                }
                NameSeg::Num(co, n) => {
                    acc = self.sink.intern_name(NameData::Num(acc, n));
                    self.name_cache.insert(co, acc);
                }
            }
        }
        Ok(acc)
    }

    fn decode_name_list(&mut self, ptr: u64) -> Result<Vec<NameId>, OleanError> {
        let mut out = Vec::new();
        for item in self.region.list_iter(ptr) {
            out.push(self.decode_name(item?)?);
        }
        Ok(out)
    }

    fn decode_level(&mut self, root_ptr: u64) -> Result<LevelId, OleanError> {
        if Region::is_scalar(root_ptr) {
            return Ok(LevelId::ZERO);
        }
        let root_off = self.region.ptr_to_offset(root_ptr)? as u32;
        if let Some(&id) = self.level_cache.get(&root_off) {
            return Ok(id);
        }

        self.level_work.clear();
        self.level_vals.clear();
        self.level_work.push(LevelWork::Visit(root_ptr));

        while let Some(item) = self.level_work.pop() {
            match item {
                LevelWork::Visit(ptr) => {
                    if Region::is_scalar(ptr) {
                        self.level_vals.push(LevelId::ZERO);
                        continue;
                    }
                    let off = self.region.ptr_to_offset(ptr)? as u32;
                    if let Some(&id) = self.level_cache.get(&off) {
                        self.level_vals.push(id);
                        continue;
                    }
                    let o = off as usize;
                    let hdr = self.region.ctor_at(o, 0)?;
                    match hdr.tag {
                        0 => {
                            self.level_cache.insert(off, LevelId::ZERO);
                            self.level_vals.push(LevelId::ZERO);
                        }
                        1 => {
                            let u = self.region.ctor_field(o, 0)?;
                            self.level_work.push(LevelWork::FinishSucc(off));
                            self.level_work.push(LevelWork::Visit(u));
                        }
                        2 => {
                            let a = self.region.ctor_field(o, 0)?;
                            let b = self.region.ctor_field(o, 1)?;
                            self.level_work.push(LevelWork::FinishMax(off));
                            self.level_work.push(LevelWork::Visit(b));
                            self.level_work.push(LevelWork::Visit(a));
                        }
                        3 => {
                            let a = self.region.ctor_field(o, 0)?;
                            let b = self.region.ctor_field(o, 1)?;
                            self.level_work.push(LevelWork::FinishIMax(off));
                            self.level_work.push(LevelWork::Visit(b));
                            self.level_work.push(LevelWork::Visit(a));
                        }
                        4 => {
                            let n = self.decode_name(self.region.ctor_field(o, 0)?)?;
                            let id = self.sink.intern_level(LevelData::Param(n));
                            self.level_cache.insert(off, id);
                            self.level_vals.push(id);
                        }
                        5 => {
                            let n = self.decode_name(self.region.ctor_field(o, 0)?)?;
                            let id = self.sink.intern_level(LevelData::MVar(MVarId(n.0)));
                            self.level_cache.insert(off, id);
                            self.level_vals.push(id);
                        }
                        other => {
                            return Err(OleanError::UnexpectedTag {
                                offset: o,
                                expected: "Level (0..=5)",
                                actual: other,
                            });
                        }
                    }
                }
                LevelWork::FinishSucc(off) => {
                    let u = self.level_vals.pop().unwrap();
                    let id = self.sink.intern_level(LevelData::Succ(u));
                    self.level_cache.insert(off, id);
                    self.level_vals.push(id);
                }
                LevelWork::FinishMax(off) => {
                    let b = self.level_vals.pop().unwrap();
                    let a = self.level_vals.pop().unwrap();
                    let id = self.sink.intern_level(LevelData::Max(a, b));
                    self.level_cache.insert(off, id);
                    self.level_vals.push(id);
                }
                LevelWork::FinishIMax(off) => {
                    let b = self.level_vals.pop().unwrap();
                    let a = self.level_vals.pop().unwrap();
                    let id = self.sink.intern_level(LevelData::IMax(a, b));
                    self.level_cache.insert(off, id);
                    self.level_vals.push(id);
                }
            }
        }
        Ok(self.level_vals.pop().unwrap())
    }

    fn decode_level_list(&mut self, ptr: u64) -> Result<SmallVec<[LevelId; 2]>, OleanError> {
        let mut out = SmallVec::new();
        for item in self.region.list_iter(ptr) {
            out.push(self.decode_level(item?)?);
        }
        Ok(out)
    }

    fn decode_literal(&self, ptr: u64) -> Result<Literal, OleanError> {
        let off = self.region.ptr_to_offset(ptr)?;
        let hdr = self.region.ctor_at(off, 1)?;
        let val = self.region.ctor_field(off, 0)?;
        match hdr.tag {
            0 => self.region.read_nat_literal(val),
            1 => Ok(Literal::Str(self.region.read_str(val)?.to_owned())),
            other => Err(OleanError::UnexpectedTag {
                offset: off,
                expected: "Literal (0=natVal, 1=strVal)",
                actual: other,
            }),
        }
    }

    /// Iterative, DAG-memoized Lean `Expr` decoder.
    fn decode_expr(&mut self, root_ptr: u64) -> Result<TermId, OleanError> {
        let root_off = self.region.ptr_to_offset(root_ptr)? as u32;
        if let Some(&id) = self.expr_cache.get(&root_off) {
            return Ok(id);
        }

        self.expr_work.clear();
        self.expr_vals.clear();
        self.expr_work.push(ExprWork::Visit(root_ptr));

        while let Some(item) = self.expr_work.pop() {
            match item {
                ExprWork::Visit(ptr) => {
                    let off = self.region.ptr_to_offset(ptr)? as u32;
                    if let Some(&id) = self.expr_cache.get(&off) {
                        self.expr_vals.push(id);
                        continue;
                    }
                    let o = off as usize;
                    let hdr = self.region.ctor_at(o, 1)?;
                    match hdr.tag {
                        0 => {
                            // Expr.bvar (deBruijnIndex : Nat)
                            let idx = self.region.read_nat_u64(self.region.ctor_field(o, 0)?)?;
                            let id = self.sink.intern_term(TermKind::BVar(idx as u32));
                            self.expr_cache.insert(off, id);
                            self.expr_vals.push(id);
                        }
                        1 => {
                            // Expr.fvar (fvarId : FVarId (= Name))
                            let n = self.decode_name(self.region.ctor_field(o, 0)?)?;
                            let id = self.sink.intern_term(TermKind::FVar(FVarId(n.0)));
                            self.expr_cache.insert(off, id);
                            self.expr_vals.push(id);
                        }
                        2 => {
                            // Expr.mvar (mvarId : MVarId (= Name))
                            let n = self.decode_name(self.region.ctor_field(o, 0)?)?;
                            let id = self.sink.intern_term(TermKind::MVar(MVarId(n.0)));
                            self.expr_cache.insert(off, id);
                            self.expr_vals.push(id);
                        }
                        3 => {
                            // Expr.sort (u : Level)
                            let lvl = self.decode_level(self.region.ctor_field(o, 0)?)?;
                            let id = self.sink.intern_term(TermKind::Sort(lvl));
                            self.expr_cache.insert(off, id);
                            self.expr_vals.push(id);
                        }
                        4 => {
                            // Expr.const (declName : Name) (us : List Level)
                            let n = self.decode_name(self.region.ctor_field(o, 0)?)?;
                            let lvls = self.decode_level_list(self.region.ctor_field(o, 1)?)?;
                            let id = self.sink.intern_term(TermKind::Const(n, lvls));
                            self.expr_cache.insert(off, id);
                            self.expr_vals.push(id);
                        }
                        5 => {
                            // Expr.app (fn : Expr) (arg : Expr)
                            let f = self.region.ctor_field(o, 0)?;
                            let a = self.region.ctor_field(o, 1)?;
                            self.expr_work.push(ExprWork::FinishApp(off));
                            self.expr_work.push(ExprWork::Visit(a));
                            self.expr_work.push(ExprWork::Visit(f));
                        }
                        6 => {
                            // Expr.lam (name, ty, body) + scalar[0..8]=data, scalar[8]=binderInfo
                            let name = self.decode_name(self.region.ctor_field(o, 0)?)?;
                            let ty = self.region.ctor_field(o, 1)?;
                            let body = self.region.ctor_field(o, 2)?;
                            let bi =
                                decode_binder_info(self.region.ctor_scalar_u8(o, hdr.other, 8)?);
                            self.expr_work.push(ExprWork::FinishLam(off, name, bi));
                            self.expr_work.push(ExprWork::Visit(body));
                            self.expr_work.push(ExprWork::Visit(ty));
                        }
                        7 => {
                            // Expr.forallE (name, ty, body) + scalar[0..8]=data, scalar[8]=binderInfo
                            let name = self.decode_name(self.region.ctor_field(o, 0)?)?;
                            let ty = self.region.ctor_field(o, 1)?;
                            let body = self.region.ctor_field(o, 2)?;
                            let bi =
                                decode_binder_info(self.region.ctor_scalar_u8(o, hdr.other, 8)?);
                            self.expr_work.push(ExprWork::FinishForall(off, name, bi));
                            self.expr_work.push(ExprWork::Visit(body));
                            self.expr_work.push(ExprWork::Visit(ty));
                        }
                        8 => {
                            // Expr.letE (name, ty, val, body) + scalar[0..8]=data, scalar[8]=nonDep
                            let name = self.decode_name(self.region.ctor_field(o, 0)?)?;
                            let ty = self.region.ctor_field(o, 1)?;
                            let val = self.region.ctor_field(o, 2)?;
                            let body = self.region.ctor_field(o, 3)?;
                            let non_dep = self.region.ctor_scalar_u8(o, hdr.other, 8)? != 0;
                            self.expr_work.push(ExprWork::FinishLet(off, name, non_dep));
                            self.expr_work.push(ExprWork::Visit(body));
                            self.expr_work.push(ExprWork::Visit(val));
                            self.expr_work.push(ExprWork::Visit(ty));
                        }
                        9 => {
                            // Expr.lit (l : Literal)
                            let lit = self.decode_literal(self.region.ctor_field(o, 0)?)?;
                            let id = self.sink.intern_term(TermKind::Lit(lit));
                            self.expr_cache.insert(off, id);
                            self.expr_vals.push(id);
                        }
                        10 => {
                            // Expr.mdata (data : MData) (expr : Expr)
                            let inner = self.region.ctor_field(o, 1)?;
                            self.expr_work.push(ExprWork::FinishMData(off));
                            self.expr_work.push(ExprWork::Visit(inner));
                        }
                        11 => {
                            // Expr.proj (typeName : Name) (idx : Nat) (struct : Expr)
                            let struct_name = self.decode_name(self.region.ctor_field(o, 0)?)?;
                            let field_idx =
                                self.region.read_nat_u64(self.region.ctor_field(o, 1)?)? as u32;
                            let inner = self.region.ctor_field(o, 2)?;
                            self.expr_work
                                .push(ExprWork::FinishProj(off, struct_name, field_idx));
                            self.expr_work.push(ExprWork::Visit(inner));
                        }
                        other => {
                            return Err(OleanError::UnexpectedTag {
                                offset: o,
                                expected: "Expr (0..=11)",
                                actual: other,
                            });
                        }
                    }
                }
                ExprWork::FinishApp(off) => {
                    let arg = self.expr_vals.pop().unwrap();
                    let f = self.expr_vals.pop().unwrap();
                    let id = self.sink.intern_term(TermKind::App(f, arg));
                    self.expr_cache.insert(off, id);
                    self.expr_vals.push(id);
                }
                ExprWork::FinishLam(off, name, binder_info) => {
                    let body = self.expr_vals.pop().unwrap();
                    let ty = self.expr_vals.pop().unwrap();
                    let id = self.sink.intern_term(TermKind::Lam {
                        name,
                        binder_info,
                        ty,
                        body,
                    });
                    self.expr_cache.insert(off, id);
                    self.expr_vals.push(id);
                }
                ExprWork::FinishForall(off, name, binder_info) => {
                    let body = self.expr_vals.pop().unwrap();
                    let ty = self.expr_vals.pop().unwrap();
                    let id = self.sink.intern_term(TermKind::Forall {
                        name,
                        binder_info,
                        ty,
                        body,
                    });
                    self.expr_cache.insert(off, id);
                    self.expr_vals.push(id);
                }
                ExprWork::FinishLet(off, name, non_dep) => {
                    let body = self.expr_vals.pop().unwrap();
                    let val = self.expr_vals.pop().unwrap();
                    let ty = self.expr_vals.pop().unwrap();
                    let id = self.sink.intern_term(TermKind::Let {
                        name,
                        ty,
                        val,
                        body,
                        non_dep,
                    });
                    self.expr_cache.insert(off, id);
                    self.expr_vals.push(id);
                }
                ExprWork::FinishMData(off) => {
                    let inner = self.expr_vals.pop().unwrap();
                    let id = self.sink.intern_term(TermKind::MData(inner));
                    self.expr_cache.insert(off, id);
                    self.expr_vals.push(id);
                }
                ExprWork::FinishProj(off, struct_name, field_idx) => {
                    let expr = self.expr_vals.pop().unwrap();
                    let id = self.sink.intern_term(TermKind::Proj {
                        struct_name,
                        field_idx,
                        expr,
                    });
                    self.expr_cache.insert(off, id);
                    self.expr_vals.push(id);
                }
            }
        }
        Ok(self.expr_vals.pop().unwrap())
    }

    fn decode_constant_val(
        &mut self,
        ptr: u64,
    ) -> Result<(NameId, Vec<NameId>, TermId), OleanError> {
        let off = self.region.ptr_to_offset(ptr)?;
        self.region.ctor_at(off, 3)?;
        let name = self.decode_name(self.region.ctor_field(off, 0)?)?;
        let level_params = self.decode_name_list(self.region.ctor_field(off, 1)?)?;
        let ty = self.decode_expr(self.region.ctor_field(off, 2)?)?;
        Ok((name, level_params, ty))
    }

    fn decode_reducibility_hints(&self, ptr: u64) -> Result<ReducibilityHints, OleanError> {
        if Region::is_scalar(ptr) {
            return Ok(match Region::unbox(ptr) {
                1 => ReducibilityHints::Abbrev,
                _ => ReducibilityHints::Opaque,
            });
        }
        let off = self.region.ptr_to_offset(ptr)?;
        let hdr = self.region.ctor_at(off, 0)?;
        match hdr.tag {
            0 => Ok(ReducibilityHints::Opaque),
            1 => Ok(ReducibilityHints::Abbrev),
            2 => {
                let height = self.region.ctor_scalar_u32(off, hdr.other, 0)?;
                Ok(ReducibilityHints::Regular(height))
            }
            other => Err(OleanError::UnexpectedTag {
                offset: off,
                expected: "ReducibilityHints (0..=2)",
                actual: other,
            }),
        }
    }

    fn decode_constant_info(&mut self, ptr: u64) -> Result<ConstantInfo, OleanError> {
        let outer_off = self.region.ptr_to_offset(ptr)?;
        let outer_hdr = self.region.ctor_at(outer_off, 1)?;
        let inner_ptr = self.region.ctor_field(outer_off, 0)?;
        let off = self.region.ptr_to_offset(inner_ptr)?;

        match outer_hdr.tag {
            0 => {
                // AxiomVal: [toConstantVal], scalar[0] = isUnsafe
                let hdr = self.region.ctor_at(off, 1)?;
                let (name, level_params, ty) =
                    self.decode_constant_val(self.region.ctor_field(off, 0)?)?;
                let is_unsafe = self.region.ctor_scalar_u8(off, hdr.other, 0)? != 0;
                Ok(ConstantInfo::Axiom {
                    name,
                    level_params,
                    ty,
                    is_unsafe,
                })
            }
            1 => {
                // DefinitionVal: [toConstantVal, value, hints, all], scalar[0] = safety
                let hdr = self.region.ctor_at(off, 4)?;
                let (name, level_params, ty) =
                    self.decode_constant_val(self.region.ctor_field(off, 0)?)?;
                let val = if self.opts.load_def_values {
                    Some(self.decode_expr(self.region.ctor_field(off, 1)?)?)
                } else {
                    None
                };
                let hints = self.decode_reducibility_hints(self.region.ctor_field(off, 2)?)?;
                let safety = match self.region.ctor_scalar_u8(off, hdr.other, 0)? {
                    0 => DefinitionSafety::Unsafe,
                    2 => DefinitionSafety::Partial,
                    _ => DefinitionSafety::Safe,
                };
                Ok(ConstantInfo::Definition {
                    name,
                    level_params,
                    ty,
                    val,
                    hints,
                    safety,
                })
            }
            2 => {
                // TheoremVal: [toConstantVal, value, all]
                self.region.ctor_at(off, 2)?;
                let (name, level_params, ty) =
                    self.decode_constant_val(self.region.ctor_field(off, 0)?)?;
                let val = if self.opts.erase_theorem_bodies {
                    None
                } else {
                    Some(self.decode_expr(self.region.ctor_field(off, 1)?)?)
                };
                Ok(ConstantInfo::Theorem {
                    name,
                    level_params,
                    ty,
                    val,
                })
            }
            3 => {
                // OpaqueVal: [toConstantVal, value, all], scalar[0] = isUnsafe
                let hdr = self.region.ctor_at(off, 2)?;
                let (name, level_params, ty) =
                    self.decode_constant_val(self.region.ctor_field(off, 0)?)?;
                let val = if self.opts.load_def_values {
                    Some(self.decode_expr(self.region.ctor_field(off, 1)?)?)
                } else {
                    None
                };
                let is_unsafe = self.region.ctor_scalar_u8(off, hdr.other, 0)? != 0;
                Ok(ConstantInfo::Opaque {
                    name,
                    level_params,
                    ty,
                    val,
                    is_unsafe,
                })
            }
            4 => {
                // QuotVal: [toConstantVal], scalar[0] = QuotKind
                let hdr = self.region.ctor_at(off, 1)?;
                let (name, level_params, ty) =
                    self.decode_constant_val(self.region.ctor_field(off, 0)?)?;
                let kind = match self.region.ctor_scalar_u8(off, hdr.other, 0)? {
                    1 => QuotKind::Ctor,
                    2 => QuotKind::Lift,
                    3 => QuotKind::Ind,
                    _ => QuotKind::Type,
                };
                Ok(ConstantInfo::Quot {
                    name,
                    level_params,
                    ty,
                    kind,
                })
            }
            5 => {
                // InductiveVal: [toConstantVal, numParams, numIndices, all, ctors, numNested],
                // scalar[0]=isRec, scalar[1]=isUnsafe, scalar[2]=isReflexive
                let hdr = self.region.ctor_at(off, 5)?;
                let (name, level_params, ty) =
                    self.decode_constant_val(self.region.ctor_field(off, 0)?)?;
                let num_params = self.region.read_nat_u64(self.region.ctor_field(off, 1)?)? as u32;
                let num_indices = self.region.read_nat_u64(self.region.ctor_field(off, 2)?)? as u32;
                let ctors = self.decode_name_list(self.region.ctor_field(off, 4)?)?;
                let is_rec = self.region.ctor_scalar_u8(off, hdr.other, 0)? != 0;
                let is_unsafe = self.region.ctor_scalar_u8(off, hdr.other, 1)? != 0;
                let is_reflexive = self.region.ctor_scalar_u8(off, hdr.other, 2)? != 0;
                Ok(ConstantInfo::Inductive {
                    name,
                    level_params,
                    ty,
                    num_params,
                    num_indices,
                    ctors,
                    is_rec,
                    is_unsafe,
                    is_reflexive,
                })
            }
            6 => {
                // ConstructorVal: [toConstantVal, induct, cidx, numParams, numFields]
                self.region.ctor_at(off, 5)?;
                let (name, level_params, ty) =
                    self.decode_constant_val(self.region.ctor_field(off, 0)?)?;
                let induct = self.decode_name(self.region.ctor_field(off, 1)?)?;
                let cidx = self.region.read_nat_u64(self.region.ctor_field(off, 2)?)? as u32;
                let num_params = self.region.read_nat_u64(self.region.ctor_field(off, 3)?)? as u32;
                let num_fields = self.region.read_nat_u64(self.region.ctor_field(off, 4)?)? as u32;
                Ok(ConstantInfo::Constructor {
                    name,
                    level_params,
                    ty,
                    induct,
                    cidx,
                    num_params,
                    num_fields,
                })
            }
            7 => {
                // RecursorVal: [toConstantVal, all, numParams, numIndices, numMotives, numMinors, rules]
                self.region.ctor_at(off, 6)?;
                let (name, level_params, ty) =
                    self.decode_constant_val(self.region.ctor_field(off, 0)?)?;
                let num_params = self.region.read_nat_u64(self.region.ctor_field(off, 2)?)? as u32;
                let num_indices = self.region.read_nat_u64(self.region.ctor_field(off, 3)?)? as u32;
                let num_motives = self.region.read_nat_u64(self.region.ctor_field(off, 4)?)? as u32;
                let num_minors = self.region.read_nat_u64(self.region.ctor_field(off, 5)?)? as u32;
                Ok(ConstantInfo::Recursor {
                    name,
                    level_params,
                    ty,
                    num_params,
                    num_indices,
                    num_motives,
                    num_minors,
                })
            }
            other => Err(OleanError::UnexpectedTag {
                offset: outer_off,
                expected: "ConstantInfo (0..=7)",
                actual: other,
            }),
        }
    }
}

#[inline]
fn decode_binder_info(byte: u8) -> BinderInfo {
    match byte {
        1 => BinderInfo::Implicit,
        2 => BinderInfo::StrictImplicit,
        3 => BinderInfo::InstImplicit,
        _ => BinderInfo::Default,
    }
}

/// Format a Lean `Name` directly from a `Region` into a dotted `String`.
pub(crate) fn read_name_string_raw(region: Region<'_>, ptr: u64) -> Result<String, OleanError> {
    if Region::is_scalar(ptr) {
        return Ok(String::new());
    }
    let mut parts: SmallVec<[String; 6]> = SmallVec::new();
    let mut cur = ptr;
    while !Region::is_scalar(cur) {
        let off = region.ptr_to_offset(cur)?;
        let hdr = region.ctor_at(off, 2)?;
        let parent = region.ctor_field(off, 0)?;
        let seg = region.ctor_field(off, 1)?;
        match hdr.tag {
            1 => parts.push(region.read_str(seg)?.to_owned()),
            2 => parts.push(region.read_nat_u64(seg)?.to_string()),
            other => {
                return Err(OleanError::UnexpectedTag {
                    offset: off,
                    expected: "Name.str (1) or Name.num (2)",
                    actual: other,
                });
            }
        }
        cur = parent;
    }
    parts.reverse();
    Ok(parts.join("."))
}

/// Extract deduplicated import module names from `ModuleData.field[0]`.
pub(crate) fn decode_imports_raw(
    region: Region<'_>,
    root_offset: usize,
) -> Result<Vec<String>, OleanError> {
    region.ctor_at(root_offset, 5)?;
    let imports_ptr = region.ctor_field(root_offset, 0)?;
    let arr = region.array_iter(imports_ptr)?;
    let mut out = Vec::with_capacity(arr.len());
    for imp_ptr in arr {
        let io = region.ptr_to_offset(imp_ptr)?;
        region.ctor_at(io, 1)?;
        let mod_name_ptr = region.ctor_field(io, 0)?;
        let mod_name = read_name_string_raw(region, mod_name_ptr)?;
        if !mod_name.is_empty() && !out.contains(&mod_name) {
            out.push(mod_name);
        }
    }
    Ok(out)
}

/// Decode a `ModuleData` from raw `.olean` bytes into any `DecodeSink`.
fn decode_module_into<S: DecodeSink>(
    bytes: &[u8],
    header: &OleanHeader,
    sink: &mut S,
    opts: &LoadOptions,
) -> Result<LoadedModule, OleanError> {
    let region = Region::new(bytes, header.base_addr);
    let root_off = header.root_offset;
    region.ctor_at(root_off, 5)?;

    let imports = decode_imports_raw(region, root_off)?;
    let constants_ptr = region.ctor_field(root_off, 2)?;
    let constants_arr = region.array_iter(constants_ptr)?;
    let num_constants = constants_arr.len();

    let mut decoder = Decoder::new(region, sink, opts, num_constants);
    for c_ptr in constants_arr {
        let info = decoder.decode_constant_info(c_ptr)?;
        decoder.sink.add_constant(info);
    }

    Ok(LoadedModule {
        imports,
        num_constants,
        lean_version: header.lean_version.clone(),
    })
}

/// Load a single `.olean` file directly into `env` using zero-copy `memmap2`.
pub fn load_olean_file(
    path: &Path,
    env: &mut Environment,
    opts: &LoadOptions,
) -> anyhow::Result<LoadedModule> {
    let (mmap, header) = mmap_olean(path)?;
    decode_module_into(&mmap, &header, env, opts)
        .with_context(|| format!("failed to decode .olean module {}", path.display()))
}

/// Decode a single `.olean` file into an isolated thread-local `DecodedModule` IR (used by rayon workers).
pub(crate) fn decode_olean_isolated(
    module_name: String,
    path: &Path,
    opts: &LoadOptions,
) -> anyhow::Result<DecodedModule> {
    let (mmap, header) = mmap_olean(path)?;
    let file_bytes = mmap.len() as u64;

    let region = Region::new(&mmap, header.base_addr);
    let constants_ptr = region.ctor_field(header.root_offset, 2)?;
    let num_consts = region.array_iter(constants_ptr)?.len();

    let mut sink = LocalSink::with_capacity(num_consts);
    let loaded = decode_module_into(&mmap, &header, &mut sink, opts)
        .with_context(|| format!("failed to decode .olean module {}", path.display()))?;

    Ok(DecodedModule {
        module_name,
        lean_version: loaded.lean_version,
        imports: loaded.imports,
        file_bytes,
        names: sink.names,
        levels: sink.levels,
        terms: sink.terms,
        constants: sink.constants,
    })
}

/// Reusable scratch buffers for zero-allocation remapping across many modules.
#[derive(Default)]
pub(crate) struct MergeScratch {
    names: Vec<NameId>,
    levels: Vec<LevelId>,
    terms: Vec<TermId>,
}

/// Merge a worker-decoded `DecodedModule` into the global `Environment` via dense linear remapping.
pub(crate) fn merge_decoded_module(
    module: DecodedModule,
    env: &mut Environment,
    scratch: &mut MergeScratch,
) -> usize {
    // 1. Remap Names (topological order: parent < child).
    let name_map = &mut scratch.names;
    name_map.clear();
    name_map.reserve(module.names.len());
    for nd in module.names {
        let gid = match nd {
            NameData::Anonymous => NameId::ANON,
            NameData::Str(p, s) => env.names.intern(NameData::Str(name_map[p.idx()], s)),
            NameData::Num(p, n) => env.names.intern(NameData::Num(name_map[p.idx()], n)),
        };
        name_map.push(gid);
    }

    // 2. Remap Levels (topological order: children < parent).
    let level_map = &mut scratch.levels;
    level_map.clear();
    level_map.reserve(module.levels.len());
    for ld in module.levels {
        let gid = match ld {
            LevelData::Zero => LevelId::ZERO,
            LevelData::Succ(u) => env.levels.intern(LevelData::Succ(level_map[u.idx()])),
            LevelData::Max(a, b) => env
                .levels
                .intern(LevelData::Max(level_map[a.idx()], level_map[b.idx()])),
            LevelData::IMax(a, b) => env
                .levels
                .intern(LevelData::IMax(level_map[a.idx()], level_map[b.idx()])),
            LevelData::Param(n) => env.levels.intern(LevelData::Param(name_map[n.idx()])),
            LevelData::MVar(m) => {
                let mapped = name_map.get(m.idx()).map_or(m, |n| MVarId(n.0));
                env.levels.intern(LevelData::MVar(mapped))
            }
        };
        level_map.push(gid);
    }

    // 3. Remap Terms (topological order: children < parent).
    let term_map = &mut scratch.terms;
    term_map.clear();
    term_map.reserve(module.terms.len());
    for tk in module.terms {
        let mapped = match tk {
            TermKind::BVar(i) => TermKind::BVar(i),
            TermKind::FVar(fv) => {
                let mf = name_map.get(fv.idx()).map_or(fv, |n| FVarId(n.0));
                TermKind::FVar(mf)
            }
            TermKind::MVar(mv) => {
                let mm = name_map.get(mv.idx()).map_or(mv, |n| MVarId(n.0));
                TermKind::MVar(mm)
            }
            TermKind::Sort(l) => TermKind::Sort(level_map[l.idx()]),
            TermKind::Const(n, lvls) => {
                let mut ml = SmallVec::with_capacity(lvls.len());
                for l in lvls {
                    ml.push(level_map[l.idx()]);
                }
                TermKind::Const(name_map[n.idx()], ml)
            }
            TermKind::App(f, a) => TermKind::App(term_map[f.idx()], term_map[a.idx()]),
            TermKind::Lam {
                name,
                binder_info,
                ty,
                body,
            } => TermKind::Lam {
                name: name_map[name.idx()],
                binder_info,
                ty: term_map[ty.idx()],
                body: term_map[body.idx()],
            },
            TermKind::Forall {
                name,
                binder_info,
                ty,
                body,
            } => TermKind::Forall {
                name: name_map[name.idx()],
                binder_info,
                ty: term_map[ty.idx()],
                body: term_map[body.idx()],
            },
            TermKind::Let {
                name,
                ty,
                val,
                body,
                non_dep,
            } => TermKind::Let {
                name: name_map[name.idx()],
                ty: term_map[ty.idx()],
                val: term_map[val.idx()],
                body: term_map[body.idx()],
                non_dep,
            },
            TermKind::Lit(lit) => TermKind::Lit(lit),
            TermKind::Proj {
                struct_name,
                field_idx,
                expr,
            } => TermKind::Proj {
                struct_name: name_map[struct_name.idx()],
                field_idx,
                expr: term_map[expr.idx()],
            },
            TermKind::MData(inner) => TermKind::MData(term_map[inner.idx()]),
            TermKind::ProofToken(st) => TermKind::ProofToken(st),
        };
        let gid = env.terms.intern(mapped);
        term_map.push(gid);
    }

    // 4. Remap & insert Constants.
    let remap_names =
        |ns: Vec<NameId>| -> Vec<NameId> { ns.into_iter().map(|n| name_map[n.idx()]).collect() };
    let num_constants = module.constants.len();
    for info in module.constants {
        let mapped = match info {
            ConstantInfo::Axiom {
                name,
                level_params,
                ty,
                is_unsafe,
            } => ConstantInfo::Axiom {
                name: name_map[name.idx()],
                level_params: remap_names(level_params),
                ty: term_map[ty.idx()],
                is_unsafe,
            },
            ConstantInfo::Definition {
                name,
                level_params,
                ty,
                val,
                hints,
                safety,
            } => ConstantInfo::Definition {
                name: name_map[name.idx()],
                level_params: remap_names(level_params),
                ty: term_map[ty.idx()],
                val: val.map(|v| term_map[v.idx()]),
                hints,
                safety,
            },
            ConstantInfo::Theorem {
                name,
                level_params,
                ty,
                val,
            } => ConstantInfo::Theorem {
                name: name_map[name.idx()],
                level_params: remap_names(level_params),
                ty: term_map[ty.idx()],
                val: val.map(|v| term_map[v.idx()]),
            },
            ConstantInfo::Opaque {
                name,
                level_params,
                ty,
                val,
                is_unsafe,
            } => ConstantInfo::Opaque {
                name: name_map[name.idx()],
                level_params: remap_names(level_params),
                ty: term_map[ty.idx()],
                val: val.map(|v| term_map[v.idx()]),
                is_unsafe,
            },
            ConstantInfo::Quot {
                name,
                level_params,
                ty,
                kind,
            } => ConstantInfo::Quot {
                name: name_map[name.idx()],
                level_params: remap_names(level_params),
                ty: term_map[ty.idx()],
                kind,
            },
            ConstantInfo::Inductive {
                name,
                level_params,
                ty,
                num_params,
                num_indices,
                ctors,
                is_rec,
                is_unsafe,
                is_reflexive,
            } => ConstantInfo::Inductive {
                name: name_map[name.idx()],
                level_params: remap_names(level_params),
                ty: term_map[ty.idx()],
                num_params,
                num_indices,
                ctors: remap_names(ctors),
                is_rec,
                is_unsafe,
                is_reflexive,
            },
            ConstantInfo::Constructor {
                name,
                level_params,
                ty,
                induct,
                cidx,
                num_params,
                num_fields,
            } => ConstantInfo::Constructor {
                name: name_map[name.idx()],
                level_params: remap_names(level_params),
                ty: term_map[ty.idx()],
                induct: name_map[induct.idx()],
                cidx,
                num_params,
                num_fields,
            },
            ConstantInfo::Recursor {
                name,
                level_params,
                ty,
                num_params,
                num_indices,
                num_motives,
                num_minors,
            } => ConstantInfo::Recursor {
                name: name_map[name.idx()],
                level_params: remap_names(level_params),
                ty: term_map[ty.idx()],
                num_params,
                num_indices,
                num_motives,
                num_minors,
            },
        };
        env.add_constant(mapped);
    }

    if !module.module_name.is_empty() {
        let mod_id = env.names.intern_dotted(&module.module_name);
        env.loaded_modules.insert(mod_id);
    }

    num_constants
}
