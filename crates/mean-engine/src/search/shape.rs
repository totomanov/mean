//! Pure-Rust type-shape extraction from `.olean` `TermArena` expressions.
//!
//! Extracts compact, normalized hypothesis and conclusion head-constant bags
//! (`hyp_heads`, `concl_heads`) for every constant in an `.olean` environment.
//! These power type-directed symbol index queries (`"hyp -> concl"`), `mean radar`
//! library-gravity & bridge-theorem maps, and goal-aware error enrichment.

use mean_core::{BinderInfo, NameInterner, TermArena, TermId, TermKind};
use rustc_hash::FxHashSet;

const MAX_HYP_HEADS: usize = 14;
const MAX_CONCL_HEADS: usize = 10;
const MAX_SHAPE_BYTES: usize = 192;

/// Extracted type shape of a Lean declaration.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct TypeShape {
    /// Space-separated canonical head constants appearing in non-instance hypotheses.
    pub hyp_heads: String,
    /// Space-separated canonical head constants appearing in the conclusion.
    pub concl_heads: String,
}

/// Canonicalize a Lean constant name for type-shape indexing and source matching.
///
/// Maps verbose typeclass/relation method names (`LE.le`, `Membership.mem`, `Dvd.dvd`)
/// to compact canonical tokens and drops noisy boilerplate constants.
#[must_use]
pub fn canonical_shape_token(full: &str) -> Option<&str> {
    if full.is_empty() {
        return None;
    }
    match full {
        // Pure syntax/coercion/instance plumbing that adds zero bridge signal.
        "OfNat.ofNat"
        | "OfScientific.ofScientific"
        | "AutoParam"
        | "optParam"
        | "outParam"
        | "semiOutParam"
        | "Sort"
        | "Prop"
        | "Type"
        | "PUnit"
        | "Unit"
        | "True"
        | "False"
        | "Classical.dec"
        | "Decidable"
        | "DecidablePred"
        | "DecidableRel"
        | "Nonempty"
        | "Inhabited"
        | "Unique"
        | "Subsingleton"
        | "Coe.coe"
        | "CoeTC.coe"
        | "CoeT.coe"
        | "CoeHTCT.coe"
        | "CoeFun.coe"
        | "CoeSort.coe"
        | "Nat.cast"
        | "Int.cast"
        | "Rat.cast"
        | "Algebra.cast"
        | "id"
        | "Function.comp"
        | "HAdd.hAdd"
        | "HSub.hSub"
        | "HMul.hMul"
        | "HDiv.hDiv"
        | "HPow.hPow"
        | "HMod.hMod"
        | "Add.add"
        | "Sub.sub"
        | "Mul.mul"
        | "Div.div"
        | "Pow.pow"
        | "Neg.neg"
        | "Inv.inv"
        | "Zero.zero"
        | "One.one"
        | "Singleton.singleton"
        | "Insert.insert"
        | "EmptyCollection.emptyCollection" => None,
        // Normalize core relations to clean, searchable canonical tokens.
        "LE.le" | "GE.ge" => Some("LE"),
        "LT.lt" | "GT.gt" => Some("LT"),
        "Dvd.dvd" => Some("Dvd"),
        "Membership.mem" => Some("Mem"),
        "HasSubset.Subset" => Some("Subset"),
        "Norm.norm" => Some("norm"),
        "Abs.abs" => Some("abs"),
        other => {
            if other.starts_with("inst")
                || other.starts_with("Lean.")
                || other.contains("._")
                || other.starts_with('_')
            {
                None
            } else {
                Some(other)
            }
        }
    }
}

/// Extract `(hyp_heads, concl_heads)` from a declaration's type expression `ty`.
#[must_use]
pub fn extract_type_shape(terms: &TermArena, names: &NameInterner, ty: TermId) -> TypeShape {
    let mut hyp_vec: Vec<String> = Vec::with_capacity(8);
    let mut hyp_seen: FxHashSet<String> = FxHashSet::default();
    let mut concl_vec: Vec<String> = Vec::with_capacity(8);
    let mut concl_seen: FxHashSet<String> = FxHashSet::default();

    let mut cur = ty;
    let mut binder_depth = 0usize;
    while binder_depth < 64 {
        binder_depth += 1;
        match terms.get(cur) {
            TermKind::MData(inner) => cur = *inner,
            TermKind::Let { body, .. } => cur = *body,
            TermKind::Forall {
                binder_info,
                ty: domain,
                body,
                ..
            } => {
                if !matches!(binder_info, BinderInfo::InstImplicit) && hyp_vec.len() < MAX_HYP_HEADS
                {
                    collect_heads(
                        terms,
                        names,
                        *domain,
                        0,
                        MAX_HYP_HEADS,
                        &mut hyp_seen,
                        &mut hyp_vec,
                    );
                }
                cur = *body;
            }
            _ => break,
        }
    }

    collect_heads(
        terms,
        names,
        cur,
        0,
        MAX_CONCL_HEADS,
        &mut concl_seen,
        &mut concl_vec,
    );

    TypeShape {
        hyp_heads: join_bounded(&hyp_vec, MAX_SHAPE_BYTES),
        concl_heads: join_bounded(&concl_vec, MAX_SHAPE_BYTES),
    }
}

fn push_token(tok: &str, max_items: usize, seen: &mut FxHashSet<String>, out: &mut Vec<String>) {
    if out.len() >= max_items {
        return;
    }
    if let Some(canon) = canonical_shape_token(tok)
        && !seen.contains(canon)
    {
        let owned = canon.to_string();
        seen.insert(owned.clone());
        out.push(owned);
    }
}

fn collect_heads(
    terms: &TermArena,
    names: &NameInterner,
    id: TermId,
    depth: usize,
    max_items: usize,
    seen: &mut FxHashSet<String>,
    out: &mut Vec<String>,
) {
    if depth > 3 || out.len() >= max_items {
        return;
    }

    match terms.get(id) {
        TermKind::MData(inner) => {
            collect_heads(terms, names, *inner, depth, max_items, seen, out);
        }
        TermKind::Const(cname, _) => {
            let full = names.format(*cname);
            push_token(&full, max_items, seen, out);
        }
        TermKind::App(_, _) => {
            let mut args = Vec::new();
            let mut head = id;
            while let TermKind::App(f, a) = terms.get(head) {
                args.push(*a);
                head = *f;
            }
            args.reverse();

            // Peel MData around head.
            while let TermKind::MData(inner) = terms.get(head) {
                head = *inner;
            }

            if let TermKind::Const(cname, _) = terms.get(head) {
                let full = names.format(*cname);
                let skip_prefix = match (full.as_str(), args.len()) {
                    ("Eq" | "Ne", 3) => {
                        push_token(&full, max_items, seen, out);
                        1usize
                    }
                    ("LE.le" | "LT.lt" | "GE.ge" | "GT.gt" | "Dvd.dvd", 4)
                    | ("Norm.norm" | "Abs.abs", 3) => {
                        push_token(&full, max_items, seen, out);
                        2usize
                    }
                    ("Membership.mem", 5) => {
                        push_token(&full, max_items, seen, out);
                        3usize
                    }
                    ("HAdd.hAdd" | "HSub.hSub" | "HMul.hMul" | "HDiv.hDiv" | "HPow.hPow", 6) => {
                        4usize
                    }
                    ("OfNat.ofNat", _) => return,
                    _ => {
                        push_token(&full, max_items, seen, out);
                        0usize
                    }
                };
                for &arg in args.iter().skip(skip_prefix).take(6) {
                    if out.len() >= max_items {
                        break;
                    }
                    collect_heads(terms, names, arg, depth + 1, max_items, seen, out);
                }
            } else {
                collect_heads(terms, names, head, depth + 1, max_items, seen, out);
                for &arg in args.iter().take(4) {
                    if out.len() >= max_items {
                        break;
                    }
                    collect_heads(terms, names, arg, depth + 1, max_items, seen, out);
                }
            }
        }
        TermKind::Forall {
            binder_info,
            ty: domain,
            body,
            ..
        } => {
            if !matches!(binder_info, BinderInfo::InstImplicit) {
                collect_heads(terms, names, *domain, depth + 1, max_items, seen, out);
            }
            collect_heads(terms, names, *body, depth + 1, max_items, seen, out);
        }
        TermKind::Lam { body, .. } | TermKind::Let { body, .. } => {
            collect_heads(terms, names, *body, depth + 1, max_items, seen, out);
        }
        TermKind::Proj {
            struct_name, expr, ..
        } => {
            let full = names.format(*struct_name);
            push_token(&full, max_items, seen, out);
            collect_heads(terms, names, *expr, depth + 1, max_items, seen, out);
        }
        TermKind::Sort(_)
        | TermKind::BVar(_)
        | TermKind::FVar(_)
        | TermKind::MVar(_)
        | TermKind::Lit(_)
        | TermKind::ProofToken(_) => {}
    }
}

fn join_bounded(items: &[String], max_bytes: usize) -> String {
    let mut out = String::new();
    for item in items {
        let extra = usize::from(!out.is_empty()) + item.len();
        if out.len() + extra > max_bytes {
            break;
        }
        if !out.is_empty() {
            out.push(' ');
        }
        out.push_str(item);
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use mean_core::{Environment, LevelId};

    #[test]
    fn extracts_hyp_and_concl_heads_skipping_instances() {
        use mean_core::NameId;
        let mut env = Environment::new();
        let matrix = env.names.intern_dotted("Matrix");
        let charpoly = env.names.intern_dotted("Matrix.charpoly");
        let det = env.names.intern_dotted("Matrix.det");
        let eq = env.names.intern_dotted("Eq");
        let comm_ring = env.names.intern_dotted("CommRing");
        let real = env.names.intern_dotted("Real");

        let real_t = env.terms.mk_const(real, vec![]);
        let mat_t = env.terms.mk_const(matrix, vec![]);
        let ring_const = env.terms.mk_const(comm_ring, vec![]);
        let inst_t = env.terms.mk_app(ring_const, real_t);
        let poly_const = env.terms.mk_const(charpoly, vec![]);
        let cp_a = env.terms.mk_app(poly_const, mat_t);
        let det_c = env.terms.mk_const(det, vec![]);
        let det_a = env.terms.mk_app(det_c, mat_t);
        let eq_const = env.terms.mk_const(eq, vec![]);
        let eq_real = env.terms.mk_app(eq_const, real_t);
        let eq_lhs = env.terms.mk_app(eq_real, det_a);
        let eq_c = env.terms.mk_app(eq_lhs, det_a);
        let hyp_mat = env.terms.mk_app(eq_const, mat_t);
        let hyp_lhs = env.terms.mk_app(hyp_mat, cp_a);
        let hyp_eq = env.terms.mk_app(hyp_lhs, cp_a);
        let t1 = env
            .terms
            .mk_forall(NameId::ANON, BinderInfo::Default, hyp_eq, eq_c);
        let t2 = env
            .terms
            .mk_forall(NameId::ANON, BinderInfo::InstImplicit, inst_t, t1);
        let ty = env
            .terms
            .mk_forall(NameId::ANON, BinderInfo::Default, mat_t, t2);

        let shape = extract_type_shape(&env.terms, &env.names, ty);
        assert!(shape.hyp_heads.contains("Matrix.charpoly"));
        assert!(
            !shape.hyp_heads.contains("CommRing"),
            "instance binders must be skipped"
        );
        assert!(shape.concl_heads.contains("Eq"));
        assert!(shape.concl_heads.contains("Matrix.det"));

        // Ensure Sort-only types produce empty shape cleanly.
        let sort_t = env.terms.mk_sort(LevelId::ZERO);
        let sort_shape = extract_type_shape(&env.terms, &env.names, sort_t);
        assert_eq!(sort_shape.hyp_heads, "");
        assert_eq!(sort_shape.concl_heads, "");
    }
}
