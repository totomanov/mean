//! Compiler-noise filtering and compact Unicode type formatting for the
//! `.olean` symbol index.

use mean_core::{
    BinderInfo, LevelId, Literal, NameData, NameId, NameInterner, TermArena, TermId, TermKind,
};
use std::fmt::Write as _;

const MAX_SIG_BYTES: usize = 300;

/// Returns `true` for compiler-generated helper declarations that pollute
/// interactive lemma search results (`_proof_N`, `_private`, `match_N`, etc.).
#[must_use]
pub fn is_internal_search_noise(names: &NameInterner, id: NameId) -> bool {
    let mut cur = id;
    let mut is_leaf = true;
    while cur != NameId::ANON {
        match names.get(cur) {
            NameData::Anonymous => break,
            NameData::Num(parent, _) => {
                if is_leaf {
                    return true;
                }
                cur = *parent;
            }
            NameData::Str(parent, seg) => {
                if seg.starts_with("_proof_")
                    || seg.starts_with("_private")
                    || seg.starts_with("_uniq")
                    || seg.starts_with("_hyg")
                    || seg.starts_with("match_")
                    || seg.starts_with("_sunfold")
                    || seg.starts_with("_eq_")
                    || seg.starts_with("instDecidable")
                {
                    return true;
                }
                if is_leaf
                    && matches!(
                        seg.as_str(),
                        "rec"
                            | "recOn"
                            | "casesOn"
                            | "brecOn"
                            | "below"
                            | "ibelow"
                            | "noConfusion"
                            | "noConfusionType"
                            | "ctorIdx"
                            | "ctorElim"
                            | "ctorElimType"
                            | "sizeOf_spec"
                            | "injEq"
                            | "inj"
                            | "eq_1"
                            | "eq_2"
                            | "eq_3"
                            | "eq_def"
                    )
                {
                    return true;
                }
                cur = *parent;
            }
        }
        is_leaf = false;
    }
    false
}

/// Format a Lean type term into a compact, readable signature for search output.
#[must_use]
pub fn pretty_search_sig(terms: &TermArena, names: &NameInterner, ty: TermId) -> String {
    let mut out = String::with_capacity(96);
    let mut binders: Vec<String> = Vec::new();
    fmt_term(terms, names, ty, &mut binders, 0, &mut out);
    if out.len() > MAX_SIG_BYTES {
        let mut end = MAX_SIG_BYTES;
        while end > 0 && !out.is_char_boundary(end) {
            end -= 1;
        }
        out.truncate(end);
        out.push('…');
    }
    out
}

fn write_short_const_display(names: &NameInterner, id: NameId, out: &mut String) {
    let full = names.format(id);
    match full.as_str() {
        "Nat" => out.push('ℕ'),
        "Int" => out.push('ℤ'),
        "Real" => out.push('ℝ'),
        "Rat" => out.push('ℚ'),
        "Complex" => out.push('ℂ'),
        _ => out.push_str(&full),
    }
}

fn fmt_term(
    terms: &TermArena,
    names: &NameInterner,
    id: TermId,
    binders: &mut Vec<String>,
    depth: usize,
    out: &mut String,
) {
    if out.len() >= MAX_SIG_BYTES || depth > 24 {
        if out.len() < MAX_SIG_BYTES {
            out.push('…');
        }
        return;
    }

    match terms.get(id) {
        TermKind::BVar(idx) => {
            let i = *idx as usize;
            if let Some(name) = binders
                .len()
                .checked_sub(i + 1)
                .and_then(|p| binders.get(p))
            {
                out.push_str(name);
            } else {
                out.push('_');
            }
        }
        TermKind::FVar(_) | TermKind::MVar(_) | TermKind::ProofToken(_) => out.push('_'),
        TermKind::Sort(lvl) => {
            if *lvl == LevelId::ZERO {
                out.push_str("Prop");
            } else {
                out.push_str("Type");
            }
        }
        TermKind::Const(name, _) => write_short_const_display(names, *name, out),
        TermKind::Lit(lit) => match lit {
            Literal::Nat(n) => {
                let _ = write!(out, "{n}");
            }
            Literal::BigNat(s) => out.push_str(s),
            Literal::Str(s) => {
                out.push('"');
                out.push_str(s);
                out.push('"');
            }
        },
        TermKind::MData(inner) => fmt_term(terms, names, *inner, binders, depth + 1, out),
        TermKind::Proj {
            struct_name: _,
            field_idx: idx,
            expr: s,
        } => {
            fmt_term(terms, names, *s, binders, depth + 1, out);
            let _ = write!(out, ".{idx}");
        }
        TermKind::Forall {
            name,
            binder_info,
            ty: domain,
            body,
        } => {
            let depends = terms.has_bvar(*body, 0);
            let bname = if *name == NameId::ANON {
                "x".to_string()
            } else {
                names.format(*name)
            };
            if matches!(binder_info, BinderInfo::InstImplicit) {
                // Skip verbose typeclass instances in compact search signatures.
                binders.push("_".to_string());
                fmt_term(terms, names, *body, binders, depth + 1, out);
                binders.pop();
            } else if !depends && matches!(binder_info, BinderInfo::Default) {
                let need_parens = matches!(terms.get(*domain), TermKind::Forall { .. });
                if need_parens {
                    out.push('(');
                }
                fmt_term(terms, names, *domain, binders, depth + 1, out);
                if need_parens {
                    out.push(')');
                }
                out.push_str(" → ");
                binders.push(bname);
                fmt_term(terms, names, *body, binders, depth + 1, out);
                binders.pop();
            } else if matches!(
                binder_info,
                BinderInfo::Implicit | BinderInfo::StrictImplicit
            ) && matches!(terms.get(*domain), TermKind::Sort(_))
            {
                // Skip pure universe-carrier implicit binders (`{R : Type}`, `{n : Type}`) so
                // signatures reach the real mathematical statement without truncating!
                binders.push(bname);
                fmt_term(terms, names, *body, binders, depth + 1, out);
                binders.pop();
            } else {
                let (open, close) = match binder_info {
                    BinderInfo::Implicit => ('{', '}'),
                    BinderInfo::StrictImplicit => ('⦃', '⦄'),
                    _ => ('(', ')'),
                };
                out.push(open);
                out.push_str(&bname);
                out.push_str(" : ");
                fmt_term(terms, names, *domain, binders, depth + 1, out);
                out.push(close);
                out.push_str(" → ");
                binders.push(bname);
                fmt_term(terms, names, *body, binders, depth + 1, out);
                binders.pop();
            }
        }
        TermKind::Lam { name, body, .. } => {
            let bname = if *name == NameId::ANON {
                "x".to_string()
            } else {
                names.format(*name)
            };
            out.push_str("fun ");
            out.push_str(&bname);
            out.push_str(" => ");
            binders.push(bname);
            fmt_term(terms, names, *body, binders, depth + 1, out);
            binders.pop();
        }
        TermKind::Let { name, body, .. } => {
            let bname = if *name == NameId::ANON {
                "x".to_string()
            } else {
                names.format(*name)
            };
            binders.push(bname);
            fmt_term(terms, names, *body, binders, depth + 1, out);
            binders.pop();
        }
        TermKind::App(_, _) => fmt_app(terms, names, id, binders, depth, out),
    }
}

/// Shared predicate for Lean 4 typeclass instance / hierarchy-coercion constant names
/// (`inst*`, `*toSemiring`, `*.inst*`) elided from compact signatures and canonical views.
#[must_use]
pub(crate) fn is_const_instance_noise(full: &str) -> bool {
    let leaf = full.rsplit('.').next().unwrap_or(full);
    leaf.starts_with("inst")
        || (leaf.starts_with("to") && leaf.as_bytes().get(2).is_some_and(u8::is_ascii_uppercase))
        || full.contains(".inst")
}

/// Returns `true` if `id` is a typeclass instance or algebraic-hierarchy coercion subterm
/// (`CommSemiring.toSemiring ...`, `instDecidableEqFin ...`, `Semiring.toAddCommMonoid ...`,
/// or a `_` instance placeholder) that should be elided from compact search signatures.
fn is_instance_noise_arg(
    terms: &TermArena,
    names: &NameInterner,
    id: TermId,
    binders: &[String],
) -> bool {
    let mut head = id;
    while let TermKind::App(f, _) | TermKind::MData(f) = terms.get(head) {
        head = *f;
    }
    match terms.get(head) {
        TermKind::BVar(idx) => binders
            .len()
            .checked_sub(*idx as usize + 1)
            .and_then(|p| binders.get(p))
            .is_some_and(|n| n == "_"),
        TermKind::FVar(_) | TermKind::MVar(_) | TermKind::ProofToken(_) => true,
        TermKind::Const(cname, _) => {
            let full = names.format(*cname);
            is_const_instance_noise(&full)
                || matches!(
                    full.as_str(),
                    "RingHom" | "LinearMap" | "AlgHom" | "MonoidHom" | "AddMonoidHom"
                )
        }
        _ => false,
    }
}

fn fmt_app(
    terms: &TermArena,
    names: &NameInterner,
    id: TermId,
    binders: &mut Vec<String>,
    depth: usize,
    out: &mut String,
) {
    let mut args = Vec::new();
    let mut head = id;
    while let TermKind::App(f, a) = terms.get(head) {
        args.push(*a);
        head = *f;
    }
    args.reverse();

    if let TermKind::Const(cname, _) = terms.get(head) {
        let full = names.format(*cname);
        // Unwrap `DFunLike.coe ... f x...` / `FunLike.coe ... f x...` directly to `f x...`.
        if matches!(full.as_str(), "DFunLike.coe" | "FunLike.coe") && args.len() >= 5 {
            fmt_term(terms, names, args[4], binders, depth + 1, out);
            for &extra in &args[5..] {
                if out.len() >= MAX_SIG_BYTES {
                    break;
                }
                if is_instance_noise_arg(terms, names, extra, binders) {
                    continue;
                }
                out.push(' ');
                let parens = matches!(
                    terms.get(extra),
                    TermKind::App(_, _) | TermKind::Forall { .. }
                );
                if parens {
                    out.push('(');
                }
                fmt_term(terms, names, extra, binders, depth + 1, out);
                if parens {
                    out.push(')');
                }
            }
            return;
        }
        let infix = match (full.as_str(), args.len()) {
            ("Eq", 3) => Some((" = ", args[1], args[2])),
            ("Ne", 3) => Some((" ≠ ", args[1], args[2])),
            ("Iff", 2) => Some((" ↔ ", args[0], args[1])),
            ("And", 2) => Some((" ∧ ", args[0], args[1])),
            ("Or", 2) => Some((" ∨ ", args[0], args[1])),
            ("LE.le", 4) => Some((" ≤ ", args[2], args[3])),
            ("LT.lt", 4) => Some((" < ", args[2], args[3])),
            ("GE.ge", 4) => Some((" ≥ ", args[2], args[3])),
            ("GT.gt", 4) => Some((" > ", args[2], args[3])),
            ("HAdd.hAdd", 6) => Some((" + ", args[4], args[5])),
            ("HSub.hSub", 6) => Some((" - ", args[4], args[5])),
            ("HMul.hMul", 6) => Some((" * ", args[4], args[5])),
            ("HDiv.hDiv", 6) => Some((" / ", args[4], args[5])),
            ("HPow.hPow", 6) => Some((" ^ ", args[4], args[5])),
            ("Dvd.dvd", 4) => Some((" ∣ ", args[2], args[3])),
            ("Membership.mem", 5) => Some((" ∈ ", args[4], args[3])),
            _ => None,
        };
        if let Some((op, lhs, rhs)) = infix {
            fmt_term(terms, names, lhs, binders, depth + 1, out);
            out.push_str(op);
            fmt_term(terms, names, rhs, binders, depth + 1, out);
            return;
        }
        if full == "Not" && args.len() == 1 {
            out.push('¬');
            fmt_term(terms, names, args[0], binders, depth + 1, out);
            return;
        }
        if full == "OfNat.ofNat" && args.len() >= 2 {
            fmt_term(terms, names, args[1], binders, depth + 1, out);
            return;
        }
    }

    fmt_term(terms, names, head, binders, depth + 1, out);
    let mut emitted = 0usize;
    for arg in args {
        if out.len() >= MAX_SIG_BYTES || emitted >= 5 {
            break;
        }
        if is_instance_noise_arg(terms, names, arg, binders) {
            continue;
        }
        out.push(' ');
        let parens = matches!(
            terms.get(arg),
            TermKind::App(_, _) | TermKind::Forall { .. }
        );
        if parens {
            out.push('(');
        }
        fmt_term(terms, names, arg, binders, depth + 1, out);
        if parens {
            out.push(')');
        }
        emitted += 1;
    }
}
