//! Multi-view α-normalized statement canonicalization (`MEANIDX4`).
//!
//! Canonicalizes Lean 4 `.olean` `TermArena` conclusions and live `$/lean/plainGoal`
//! goal strings into variable-name-invariant structural keys (`$0`, `$1`, ...),
//! emitting symmetric (`a = b` ↔ `b = a`), inequality-flipped (`≥` ↔ `≤`), and
//! biconditional (`.mp` / `.mpr`) views so failing subgoals immediately match
//! applicable Mathlib/project lemmas regardless of variable naming or orientation.

use super::pretty::is_const_instance_noise;
use mean_core::{BinderInfo, Literal, NameInterner, TermArena, TermId, TermKind};
use rustc_hash::FxHashMap;
use std::fmt::Write as _;

const MAX_CANON_BYTES: usize = 220;
const MAX_SINGLE_VIEW_BYTES: usize = 96;

/// Separator between multiple canonical views stored in one `MEANIDX4` entry.
pub const VIEW_SEP: char = '\x1f';

/// Canonicalize a declaration's type `ty` into `\x1f`-separated multi-view conclusion keys.
///
/// Peels all leading `Forall`/`Let`/`MData` binders, normalizes bound variables to `$0, $1, ...`
/// by order of first occurrence, strips coercions & typeclass instances, and emits:
/// - primary view (`p:<key>`)
/// - symmetric flip (`s:<key>`) for `Eq`, `Ne`, `Iff`, `LE`, `LT`
/// - directional `.mp` / `.mpr` views (`m:<key>`) for `Iff`
#[must_use]
pub fn extract_canonical_views(terms: &TermArena, names: &NameInterner, ty: TermId) -> String {
    let mut cur = ty;
    let mut depth = 0usize;
    while depth < 64 {
        depth += 1;
        match terms.get(cur) {
            TermKind::MData(inner) => cur = *inner,
            TermKind::Let { body, .. } | TermKind::Forall { body, .. } => cur = *body,
            _ => break,
        }
    }

    let mut views: Vec<String> = Vec::with_capacity(4);

    // Primary view.
    let primary = canon_term_fresh(terms, names, cur);
    if is_useful_view(&primary) {
        views.push(format!("p:{primary}"));
    }

    // Check top-level relational head for symmetric / flipped / biconditional views.
    if let Some((op, lhs, rhs)) = decompose_binary_rel(terms, names, cur) {
        match op {
            BinRel::Eq | BinRel::Ne => {
                let sym_sym = if op == BinRel::Eq { " = " } else { " ≠ " };
                let flipped = canon_pair_fresh(terms, names, rhs, sym_sym, lhs);
                if is_useful_view(&flipped) && flipped != primary {
                    views.push(format!("s:{flipped}"));
                }
            }
            BinRel::Le | BinRel::Lt => {
                // Both `≤`/`≥` normalize to `≤`, so flipping operands indexes the reverse direction.
                let sym = if op == BinRel::Le { " ≤ " } else { " < " };
                let flipped = canon_pair_fresh(terms, names, rhs, sym, lhs);
                if is_useful_view(&flipped) && flipped != primary {
                    views.push(format!("r:{flipped}"));
                }
            }
            BinRel::Iff => {
                let flipped = canon_pair_fresh(terms, names, rhs, " ↔ ", lhs);
                if is_useful_view(&flipped) && flipped != primary {
                    views.push(format!("s:{flipped}"));
                }
                let lhs_v = canon_term_fresh(terms, names, lhs);
                let rhs_v = canon_term_fresh(terms, names, rhs);
                if is_useful_view(&lhs_v) {
                    views.push(format!("m:{lhs_v}"));
                }
                if is_useful_view(&rhs_v) && rhs_v != lhs_v {
                    views.push(format!("m:{rhs_v}"));
                }
            }
        }
    }

    join_views_bounded(&views, MAX_CANON_BYTES)
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum BinRel {
    Eq,
    Ne,
    Le,
    Lt,
    Iff,
}

fn decompose_binary_rel(
    terms: &TermArena,
    names: &NameInterner,
    mut id: TermId,
) -> Option<(BinRel, TermId, TermId)> {
    while let TermKind::MData(inner) = terms.get(id) {
        id = *inner;
    }
    let mut args = Vec::new();
    let mut head = id;
    while let TermKind::App(f, a) = terms.get(head) {
        args.push(*a);
        head = *f;
    }
    args.reverse();
    while let TermKind::MData(inner) = terms.get(head) {
        head = *inner;
    }
    let TermKind::Const(cname, _) = terms.get(head) else {
        return None;
    };
    let full = names.format(*cname);
    match (full.as_str(), args.len()) {
        ("Eq", 3) => Some((BinRel::Eq, args[1], args[2])),
        ("Ne", 3) => Some((BinRel::Ne, args[1], args[2])),
        ("Iff", 2) => Some((BinRel::Iff, args[0], args[1])),
        ("LE.le", 4) => Some((BinRel::Le, args[2], args[3])),
        ("GE.ge", 4) => Some((BinRel::Le, args[3], args[2])),
        ("LT.lt", 4) => Some((BinRel::Lt, args[2], args[3])),
        ("GT.gt", 4) => Some((BinRel::Lt, args[3], args[2])),
        _ => None,
    }
}

fn canon_term_fresh(terms: &TermArena, names: &NameInterner, id: TermId) -> String {
    let mut out = String::with_capacity(64);
    let mut var_map: FxHashMap<u32, usize> = FxHashMap::default();
    canon_term(terms, names, id, 0, &mut var_map, &mut out);
    out.trim().to_string()
}

fn canon_pair_fresh(
    terms: &TermArena,
    names: &NameInterner,
    lhs: TermId,
    op: &str,
    rhs: TermId,
) -> String {
    let mut out = String::with_capacity(64);
    let mut var_map: FxHashMap<u32, usize> = FxHashMap::default();
    canon_term(terms, names, lhs, 0, &mut var_map, &mut out);
    out.push_str(op);
    canon_term(terms, names, rhs, 0, &mut var_map, &mut out);
    out.trim().to_string()
}

fn is_useful_view(v: &str) -> bool {
    if v.len() < 4 || v.len() > MAX_SINGLE_VIEW_BYTES {
        return false;
    }
    // Reject degenerate pure-placeholder views like `$0 = $1` or `$0`.
    let has_const_or_op = v.chars().any(|c| {
        c.is_alphabetic() || matches!(c, '+' | '-' | '*' | '/' | '^' | '∣' | '∈' | '⊆' | '¬')
    });
    has_const_or_op && !v.contains('…')
}

fn is_coercion_or_wrapper(full: &str) -> bool {
    matches!(
        full,
        "Nat.cast"
            | "Int.cast"
            | "Rat.cast"
            | "Algebra.cast"
            | "Coe.coe"
            | "CoeTC.coe"
            | "CoeT.coe"
            | "CoeHTCT.coe"
            | "CoeSort.coe"
            | "CoeFun.coe"
    )
}

fn is_canon_noise_arg(terms: &TermArena, names: &NameInterner, id: TermId) -> bool {
    let mut head = id;
    while let TermKind::App(f, _) | TermKind::MData(f) = terms.get(head) {
        head = *f;
    }
    match terms.get(head) {
        TermKind::Sort(_) | TermKind::FVar(_) | TermKind::MVar(_) | TermKind::ProofToken(_) => true,
        TermKind::Const(cname, _) => {
            let full = names.format(*cname);
            is_const_instance_noise(&full)
                || matches!(
                    full.as_str(),
                    "Nat" | "Int" | "Real" | "Rat" | "Complex" | "Bool" | "Prop" | "Type"
                )
        }
        _ => false,
    }
}

fn short_canon_const(full: &str) -> &str {
    // Strip verbose module prefixes only for standard core math heads so source-side goal
    // text (`sin x`, `det A`, `charpoly A`, `sum`) matches `.olean` constants (`Real.sin`,
    // `Matrix.det`, `Matrix.charpoly`, `Finset.sum`) uniformly!
    match full {
        "AddMonoidAlgebra.coeff" | "Polynomial.coeff" => "coeff",
        "Polynomial.eval" => "eval",
        "Polynomial.derivative" => "derivative",
        "Polynomial.natDegree" => "natDegree",
        "Matrix.det" => "det",
        "Matrix.charpoly" => "charpoly",
        "Matrix.transpose" => "transpose",
        "Finset.sum" => "sum",
        "Finset.prod" => "prod",
        "Finset.card" => "card",
        "Real.sin" => "sin",
        "Real.cos" => "cos",
        "Real.exp" => "exp",
        "Real.log" => "log",
        "Real.pi" => "pi",
        "Function.Injective" => "Injective",
        "Function.Surjective" => "Surjective",
        "Filter.Tendsto" => "Tendsto",
        "Nat.factorial" => "factorial",
        "Nat.totient" => "totient",
        "Nat.gcd" => "gcd",
        "Nat.Prime" => "Prime",
        "Nat.iterate" | "Function.iterate" => "iterate",
        "intervalIntegral" => "intervalIntegral",
        "MeasureTheory.integral" => "integral",
        other => other.rsplit('.').next().unwrap_or(other),
    }
}

fn canon_term(
    terms: &TermArena,
    names: &NameInterner,
    id: TermId,
    depth: usize,
    var_map: &mut FxHashMap<u32, usize>,
    out: &mut String,
) {
    if out.len() >= MAX_SINGLE_VIEW_BYTES || depth > 14 {
        out.push('…');
        return;
    }

    match terms.get(id) {
        TermKind::BVar(idx) => {
            let next_id = var_map.len();
            let slot = *var_map.entry(*idx).or_insert(next_id);
            out.push('$');
            out.push_str(&slot.to_string());
        }
        TermKind::FVar(_) | TermKind::MVar(_) | TermKind::ProofToken(_) | TermKind::Sort(_) => {
            out.push('_');
        }
        TermKind::Const(cname, _) => {
            let full = names.format(*cname);
            out.push_str(short_canon_const(&full));
        }
        TermKind::Lit(lit) => match lit {
            Literal::Nat(n) => out.push_str(&n.to_string()),
            Literal::BigNat(s) => out.push_str(s),
            Literal::Str(_) => out.push_str("\"\""),
        },
        TermKind::MData(inner) => canon_term(terms, names, *inner, depth, var_map, out),
        TermKind::Proj {
            expr, field_idx, ..
        } => {
            canon_term(terms, names, *expr, depth + 1, var_map, out);
            out.push('.');
            out.push_str(&field_idx.to_string());
        }
        TermKind::Forall {
            binder_info, body, ..
        } => {
            if matches!(binder_info, BinderInfo::InstImplicit) {
                canon_term(terms, names, *body, depth + 1, var_map, out);
            } else {
                out.push_str("∀ ");
                canon_term(terms, names, *body, depth + 1, var_map, out);
            }
        }
        TermKind::Lam { body, .. } | TermKind::Let { body, .. } => {
            canon_term(terms, names, *body, depth + 1, var_map, out);
        }
        TermKind::App(_, _) => canon_app(terms, names, id, depth, var_map, out),
    }
}

fn canon_app(
    terms: &TermArena,
    names: &NameInterner,
    id: TermId,
    depth: usize,
    var_map: &mut FxHashMap<u32, usize>,
    out: &mut String,
) {
    let mut args = Vec::new();
    let mut head = id;
    while let TermKind::App(f, a) = terms.get(head) {
        args.push(*a);
        head = *f;
    }
    args.reverse();
    while let TermKind::MData(inner) = terms.get(head) {
        head = *inner;
    }

    if let TermKind::Const(cname, _) = terms.get(head) {
        let full = names.format(*cname);

        // Strip numeric/generic coercions transparently (`↑x` -> `x`).
        if is_coercion_or_wrapper(&full)
            && let Some(&last) = args.last()
        {
            canon_term(terms, names, last, depth + 1, var_map, out);
            return;
        }
        // Unwrap `DFunLike.coe ... f x...` directly to `f x...`.
        if matches!(full.as_str(), "DFunLike.coe" | "FunLike.coe") && args.len() >= 5 {
            canon_term(terms, names, args[4], depth + 1, var_map, out);
            for &extra in &args[5..] {
                if !is_canon_noise_arg(terms, names, extra) {
                    out.push(' ');
                    canon_term(terms, names, extra, depth + 1, var_map, out);
                }
            }
            return;
        }
        if full == "OfNat.ofNat" && args.len() >= 2 {
            canon_term(terms, names, args[1], depth + 1, var_map, out);
            return;
        }
        if full == "Not" && args.len() == 1 {
            out.push('¬');
            canon_term(terms, names, args[0], depth + 1, var_map, out);
            return;
        }

        let infix = match (full.as_str(), args.len()) {
            ("Eq", 3) => Some((" = ", args[1], args[2])),
            ("Ne", 3) => Some((" ≠ ", args[1], args[2])),
            ("Iff", 2) => Some((" ↔ ", args[0], args[1])),
            ("And", 2) => Some((" ∧ ", args[0], args[1])),
            ("Or", 2) => Some((" ∨ ", args[0], args[1])),
            ("LE.le", 4) => Some((" ≤ ", args[2], args[3])),
            ("GE.ge", 4) => Some((" ≤ ", args[3], args[2])),
            ("LT.lt", 4) => Some((" < ", args[2], args[3])),
            ("GT.gt", 4) => Some((" < ", args[3], args[2])),
            ("HAdd.hAdd", 6) => Some((" + ", args[4], args[5])),
            ("HSub.hSub", 6) => Some((" - ", args[4], args[5])),
            ("HMul.hMul", 6) => Some((" * ", args[4], args[5])),
            ("HDiv.hDiv", 6) => Some((" / ", args[4], args[5])),
            ("HPow.hPow", 6) => Some((" ^ ", args[4], args[5])),
            ("Dvd.dvd", 4) => Some((" ∣ ", args[2], args[3])),
            ("Membership.mem", 5) => Some((" ∈ ", args[4], args[3])),
            ("HasSubset.Subset", 4) => Some((" ⊆ ", args[2], args[3])),
            ("Norm.norm", 3) => {
                out.push_str("norm ");
                canon_term(terms, names, args[2], depth + 1, var_map, out);
                return;
            }
            ("Abs.abs", 3) => {
                out.push_str("abs ");
                canon_term(terms, names, args[2], depth + 1, var_map, out);
                return;
            }
            _ => None,
        };
        if let Some((op, lhs, rhs)) = infix {
            canon_term(terms, names, lhs, depth + 1, var_map, out);
            out.push_str(op);
            canon_term(terms, names, rhs, depth + 1, var_map, out);
            return;
        }
    }

    canon_term(terms, names, head, depth + 1, var_map, out);
    let mut emitted = 0usize;
    for arg in args {
        if out.len() >= MAX_SINGLE_VIEW_BYTES || emitted >= 4 {
            break;
        }
        if is_canon_noise_arg(terms, names, arg) {
            continue;
        }
        out.push(' ');
        canon_term(terms, names, arg, depth + 1, var_map, out);
        emitted += 1;
    }
}

fn join_views_bounded(views: &[String], max_bytes: usize) -> String {
    let mut out = String::new();
    for v in views {
        let extra = usize::from(!out.is_empty()) + v.len();
        if out.len() + extra > max_bytes {
            break;
        }
        if !out.is_empty() {
            out.push(VIEW_SEP);
        }
        out.push_str(v);
    }
    out
}

/// Canonicalize a live Lean goal conclusion string (from `$/lean/plainGoal` or `unsolved goals`)
/// into variable-name-invariant lookup views (primary + flipped orientation).
#[must_use]
pub fn canonicalize_goal_text(goal_concl: &str) -> Vec<String> {
    let stripped = strip_goal_prefix_and_coercions(goal_concl);
    if stripped.is_empty() {
        return Vec::new();
    }
    let mut out = Vec::with_capacity(3);
    let primary = alpha_normalize_text(&stripped);
    if is_useful_view(&primary) {
        out.push(primary);
    }

    // Also normalize `a ≥ b` -> `b ≤ a` and `a > b` -> `b < a`, and flip `=` / `≠` / `↔`.
    for (op, norm_op) in [
        (" ≥ ", " ≤ "),
        (" > ", " < "),
        (" = ", " = "),
        (" ≠ ", " ≠ "),
        (" ↔ ", " ↔ "),
    ] {
        if let Some((lhs, rhs)) = split_top_level_op(&stripped, op) {
            let flipped = alpha_normalize_text(&format!("{rhs}{norm_op}{lhs}"));
            if is_useful_view(&flipped) && !out.contains(&flipped) {
                out.push(flipped);
            }
            break;
        }
    }
    out
}

fn strip_goal_prefix_and_coercions(raw: &str) -> String {
    let mut s = raw.trim().to_string();
    // Peel leading `∀ (...), ` quantifiers.
    while s.starts_with('∀') {
        if let Some((_, rest)) = s.split_once(',') {
            s = rest.trim().to_string();
        } else {
            break;
        }
    }
    // Strip explicit coercion arrows `↑` and normalize whitespace.
    let no_coe = s.replace('↑', "");
    no_coe.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn split_top_level_op<'a>(s: &'a str, op: &str) -> Option<(&'a str, &'a str)> {
    let mut depth = 0i32;
    let bytes = s.as_bytes();
    let op_bytes = op.as_bytes();
    let mut i = 0usize;
    while i + op_bytes.len() <= bytes.len() {
        let ch = s[i..].chars().next()?;
        match ch {
            '(' | '[' | '{' => depth += 1,
            ')' | ']' | '}' => depth = (depth - 1).max(0),
            _ if depth == 0 && s[i..].starts_with(op) => {
                return Some((s[..i].trim(), s[i + op.len()..].trim()));
            }
            _ => {}
        }
        i += ch.len_utf8();
    }
    None
}

/// α-normalize a compact Lean goal expression string into positional `$0, $1, ...` placeholders
/// while preserving known Mathlib constants, operators, and numeric literals.
fn alpha_normalize_text(s: &str) -> String {
    let mut out = String::with_capacity(s.len());
    let mut var_map: FxHashMap<String, usize> = FxHashMap::default();
    let bytes = s.as_bytes();
    let mut i = 0usize;

    while i < bytes.len() {
        let ch = s[i..].chars().next().unwrap_or(' ');
        if ch.is_alphabetic() || ch == '_' {
            let start = i;
            i += ch.len_utf8();
            while i < bytes.len() {
                let c2 = s[i..].chars().next().unwrap_or(' ');
                if c2.is_alphanumeric() || matches!(c2, '_' | '.' | '\'') {
                    i += c2.len_utf8();
                } else {
                    break;
                }
            }
            let tok = &s[start..i];
            if is_known_math_head(tok) {
                out.push_str(short_canon_const(tok));
            } else if let Some((obj, method)) = tok.rsplit_once('.')
                && !obj.is_empty()
                && (!obj.chars().next().is_some_and(char::is_uppercase) || obj.len() == 1)
                && is_known_math_head(method)
            {
                // Rewrite dot-projection `A.det` / `p.eval` -> `det $0` / `eval $0` to align with `.olean` prefix apps!
                let next_id = var_map.len();
                let slot = *var_map.entry(obj.to_string()).or_insert(next_id);
                let _ = write!(out, "{} ${slot}", short_canon_const(method));
            } else {
                let next_id = var_map.len();
                let slot = *var_map.entry(tok.to_string()).or_insert(next_id);
                let _ = write!(out, "${slot}");
            }
        } else {
            out.push(ch);
            i += ch.len_utf8();
        }
    }
    out.split_whitespace().collect::<Vec<_>>().join(" ")
}

fn is_known_math_head(tok: &str) -> bool {
    if let Some((head, _)) = tok.split_once('.') {
        // Multi-character capitalized prefixes (`Matrix.det`, `Polynomial.eval`, `Finset.sum`)
        // are module-qualified constants; single-letter uppercase prefixes (`A.det`, `P.eval`, `S.card`)
        // are variable dot-projections handled in the caller.
        if head.len() >= 2 && head.chars().next().is_some_and(char::is_uppercase) {
            return true;
        }
        return false;
    }
    let leaf = tok.rsplit('.').next().unwrap_or(tok);
    matches!(
        leaf,
        "sin"
            | "cos"
            | "tan"
            | "exp"
            | "log"
            | "pi"
            | "det"
            | "charpoly"
            | "transpose"
            | "eval"
            | "coeff"
            | "derivative"
            | "iteratedDeriv"
            | "fderiv"
            | "deriv"
            | "natDegree"
            | "sum"
            | "prod"
            | "card"
            | "encard"
            | "factorial"
            | "totient"
            | "gcd"
            | "Prime"
            | "Odd"
            | "Even"
            | "Irrational"
            | "Injective"
            | "Surjective"
            | "Continuous"
            | "ContinuousOn"
            | "ContDiff"
            | "Differentiable"
            | "DifferentiableOn"
            | "Integrable"
            | "Tendsto"
            | "norm"
            | "abs"
            | "iterate"
            | "intervalIntegral"
            | "integral"
            | "tsum"
            | "range"
    ) || (leaf.len() >= 4 && leaf.chars().next().is_some_and(char::is_uppercase))
}

#[cfg(test)]
mod tests {
    use super::*;
    use mean_core::{Environment, NameId};

    #[test]
    fn canonicalizes_eq_with_symmetric_view_and_matches_goal_text() {
        let mut env = Environment::new();
        let nat = env.names.intern_dotted("Nat");
        let hadd = env.names.intern_dotted("HAdd.hAdd");
        let eq = env.names.intern_dotted("Eq");
        let nat_t = env.terms.mk_const(nat, vec![]);
        let b0 = env.terms.mk_bvar(0);
        let b1 = env.terms.mk_bvar(1);
        let add_c = env.terms.mk_const(hadd, vec![]);
        // Build `HAdd.hAdd Nat Nat Nat _ b1 b0` and `b0 + b1`.
        let mut lhs = add_c;
        for a in [nat_t, nat_t, nat_t, nat_t, b1, b0] {
            lhs = env.terms.mk_app(lhs, a);
        }
        let mut rhs = add_c;
        for a in [nat_t, nat_t, nat_t, nat_t, b0, b1] {
            rhs = env.terms.mk_app(rhs, a);
        }
        let eq_c = env.terms.mk_const(eq, vec![]);
        let eq1 = env.terms.mk_app(eq_c, nat_t);
        let eq2 = env.terms.mk_app(eq1, lhs);
        let concl = env.terms.mk_app(eq2, rhs);
        let t1 = env
            .terms
            .mk_forall(NameId::ANON, BinderInfo::Default, nat_t, concl);
        let ty = env
            .terms
            .mk_forall(NameId::ANON, BinderInfo::Default, nat_t, t1);

        let views = extract_canonical_views(&env.terms, &env.names, ty);
        assert!(views.contains("p:$0 + $1 = $1 + $0"), "got views: {views}");

        let goal_views = canonicalize_goal_text("∀ u' v' : ℕ, ↑u' + ↑v' = ↑v' + ↑u'");
        assert!(
            goal_views.iter().any(|g| g == "$0 + $1 = $1 + $0"),
            "goal views should match: {goal_views:?}"
        );
    }

    #[test]
    fn canonicalizes_dot_projection_goals() {
        let goal_views = canonicalize_goal_text("A.det = B.det");
        assert!(goal_views.iter().any(|v| v == "det $0 = det $1"));
    }
}
