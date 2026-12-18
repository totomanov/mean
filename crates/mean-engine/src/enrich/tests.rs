use super::classify::{classify_errors, extract_missing_symbols};
use super::xray::{
    extract_failed_to_synthesize_targets, extract_type_mismatch_pairs,
    extract_unsolved_goal_symbols,
};
use super::*;
use crate::search::save_search_index;
use mean_core::{BinderInfo, ConstantInfo, Environment, NameId};
use std::path::PathBuf;

fn unique_tmp_project(label: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!("mean-enrich-{label}-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    std::fs::write(dir.join("lakefile.toml"), "name = \"enrich_demo\"\n").unwrap();
    // Give each test project a distinct manifest so its mmap index cache key is isolated.
    std::fs::write(
        dir.join("lake-manifest.json"),
        format!("{{\"test\":\"{label}-{}\"}}", std::process::id()),
    )
    .unwrap();
    dir
}

#[test]
fn classifies_all_error_kinds_and_skips_hints_on_zero_exit() {
    let root = unique_tmp_project("classify");
    let stderr = "\
Main.lean:2:0: error: Unknown identifier `Foo.bar`
Main.lean:3:0: error: Invalid field `baz`: The environment does not contain `Type.baz`
Main.lean:4:0: error: Application type mismatch
Main.lean:5:0: error: unsolved goals
Main.lean:6:0: error: tactic 'simp' failed
Main.lean:7:0: error: expected token
Main.lean:8:0: error: unknown constant 'Other'
";
    let res = enrich_lean_output(&root, None, "", stderr, 0);
    assert_eq!(res.hint_block, "");
    assert_eq!(res.hints_count, 0);
    assert!(!res.index_cache_missing);
    assert_eq!(
        res.error_kinds,
        vec![
            "unknown_ident",
            "invalid_field",
            "type_mismatch",
            "unsolved_goals",
            "tactic_failed",
            "syntax",
        ]
    );
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn extracts_missing_symbols_with_field_expansion_and_cap() {
    let stderr = "\
A.lean:1:0: error: Invalid field `baz`: The environment does not contain `Type.baz`
A.lean:2:0: error: unknown identifier 'Real.geom_mean_le_arith'
A.lean:3:0: error: Unknown namespace `Ignored.Fourth`
";
    let syms = extract_missing_symbols("", stderr);
    assert_eq!(syms, vec!["Type.baz", "baz", "Real.geom_mean_le_arith"]);

    let stderr2 = "\
A.lean:1:0: error: Unknown constant `Nat.foo_bar`
A.lean:2:0: error: Unknown namespace `MyNs`
A.lean:3:0: error: unknown constant 'Nat.foo_bar'
";
    let syms2 = extract_missing_symbols("", stderr2);
    assert_eq!(syms2, vec!["Nat.foo_bar", "MyNs"]);
}

#[test]
fn missing_index_cache_sets_flag_without_blocking() {
    let root = unique_tmp_project("missing_cache");
    let cache_path = search_index_cache_path(&root);
    let _ = std::fs::remove_file(&cache_path);

    let stderr = "Main.lean:1:0: error: Unknown identifier `Real.geom_mean_le_arith`\n";
    let res = enrich_lean_output(&root, None, "", stderr, 1);
    assert!(res.index_cache_missing);
    assert_eq!(res.hint_block, "");
    assert_eq!(res.hints_count, 0);
    assert!(!cache_path.exists(), "must never build index synchronously");
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn mmap_index_enrichment_uses_raw_and_comma_fallback() {
    let root = unique_tmp_project("mmap_hits");
    let cache_path = search_index_cache_path(&root);

    let mut env = Environment::new();
    let nat = env.names.intern_dotted("Nat");
    let nat_t = env.terms.mk_const(nat, vec![]);
    let ty = env
        .terms
        .mk_forall(NameId::ANON, BinderInfo::Default, nat_t, nat_t);
    for decl in [
        "Real.geom_mean_le_arith_mean",
        "Finset.geom_mean_le_arith_mean_weighted",
        "Real.arith_mean_ge_geom_mean",
    ] {
        let id = env.names.intern_dotted(decl);
        env.constants.insert(
            id,
            ConstantInfo::Theorem {
                name: id,
                level_params: vec![],
                ty,
                val: None,
            },
        );
    }
    save_search_index(&env, &cache_path).unwrap();

    let stderr = "Main.lean:5:2: error: Unknown identifier `Real.geom_mean_le_arith`\n";
    let res = enrich_lean_output(&root, None, "", stderr, 1);
    assert!(!res.index_cache_missing);
    assert!(
        res.hints_count >= 2,
        "expected comma fallback hits: {res:?}"
    );
    assert!(
        res.hint_block
            .contains("[mean hint] Similar declarations for `Real.geom_mean_le_arith`:"),
        "missing header: {}",
        res.hint_block
    );
    assert!(res.hint_block.contains("Real.geom_mean_le_arith_mean :"));
    assert!(
        res.hint_block
            .contains("Finset.geom_mean_le_arith_mean_weighted :"),
        "expected comma fallback hit in:\n{}",
        res.hint_block
    );
    assert!(res.hint_block.lines().count() <= MAX_HINT_LINES);

    let _ = std::fs::remove_file(&cache_path);
    let _ = std::fs::remove_dir_all(&root);
}

fn mk_const(env: &mut Environment, dotted: &str) -> mean_core::TermId {
    let id = env.names.intern_dotted(dotted);
    env.terms.mk_const(id, vec![])
}

fn mk_app(
    env: &mut Environment,
    f: mean_core::TermId,
    args: &[mean_core::TermId],
) -> mean_core::TermId {
    args.iter().fold(f, |acc, &arg| env.terms.mk_app(acc, arg))
}

fn add_theorem(env: &mut Environment, dotted: &str, ty: mean_core::TermId) {
    let id = env.names.intern_dotted(dotted);
    env.constants.insert(
        id,
        ConstantInfo::Theorem {
            name: id,
            level_params: vec![],
            ty,
            val: None,
        },
    );
}

#[test]
fn type_mismatch_extraction_and_bridge_lookup() {
    // Test parsing across standard, Application, lowercase, and shared-wrapper mismatches.
    let sample = "\
Main.lean:10:4: error: Type mismatch
  h
has type
  Set.encard s = n
but is expected to have type
  Set.ncard s = n
Main.lean:20:4: error: Application type mismatch: The argument
  x
has type
  Filter.Tendsto f l (nhds (0 : ENNReal))
of sort `Prop`
but is expected to have type
  Filter.Tendsto f l (nhds (0 : NNReal))
of sort `Prop`
in the application
  foo x
Main.lean:30:4: error: type mismatch
  n
has type
  ℕ : Type
but is expected to have type
  ℝ : Type
";
    let pairs = extract_type_mismatch_pairs("", sample);
    assert_eq!(
        pairs,
        vec![
            ("Set.encard".to_string(), "Set.ncard".to_string()),
            ("ENNReal".to_string(), "NNReal".to_string()),
            ("ℕ".to_string(), "ℝ".to_string()),
        ]
    );

    let root = unique_tmp_project("bridge_lookup");
    let cache_path = search_index_cache_path(&root);

    let mut env = Environment::new();
    let encard = mk_const(&mut env, "Set.encard");
    let ncard = mk_const(&mut env, "Set.ncard");
    let bridge_ty = env
        .terms
        .mk_forall(NameId::ANON, BinderInfo::Default, encard, ncard);
    for decl in [
        "Set.encard_eq_coe_toFinset_card",
        "Set.toNat_encard_eq_ncard",
        "Set.ncard_eq_toNat_encard",
        "Set.encard_ne_top_iff_ncard",
    ] {
        add_theorem(&mut env, decl, bridge_ty);
    }
    save_search_index(&env, &cache_path).unwrap();

    let stderr = "\
Main.lean:10:4: error: Type mismatch
  h
has type
  Set.encard s = n
but is expected to have type
  Set.ncard s = n
";
    let res = enrich_lean_output(&root, None, "", stderr, 1);
    assert!(!res.index_cache_missing);
    assert_eq!(res.error_kinds, vec!["type_mismatch"]);
    assert_eq!(
        res.hints_count, 4,
        "xray + bridge section should emit 1 xray + at most 3 lemmas: {}",
        res.hint_block
    );
    assert!(
        res.hint_block
            .contains("[mean xray] Minimal type diff: got `Set.encard` vs expected `Set.ncard`"),
        "missing xray line:\n{}",
        res.hint_block
    );
    assert!(
        res.hint_block
            .contains("[mean hint] Bridge lemmas (`Set.encard` ↔ `Set.ncard`):"),
        "missing bridge header:\n{}",
        res.hint_block
    );
    assert!(res.hint_block.lines().count() <= MAX_HINT_LINES);

    let _ = std::fs::remove_file(&cache_path);
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn failed_to_synthesize_extraction_and_lookup() {
    let sample = "\
Main.lean:8:2: error: failed to synthesize
  ContinuousOn (fun x => Real.sin x) (Set.Ioo a b)

Main.lean:14:2: error: failed to synthesize instance
  Fintype (Set.Ioo a b)
";
    let targets = extract_failed_to_synthesize_targets("", sample);
    assert_eq!(
        targets,
        vec![
            ("ContinuousOn".to_string(), Some("Real.sin".to_string())),
            ("Fintype".to_string(), Some("Set.Ioo".to_string())),
        ]
    );

    let root = unique_tmp_project("synth_lookup");
    let cache_path = search_index_cache_path(&root);

    let mut env = Environment::new();
    let cont_on = mk_const(&mut env, "ContinuousOn");
    let rsin = mk_const(&mut env, "Real.sin");
    let ty = mk_app(&mut env, cont_on, &[rsin]);
    add_theorem(&mut env, "Real.continuousOn_sin", ty);
    add_theorem(&mut env, "Real.continuous_sin_comp", ty);
    save_search_index(&env, &cache_path).unwrap();

    let stderr = "\
Main.lean:8:2: error: failed to synthesize
  ContinuousOn (fun x => Real.sin x) (Set.Ioo a b)
";
    let res = enrich_lean_output(&root, None, "", stderr, 1);
    assert!(!res.index_cache_missing);
    assert_eq!(res.error_kinds, vec!["tactic_failed"]);
    assert_eq!(res.hints_count, 2);
    assert!(
        res.hint_block
            .contains("[mean hint] Related lemmas for `ContinuousOn, Real.sin`:"),
        "missing synth header:\n{}",
        res.hint_block
    );
    assert!(res.hint_block.contains("Real.continuousOn_sin :"));

    let _ = std::fs::remove_file(&cache_path);
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn unsolved_goals_symbol_extraction_and_candidate_lookup() {
    // Generic `≤` goal without any >= 4-char identifier must produce None (no spam).
    let generic_goal = "\
Main.lean:3:2: error: unsolved goals
x y : ℝ
⊢ x ≤ y
";
    assert_eq!(extract_unsolved_goal_symbols("", generic_goal), None);

    // Distinctive goal with `sSup` and `≤`.
    let ssup_goal = "\
Main.lean:12:2: error: unsolved goals
s : Set ℝ
b : ℝ
⊢ sSup s ≤ b
";
    assert_eq!(
        extract_unsolved_goal_symbols("", ssup_goal),
        Some(vec!["sSup".to_string(), "≤".to_string()])
    );

    // Multi-symbol goal without relation.
    let deriv_goal = "\
Main.lean:15:2: error: unsolved goals
a : ℝ
⊢ HasDerivAt (fun x => Real.sin x) (Real.cos a) a
";
    assert_eq!(
        extract_unsolved_goal_symbols("", deriv_goal),
        Some(vec![
            "HasDerivAt".to_string(),
            "Real.sin".to_string(),
            "Real.cos".to_string(),
        ])
    );

    let root = unique_tmp_project("goal_lookup");
    let cache_path = search_index_cache_path(&root);

    let mut env = Environment::new();
    let le_const = mk_const(&mut env, "LE.le");
    let real_t = mk_const(&mut env, "Real");
    let inst = mk_const(&mut env, "instLEReal");
    let ssup = mk_const(&mut env, "sSup");
    let bound = mk_const(&mut env, "b");
    let le_ty = mk_app(&mut env, le_const, &[real_t, inst, ssup, bound]);
    add_theorem(&mut env, "csSup_le", le_ty);
    add_theorem(&mut env, "Real.sSup_le", le_ty);
    save_search_index(&env, &cache_path).unwrap();

    let res = enrich_lean_output(&root, None, "", ssup_goal, 1);
    assert!(!res.index_cache_missing);
    assert_eq!(res.error_kinds, vec!["unsolved_goals"]);
    assert_eq!(res.hints_count, 2);
    assert!(
        res.hint_block
            .contains("[mean hint] Candidate lemmas for goal (`sSup, ≤`):"),
        "missing goal header:\n{}",
        res.hint_block
    );
    assert!(res.hint_block.contains("csSup_le :"));
    assert!(res.hint_block.contains("Real.sSup_le :"));

    let _ = std::fs::remove_file(&cache_path);
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn enforces_priority_dedup_and_14_line_cap() {
    let root = unique_tmp_project("cap_and_dedup");
    let cache_path = search_index_cache_path(&root);

    let mut env = Environment::new();
    let encard = mk_const(&mut env, "Set.encard");
    let ncard = mk_const(&mut env, "Set.ncard");
    let bridge_ty = env
        .terms
        .mk_forall(NameId::ANON, BinderInfo::Default, encard, ncard);
    for i in 1..=5 {
        add_theorem(&mut env, &format!("Alpha.missing_decl_{i}"), bridge_ty);
        add_theorem(&mut env, &format!("Beta.missing_other_{i}"), bridge_ty);
    }
    for i in 1..=3 {
        add_theorem(&mut env, &format!("Set.encard_eq_ncard_{i}"), bridge_ty);
    }
    // Overlapping name that would match both `unknown_ident` and `type_mismatch`
    // plus extra hits across `failed to synthesize` and `unsolved goals`.
    let cont_on = mk_const(&mut env, "ContinuousOn");
    let rsin = mk_const(&mut env, "Real.sin");
    let synth_ty = mk_app(&mut env, cont_on, &[rsin]);
    for i in 1..=5 {
        add_theorem(&mut env, &format!("Real.continuousOn_sin_{i}"), synth_ty);
    }
    let le_const = mk_const(&mut env, "LE.le");
    let real_t = mk_const(&mut env, "Real");
    let inst = mk_const(&mut env, "instLEReal");
    let ssup = mk_const(&mut env, "sSup");
    let bound = mk_const(&mut env, "b");
    let le_ty = mk_app(&mut env, le_const, &[real_t, inst, ssup, bound]);
    for i in 1..=5 {
        add_theorem(&mut env, &format!("Real.sSup_le_{i}"), le_ty);
    }
    save_search_index(&env, &cache_path).unwrap();

    let stderr = "\
Main.lean:1:0: error: Unknown identifier `Alpha.missing_decl`
Main.lean:2:0: error: Unknown identifier `Beta.missing_other`
Main.lean:3:0: error: Type mismatch
  h
has type
  Set.encard s = n
but is expected to have type
  Set.ncard s = n
Main.lean:4:0: error: failed to synthesize
  ContinuousOn (fun x => Real.sin x) (Set.Ioo a b)
Main.lean:5:0: error: unsolved goals
s : Set ℝ
b : ℝ
⊢ sSup s ≤ b
";
    let res = enrich_lean_output(&root, None, "", stderr, 1);
    let lines: Vec<&str> = res.hint_block.lines().collect();
    assert!(
        lines.len() <= MAX_HINT_LINES,
        "exceeded {MAX_HINT_LINES} lines ({}):\n{}",
        lines.len(),
        res.hint_block
    );
    assert_eq!(lines.len(), MAX_HINT_LINES);

    // Priority: Similar declarations appear first, followed by Bridge lemmas.
    let first_similar = res
        .hint_block
        .find("[mean hint] Similar declarations for `Alpha.missing_decl`:")
        .expect("missing priority-1 section");
    let bridge_pos = res
        .hint_block
        .find("[mean hint] Bridge lemmas (`Set.encard` ↔ `Set.ncard`):")
        .expect("missing priority-3 bridge section");
    assert!(first_similar < bridge_pos);

    // No duplicate declaration names across sections.
    let mut seen_decls: FxHashSet<&str> = FxHashSet::default();
    for line in &lines {
        if let Some(rest) = line.strip_prefix("  ") {
            let decl_name = rest.split(" : ").next().unwrap_or(rest).trim();
            assert!(
                seen_decls.insert(decl_name),
                "duplicate decl `{decl_name}` in:\n{}",
                res.hint_block
            );
        }
    }

    let _ = std::fs::remove_file(&cache_path);
    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn non_ident_errors_set_index_cache_missing_without_blocking() {
    let root = unique_tmp_project("missing_cache_mismatch");
    let cache_path = search_index_cache_path(&root);
    let _ = std::fs::remove_file(&cache_path);

    let stderr = "\
Main.lean:10:4: error: Type mismatch
  h
has type
  Set.encard s = n
but is expected to have type
  Set.ncard s = n
";
    let res = enrich_lean_output(&root, None, "", stderr, 1);
    assert!(res.index_cache_missing);
    assert!(res.hint_block.contains("[mean xray]"));
    assert!(!res.hint_block.contains("[mean hint] Bridge lemmas"));
    assert!(!cache_path.exists());

    let _ = std::fs::remove_dir_all(&root);
}

#[test]
fn expanded_classifier_and_first_error_extraction() {
    let cases = [
        (
            "Foo.lean:10:2: error: linarith failed to find a contradiction",
            "tactic_failed",
            "linarith failed to find a contradiction",
        ),
        (
            "Foo.lean:11:2: error: omega could not prove the goal",
            "tactic_failed",
            "omega could not prove the goal",
        ),
        (
            "Foo.lean:12:2: error: `simp` made no progress",
            "tactic_failed",
            "`simp` made no progress",
        ),
        (
            "Foo.lean:13:2: error: (deterministic) timeout at `whnf`, maximum number of heartbeats reached",
            "timeout_or_depth",
            "(deterministic) timeout at `whnf`, maximum number of heartbeats reached",
        ),
        (
            "Foo.lean:14:2: error: unknown tactic",
            "unknown_tactic",
            "unknown tactic",
        ),
    ];

    for (line, expected_kind, expected_msg) in cases {
        let kinds = classify_errors(line, "");
        assert!(
            kinds.iter().any(|k| k == expected_kind),
            "expected `{expected_kind}` for `{line}`, got {kinds:?}"
        );
        assert_eq!(extract_first_error(line, "").as_deref(), Some(expected_msg));
    }
}
