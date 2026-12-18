use super::*;
use crate::lean_pool::LeanDiag;
use std::fmt::Write as _;

#[test]
fn finds_and_elides_downstream_have_blocks_preserving_line_numbers() {
    let mut src = String::from("import Mathlib\n\ntheorem mono (x : ℝ) : 0 ≤ x ^ 2 := by\n");
    src.push_str("  have h1 : 0 ≤ x ^ 2 := by\n    linarith\n");
    src.push_str("  let d : ℕ := 7\n");
    for i in 0..8 {
        let _ = writeln!(src, "  have h_down_{i} : {i} = {i} := by");
        for _ in 0..5 {
            src.push_str("    have _t : True := trivial\n");
        }
        src.push_str("    rfl\n");
    }
    src.push_str("  exact h1\n");

    let edited = src.replace("    linarith\n", "    positivity\n");
    let edited_lines: Vec<&str> = edited.split_inclusive('\n').collect();

    // 1. `elide_below_line` preserves exact line count and keeps `let d` untouched.
    let (elided, elide_cutoff) =
        elide_below_line(&edited_lines, 4).expect("should elide downstream haves");
    assert_eq!(elided.lines().count(), edited.lines().count());
    assert!(elided.contains("  let d : ℕ := 7\n"));
    assert!(elided.contains("  have h_down_0 : 0 = 0 := by\n    sorry\n"));
    assert!(!elided.contains("have _t : True := trivial"));
    assert!(elide_cutoff > 5);

    // 2. `maybe_elide_downstream_proofs` uses true prefix truncation (`all_goals sorry`)
    //    dropping downstream `let` and `have` headers completely while preserving exact
    //    line numbers strictly above `cutoff`.
    let (trunc, cutoff) =
        maybe_elide_downstream_proofs(&src, &edited).expect("should prefix-truncate");
    assert!(trunc.contains("    positivity\n"));
    assert!(trunc.ends_with("  all_goals sorry\n"));
    assert!(!trunc.contains("let d : ℕ := 7"));
    assert!(!trunc.contains("have h_down_0"));
    assert_eq!(cutoff, 6);
}

#[test]
fn parallel_sharding_splits_large_monolith_cleanly() {
    let mut src = String::from("import Mathlib\n\ntheorem big (n : ℕ) : n = n := by\n");
    for i in 0..12 {
        let _ = writeln!(src, "  have h{i} : {i} = {i} := by");
        for _ in 0..15 {
            src.push_str("    have _x : True := trivial\n");
        }
        src.push_str("    rfl\n");
    }
    src.push_str("  rfl\n");

    let shards = build_parallel_shards(&src, 4).expect("expected 4 shards");
    assert_eq!(shards.len(), 4);
    let orig_lines = src.lines().count();
    for sh in &shards {
        assert_eq!(sh.text.lines().count(), orig_lines);
        assert!(!sh.owned_ranges.is_empty(), "expected owned ranges");
        assert!(!sh.elided_ranges.is_empty(), "expected elided ranges");
    }
    // Every `have` owned by exactly one shard.
    let total_owned: usize = shards.iter().map(|s| s.owned_ranges.len()).sum();
    assert_eq!(total_owned, 12);
}

#[test]
fn repair_candidates_cover_no_goals_rw_type_mismatch_and_sorry() {
    let no_goals = LeanDiag {
        severity: 1,
        line: 10,
        col: 2,
        message: "No goals to be solved".to_string(),
    };
    let cands = repair_candidates_for_line("  rfl\n", 9, Some(&no_goals), None, None, false);
    assert_eq!(cands.len(), 1);
    assert_eq!(cands[0].edit, LineEditKind::Delete);

    // Column-aware inline `; ring` pruning on `have ... := by field_simp; ring`!
    let inline_line = "  have c2 : a = b := by field_simp; ring\n";
    let inline_no_goals = LeanDiag {
        severity: 1,
        line: 82,
        col: 36,
        message: "No goals to be solved".to_string(),
    };
    let inline_cands =
        repair_candidates_for_line(inline_line, 81, Some(&inline_no_goals), None, None, false);
    assert_eq!(inline_cands.len(), 1);
    assert_eq!(
        inline_cands[0].edit,
        LineEditKind::Replace("  have c2 : a = b := by field_simp".to_string())
    );

    // Column-aware inline tactic replacement inside `· have him : i = m := by omega`!
    let inline_omega = "  · have him : i = m := by omega\n";
    let omega_err = LeanDiag {
        severity: 1,
        line: 25,
        col: 27,
        message: "omega could not prove the goal:".to_string(),
    };
    let omega_cands =
        repair_candidates_for_line(inline_omega, 24, Some(&omega_err), None, None, false);
    assert!(omega_cands.iter().any(|c| {
        c.edit == LineEditKind::Replace("  · have him : i = m := by linarith".to_string())
    }));

    // Zero-overhead gating: non-fixable `Invalid ⟨...⟩` returns empty list (0ms!).
    let bad_ctor = LeanDiag {
        severity: 1,
        line: 41,
        col: 16,
        message: "Invalid `⟨...⟩` notation: The expected type of this term could not be determined"
            .to_string(),
    };
    assert!(
        repair_candidates_for_line("  exact ⟨a, b⟩\n", 40, Some(&bad_ctor), None, None, true)
            .is_empty(),
        "expected no repair candidates for bad constructor"
    );

    let rw_err = LeanDiag {
        severity: 1,
        line: 10,
        col: 2,
        message: "Tactic `rewrite` failed: Did not find an occurrence of the pattern".to_string(),
    };
    let rw_cands = repair_candidates_for_line("  rw [h]\n", 9, Some(&rw_err), None, None, false);
    assert!(rw_cands.iter().any(|c| c.label.contains("rw [← h]")));
    assert!(rw_cands.iter().any(|c| c.label.contains("erw [h]")));

    let tm_err = LeanDiag {
        severity: 1,
        line: 10,
        col: 2,
        message: "Type mismatch".to_string(),
    };
    let tm_cands = repair_candidates_for_line("  exact h\n", 9, Some(&tm_err), None, None, false);
    assert!(tm_cands.iter().any(|c| c.label.contains("(h).symm")));
    assert!(
        tm_cands
            .iter()
            .any(|c| c.label.contains("exact_mod_cast h"))
    );

    let sorry_cands =
        repair_candidates_for_line("  sorry\n", 9, None, Some("x : ℝ\n⊢ x ^ 2 ≥ 0"), None, true);
    assert!(sorry_cands.iter().any(|c| c.label == "`field_simp; ring`"));
    assert!(sorry_cands.iter().any(|c| c.label == "`grind`"));
    assert!(sorry_cands.iter().any(|c| c.is_try_this_oracle));

    // Multi-line `:= by` block `unsolved goals` -> appends closer at end of block!
    let block_lines = [
        "import Mathlib\n",
        "theorem t (m k : ℕ) (i : Fin (m + 1)) : i + ↑(k + 1) = i + ↑k + 1 := by\n",
        "  have h : i + ↑(k + 1) = i + ↑k + 1 := by\n",
        "    simp only [Fin.ofNat_eq_cast]\n",
        "  exact h\n",
    ];
    let ug = LeanDiag {
        severity: 1,
        line: 3,
        col: 42,
        message: "unsolved goals\ni : Fin (m + 1)\n⊢ i + ↑(k + 1) = i + ↑k + 1".to_string(),
    };
    let ug_cands = repair_candidates_in_file(&block_lines, 2, 2, Some(&ug), None, None, true);
    assert!(ug_cands.iter().any(|c| {
        c.line_idx == 3 && c.edit == LineEditKind::InsertAfter("    push_cast; ring".to_string())
    }));

    // Inline `(by simp [hi])` `unsolved goals` -> appends `; omega` inside parens!
    let inline_by = ["  exact Fin.ext (by simp [hi])\n"];
    let ug_inline = LeanDiag {
        severity: 1,
        line: 1,
        col: 17,
        message: "unsolved goals\n⊢ a = b".to_string(),
    };
    let ug_in_cands =
        repair_candidates_in_file(&inline_by, 0, 0, Some(&ug_inline), None, None, false);
    assert!(ug_in_cands.iter().any(|c| {
        c.edit == LineEditKind::Replace("  exact Fin.ext (by simp [hi]; omega)".to_string())
    }));
}

#[test]
fn apply_verified_edits_enforces_statement_immutability_and_no_banned_tokens() {
    let orig = "import Mathlib\n\ntheorem t (x : ℝ) : 0 ≤ x ^ 2 := by\n  linarith\n  rfl\n";
    let ok = apply_verified_edits_safely(
        orig,
        &[
            VerifiedLineEdit {
                line_idx: 3,
                edit: LineEditKind::Replace("  nlinarith".to_string()),
                summary: "L4 -> nlinarith".to_string(),
            },
            VerifiedLineEdit {
                line_idx: 4,
                edit: LineEditKind::Delete,
                summary: "L5 pruned".to_string(),
            },
        ],
    )
    .expect("valid proof edits must succeed");
    assert_eq!(
        ok,
        "import Mathlib\n\ntheorem t (x : ℝ) : 0 ≤ x ^ 2 := by\n  nlinarith\n"
    );

    // Rejects editing theorem statement line (index 2).
    assert!(
        apply_verified_edits_safely(
            orig,
            &[VerifiedLineEdit {
                line_idx: 2,
                edit: LineEditKind::Replace("theorem t : True := by".to_string()),
                summary: "bad".to_string(),
            }]
        )
        .is_none()
    );

    // Rejects introducing `sorry` or `native_decide`.
    assert!(
        apply_verified_edits_safely(
            orig,
            &[VerifiedLineEdit {
                line_idx: 3,
                edit: LineEditKind::Replace("  sorry".to_string()),
                summary: "bad".to_string(),
            }]
        )
        .is_none()
    );
}

#[test]
fn extracts_try_this_from_exact_question_info_diag() {
    let diags = vec![LeanDiag {
        severity: 3,
        line: 12,
        col: 2,
        message: "Try this:\n  [apply] exact sq_nonneg x".to_string(),
    }];
    assert_eq!(
        extract_try_this_tactic(&diags, 12).as_deref(),
        Some("exact sq_nonneg x")
    );
}

#[test]
fn domain_agnostic_meta_automation_routes_strictly_by_goal_conclusion() {
    // BitVec goal (even with unrelated `ℝ` in context!) routes to `bv_decide` first!
    let bv_goal = "x : ℝ\na b : BitVec 64\n⊢ a &&& b = b &&& a";
    let bv_cands = repair_candidates_for_line("  sorry\n", 4, None, Some(bv_goal), None, true);
    assert_eq!(bv_cands[0].label, "`bv_decide`");
    assert!(bv_cands.iter().any(|c| c.label == "`grind`"));
    assert!(bv_cands.iter().any(|c| c.label == "`apply?`"));

    // Continuity/measurability goal routes to `fun_prop`, `continuity`, `measurability`!
    let cont_goal = "f : ℝ → ℝ\n⊢ Continuous (fun x => f x + 1)";
    let cont_cands = repair_candidates_for_line("  sorry\n", 4, None, Some(cont_goal), None, false);
    assert_eq!(cont_cands[0].label, "`fun_prop`");
    assert!(cont_cands.iter().any(|c| c.label == "`continuity`"));
    assert!(cont_cands.iter().any(|c| c.label == "`measurability`"));

    // Natural-number goal with unrelated `x : ℝ` hypothesis stays `General` (gets `omega`)!
    let nat_with_real_hyp = "x : ℝ\na b : ℕ\n⊢ a + b = b + a";
    let nat_cands =
        repair_candidates_for_line("  sorry\n", 4, None, Some(nat_with_real_hyp), None, false);
    assert_eq!(nat_cands[0].label, "`omega`");
}

#[test]
fn block_cache_keys_survive_sibling_body_edit_but_invalidate_on_type_edit() {
    let mut src = String::from("import Mathlib\n\ntheorem big (n : ℕ) : n = n := by\n");
    for i in 0..8 {
        let _ = writeln!(src, "  have h{i} : {i} = {i} := by");
        for _ in 0..22 {
            src.push_str("    have _x : True := trivial\n");
        }
        src.push_str("    rfl\n");
    }
    src.push_str("  rfl\n");

    let units1 = extract_shardable_units(&src).unwrap();
    let keys1 = compute_block_cache_keys(&src, 11, 0, &units1);

    // Edit body of `h1` ONLY (leaving `h0` and `h2..h7` untouched):
    let h1_marker = "  have h1 : 1 = 1 := by\n    have _x : True := trivial\n";
    let body_edited = src.replacen(
        h1_marker,
        "  have h1 : 1 = 1 := by\n    have _y : True := trivial\n",
        1,
    );
    let units2 = extract_shardable_units(&body_edited).unwrap();
    let keys2 = compute_block_cache_keys(&body_edited, 11, 0, &units2);
    assert_eq!(keys1[0], keys2[0]);
    assert_ne!(keys1[1], keys2[1]);
    for i in 2..8 {
        assert_eq!(keys1[i], keys2[i], "sibling block {i} should stay cached");
    }

    // Edit TYPE of `h1`: `h0` stays cached, `h1..h7` MUST all invalidate!
    let type_edited = src.replace("have h1 : 1 = 1", "have h1 : 1 + 0 = 1");
    let units3 = extract_shardable_units(&type_edited).unwrap();
    let keys3 = compute_block_cache_keys(&type_edited, 11, 0, &units3);
    assert_eq!(keys1[0], keys3[0]);
    for i in 1..8 {
        assert_ne!(keys1[i], keys3[i], "downstream block {i} must invalidate");
    }

    // Building shards with 7 of 8 blocks cached emits 1 fast shard checking only block 1!
    let mask = vec![true, false, true, true, true, true, true, true];
    let shards = build_shards_with_verified_mask(&body_edited, &units2, &mask, 4).unwrap();
    assert_eq!(shards.len(), 1);
    assert_eq!(shards[0].owned_ranges.len(), 1);
    assert_eq!(shards[0].elided_ranges.len(), 7);
}

#[test]
fn col0_multiline_theorem_header_allows_safe_autofix_and_have_spans() {
    let src = "\
import Mathlib

theorem putnam_style
(n : ℕ)
(hn : n > 0)
: n + 0 = n := by
  have h1 : n + 0 = n := by
    omega
  exact h1
  rfl
";
    let lines: Vec<&str> = src.split_inclusive('\n').collect();
    let top = find_top_level_proof_spans(&lines);
    assert_eq!(top.len(), 1);
    assert_eq!(top[0].header_line, 2);
    assert_eq!(top[0].body_start, 6);
    assert_eq!(top[0].body_end, 10);

    let haves = find_have_proof_spans(&lines);
    assert_eq!(haves.len(), 1);
    assert_eq!(haves[0].header_line, 6);

    let patched = apply_verified_edits_safely(
        src,
        &[VerifiedLineEdit {
            line_idx: 9,
            edit: LineEditKind::Delete,
            summary: "prune redundant tactic".to_string(),
        }],
    )
    .expect("autofix inside col-0 multiline theorem must pass safety check");
    assert!(!patched.contains("rfl"));
    assert!(patched.contains(": n + 0 = n := by"));
}
