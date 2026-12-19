# Benchmarks

All measurements were recorded on Lean `4.37.0` with Mathlib `v4.37.0` on 8-core / 51 GB RAM Linux (`x86_64`) VMs. The underlying run logs and harnesses are not committed in this repository. Charts are rendered by [`bench/render.py`](render.py).

<picture>
  <source media="(prefers-color-scheme: dark)" srcset="../assets/proving-dark.svg">
  <img alt="mean autonomous proving speedups vs raw Lean 4.37.0" src="../assets/proving-light.svg" width="100%">
</picture>

## Methodology

- **Autonomous proving runs:** Raw Lean and the `mean` shim used identical prompts that did not mention `mean`. We checked each solved theorem outside the shim with `MEAN_SHIM_BYPASS=1`, `#print axioms`, and an exact signature comparison against the original statement.
- **Scope limits:** Only single-file checks and `--stdin` probes reuse the warm worker pool. Lake still performs all multi-file builds (`lake build`).

## Deterministic Microbenchmarks (Mathlib `v4.37.0`)

| Workload | Raw `lake env lean` | `mean` shim | Speedup |
|---|---:|---:|---:|
| 10-file PutnamBench suite (total, 1 cold boot) | 38.58 s | 19.13 s | 2.02× |
| Warm single-file re-check (p50) | 3,759 ms | 224 ms | 16.8× |
| 6-edit Mathlib proof loop | 23.79 s | 1.35 s | 17.6× |
| Auto-heal (`No goals` / wrong closer on `ℝ`) | 4.2–4.4 s (`rc=1`) | 450–464 ms (`rc=0`, healed) | 9.3–9.5× |
| Inline `--stdin` `#check` under `import Mathlib` | 17–38 s | 228 ms | ≈75–167× |
| Mathlib symbol query (~495k symbols, mmap index) | — | 28–67 ms (~31 s one-time build) | — |

## Autonomous Proving: PutnamBench

10 PutnamBench A3–B5 theorems (`gemini-4-hydrogen`, `medium`).

| Metric | Raw Lean 4.37.0 | `mean` shim | Delta |
|---|---:|---:|---:|
| Solved (raw kernel + axioms clean) | 10 / 10 | 10 / 10 | tied |
| Total wall-clock time | 28.95 min | 20.70 min | -28.5% |
| Total compile time | 23.31 min | 10.67 min | -54.2% |
| Cold Mathlib boots | 83 | 1 | -98.8% |
| Verified in-place auto-heals | 0 | 5 | +5 |

## Autonomous Proving: Multi-File Formal Paper

`google-deepmind/formal-papers` ADMM 3-file import DAG, 6 target theorems (`deepseek-v4.1-flash`, `low`). Surgical Mathlib imports (~3.2 s cold Lean), separating lemma lookup and cross-file navigation from cold import-loading latency.

| Metric | Raw Lean 4.37.0 | `mean` shim | Delta |
|---|---:|---:|---:|
| Solved (raw kernel + axioms clean) | 6 / 6 | 6 / 6 | tied |
| Total wall-clock time | 16.72 min | 9.01 min | -46.1% (1.86×) |
| Active proof span (first → last check) | 14.48 min | 7.10 min | -51.0% (2.04×) |
| On-VM Lean compile time | 73.6 s | 71.6 s | -2.0 s |
| LLM think & multi-file search time | 15.49 min | 7.82 min | -49.5% (-7.7 min) |
| Hints injected / verified auto-heals | — | 83 / 2 | — |

## Autonomous Proving: Hard Single-File Suite

5 files / 8 milestones: Niven $\pi$ irrationality plus 4 Putnam A5–B5 problems, 20-minute cap (`deepseek-v4.1-flash`, `low`).

| Arm | Verified Milestones | Solved Set |
|---|---:|---|
| Raw Lean 4.37.0 (Control) | 1 / 8 | `putnam_2018_b5` |
| `mean` shim (run A: Niven-first ordering) | 4 / 8 | All 4/4 Niven $\pi$ milestones from scratch |
| `mean` shim (run B: Putnam-first ordering) | 3 / 8 | `putnam_2018_a5`, `putnam_2015_a6`, `putnam_2018_b5` |
