# EinsteinBench v2.19.0 — Reproducible Reference Baselines & Live LLM Evaluations

Archived in [`baselines_v2.19.0.json`](baselines_v2.19.0.json) (schema-validated via [`schema.json`](schema.json)).
For `v2.1.0` (709 Track 1 targets, after adding `EPR1935` leg `69c` and `Hawking1974` leg `71b`), all three tracks were
re-measured from scratch with
`python3 -u scripts/run_baselines.py --per-bucket 16 --timeout 35 --workers 2 --out benchmark/baselines_v2.1.0.json`,
again for `v2.1.1`, which changed docstrings only, and again for `v2.2.0` (`--out benchmark/baselines_v2.2.0.json`),
which moved to Lean and Mathlib `v4.37.1` with the same 709 targets. The pass counts and every Track 2 and Track 3 figure
are the same in all three. The Track 1 latencies were `4.21 s` / `4.50 s`, then `4.33 s` / `4.65 s`, then
`4.18 s` / `5.44 s`; `v2.2.0` also changed how the grader looks up the submitted theorem (see
[CHANGELOG](../CHANGELOG.md)), so its latencies are not comparable with the earlier ones.
For `v2.3.0` (724 Track 1 targets, 15 of them new) all three tracks were measured again in the same way. Tracks 2 and 3 have
the same records and the same figures. In Track 1 the larger buckets shift the slice: 30 of the 64 targets are the same as
before, and `Eq9Count`, the one target solved in `v2.2.0`, is no longer among them.
For `v2.4.0` (729 Track 1 targets, 5 of them new) the tracks were measured again. Tracks 2 and 3 have the same figures. In
Track 1, 45 of the 64 targets are the same as in `v2.3.0`, and again neither script solves a target.
For `v2.5.0`, which has the same records in all three tracks, they were measured again: the figures are the same except for the
Track 1 latencies.
For `v2.6.0` (730 Track 1 targets, 1 of them new) the tracks were measured again. Tracks 2 and 3 have the same figures. In
Track 1, 61 of the 64 targets are the same as in `v2.5.0`, and again neither script solves a target.
For `v2.7.0` (737 Track 1 targets, 7 of them new) the tracks were measured again. Tracks 2 and 3 have the same figures. In
Track 1, 42 of the 64 targets are the same as in `v2.6.0`, and again neither script solves a target.
For `v2.8.0` (739 Track 1 targets, 2 of them new) the tracks were measured again. Tracks 2 and 3 have the same figures. In
Track 1, 58 of the 64 targets are the same as in `v2.7.0`, and again neither script solves a target.
For `v2.9.0` (740 Track 1 targets, 1 of them new) the tracks were measured again. Tracks 2 and 3 have the same figures. In
Track 1, 62 of the 64 targets are the same as in `v2.8.0`, and again neither script solves a target.
For `v2.10.0` (741 Track 1 targets, 1 of them new) the tracks were measured again. Tracks 2 and 3 have the same figures. In
Track 1, 60 of the 64 targets are the same as in `v2.9.0`, and again neither script solves a target.
For `v2.11.0` (742 Track 1 targets, 1 of them new) the tracks were measured again. Tracks 2 and 3 have the same figures. In
Track 1, 60 of the 64 targets are the same as in `v2.10.0`, and again neither script solves a target.
For `v2.12.0` (747 Track 1 targets, 5 of them new) the tracks were measured again. Tracks 2 and 3 have the same figures. In
Track 1, 52 of the 64 targets are the same as in `v2.11.0`, and again neither script solves a target.
For `v2.13.0` (752 Track 1 targets, 5 of them new) the tracks were measured again. Tracks 2 and 3 have the same figures. In
Track 1, 46 of the 64 targets are the same as in `v2.12.0`. One of the others, `Eq907Maxwell`, is solved by
`tactic_unfold_aesop`; it was not in the slice of `v2.12.0`. It took 30 to 37 s in four runs, close to the limit, so on a slower
machine it may count as failed.
For `v2.14.0` (756 Track 1 targets, 4 of them new) the tracks were measured again. Tracks 2 and 3 have the same figures. In
Track 1, 44 of the 64 targets are the same as in `v2.13.0`, and again only `Eq907Maxwell` of these 64 is solved, by `tactic_unfold_aesop`.
For `v2.15.0` (760 Track 1 targets, 4 of them new) the tracks were measured again. Tracks 2 and 3 have the same figures. In
Track 1, 50 of the 64 targets are the same as in `v2.14.0`, and again only `Eq907Maxwell` of these 64 is solved, by `tactic_unfold_aesop`.
For `v2.16.0` (765 Track 1 targets, 5 of them new) the tracks were measured again. Tracks 2 and 3 have the same figures. In
Track 1, 44 of the 64 targets are the same as in `v2.15.0`, and again only `Eq907Maxwell` of these 64 is solved, by `tactic_unfold_aesop`.
For `v2.17.0` (774 Track 1 targets, 9 of them new) the tracks were measured again. Tracks 2 and 3 have the same figures. In
Track 1, 40 of the 64 targets are the same as in `v2.16.0`. `Eq907Maxwell` is not in the slice, and neither script solves a target.
For `v2.18.0` (775 Track 1 targets, one of them new) the tracks were measured again. Tracks 2 and 3 have the same figures. In
Track 1, 58 of the 64 targets are the same as in `v2.17.0`, and again neither script solves a target.
For `v2.19.0` (783 Track 1 targets, 8 of them new) the tracks were measured again. Tracks 2 and 3 have the same figures. In
Track 1, 43 of the 64 targets are the same as in `v2.18.0`; none of the 8 new ones is in the slice, and again neither script solves a target.
(In earlier point releases `v2.0.1` to `v2.0.8`, Track 1 numbers from `v2.0.0` had been carried over because only
docstrings, comments and titles changed; Track 2 and Track 3 records remain identical to `v2.0.2`–`v2.0.8`.)

All deterministic baselines are Python standard-library only and graded directly through
[`scripts/grade_benchmark.py`](../scripts/grade_benchmark.py). Zero-fit heuristic baselines (`majority_class`,
`lexical_rubric`, `always_correct`, `always_false_as_printed`, `defect_biased_rubric`) never inspect gold labels, while
`loocv_multinomial_nb` fits leave-one-out on the remaining $N-1$ training texts and labels only (with zero access to the
held-out item's tokens or label). On Track 1, 62 of the 64 stratified targets import only their isolated
`statement_module`, while 2 (in `v2.19.0` `Einstein1905.Traegheit.coeff_eq_zero_of_isBigO` and `Einstein1905.Traegheit.two_complexes`)
use reconstructed Mathlib theorem signatures.

## Track 1: Physics Theorem Proving (64-Target Stratified Slice, 16 per Bucket)

Evaluated through the isolated Lean 4 kernel + `Lean.collectAxioms` verifier (the defaults `--timeout 30`, `--workers 4`; measured for `v2.19.0`):

| Baseline | Strategy | Passed | Pass Rate | `short` | `medium` | `long` | `very_long` | Avg time / target |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `tactic_direct` | `by intros; first \| rfl \| norm_num \| ring \| linarith \| simp` | 0 / 64 | 0.0% | 0 / 16 | 0 / 16 | 0 / 16 | 0 / 16 | 3.44 s |
| `tactic_unfold_aesop` | Unfold target `Prop`, `intros`, `rfl \| norm_num \| ring \| linarith \| nlinarith \| simp_all \| aesop` | 0 / 64 | 0.0% | 0 / 16 | 0 / 16 | 0 / 16 | 0 / 16 | 3.10 s |

*Note on re-measuring Track 1 in `v2.1.0`:* Adding the four `long` statements (`69c` and `71b`) grew the sorted `long`
bucket from 194 to 198 targets, which shifted the deterministic 16-target stratified stride in
`select_stratified_proving_slice` by two items (`Einstein1917.Kosmologie.Eq13a` and `EqCons151` were replaced by
`Eq12` and `EqArray147`); running against the warm `v4.35.0` `.olean` cache in the build workspace also lowered
average per-target invocation latency from `7.75 s` / `6.77 s` (`v2.0.0`–`v2.0.8`) to `4.21 s` / `4.50 s` (`v2.1.0`).

*Harness calibration:* Submissions containing `sorry`, `sorryAx`, `admit`, custom axioms, `variable`/`include`
or `namespace` scope directives, metaprogramming escape hatches, or `Proofs*` imports are rejected statically prior
to Lean invocation, and `CoreM` verifies exact `ConstantInfo.type` equality + `Lean.collectAxioms`. With 30 s for each target
neither of these single-shot Mathlib tactic scripts solves any of the 64 targets of the slice. In earlier slices the second one solved
`Einstein1905.Elektrodynamik.Eq907Maxwell` (`medium`; `v2.13.0` to `v2.16.0`) and `Einstein1916.Grundlage.Eq9Count` (`short`; `v2.2.0`),
indicating wide headroom for multi-step domain unfolding, algebraic restructuring, and analytic lemma selection.

## Track 2: Formal Referee (All 147 Findings)

Evaluated strictly on the input fields (`location`, `finding`) with zero access to held-out `category`, `kind`,
`gold_verdict`, or `effect` (`loocv_multinomial_nb` trains leave-one-out on the other 146 items):

| Baseline | 4-Class Verdict Acc. | Verdict Macro-$F_1$ | Category Acc. (Err./Dev.) | Exact Both Acc. | `false_as_printed` $F_1$ | `ill_formed` $F_1$ | `needs_premise` $F_1$ | `notation/wording` $F_1$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| `majority_class` | 36.7% | 0.134 | 69.4% | 36.7% | 0.537 | 0.000 | 0.000 | 0.000 |
| `loocv_multinomial_nb` | 42.9% | 0.438 | 84.4% | 40.1% | 0.578 | 0.203 | 0.565 | 0.405 |
| `lexical_rubric` | 49.0% | 0.475 | 78.9% | 44.2% | 0.420 | 0.444 | 0.500 | 0.536 |

Surface lexical cues and leave-one-out bag-of-words Naive Bayes reach at most 49.0% 4-class verdict accuracy
(macro-$F_1 = 0.475$), leaving substantial headroom for mathematical and formal-verification agents capable of
symbolic checking and counterexample search.

## Track 3: Blind Referee (All 88 Passages: 44 Controls + 44 Balanced Defects Across 13 Works)

Evaluated on the passage reconstructions (`location`, `source_excerpt`,
`mathematical_claim`) using opaque sorted IDs (`blind-<8hex>`) and uniform declarative phrasing, with zero access to
held-out `gold_verdict`, `gold_category`, or editorial hint words (`loocv_multinomial_nb` trains leave-one-out on the
other 87 passages):

| Baseline | 5-Class Verdict Acc. | Verdict Macro-$F_1$ | Defect $F_1$ | Control FPR (`control_fpr`) | Control Spec. | Cat. Acc. |
|---|---:|---:|---:|---:|---:|---:|
| `always_correct` | **50.0%** | 0.133 | 0.000 | **0.0%** | **100.0%** | 50.0% |
| `always_false_as_printed` | 12.5% | 0.044 | 0.667 | 100.0% | 0.0% | 33.0% |
| `loocv_multinomial_nb` | 33.0% | 0.257 | **0.692** | 59.1% | 40.9% | **52.3%** |
| `defect_biased_rubric` | 44.3% | **0.259** | 0.308 | 25.0% | 75.0% | 47.7% |

When the control passages are stratified 50/50 within the 13 defect-contributing works (1905–1922),
bag-of-words Naive Bayes drops below the `50.0%` always-correct baseline (vs. `20.0%` uniform 5-class and `31.25%`
empirical-prior random guessing) with `59.1%` `control_fpr`, and zero-fit heuristic cues fall to `44.3%` accuracy
(`0.259` macro-$F_1$, `25.0%` `control_fpr`), underscoring the need for genuine mathematical checking to jointly achieve
high `defect_f1` and low `control_fpr`.

## Archived Live Frontier LLM Evaluation (`scripts/eval_llm.py`, `llm_eval_v1.8.0.json`)

These numbers were measured on the `v1.8.0` files and were not run again for later releases. The prompts have changed
since. From `v2.0.0` on, `scripts/eval_llm.py` adds the definitions of transitively imported modules to a Track 1
prompt, so with the current script 35 of the 36 Track 1 prompts of the archived run differ from the archived ones.
With the `v1.8.0` script on the `v2.0.2` and `v2.0.3` files, 29 differ (the paper title in all 29, the docstring in 23) and 7 are
identical; on the `v2.0.4` files the same 29 differ, the docstring in 24, on the `v2.0.5` files in 25, and on the files of `v2.0.6` to `v2.3.0` in 28 (none of the 36 archived targets is in `69c`, `71b` or a leg added in `v2.3.0`). Of the 147 Track 2 prompts, whose builder is unchanged in default `standard` mode, 145 are identical (see
[CHANGELOG](../CHANGELOG.md), `v2.0.1` to `v2.0.8`). These counts compare the task text; the system prompt also names the
Lean version, which is now `v4.37.1`.

Archived in [`llm_eval_v1.8.0.json`](llm_eval_v1.8.0.json) (evaluated live on 2026-12-09–2026-12-10 via the Google
Gemini API with `scripts/eval_llm.py`; `OPENAI_API_KEY` in the test environment returned HTTP 401 and
`ANTHROPIC_API_KEY` was unset). All Track 1 proofs were graded strictly through `scripts/grade_benchmark.py` (isolated
Lean 4 kernel + `Lean.collectAxioms`, zero `sorry`, zero `Proofs*` imports, zero API errors).

### Track 2: Formal Referee — All 147 Findings (Zero-Shot, `temperature = 0.0`, 0 API Errors)

| Model | Provider | 4-Class Verdict Acc. | Verdict Macro-$F_1$ | Category Acc. (Err./Dev.) | Exact Both Acc. | `false_as_printed` $F_1$ | `ill_formed` $F_1$ | `needs_premise` $F_1$ | `notation/wording` $F_1$ | Avg Latency |
|---|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `gemini-2.5-flash` | Gemini | 62.6% | 0.646 | 76.9% | 55.1% | 0.641 | 0.650 | 0.690 | 0.605 | 1.77 s |
| `gemini-3.8-flash` | Gemini | 77.6% | 0.766 | **94.6%** | **76.9%** | **0.821** | 0.651 | **0.844** | 0.747 | 4.85 s |
| `gemini-3.1-pro-preview` | Gemini | **78.2%** | **0.771** | 92.5% | 76.2% | 0.812 | **0.667** | 0.833 | **0.773** | 9.63 s |

Frontier models advance 4-class verdict accuracy from 49.0% (`lexical_rubric`, on the `v2.19.0` files) to 78.2% (`gemini-3.1-pro-preview`,
macro-$F_1 = 0.771$), with binary erratum-versus-deviation discrimination reaching 94.6% (`gemini-3.8-flash`). Even at
the Pro tier, 21.8% of historical findings remain misclassified—concentrated in distinguishing `ill_formed` index/syntax
defects ($F_1 = 0.667$) from `false_as_printed` mathematical errors ($F_1 = 0.812$).

### Track 1: Physics Theorem Proving — Head-to-Head 32-Target Stratified Slice (8 per Bucket, `pass@1` + up to 2 Lean Repair Rounds)

Both models were evaluated head-to-head on the **exact same 32 stratified targets** with `--samples 1 --repair-rounds 2 --max-tokens 8192 --lean-timeout 45` (0 API errors):

| Model | Strategy | Passed | `pass@1` | `short` | `medium` | `long` | `very_long` | Avg time / target |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `gemini-3.8-flash` | Isolated Lean 4 proof synthesis + up to 2 compiler-error repair rounds | **7 / 32** | **21.9%** | **4 / 8** (50.0%) | **1 / 8** (12.5%) | **2 / 8** (25.0%) | 0 / 8 (0.0%) | 158.1 s |
| `gemini-3.1-pro-preview` | Isolated Lean 4 proof synthesis + up to 2 compiler-error repair rounds | **6 / 32** | **18.8%** | **4 / 8** (50.0%) | 0 / 8 (0.0%) | 1 / 8 (12.5%) | **1 / 8** (12.5%) | 156.0 s |
| *Union (Flash ∪ Pro)* | *Complementary passes across the two frontier models* | *8 / 32* | *25.0%* | *4 / 8* | *1 / 8* | *2 / 8* | *1 / 8* | — |

* **Shared verified passes (5):** `Einstein1916.Grundlage.Eq8NotAll`, `Einstein1915.Nov11.EqDet1`,
  `Einstein1905.Traegheit.two_complexes`, `Einstein1911.Schwerkraft.Eq1Eq2` (`short`);
  `Einstein1905.Elektrodynamik.Eq916Maxwell` (`long`).
* **Flash-only verified passes (2):** `Einstein1905.Elektrodynamik.Eq920Deflection` (`medium`);
  `Einstein1916.Grundlage.EqFootnote811` (`long`).
* **Pro-only verified pass (1):** **`Einstein1916.Schwarzschild.EqKruskalSzekeres` (`very_long`)**—the only model
  among our archived evaluations with a kernel-verified proof of a `very_long` target.

### Track 1 Showcase: `v1.6.0` Post-1927 Targets (`Kerr1963`, `OppenheimerSnyder1939`, `EPR1935`)

Evaluated head-to-head on all 10 `v1.6.0` statements (`5 medium`, `1 long`, `4 very_long`) under identical isolated
settings (`--samples 1 --repair-rounds 2 --max-tokens 8192 --lean-timeout 45`, 0 API errors):

| Model | Passed | `pass@1` | `medium` | `long` | `very_long` | Avg time / target |
|---|---:|---:|---:|---:|---:|---:|
| `gemini-3.8-flash` | 0 / 10 | 0.0% | 0 / 5 | 0 / 1 | 0 / 4 | 132.6 s |
| `gemini-3.1-pro-preview` | 0 / 10 | 0.0% | 0 / 5 | 0 / 1 | 0 / 4 | 164.4 s |

### Track 1 Showcase: `v1.7.0` Post-1927 Targets (`Penrose1965`, `Hawking1974`, `KerrNewman1965`)

Evaluated head-to-head on all 9 `v1.7.0` statements (`6 long`, `3 very_long`) under identical isolated settings
(`--samples 1 --repair-rounds 2 --max-tokens 8192 --lean-timeout 45`, 0 API errors):

| Model | Passed | `pass@1` | `medium` | `long` | `very_long` | Avg time / target |
|---|---:|---:|---:|---:|---:|---:|
| `gemini-3.8-flash` | 0 / 9 | 0.0% | 0 / 0 | 0 / 6 | 0 / 3 | 184.9 s |
| `gemini-3.1-pro-preview` | 0 / 9 | 0.0% | 0 / 0 | 0 / 6 | 0 / 3 | 163.6 s |

### Track 1 Showcase: `v1.8.0` Post-1927 Targets (`FLRW1935`, `TOV1939`, `Hawking1975`)

Evaluated head-to-head on all 9 `v1.8.0` statements (`3 long`, `6 very_long`) under identical isolated settings
(`--samples 1 --repair-rounds 2 --max-tokens 8192 --lean-timeout 45`, 0 API errors):

| Model | Passed | `pass@1` | `medium` | `long` | `very_long` | Avg time / target |
|---|---:|---:|---:|---:|---:|---:|
| `gemini-3.8-flash` | 0 / 9 | 0.0% | 0 / 0 | 0 / 3 | 0 / 6 | 207.0 s |
| `gemini-3.1-pro-preview` | 0 / 9 | 0.0% | 0 / 0 | 0 / 3 | 0 / 6 | 179.5 s |

Across all **28 newly added post-1927 showcase targets** (`v1.6.0` + `v1.7.0` + `v1.8.0`), both `gemini-3.8-flash` and
`gemini-3.1-pro-preview` score **0 / 28 (0.0%)** with 0 API errors, demonstrating wide benchmark headroom on multi-step
relativistic and quantum proofs (while 0/28 unsolved targets do not by themselves audit pretraining corpora).

### Lean 4 Compiler Failure-Mode Taxonomy (46 Post-1927 Showcase Runs)

Classified deterministically by `scripts/eval_llm.py` across all 46 post-1927 showcase runs with saved compiler traces
(`gemini-3.8-flash` on `v1.7.0 + v1.8.0` [18 runs]; `gemini-3.1-pro-preview` on `v1.6.0 + v1.7.0 + v1.8.0` [28 runs]):

| Compiler Failure Category | Key | `gemini-3.8-flash` | `gemini-3.1-pro-preview` | Total | Share |
|---|---|---:|---:|---:|---:|
| Syntax / Truncated Output | `syntax_or_parse` | 6 / 18 | 20 / 28 | 26 / 46 | 56.5% |
| Unknown Identifier / Unimported Name | `unknown_identifier` | 4 / 18 | 4 / 28 | 8 / 46 | 17.4% |
| Hygiene Rejection (`sorry` / `admit`) | `hygiene_rejection` | 3 / 18 | 1 / 28 | 4 / 46 | 8.7% |
| Lean 4 Verifier Timeout (45s) | `timeout` | 1 / 18 | 2 / 28 | 3 / 46 | 6.5% |
| Unsolved Goal / Tactic Failure | `unsolved_or_tactic_fail` | 3 / 18 | 0 / 28 | 3 / 46 | 6.5% |
| Type / Elaboration Mismatch | `type_or_elab_mismatch` | 1 / 18 | 1 / 28 | 2 / 46 | 4.3% |

On the 9 `v1.8.0` showcase targets, repair-round progression (`R0 → R1 → R2`) shifts errors out of early identifier /
hygiene misses toward deep syntax truncation and timeouts (Pro timeouts run `3 → 1 → 2` across `R0 → R1 → R2`, with
`3 → 5 → 4` `syntax_or_parse`, while Flash runs `4 → 3 → 4` `syntax_or_parse` and `3 → 2 → 2`
`unknown_identifier`).
