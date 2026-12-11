# EinsteinBench (v2.0.0)

A three-track, machine-checkable Lean 4 benchmark exported directly from the thirty-three formalized historical
physics works (1905–1975) in [`scottdhughes/einstein-lean`](https://github.com/scottdhughes/einstein-lean).

Unlike standard competition-math benchmarks where every problem statement is guaranteed true, **EinsteinBench**
captures theorem synthesis, formal-referee classification, and blinded primary-source auditing:

1. **Track 1 — Physics Theorem Proving (`einstein_proving_v2.0.0.jsonl`, 705 targets):**
   Prove the displayed equations and prose claims across quantum physics, Brownian motion, special relativity,
   coordinate Riemannian geometry, general relativity, Schwarzschild/Eddington–Finkelstein/Kruskal–Szekeres horizons,
   Einstein–Rosen wormhole bridges & spatial slice embeddings, ADM `3+1` Hamiltonian decomposition & Gauss–Codazzi
   constraints, Weyl conformal curvature & Penrose conformal infinity `ℐ⁺`, Birkhoff's uniqueness theorem,
   Reissner–Nordström charged black holes, Kerr & Kerr–Newman rotating black holes, Oppenheimer–Snyder gravitational
   collapse, Tolman–Oppenheimer–Volkoff relativistic stars & Buchdahl's quantitative compactness margin,
   Raychaudhuri–Penrose focusing & closed trapped surfaces, Bardeen–Carter–Hawking black-hole mechanics,
   Hawking (1975) Bogoliubov radiation/evaporation, EPR–Bell–CHSH–Tsirelson foundations (including general ordered
   `★`-algebras via `Mathlib.Algebra.Star.CHSH`), linearized gravity, variational principles, and static,
   Friedmann–Lemaître, & unified Robertson–Walker–Etherington FLRW cosmology in Lean 4 + Mathlib (`v4.35.0`).
2. **Track 2 — Formal Referee (`einstein_referee_v2.0.0.jsonl`, 147 findings):**
   Given a printed historical claim or equation from the first printings, classify whether it is
   false as printed (`false_as_printed`), syntactically ill-formed (`ill_formed`), missing a premise or convention
   (`needs_premise_or_convention`), or a notation/wording slip (`notation_or_wording`), and distinguish printed
   errata (`erratum`) from argument deviations (`deviation`).
3. **Track 3 — Blind Primary-Source Referee (`einstein_blind_referee_v2.0.0.jsonl`, 88 passages):**
   Removes the 100%-defect base-rate leak and paper/year confounding by pairing **44 faithful primary-source controls**
   (`correct_as_printed`) with **44 genuine defect/nuance passages** (**11** each across `false_as_printed`,
   `ill_formed`, `needs_premise_or_convention`, and `notation_or_wording`) with **exact 50/50 per-paper parity across
   the same 13 primary-source works (1905–1922)**. All passages are neutral English scholarly reconstructions anchored to
   first-printing page/equation citations and verified Lean declarations, written in uniform declarative style with
   opaque deterministic hash IDs (`blind-<8hex>`) and checked automatically by `scripts/export_benchmark.py --check`.

---

## Strict Proof Isolation & Transitive Context (`--context-mode`)

Across the entire library, **zero** `Defs*.lean` or `Statements*.lean` files import any `Proofs*.lean` module
or `Traegheit1905.lean`. Consequently:

* All **696 `Prop` statements** (`proof_isolated: true`) can be evaluated by importing **only** `statement_module`
  (e.g., `EinsteinFormal.Schwarzschild1916.Statements61c`, `EinsteinFormal.Kosmologie1917.Statements59e`,
  `EinsteinFormal.ADM1959.Statements77`, or `EinsteinFormal.WeylPenrose1963.Statements78`), which exposes the required
  definitions and exact target `Prop` with zero access to any proving theorem in `Proofs*.lean`.
* The **9 indexed theorems** of `EinsteinFormal/Traegheit1905.lean` (`proof_isolated: false`, where definitions and
  proofs share one file) are graded by reconstructing the two helper definitions (`lorentzFactor`, `lstar`) inline
  with `import Mathlib` only.
* In `scripts/eval_llm.py`, `--context-mode {direct,transitive}` (default **`transitive`**, budget
  `--defs-max-chars 24000`) resolves all upstream `Defs*` and `Core.*` imports in cost-weighted dependency order—prioritizing
  paper-local `Defs*` modules before deeper `Core.*` internals and compacting `Core.*` theorem proof bodies when
  needed—while enforcing strict non-leakage so zero `Proofs*` files can ever enter the prompt.

---

## Dataset Summary (`manifest.json` & `schema.json`)

All JSONL records, `manifest.json`, baseline reports, and LLM evaluation reports conform to the Draft 2020-12 JSON Schema
in [`schema.json`](schema.json) (enforced automatically across all 940+ track records + manifest/baseline JSONs by
`python3 scripts/export_benchmark.py --check`).

### Track 1: Physics Proving (`einstein_proving_v2.0.0.jsonl`)

| Bucket (amortized proof LOC) | Count | Description |
|---|---:|---|
| `short` (≤ 40 lines) | 91 | Direct algebraic / coordinate verifications |
| `medium` (41–100 lines) | 369 | Multi-step calculus, Lorentz/tensor identities, expansions, 1905 quantum & statistical physics, FLRW domain (`EqFLRWLorentzianDomain`), & Oppenheimer–Snyder |
| `long` (101–250 lines) | 194 | Full tensor calculus, conservation laws, retarded/quadrupole bounds, Schwarzschild vacuum pullback (`EqGeometricVacuumTransport`), EPR–CHSH (`EqGeneralStarAlgebraTsirelson`), Einstein–Rosen throat degeneracy & slice embedding (`EqEinsteinRosenThroatDegeneracyAndSliceEmbedding`), Buchdahl margin (`EqBuchdahlQuantitativeMargin`), Raychaudhuri–Penrose & Hawking (1974–1975) |
| `very_long` (> 250 lines) | 51 | Deep constructions (`EqStars143`, `EqStarsScaleRegimes`, `EqFlatSufficient`, `EqHamiltonIntegralGstar`, `EqKruskalSzekeres`, `EqBirkhoffTheorem`, `EqReissnerNordstrom`, `EqKerrVacuum`, `EqKerrNewmanEinsteinMaxwell`, `EqRWEinsteinEquations`, `EqBuchdahlCompactnessBound`, `EqADMSchwarzschildAndFLRWFoliations`, `EqPenroseConformalCompactification`) |
| **Total** | **705** | **696 strictly isolated `Prop` statements + 9 *E = mc²* theorems** |

*(Amortized proof LOC divides each `Proofs*.lean` file's total line count across the statements proved in that file—taking the maximum with the wrapper theorem's own line count—so helper-lemma-heavy proofs are not misclassified as short.)*

### Track 2: Formal Referee (`einstein_referee_v2.0.0.jsonl`)

| Gold Verdict | Count | Included Kinds |
|---|---:|---|
| `false_as_printed` | 54 | `wrong value` (41), `false as stated` (13) |
| `ill_formed` | 18 | `ill-formed` (18) |
| `needs_premise_or_convention` | 29 | `premise stated elsewhere` (12), `convention unstated` (8), `premise absent` (5), `derivation omitted` (4) |
| `notation_or_wording` | 46 | `notation` (30), `wording` (12), `notation, no change of value` (4) |
| **Total** | **147** | **102 errata + 45 deviations (40 with explicit Lean refutation witnesses; 140 stated in Lean)** |

### Track 3: Blind Primary-Source Referee (`einstein_blind_referee_v2.0.0.jsonl`)

| Gold Verdict | Count | Category & Source Balance |
|---|---:|---|
| `correct_as_printed` | 44 | `control` (44 faithful passages matched 1-to-1 per paper across the 13 works, 1905–1922) |
| `false_as_printed` | 11 | Balanced defect slice (`erratum`) |
| `ill_formed` | 11 | Balanced defect slice (`erratum`) |
| `needs_premise_or_convention` | 11 | Balanced defect slice (`deviation`) |
| `notation_or_wording` | 11 | Balanced defect slice (`erratum` / `deviation`) |
| **Total** | **88** | **50% faithful controls + 50% genuine defects/nuances** (graded with `control_fpr`, `control_specificity`, `defect_f1`, `verdict_accuracy`, `macro_f1`, plus `valid_answered` / `invalid_or_abstained` verdict-enum coverage counts) |

---

## Submission Formats & Grading

### Regenerating or Checking Exports

```sh
python3 scripts/export_benchmark.py          # regenerate all 3 JSONLs and manifest.json
python3 scripts/export_benchmark.py --check  # verify committed files match Lean sources & schema.json
```

### Grading Track 1 (Physics Proving)

Supply a JSONL where each line contains `id`, `proof` (Lean proof term or `by ...` tactic block), and an optional
`preamble` (local helper lemmas only—`Proofs*` imports, `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`,
`implemented_by`, and `extern` are rejected statically and by kernel `Lean.collectAxioms`):

```json
{"id": "Einstein1915.Nov4.Eq6", "preamble": "", "proof": "by ..."}
```

Run the local Lean 4 verifier (after `lake exe cache get && lake build`; executes `lake env lean` in the repo working directory—intended for CI/developer verification, not hostile-code sandboxing):

```sh
python3 scripts/grade_benchmark.py --track proving --submissions preds.jsonl --timeout 120 --out report.json
```

### Grading Track 2 (Formal Referee) & Track 3 (Blind Referee)

Supply a JSONL with predicted `verdict` and `category` (unique `id` per row; both `answered` and `valid_answered` / `invalid_or_abstained` counts are reported):

```json
{"id": "naeherung-1916:E:S4", "category": "erratum", "verdict": "false_as_printed"}
{"id": "blind-024e215f", "category": "control", "verdict": "correct_as_printed"}
```

Run the scorer:

```sh
python3 scripts/grade_benchmark.py --track referee --submissions referee_preds.jsonl --out referee_report.json
python3 scripts/grade_benchmark.py --track blind_referee --submissions blind_preds.jsonl --out blind_report.json
```

### Fast Self-Test (No Lean Required)

```sh
python3 scripts/grade_benchmark.py --self-test
python3 scripts/eval_llm.py --self-test
```

### Multi-Provider LLM & Agent Evaluation (`scripts/eval_llm.py`)

`scripts/eval_llm.py` (Python 3 standard library only, zero external packages) evaluates OpenAI, Anthropic, Gemini,
or any OpenAI-compatible local/hosted endpoint (`--base-url`) across all three tracks with strict proof isolation,
transitive `Defs*`/`Core.*` context loading (`--context-mode transitive`), non-leaking Track 2/3 prompts, `pass@k`
sampling, optional Lean compiler-feedback repair rounds (`--repair-rounds`), and resumable JSONL checkpointing:

```sh
# Track 3 (Blind Primary-Source Referee, 88 items: 44 controls + 44 defects)
python3 scripts/eval_llm.py --track blind_referee --provider openai --model gpt-4.1 --out results/blind_gpt41.jsonl

# Track 2 (Formal Referee, all 147 items)
python3 scripts/eval_llm.py --track referee --provider gemini --model gemini-2.5-pro --out results/referee_gemini.jsonl

# Track 1 (Physics Proving, 64-target stratified slice, pass@4 with 2 Lean repair rounds & transitive Defs* context)
python3 scripts/eval_llm.py --track proving --context-mode transitive --provider openai --model o3 \
  --slice stratified --per-bucket 16 --samples 4 --repair-rounds 2 --out results/proving_o3.jsonl
```

---

## License

Apache License 2.0 (same as the repository). Original printed Einstein papers are not included; docstrings contain
brief scholarly quotations and mathematical specifications only.
