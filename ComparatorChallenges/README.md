# [Comparator](https://github.com/leanprover/comparator) challenges & multi-kernel audit

Each `<Work>.json` file in this directory configures [`leanprover/comparator`](https://github.com/leanprover/comparator)
for one of the 33 formalized works in `EinsteinFormal`, checking all theorem types in `theorem_names`
with zero definition holes (`definition_names = []`, so every `Prop` statement and helper definition referenced
by the challenge must match `solution_module = "EinsteinFormal"` definitionally) under
`permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]`.

Note: Upstream `leanprover/comparator` is deprecated on Lean `v4.37.1` in favor of `lake comparator`, and
`lakefile.toml` omits `ComparatorChallenges` by default so the tracked library has zero `sorry` tokens.
Challenge stub `.lean` files are generated on demand rather than committed. The configurations are not run by the
repository's continuous integration:

```sh
# 1. Materialize temporary challenge stub modules (adds zero changes to EinsteinFormal/)
python3 scripts/export_comparator.py --materialize-stubs

# 2. Check that the 33 stub files elaborate (this checks the stubs only; the comparison with
#    EinsteinFormal is what `comparator` does, after temporarily adding
#    `[[lean_lib]] name = "ComparatorChallenges"` to lakefile.toml)
for f in ComparatorChallenges/*.lean; do lake env lean "$f"; done

# 3. Clean up stub .lean files when finished
python3 scripts/export_comparator.py --clean-stubs
```

For the multi-kernel check without `comparator`/`landrun`, run:

```sh
python3 scripts/verify_kernels.py --leanlink-root DIR --wolfram-local FILE
```

(Gates 3–5 need `nanoda-check`, `con-leche` and a Wolfram Engine with the `LeanLink` paclet and a runner script, which
are not distributed with this repository; `--skip-external` runs Gates 1–2, which need only Lean.)

which checks the 709 corpus theorems and the 10 of the modern supplement `FLRWSingularity` across `Lean 4.37.1` (`CoreM` statement-type pairing and `scripts/Axioms.lean`),
Rust `nanoda-check` (`nanoda_bin 0.4.31`), and Rocq-extracted OCaml `con-leche --verified` (plus schema-valid
ill-typed NDJSON kernel mutants), and replays 8 theorems across 6 modules through Lean's own kernel in Wolfram
`LeanLink` (`KernelCheck`, not an independent kernel) with positive and bad-proof string-import controls, together
with the external statement bridge
(`bridges/InteropAndCHSHBridge.lean`).
