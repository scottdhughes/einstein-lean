# [Comparator](https://github.com/leanprover/comparator) challenges & multi-kernel audit

Each `<Work>.json` file in this directory configures [`leanprover/comparator`](https://github.com/leanprover/comparator)
for one of the 33 formalized works in `EinsteinFormal`, checking all theorem types in `theorem_names`
with zero definition holes (`definition_names = []`, so every `Prop` statement and helper definition referenced
by the challenge must match `solution_module = "EinsteinFormal"` definitionally) under
`permitted_axioms = ["propext", "Quot.sound", "Classical.choice"]`.

Note: Upstream `leanprover/comparator` is deprecated on Lean `v4.35.0` in favor of `lake comparator`, and
`lakefile.toml` omits `ComparatorChallenges` by default so the tracked library has zero `sorry` tokens.
Challenge stub `.lean` files are generated on demand rather than committed:

```sh
# 1. Materialize temporary challenge stub modules (adds zero changes to EinsteinFormal/)
python3 scripts/export_comparator.py --materialize-stubs

# 2. Check all 33 stub files against EinsteinFormal statements (or run external `comparator`
#    after temporarily adding `[[lean_lib]] name = "ComparatorChallenges"` to lakefile.toml)
for f in ComparatorChallenges/*.lean; do lake env lean "$f"; done

# 3. Clean up stub .lean files when finished
python3 scripts/export_comparator.py --clean-stubs
```

For full out-of-the-box multi-kernel verification without external `comparator`/`landrun`, run:

```sh
python3 scripts/verify_kernels.py
```

which checks all 709 corpus theorems across `Lean 4.35.0` (`CoreM` statement-type pairing and `scripts/Axioms.lean`),
Rust `nanoda-check` (`nanoda_bin 0.4.31`), and Rocq-extracted OCaml `con-leche --verified` (plus schema-valid
ill-typed NDJSON kernel mutants), and verifies 8 theorems across 6 modules in Wolfram `LeanLink` (`KernelCheck`)
with positive and bad-proof string-import controls together with the external statement bridge
(`bridges/InteropAndCHSHBridge.lean`).
