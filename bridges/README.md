# External Statement & Convention Bridges (`bridges/`)

Files in `bridges/` sit outside `EinsteinFormal/` and import **zero** `EinsteinFormal/*/Proofs*.lean` modules.

In [`InteropAndCHSHBridge.lean`](InteropAndCHSHBridge.lean), Bridges 1–3 take only proof-isolated `Prop`
statements from `EinsteinFormal/*/Statements*.lean` as hypotheses and prove conclusions containing **zero**
`EinsteinFormal` identifiers (using only standard Mathlib and real-number definitions); Bridge 4 uses
`EinsteinFormal.Core.Interop` directly (still zero `Proofs*` imports) to transport `G_{μν} = 0` across signature
and time-first index conventions:

- `bridge_mathlib_tsirelson_and_classical_chsh`: derives Mathlib's two-sided operator Tsirelson
  bound (`Mathlib.Algebra.Star.CHSH.IsCHSHTuple`) and commutative classical Bell–CHSH bound `≤ 2`
  directly from `Einstein1935.EPR.EqGeneralStarAlgebraTsirelson`.
- `bridge_mathlib_inner_product_cat0_quadrilateral`: derives the inner-product four-point quadrilateral
  (Berg–Nikolaev `CAT(0)`) inequality and parallelogram equality condition in any Mathlib real
  `InnerProductSpace ℝ E` directly from `Einstein1935.EPR.EqSquareCutObstructionAndHadamardCAT0`.
- `bridge_textbook_kerr_newman_penrose_inequality`: from `Einstein1974.Hawking.EqKerrNewmanAreaSpinChargeIdentity`
  and `Einstein1974.Hawking.EqKerrNewmanPenroseMonotonicityAndEMTailShift`, obtains the pure-`ℝ` Kerr–Newman
  horizon area range `4 π √(Q⁴ + 4 J²) ≤ A_H ≤ 16 π M²` and propagates the algebraic bound
  `A_surf / (16 π) + Q² / 2 + π (Q⁴ + 4 J²) / A_surf ≤ m²` downward from any surface area `A_surf ≥ A_H` to `A_H`
  by monotonicity on `[4 π √(Q⁴ + 4 J²), ∞)` (without deriving the geometric Penrose inequality from
  Einstein–Maxwell initial data).
- `bridge_physlib_and_mtw_vacuum_equivalence`: verifies forward transport that for a symmetric, nondegenerate
  `C²` (`ContDiffAt ℝ 2`) metric `g`, `G_{μν} = 0` in Einstein's historical `(x, y, z, t)` `(−,−,−,+)` convention
  implies `G_{μν} = 0` under the time-first `(t, y, z, x)` converters `einsteinToPhysLib` (`(+,−,−,−)`) and
  `einsteinToMTW` (`(−,+,+,+)`). Its conclusion references `EinsteinFormal.Core.Interop`.

## Verification

From the repository root (after `lake build`):

```sh
lake env lean bridges/InteropAndCHSHBridge.lean
```

`python3 scripts/verify_kernels.py` also typechecks `bridges/InteropAndCHSHBridge.lean` and audits
its transitive axioms (`⊆ {propext, Classical.choice, Quot.sound}`).
