import EinsteinFormal.Core.Interop
import EinsteinFormal.EPR1935.Statements69b
import EinsteinFormal.EPR1935.Statements69c
import EinsteinFormal.Hawking1974.Statements71b

/-!
# External Statement & Convention Bridge (`bridges/InteropAndCHSHBridge.lean`)

Standalone human-auditable statement and convention bridge. Imports **zero** `Proofs*.lean` modules from
`EinsteinFormal`:
- Bridges 1–3 take proof-isolated `Statements*.lean` `Prop` declarations as explicit hypotheses and prove
  conclusions containing **zero** `EinsteinFormal` identifiers (using only Mathlib `IsCHSHTuple`,
  `InnerProductSpace ℝ E`, `Real.pi`, `Real.sqrt`, and real arithmetic).
- Bridge 4 imports `EinsteinFormal.Core.Interop` directly (still zero `Proofs*` imports) and verifies one-way
  forward transport of `G_{μν} = 0` under the time-first coordinate converters `einsteinToPhysLib` and
  `einsteinToMTW`.

Verify directly from the repository root with:
```sh
lake env lean bridges/InteropAndCHSHBridge.lean
```
-/

set_option autoImplicit false

namespace EinsteinFormal.Bridges

open Matrix Finset Filter Topology

/-- **Bridge 1 (Mathlib Ordered `★`-Algebra CHSH & Tsirelson Bound):**
Assuming `Einstein1935.EPR.EqGeneralStarAlgebraTsirelson` (without importing `Proofs69b`), any
Mathlib `IsCHSHTuple A₀ A₁ B₀ B₁` (`Mathlib.Algebra.Star.CHSH`) in any `★`-ordered `ℝ`-algebra `R`
satisfies the two-sided operator Tsirelson bound
`-(2 √2 • 1) ≤ A₀ B₀ − A₀ B₁ + A₁ B₀ + A₁ B₁ ≤ 2 √2 • 1`, and in any commutative `★`-ordered
`ℝ`-algebra every positive normalized linear functional `ω : R →ₗ[ℝ] ℝ` satisfies the classical
Bell–CHSH bound `|ω (A₀ B₀ − A₀ B₁ + A₁ B₀ + A₁ B₁)| ≤ 2`. Zero `EinsteinFormal` identifiers appear
in the conclusion. -/
theorem bridge_mathlib_tsirelson_and_classical_chsh
    (h69b : Einstein1935.EPR.EqGeneralStarAlgebraTsirelson) :
    (∀ (R : Type) [Ring R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
        [Algebra ℝ R] [IsOrderedModule ℝ R] [StarModule ℝ R]
        (A₀ A₁ B₀ B₁ : R),
      IsCHSHTuple A₀ A₁ B₀ B₁ →
      -((2 * Real.sqrt 2) • (1 : R)) ≤ A₀ * B₀ - A₀ * B₁ + A₁ * B₀ + A₁ * B₁ ∧
        A₀ * B₀ - A₀ * B₁ + A₁ * B₀ + A₁ * B₁ ≤ (2 * Real.sqrt 2) • (1 : R)) ∧
    (∀ (R : Type) [CommRing R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
        [Algebra ℝ R] [IsOrderedModule ℝ R]
        (A₀ A₁ B₀ B₁ : R),
      IsCHSHTuple A₀ A₁ B₀ B₁ →
      ∀ ω : R →ₗ[ℝ] ℝ, (∀ x : R, 0 ≤ x → 0 ≤ ω x) → ω 1 = 1 →
        |ω (A₀ * B₀ - A₀ * B₁ + A₁ * B₀ + A₁ * B₁)| ≤ 2) := by
  refine ⟨?_, ?_⟩
  · intro R _ _ _ _ _ _ _ A₀ A₁ B₀ B₁ hTuple
    exact (h69b.1 R A₀ A₁ B₀ B₁ hTuple).1
  · intro R _ _ _ _ _ _ A₀ A₁ B₀ B₁ hTuple ω hpos hunit
    exact h69b.2 R A₀ A₁ B₀ B₁ hTuple ω ⟨hpos, hunit⟩

/-- **Bridge 2 (Mathlib `InnerProductSpace` Four-Point `CAT(0)` & Parallelogram Rigidity):**
Assuming `Einstein1935.EPR.EqSquareCutObstructionAndHadamardCAT0` (without importing `Proofs69c`),
any four vectors `A, B, C, D` in any Mathlib real `InnerProductSpace ℝ E` satisfy the inner-product
four-point quadrilateral (Berg–Nikolaev `CAT(0)`) inequality
`‖A − C‖² + ‖B − D‖² ≤ ‖A − B‖² + ‖B − C‖² + ‖C − D‖² + ‖D − A‖²`, with equality if and only if
`A + C = B + D`. Zero `EinsteinFormal` identifiers appear in the conclusion. -/
theorem bridge_mathlib_inner_product_cat0_quadrilateral
    (h69c : Einstein1935.EPR.EqSquareCutObstructionAndHadamardCAT0)
    (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A B C D : E) :
    ‖A - C‖ ^ 2 + ‖B - D‖ ^ 2 ≤
      ‖A - B‖ ^ 2 + ‖B - C‖ ^ 2 + ‖C - D‖ ^ 2 + ‖D - A‖ ^ 2 ∧
    (‖A - C‖ ^ 2 + ‖B - D‖ ^ 2 =
      ‖A - B‖ ^ 2 + ‖B - C‖ ^ 2 + ‖C - D‖ ^ 2 + ‖D - A‖ ^ 2 ↔ A + C = B + D) := by
  have hQuad := (h69c.2.2 E).2 A B C D
  exact ⟨hQuad.2.1, hQuad.2.2⟩

/-- **Bridge 3 (Pure-`ℝ` Kerr–Newman Area Range & Upward-Bound Monotonicity Propagation):**
Assuming `EqKerrNewmanAreaSpinChargeIdentity` and `EqKerrNewmanPenroseMonotonicityAndEMTailShift`
(without importing `Proofs71b`), for any Kerr–Newman parameters `M > 0`,
`a² + Q² ≤ M²` with Boyer–Lindquist outer-horizon area
`A_H = 4 π ((M + √(M² − a² − Q²))² + a²)` and angular momentum `J = M a`:
1. `4 π √(Q⁴ + 4 J²) ≤ A_H ≤ 16 π M²`; and
2. for any surface area `A_surf ≥ A_H`, the algebraic bound
   `A_surf / (16 π) + Q² / 2 + π (Q⁴ + 4 J²) / A_surf ≤ m²` (`m ≥ 0`) propagates downward to `A_H`,
   `A_H / (16 π) + Q² / 2 + π (Q⁴ + 4 J²) / A_H ≤ m²`, by monotonicity on `[4 π √(Q⁴ + 4 J²), ∞)`
   (this does not derive the geometric Penrose inequality from Einstein–Maxwell initial data).
Zero `EinsteinFormal` identifiers appear in the conclusion. -/
theorem bridge_textbook_kerr_newman_penrose_inequality
    (h_area : Einstein1974.Hawking.EqKerrNewmanAreaSpinChargeIdentity)
    (h_pen : Einstein1974.Hawking.EqKerrNewmanPenroseMonotonicityAndEMTailShift)
    (M a Q A_surf m : ℝ)
    (hM : 0 < M)
    (hsub : a ^ 2 + Q ^ 2 ≤ M ^ 2)
    (hm : 0 ≤ m) :
    let A_H := 4 * Real.pi * ((M + Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2)) ^ 2 + a ^ 2)
    let J := M * a
    (4 * Real.pi * Real.sqrt (Q ^ 4 + 4 * J ^ 2) ≤ A_H ∧ A_H ≤ 16 * Real.pi * M ^ 2) ∧
    (A_H ≤ A_surf →
      A_surf / (16 * Real.pi) + Q ^ 2 / 2 + Real.pi * (Q ^ 4 + 4 * J ^ 2) / A_surf ≤ m ^ 2 →
      A_H / (16 * Real.pi) + Q ^ 2 / 2 + Real.pi * (Q ^ 4 + 4 * J ^ 2) / A_H ≤ m ^ 2) := by
  intro A_H J
  have hA_def : A_H = Einstein1974.Hawking.bhArea M a Q := rfl
  have hExt_def : 4 * Real.pi * Real.sqrt (Q ^ 4 + 4 * J ^ 2) =
      Einstein1974.Hawking.knExtremalArea J Q := rfl
  have hId := h_area M a Q hM hsub
  have hSandwich : 4 * Real.pi * Real.sqrt (Q ^ 4 + 4 * J ^ 2) ≤ A_H ∧ A_H ≤ 16 * Real.pi * M ^ 2 :=
    ⟨by simpa only [hA_def, hExt_def] using hId.2.2.1,
     by simpa only [hA_def] using hId.2.2.2.1⟩
  refine ⟨hSandwich, ?_⟩
  intro hle hPenSurf
  have hpi : 0 < Real.pi := Real.pi_pos
  have hAH_pos : 0 < A_H := by
    have h1 : 0 < M + Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2) :=
      add_pos_of_pos_of_nonneg hM (Real.sqrt_nonneg _)
    have h2 : 0 < (M + Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2)) ^ 2 + a ^ 2 :=
      add_pos_of_pos_of_nonneg (pow_pos h1 2) (sq_nonneg a)
    exact mul_pos (by positivity) h2
  have hAsurf_pos : 0 < A_surf := lt_of_lt_of_le hAH_pos hle
  have hRHS_H : (Einstein1974.Hawking.crMass A_H J Q) ^ 2 =
      A_H / (16 * Real.pi) + Q ^ 2 / 2 + Real.pi * (Q ^ 4 + 4 * J ^ 2) / A_H :=
    (h_pen.1 A_H J Q hAH_pos).2.1
  have hRHS_surf : (Einstein1974.Hawking.crMass A_surf J Q) ^ 2 =
      A_surf / (16 * Real.pi) + Q ^ 2 / 2 + Real.pi * (Q ^ 4 + 4 * J ^ 2) / A_surf :=
    (h_pen.1 A_surf J Q hAsurf_pos).2.1
  have hcr_surf_le_m : Einstein1974.Hawking.crMass A_surf J Q ≤ m := by
    have hsq : (Einstein1974.Hawking.crMass A_surf J Q) ^ 2 ≤ m ^ 2 := by
      rw [hRHS_surf]; exact hPenSurf
    have hcr_nn : 0 ≤ Einstein1974.Hawking.crMass A_surf J Q := Real.sqrt_nonneg _
    nlinarith [sq_nonneg (m - Einstein1974.Hawking.crMass A_surf J Q)]
  have hExt_le : Einstein1974.Hawking.knExtremalArea J Q ≤ A_H := by
    rw [← hExt_def]; exact hSandwich.1
  have hcr_H_le_m : Einstein1974.Hawking.crMass A_H J Q ≤ m :=
    (h_pen.2.2.1 A_H A_surf J Q hAH_pos hExt_le).2.2 m hle hcr_surf_le_m
  have hcr_H_nn : 0 ≤ Einstein1974.Hawking.crMass A_H J Q := Real.sqrt_nonneg _
  have hsq_H : (Einstein1974.Hawking.crMass A_H J Q) ^ 2 ≤ m ^ 2 := by
    nlinarith
  rwa [← hRHS_H]

/-- **Bridge 4 (One-Way Signature & Index-Ordering Transport for Vacuum Einstein Equations):**
Via `EinsteinFormal.Core.Interop` (without importing any `Proofs*` module), any symmetric nondegenerate metric
`g` that is twice continuously differentiable (`ContDiffAt ℝ 2`) and solves `G_{μν} = 0` in Einstein's historical
`(x, y, z, t)` `(−,−,−,+)` convention also solves `G_{μν} = 0` after the time-first coordinate converters
`einsteinToPhysLib g` (`(t, y, z, x)` `(+,−,−,−)`) and `einsteinToMTW g` (`(t, y, z, x)` `(−,+,+,+)`), while mapping
`minkowskiEinstein` to `diag(1, −1, −1, −1)` and `diag(−1, 1, 1, 1)` respectively. Unlike Bridges 1–3, this
statement uses `EinsteinFormal.Core.Interop` definitions in its conclusion. -/
theorem bridge_physlib_and_mtw_vacuum_equivalence
    (g : EinsteinFormal.Core.MetricField 4)
    (hsym : ∀ x a b, g x a b = g x b a)
    (hg_cd : ∀ x a b, ContDiffAt ℝ 2 (fun w => g w a b) x)
    (hg_det : ∀ x, IsUnit (g x).det)
    (hvac : ∀ x μ ν, EinsteinFormal.Core.einsteinTensor g x μ ν = 0) :
    EinsteinFormal.Core.einsteinToPhysLib EinsteinFormal.Core.minkowskiEinstein =
      EinsteinFormal.Core.minkowskiPhysLib ∧
    EinsteinFormal.Core.einsteinToMTW EinsteinFormal.Core.minkowskiEinstein =
      EinsteinFormal.Core.minkowskiMostlyPlus ∧
    (∀ y μ ν, EinsteinFormal.Core.einsteinTensor (EinsteinFormal.Core.einsteinToPhysLib g) y μ ν = 0) ∧
    (∀ y μ ν, EinsteinFormal.Core.einsteinTensor (EinsteinFormal.Core.einsteinToMTW g) y μ ν = 0) := by
  refine ⟨EinsteinFormal.Core.einsteinToPhysLib_minkowski,
          EinsteinFormal.Core.einsteinToMTW_minkowski, ?_, ?_⟩
  · intro y μ ν
    rw [EinsteinFormal.Core.einsteinToPhysLib_einsteinTensor g y
      (Filter.Eventually.of_forall hsym) (hg_cd _) (hg_det _) μ ν]
    simp [hvac]
  · intro y μ ν
    rw [EinsteinFormal.Core.einsteinToMTW_einsteinTensor g y
      (Filter.Eventually.of_forall hsym) (hg_cd _) (hg_det _) μ ν]
    simp [hvac]

end EinsteinFormal.Bridges
