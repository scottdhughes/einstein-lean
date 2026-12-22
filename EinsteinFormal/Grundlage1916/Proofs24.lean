import EinsteinFormal.Grundlage1916.Statements24
import EinsteinFormal.Grundlage1916.Proofs23

/-!
# Proofs for *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 8, leg 24

The twenty-three Props of `Statements24.lean`.

* The contravariant fundamental tensor: the signed minor of g_{μν} is Mathlib's adjugate entry (ν, μ)
  (`adjugate_fin_succ_eq_det_submatrix`), so `gup g` is (g⁻¹)ᵀ for every g (`gup_apply`, `gup_eq`; both 0 when
  det g = 0). (16) in the print's order is g g⁻¹ = 1 and needs no symmetry; the middle display of p. 788 sums g against
  (g⁻¹)ᵀ and needs it.
* The rank-2 laws as matrices (legs 22–23): (11) is J⁻¹ᵀ A J⁻¹ (`cov2_eq'`), (9) is J A Jᵀ (`contra2_eq'`), (13) is
  J⁻¹ᵀ A Jᵀ (`mixed2_eq'`); dξ is dx g (`dxi_eq`), the quadratic form v ⬝ᵥ M v (`quad_eq`). The inverse of the
  transformed g is J g⁻¹ Jᵀ for det J ≠ 0 and every g (`inv_cov2`, through `Matrix.mul_inv_rev`), hence the law of
  g^{μν} (`gup_cov2`). The contravariant symmetric form is leg 23's covariant one at J⁻¹ᵀ, whose inverse is Jᵀ.
* Determinants: det (J⁻¹ᵀ g J⁻¹) = (det J⁻¹)² det g for every J (`det_cov2`); square roots by `Real.sqrt_mul` and
  `Real.sqrt_sq_eq_abs`.
* Volumes: Lebesgue measure on `Pt`, an additive Haar measure; for a constant Jacobian
  `Measure.addHaar_image_linearMap` with `LinearMap.det_toLin'`; for a substitution
  `lintegral_abs_det_fderiv_eq_addHaar_image` and `integral_image_eq_integral_abs_det_fderiv_smul`, with the
  determinant of the Fréchet derivative equal to that of `jac` (`toMatrix'_fderiv`, `det_fderiv`); the unit cube
  `Set.Icc 0 1` has volume 1 (`Real.volume_Icc_pi`).
* Sign of g: det g is continuous where the g_{μν} are (`Continuous.matrix_det` on the subtype), and the intermediate
  value theorem on a preconnected set.
* g^{μν} g_{μν} = 4 (`trace_gup_g`); the two Ergänzungen undo each other for symmetric g with g ≠ 0 (`down2_up2`,
  `up2_down2`) and g_{μν} is the Ergänzung of g^{μν} (`gup_gup`); the reduced tensor has four times the trace of A
  (`trace_red`).
* Further lemmas: the clauses that hold for every g or every J (`contravariantScalar_every_g`, `gupComplement_every_g`,
  `dxi_cov_every_J`, `eq19_every_J`, `mixedFundamental_every_J`, `lowerComplement_every_J`, `lowerReduced_every_J`; at a
  singular array Lean's inverse is 0, `inv_singular`, `gup_singular`), the law of g^{μν} failing at a singular J
  (`gupLaw_needs_det`), (18) over regions with the extended-valued integral and no integrability (`eq18_lintegral`,
  through `lintegral_image_eq_lintegral_abs_det_fderiv_mul`), the two densities integrable together
  (`eq18_integrableOn_iff`), the Bochner integral of the stated clause 0 where the volume is infinite
  (`eq18_bochner_totalizes`), and the print's signed factor for det J > 0 (`sqrt_cov2_oriented`).
-/

namespace Einstein1916.Grundlage

open Matrix Finset MeasureTheory
open Einstein1915.Nov4 (Pt pd)
open Einstein1915.Nov18 (eta4)

/-! ## The arrays as matrices -/

theorem delta_eq_one : delta = 1 := by
  ext μ ν; simp [delta, Matrix.one_apply]

/-- The signed minor of g_{μν}, divided by g, is the (ν, μ) entry of g⁻¹, for every g. -/
theorem gup_apply (g : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) : gup g μ ν = g⁻¹ ν μ := by
  have h : (-1) ^ (μ.val + ν.val) * minor g μ ν = g.adjugate ν μ := by
    rw [adjugate_fin_succ_eq_det_submatrix]; rfl
  simp only [gup, of_apply, h, Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, Ring.inverse_eq_inv']
  rw [div_eq_inv_mul]

theorem gup_eq (g : Matrix (Fin 4) (Fin 4) ℝ) : gup g = g⁻¹ᵀ := by
  ext μ ν; rw [gup_apply, transpose_apply]

theorem inv_symm (g : Matrix (Fin 4) (Fin 4) ℝ) (hg : ∀ μ ν, g μ ν = g ν μ) (μ ν : Fin 4) :
    g⁻¹ μ ν = g⁻¹ ν μ := by
  have ht : gᵀ = g := by ext μ ν; exact hg ν μ
  have h1 : g⁻¹ᵀ = g⁻¹ := by rw [transpose_nonsing_inv, ht]
  have h2 := congrFun (congrFun h1 μ) ν
  rw [transpose_apply] at h2
  exact h2.symm

theorem det_inv_mul (J : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0) : J⁻¹.det * J.det = 1 := by
  rw [det_nonsing_inv, Ring.inverse_eq_inv', inv_mul_cancel₀ hJ]

theorem det_inv_ne (J : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0) : J⁻¹.det ≠ 0 := by
  rw [det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hJ

theorem det_gup (g : Matrix (Fin 4) (Fin 4) ℝ) : (gup g).det = g⁻¹.det := by
  rw [gup_eq, det_transpose]

theorem det_cov2 (J g : Matrix (Fin 4) (Fin 4) ℝ) : (Matrix.of (cov2 J g)).det = J⁻¹.det ^ 2 * g.det := by
  have : Matrix.of (cov2 J g) = J⁻¹ᵀ * g * J⁻¹ := by
    ext σ τ; simp only [of_apply]; exact cov2_apply_eq J g σ τ
  rw [this, det_mul, det_mul, det_transpose]; ring

theorem quad_eq (M : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ) : quad M v = v ⬝ᵥ (M *ᵥ v) := bil_eq M v v

theorem dxi_eq (g : Matrix (Fin 4) (Fin 4) ℝ) (dx : Fin 4 → ℝ) : dxi g dx = dx ᵥ* g := by
  ext σ; simp only [dxi, vecMul, dotProduct]; exact sum_congr rfl fun μ _ => mul_comm _ _

/-- ds² is invariant: the form of (11) of g at (5a) of dx is the form of g at dx. -/
theorem quad_cov2 (J g : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0) (dx : Fin 4 → ℝ) :
    quad (J⁻¹ᵀ * g * J⁻¹) (J *ᵥ dx) = quad g dx := by
  have hu : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
  have h1 : J⁻¹ *ᵥ (J *ᵥ dx) = dx := by rw [mulVec_mulVec, nonsing_inv_mul J hu, one_mulVec]
  have h := bil_cov2 J g (J *ᵥ dx) (J *ᵥ dx)
  rw [h1] at h
  exact h.symm

/-- ds² = g^{στ} dξ_σ dξ_τ, for g ≠ 0. -/
theorem quad_gup_dxi (g : Matrix (Fin 4) (Fin 4) ℝ) (hg : g.det ≠ 0) (dx : Fin 4 → ℝ) :
    quad (gup g) (dxi g dx) = quad g dx := by
  have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
  rw [quad_eq, quad_eq, gup_eq, dxi_eq, mulVec_transpose, vecMul_vecMul, mul_nonsing_inv g hu, vecMul_one,
    dotProduct_mulVec]

/-- The inverse of the transformed g, for det J ≠ 0 and every g. -/
theorem inv_cov2 (J g : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0) :
    (J⁻¹ᵀ * g * J⁻¹)⁻¹ = J * g⁻¹ * Jᵀ := by
  have hu : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev, nonsing_inv_nonsing_inv J hu, ← transpose_nonsing_inv,
    nonsing_inv_nonsing_inv J hu, Matrix.mul_assoc]

theorem gup_cov2' (J g : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0) :
    gup (J⁻¹ᵀ * g * J⁻¹) = J * gup g * Jᵀ := by
  rw [gup_eq, gup_eq, inv_cov2 J g hJ]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]

/-- The law of g^{μν}: (9) of the g^{μν}, for det J ≠ 0 and every g. -/
theorem gup_cov2 (J g : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0) : gup (cov2 J g) = J * gup g * Jᵀ := by
  rw [cov2_eq']; exact gup_cov2' J g hJ

theorem up1_eq (g : Matrix (Fin 4) (Fin 4) ℝ) (A : Fin 4 → ℝ) : up1 g A = gup g *ᵥ A := rfl

theorem up2_eq (g A : Matrix (Fin 4) (Fin 4) ℝ) : up2 g A = gup g * A * (gup g)ᵀ := by
  ext μ ν; exact contra2_eq (gup g) A μ ν

theorem down2_eq (g A : Matrix (Fin 4) (Fin 4) ℝ) : down2 g A = g * A * gᵀ := by
  ext μ ν; exact contra2_eq g A μ ν

theorem inner2_comm (A B : Matrix (Fin 4) (Fin 4) ℝ) : inner2 A B = inner2 B A := by
  simp only [inner2]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

theorem red_eq (g A : Matrix (Fin 4) (Fin 4) ℝ) : red g A = inner2 (gup g) A • g := by
  ext μ ν; simp only [red, of_apply, inner2, Matrix.smul_apply, smul_eq_mul]; exact mul_comm _ _

theorem redUp_eq (g A : Matrix (Fin 4) (Fin 4) ℝ) : redUp g A = inner2 g A • gup g := by
  ext μ ν; simp only [redUp, of_apply, inner2, Matrix.smul_apply, smul_eq_mul]; exact mul_comm _ _

/-! ## Volumes -/

theorem toMatrix'_fderiv (φ : Pt → Pt) (x : Pt) (h : DifferentiableAt ℝ φ x) :
    LinearMap.toMatrix' (fderiv ℝ φ x : Pt →ₗ[ℝ] Pt) = jac φ x := by
  ext σ ν
  rw [LinearMap.toMatrix'_apply]
  simp only [jac, of_apply, pd]
  have hσ : fderiv ℝ (fun y => φ y σ) x = (ContinuousLinearMap.proj σ).comp (fderiv ℝ φ x) := by
    have := (hasFDerivAt_apply σ (φ x)).comp x h.hasFDerivAt
    exact this.fderiv
  rw [hσ]; rfl

theorem det_fderiv (φ : Pt → Pt) (x : Pt) (h : DifferentiableAt ℝ φ x) :
    (fderiv ℝ φ x).det = (jac φ x).det := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', toMatrix'_fderiv φ x h]

theorem volume_linear (J : Matrix (Fin 4) (Fin 4) ℝ) (s : Set Pt) :
    volume (Matrix.toLin' J '' s) = ENNReal.ofReal |J.det| * volume s := by
  rw [Measure.addHaar_image_linearMap, LinearMap.det_toLin']

theorem sqrt_cov2 (J g : Matrix (Fin 4) (Fin 4) ℝ) :
    Real.sqrt (Matrix.of (cov2 J g)).det = |J⁻¹.det| * Real.sqrt g.det ∧
    Real.sqrt (-(Matrix.of (cov2 J g)).det) = |J⁻¹.det| * Real.sqrt (-g.det) := by
  constructor
  · rw [det_cov2, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  · rw [det_cov2, show -(J⁻¹.det ^ 2 * g.det) = J⁻¹.det ^ 2 * -g.det by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq_eq_abs]

theorem sqrt_cov2_mul (J g : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0) :
    Real.sqrt (Matrix.of (cov2 J g)).det * |J.det| = Real.sqrt g.det ∧
    Real.sqrt (-(Matrix.of (cov2 J g)).det) * |J.det| = Real.sqrt (-g.det) := by
  have habs : |J⁻¹.det| * |J.det| = 1 := by rw [← abs_mul, det_inv_mul J hJ, abs_one]
  constructor
  · rw [(sqrt_cov2 J g).1, mul_comm |J⁻¹.det|, mul_assoc, habs, mul_one]
  · rw [(sqrt_cov2 J g).2, mul_comm |J⁻¹.det|, mul_assoc, habs, mul_one]

/-! ## p. 787 -/

theorem eq787CovariantFundamental : Eq787CovariantFundamental := by
  intro J hJ g g' hg hg' h
  exact eq786SymmetricForm J hJ g g' hg hg' h

theorem eq787GupDef : Eq787GupDef := by
  refine ⟨gup_apply, fun g hg μ ν => ⟨?_, ?_⟩⟩
  · rw [gup_apply, gup_apply, inv_symm g hg]
  · rw [gup_apply, inv_symm g hg]

theorem eq16 : Eq16 := by
  intro g hg μ ν
  simp only [gup_apply]
  rw [← Matrix.mul_apply, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg), delta_eq_one]

theorem eq16UnsignedMinor : Eq16UnsignedMinor := by
  refine ⟨!![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], ?_, ?_, 0, 0, ?_⟩
  · intro μ ν; fin_cases μ <;> fin_cases ν <;> rfl
  · simp [det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  · simp [minor, det_succ_row_zero, Fin.sum_univ_succ, delta, Fin.succAbove, submatrix]
    norm_num

theorem ds_delta (g : Matrix (Fin 4) (Fin 4) ℝ) (dx : Fin 4 → ℝ) :
    quad g dx = ∑ μ, ∑ ν, ∑ σ, g μ σ * delta ν σ * dx μ * dx ν := by
  simp only [quad, delta, of_apply]
  refine sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => ?_
  simp [Finset.sum_ite_eq]

theorem eq787DsRewrites : Eq787DsRewrites := by
  refine ⟨ds_delta, fun g hg dx => ?_⟩
  rw [ds_delta]
  refine sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => sum_congr rfl fun σ _ => ?_
  rw [← eq16 g hg ν σ, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  exact sum_congr rfl fun τ _ => by ring

theorem eq787Dxi : Eq787Dxi := by
  refine ⟨fun J hJ g dx => ?_, fun g hg => ⟨fun ξ => ?_, fun dx => (quad_gup_dxi g hg dx).symm⟩⟩
  · have hu : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
    have hT : Jᵀ * J⁻¹ᵀ = 1 := by rw [← transpose_mul, nonsing_inv_mul J hu, transpose_one]
    rw [cov2_eq', dxi_eq, dxi_eq, cov1_eq, contra1_mulVec, ← vecMul_transpose, vecMul_vecMul, vecMul_vecMul]
    simp only [← Matrix.mul_assoc, hT, Matrix.one_mul]
  · have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
    refine ⟨ξ ᵥ* g⁻¹, ?_⟩
    rw [dxi_eq, vecMul_vecMul, nonsing_inv_mul g hu, vecMul_one]

theorem eq787ContraSymmetricForm : Eq787ContraSymmetricForm := by
  intro J hJ A A' hA hA' h σ τ
  have hu : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
  have hK : (J⁻¹ᵀ).det ≠ 0 := by rw [det_transpose]; exact det_inv_ne J hJ
  have hKinv : (J⁻¹ᵀ)⁻¹ = Jᵀ := by rw [← transpose_nonsing_inv, nonsing_inv_nonsing_inv J hu]
  have h' := eq786SymmetricForm (J⁻¹ᵀ) hK A A' hA hA' (fun B => h B) σ τ
  rw [h', cov2_apply_eq, hKinv, transpose_transpose, contra2_eq]

theorem eq787ContravariantFundamental : Eq787ContravariantFundamental := by
  intro J hJ
  refine ⟨fun g σ τ => by rw [gup_cov2 J g hJ, contra2_eq], fun g hg dx => ?_⟩
  have hM : (J⁻¹ᵀ * g * J⁻¹).det ≠ 0 := by
    rw [det_mul, det_mul, det_transpose]
    exact mul_ne_zero (mul_ne_zero (det_inv_ne J hJ) hg) (det_inv_ne J hJ)
  rw [cov2_eq', contra1_mulVec, quad_gup_dxi _ hM, quad_gup_dxi g hg, quad_cov2 J g hJ]

theorem eq787MixedFundamental : Eq787MixedFundamental := by
  intro J hJ
  have hu : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
  refine ⟨fun σ τ => ?_, fun g σ τ => ?_⟩
  · rw [mixed2_eq', delta_eq_one, Matrix.mul_one, ← transpose_mul, mul_nonsing_inv J hu, transpose_one]
  · have e : (Matrix.of fun μ ν => ∑ ρ, g μ ρ * gup g ν ρ) = g * g⁻¹ := by
      ext μ ν; simp only [of_apply, gup_apply, Matrix.mul_apply]
    have e2 : ∑ ρ, cov2 J g σ ρ * gup (cov2 J g) τ ρ = ((J⁻¹ᵀ * g * J⁻¹) * (J⁻¹ᵀ * g * J⁻¹)⁻¹) σ τ := by
      rw [Matrix.mul_apply]; simp only [gup_apply, cov2_eq']
    rw [e, mixed2_eq', e2, inv_cov2 J g hJ]
    simp only [Matrix.mul_assoc, nonsing_inv_mul_cancel_left _ _ hu]

/-! ## p. 788 -/

theorem prod_gup (g : Matrix (Fin 4) (Fin 4) ℝ) :
    (Matrix.of fun μ ν => ∑ α, g μ α * gup g α ν) = g * gup g := by
  ext μ ν; simp only [of_apply, Matrix.mul_apply]

theorem eq17 : Eq17 := by
  have hdet : ∀ g : Matrix (Fin 4) (Fin 4) ℝ, g.det ≠ 0 → g.det * (gup g).det = 1 := by
    intro g hg
    rw [det_gup, det_nonsing_inv, Ring.inverse_eq_inv', mul_inv_cancel₀ hg]
  refine ⟨fun g => by rw [prod_gup, det_mul], by rw [delta_eq_one, det_one], fun g hg hd μ ν => ?_,
    fun g hg => by rw [prod_gup, det_mul, hdet g hg], hdet⟩
  have : ∀ α, gup g α ν = g⁻¹ α ν := fun α => by rw [gup_apply, inv_symm g hg]
  simp only [this]
  rw [← Matrix.mul_apply, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd), delta_eq_one]

theorem eq788MiddleStepControl : Eq788MiddleStepControl := by
  have hM : (!![1, 1, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] : Matrix (Fin 4) (Fin 4) ℝ) *
      !![1, -1, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_four]
  have hinv := inv_eq_right_inv hM
  refine ⟨!![1, 1, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1], ?_, 0, 0, ?_⟩
  · have h := congrArg det hM
    rw [det_mul, det_one] at h
    exact left_ne_zero_of_mul_eq_one h
  · simp only [gup_apply, hinv, delta, of_apply, Fin.sum_univ_four]
    norm_num

theorem eq788DetLaw : Eq788DetLaw := fun J g => ⟨by rw [det_cov2]; ring, det_cov2 J g⟩

theorem eq788SqrtLaw : Eq788SqrtLaw := by
  refine ⟨sqrt_cov2, Matrix.diagonal ![-1, 1, 1, 1], 1, ?_, by simp, ?_⟩
  · simp [det_diagonal, Fin.prod_univ_four]
  · have hJ : (Matrix.diagonal ![(-1 : ℝ), 1, 1, 1]).det = -1 := by simp [det_diagonal, Fin.prod_univ_four]
    rw [det_cov2, det_nonsing_inv, Ring.inverse_eq_inv', hJ]
    norm_num

theorem eq788Jacobi : Eq788Jacobi := by
  refine ⟨volume_linear, fun φ s hs hd hi => ?_⟩
  rw [← lintegral_abs_det_fderiv_eq_addHaar_image volume hs
    (fun x hx => (hd x hx).hasFDerivAt.hasFDerivWithinAt) hi]
  refine setLIntegral_congr_fun hs (fun x hx => ?_)
  rw [det_fderiv φ x (hd x hx)]

theorem eq18 : Eq18 := by
  refine ⟨sqrt_cov2_mul, fun φ s g g' hs hd hi hdet hg' => ?_⟩
  rw [integral_image_eq_integral_abs_det_fderiv_smul volume hs
    (fun x hx => (hd x hx).hasFDerivAt.hasFDerivWithinAt) hi]
  refine setIntegral_congr_fun hs (fun x hx => ?_)
  have e : g' (φ x) = Matrix.of (cov2 (jac φ x) (g x)) := by
    ext σ τ; simp only [of_apply]; exact hg' x hx σ τ
  simp only [smul_eq_mul]
  rw [det_fderiv φ x (hd x hx), e, mul_comm]
  exact (sqrt_cov2_mul (jac φ x) (g x) (hdet x hx)).2

/-! ## p. 789 -/

theorem eq18a : Eq18a := by
  intro a
  have h1 : -(g3 a).det = a.det ^ 2 := by rw [g3_det]; ring
  have h2 : Real.sqrt (-(g3 a).det) = |a.det| := by rw [h1, Real.sqrt_sq_eq_abs]
  refine ⟨by rw [h1]; positivity, h2, fun s => by rw [h2, volume_linear], fun h0 s => ?_⟩
  have h3 : a.det ^ 2 = 0 := by rw [← h1, h0, neg_zero]
  have h4 : a.det = 0 := (pow_eq_zero_iff two_ne_zero).mp h3
  rw [volume_linear, h4, abs_zero, ENNReal.ofReal_zero, zero_mul]

theorem eq789SignConstant : Eq789SignConstant := by
  intro U g hU hg h0
  have hc : ContinuousOn (fun y => (g y).det) U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have : Continuous fun y : U => g y :=
      continuous_pi fun μ => continuous_pi fun ν => continuousOn_iff_continuous_domRestrict.mp (hg μ ν)
    exact this.matrix_det
  by_contra hne
  push Not at hne
  obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩ := hne
  obtain ⟨c, hc', hc0⟩ := hU.intermediate_value ha hb hc ⟨ha', hb'⟩
  exact h0 c hc' hc0

theorem eq19 : Eq19 := by
  refine ⟨fun J g hJ hg => ?_, fun J => ⟨fun h => ?_, fun h s => ?_⟩⟩
  · rw [det_cov2, hg, det_nonsing_inv, Ring.inverse_eq_inv']
    constructor
    · intro h
      have h2 : (J.det ^ 2)⁻¹ = 1 := by rw [← inv_pow]; linarith
      have h3 : J.det ^ 2 = 1 := inv_eq_one.mp h2
      have h4 : (J.det - 1) * (J.det + 1) = 0 := by ring_nf; linarith
      rcases mul_eq_zero.mp h4 with h5 | h5
      · left; linarith
      · right; linarith
    · rintro (h | h) <;> rw [h] <;> norm_num
  · have hc := h (Set.Icc (0 : Pt) 1)
    rw [volume_linear, Real.volume_Icc_pi] at hc
    simp only [Pi.one_apply, Pi.zero_apply, sub_zero, ENNReal.ofReal_one, Finset.prod_const_one, mul_one,
      ENNReal.ofReal_eq_one] at hc
    exact hc
  · rw [volume_linear, h, ENNReal.ofReal_one, one_mul]

theorem eq19Reflection : Eq19Reflection := by
  have hJ : (Matrix.diagonal ![(-1 : ℝ), 1, 1, 1]).det = -1 := by simp [det_diagonal, Fin.prod_univ_four]
  have hg : eta4.det = -1 := by simp [eta4, det_diagonal, Fin.prod_univ_four]
  refine ⟨Matrix.diagonal ![-1, 1, 1, 1], eta4, hJ, hg, ?_, fun s => ?_⟩
  · rw [det_cov2, hg, det_nonsing_inv, Ring.inverse_eq_inv', hJ]; norm_num
  · exact (eq19.2 _).mpr (by rw [hJ]; norm_num) s

/-! ## p. 790 -/

theorem eq790Examples : Eq790Examples := by
  intro J hJ g A
  have hu : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
  have hT : Jᵀ * J⁻¹ᵀ = 1 := by rw [← transpose_mul, nonsing_inv_mul J hu, transpose_one]
  rw [cov2_eq', up1_eq, up1_eq, gup_cov2' J g hJ, cov1_mulVec, contra1_mulVec, mulVec_mulVec, mulVec_mulVec,
    Matrix.mul_assoc (J * gup g) Jᵀ J⁻¹ᵀ, hT, Matrix.mul_one]

theorem eq790Complement : Eq790Complement := by
  intro J hJ g
  have hu : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
  have hT : Jᵀ * J⁻¹ᵀ = 1 := by rw [← transpose_mul, nonsing_inv_mul J hu, transpose_one]
  have hT' : ∀ X : Matrix (Fin 4) (Fin 4) ℝ, Jᵀ * (J⁻¹ᵀ * X) = X := fun X => by
    rw [← Matrix.mul_assoc, hT, Matrix.one_mul]
  have hI : ∀ X : Matrix (Fin 4) (Fin 4) ℝ, J⁻¹ * (J * X) = X := fun X => nonsing_inv_mul_cancel_left J X hu
  refine ⟨fun A σ τ => ?_, fun A σ τ => ?_⟩
  · rw [cov2_eq' J g, cov2_eq' J A, up2_eq, up2_eq, gup_cov2' J g hJ, contra2_eq]
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc, hT', hI]
  · rw [cov2_eq' J g, contra2_eq' J A, down2_eq, down2_eq, cov2_apply_eq]
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc, hT', hI]

theorem eq790Reduced : Eq790Reduced := by
  intro J hJ g
  refine ⟨fun A σ τ => ?_, fun A σ τ => ?_⟩
  · have hs : inner2 (gup (cov2 J g)) (cov2 J A) = inner2 (gup g) A := by
      rw [gup_cov2 J g hJ, ← contra2_eq' J (gup g), inner2_comm (contra2 J (gup g)) (cov2 J A),
        inner2_cov2_contra2 J hJ, inner2_comm]
    show cov2 J g σ τ * inner2 (gup (cov2 J g)) (cov2 J A) = cov2 J (red g A) σ τ
    rw [hs, red_eq, cov2_smul]
    exact mul_comm _ _
  · show gup (cov2 J g) σ τ * inner2 (cov2 J g) (contra2 J A) = contra2 J (redUp g A) σ τ
    rw [inner2_cov2_contra2 J hJ, gup_cov2 J g hJ, redUp_eq, contra2_smul, contra2_eq]
    exact mul_comm _ _

theorem eq790GupComplement : Eq790GupComplement := by
  intro g hg
  have h1 : ∀ μ ν, ∑ α, ∑ β, gup g μ α * gup g ν β * g α β = ∑ α, gup g μ α * delta α ν := by
    intro μ ν
    refine sum_congr rfl fun α _ => ?_
    rw [← eq16 g hg α ν, Finset.mul_sum]
    exact sum_congr rfl fun β _ => by ring
  have h2 : ∀ μ ν, ∑ α, gup g μ α * delta α ν = gup g μ ν := by
    intro μ ν; rw [delta_eq_one, ← Matrix.mul_apply, Matrix.mul_one]
  refine ⟨h1, h2, fun μ ν => ?_⟩
  show ∑ α, ∑ β, gup g μ α * gup g ν β * g α β = gup g μ ν
  rw [h1, h2]

/-! ## Further named lemmas -/

/-- g^{μν} g_{μν} = 4 (not printed in § 8): the full contraction of the two fundamental tensors, for every g with
g ≠ 0; no symmetry. -/
theorem trace_gup_g (g : Matrix (Fin 4) (Fin 4) ℝ) (hg : g.det ≠ 0) : inner2 (gup g) g = 4 := by
  have : inner2 (gup g) g = ∑ ν, (g⁻¹ * g) ν ν := by
    simp only [inner2, gup_apply, Matrix.mul_apply]; rw [Finset.sum_comm]
  rw [this, nonsing_inv_mul g (isUnit_iff_ne_zero.mpr hg)]
  simp

/-- The reduced tensor of p. 790 has four times the trace of A: g^{μν} B_{μν} = 4 g^{αβ} A_{αβ} (not printed). -/
theorem trace_red (g A : Matrix (Fin 4) (Fin 4) ℝ) (hg : g.det ≠ 0) :
    inner2 (gup g) (red g A) = 4 * inner2 (gup g) A := by
  rw [red_eq]
  have : inner2 (gup g) (inner2 (gup g) A • g) = inner2 (gup g) A * inner2 (gup g) g := by
    simp only [inner2, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [this, trace_gup_g g hg, mul_comm]

/-- The two Ergänzungen of p. 790 undo each other for symmetric g with g ≠ 0 (not printed): lowering both indices of
the Ergänzung of a covariant A returns A. -/
theorem down2_up2 (g A : Matrix (Fin 4) (Fin 4) ℝ) (hs : ∀ μ ν, g μ ν = g ν μ) (hg : g.det ≠ 0) :
    down2 g (up2 g A) = A := by
  have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
  have ht : gᵀ = g := by ext μ ν; exact hs ν μ
  have hgi : (g⁻¹)ᵀ = g⁻¹ := by rw [transpose_nonsing_inv, ht]
  rw [down2_eq, up2_eq, gup_eq, transpose_transpose, hgi, ht]
  simp only [Matrix.mul_assoc, mul_nonsing_inv_cancel_left g _ hu, nonsing_inv_mul g hu, Matrix.mul_one]

/-- Raising both indices of the Ergänzung of a contravariant A returns A, for symmetric g with g ≠ 0 (not printed). -/
theorem up2_down2 (g A : Matrix (Fin 4) (Fin 4) ℝ) (hs : ∀ μ ν, g μ ν = g ν μ) (hg : g.det ≠ 0) :
    up2 g (down2 g A) = A := by
  have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
  have ht : gᵀ = g := by ext μ ν; exact hs ν μ
  have hgi : (g⁻¹)ᵀ = g⁻¹ := by rw [transpose_nonsing_inv, ht]
  rw [down2_eq, up2_eq, gup_eq, transpose_transpose, hgi, ht]
  simp only [Matrix.mul_assoc, nonsing_inv_mul_cancel_left g _ hu, mul_nonsing_inv g hu, Matrix.mul_one]

/-- g_{μν} is the contravariant fundamental tensor of g^{μν}, for symmetric g with g ≠ 0 (the dual of the last remark of
§ 8; not printed). -/
theorem gup_gup (g : Matrix (Fin 4) (Fin 4) ℝ) (hs : ∀ μ ν, g μ ν = g ν μ) (hg : g.det ≠ 0) : gup (gup g) = g := by
  have hu : IsUnit g.det := isUnit_iff_ne_zero.mpr hg
  have ht : gᵀ = g := by ext μ ν; exact hs ν μ
  rw [gup_eq, gup_eq, transpose_nonsing_inv, transpose_transpose, nonsing_inv_nonsing_inv g hu]

/-! ## Further lemmas -/

theorem gup_singular (g : Matrix (Fin 4) (Fin 4) ℝ) (hg : g.det = 0) : gup g = 0 := by
  rw [gup_eq, inv_singular g hg, transpose_zero]

/-- The scalar clause of `Eq787ContravariantFundamental` for every g: at g = 0 both g^{μν} vanish. -/
theorem contravariantScalar_every_g (J g : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0) (dx : Fin 4 → ℝ) :
    quad (gup (cov2 J g)) (dxi (cov2 J g) (contra1 J dx)) = quad (gup g) (dxi g dx) := by
  by_cases hg : g.det = 0
  · have h2 : (J⁻¹ᵀ * g * J⁻¹).det = 0 := by rw [det_mul, det_mul, hg]; ring
    rw [cov2_eq', gup_singular _ h2, gup_singular g hg]
    simp [quad]
  · exact (eq787ContravariantFundamental J hJ).2 g hg dx

/-- `Eq790GupComplement` for every g: at g = 0 every member is 0. -/
theorem gupComplement_every_g (g : Matrix (Fin 4) (Fin 4) ℝ) :
    (∀ μ ν, ∑ α, ∑ β, gup g μ α * gup g ν β * g α β = ∑ α, gup g μ α * delta α ν) ∧
    (∀ μ ν, ∑ α, gup g μ α * delta α ν = gup g μ ν) ∧ ∀ μ ν, up2 g g μ ν = gup g μ ν := by
  by_cases hg : g.det = 0
  · have h1 : gup g = 0 := gup_singular g hg
    refine ⟨fun μ ν => ?_, fun μ ν => ?_, fun μ ν => ?_⟩ <;> simp [h1, up2]
  · exact eq790GupComplement g hg

/-- The covariance of dξ_σ (`Eq787Dxi`, first conjunct) for every J: at a singular J both sides vanish. -/
theorem dxi_cov_every_J (J g : Matrix (Fin 4) (Fin 4) ℝ) (dx : Fin 4 → ℝ) :
    dxi (cov2 J g) (contra1 J dx) = cov1 J (dxi g dx) := by
  by_cases hJ : J.det = 0
  · rw [cov2_eq', cov1_mulVec, inv_singular J hJ]
    ext σ; simp [dxi]
  · exact eq787Dxi.1 J hJ g dx

/-- The first conjunct of `Eq19` for every J: at a singular J both sides are false. -/
theorem eq19_every_J (J g : Matrix (Fin 4) (Fin 4) ℝ) (hg : g.det = -1) :
    (Matrix.of (cov2 J g)).det = -1 ↔ J.det = 1 ∨ J.det = -1 := by
  by_cases hJ : J.det = 0
  · rw [det_cov2, inv_singular J hJ, hJ]
    norm_num
  · exact eq19.1 J g hJ hg

/-- The second conjunct of `Eq787MixedFundamental` for every J. -/
theorem mixedFundamental_every_J (J g : Matrix (Fin 4) (Fin 4) ℝ) (σ τ : Fin 4) :
    mixed2 J (Matrix.of fun μ ν => ∑ ρ, g μ ρ * gup g ν ρ) σ τ = ∑ ρ, cov2 J g σ ρ * gup (cov2 J g) τ ρ := by
  by_cases hJ : J.det = 0
  · rw [mixed2_eq', cov2_eq', inv_singular J hJ]
    simp
  · exact (eq787MixedFundamental J hJ).2 g σ τ

/-- The lowered Ergänzung of `Eq790Complement` for every J. -/
theorem lowerComplement_every_J (J g A : Matrix (Fin 4) (Fin 4) ℝ) (σ τ : Fin 4) :
    down2 (cov2 J g) (contra2 J A) σ τ = cov2 J (down2 g A) σ τ := by
  by_cases hJ : J.det = 0
  · rw [cov2_eq' J g, cov2_apply_eq, inv_singular J hJ]
    simp [down2]
  · exact (eq790Complement J hJ g).2 A σ τ

/-- The covariant reduced tensor of `Eq790Reduced` for every J. -/
theorem lowerReduced_every_J (J g A : Matrix (Fin 4) (Fin 4) ℝ) (σ τ : Fin 4) :
    red (cov2 J g) (cov2 J A) σ τ = cov2 J (red g A) σ τ := by
  by_cases hJ : J.det = 0
  · rw [cov2_eq' J g, cov2_apply_eq, inv_singular J hJ]
    simp [red]
  · exact (eq790Reduced J hJ g).1 A σ τ

/-- The law of g^{μν} needs det J ≠ 0: at J = diag(1, 1, 1, 0) and g = 1 the transformed g is 0, its g^{μν} are 0, and
(9) of g^{μν} is J itself. -/
theorem gupLaw_needs_det : ∃ J g : Matrix (Fin 4) (Fin 4) ℝ, J.det = 0 ∧
    gup (cov2 J g) 0 0 ≠ contra2 J (gup g) 0 0 := by
  have hP : (Matrix.diagonal ![(1 : ℝ), 1, 1, 0]).det = 0 := by simp [det_diagonal, Fin.prod_univ_four]
  refine ⟨Matrix.diagonal ![1, 1, 1, 0], 1, hP, ?_⟩
  rw [cov2_eq', inv_singular _ hP, contra2_eq, gup_eq, gup_eq]
  simp [Matrix.mul_apply, Fin.sum_univ_four]

/-- (18) over regions with the extended-valued integral: ∫⁻_{φ(s)} √−g′ = ∫⁻_s √−g, with no integrability; for the
constant metric η on all of Pt both sides are ∞ (`eq18_bochner_totalizes`). -/
theorem eq18_lintegral (φ : Pt → Pt) (s : Set Pt) (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (hs : MeasurableSet s)
    (hd : ∀ x ∈ s, DifferentiableAt ℝ φ x) (hi : Set.InjOn φ s) (hdet : ∀ x ∈ s, (jac φ x).det ≠ 0)
    (hg' : ∀ x ∈ s, ∀ σ τ, g' (φ x) σ τ = cov2 (jac φ x) (g x) σ τ) :
    ∫⁻ x' in φ '' s, ENNReal.ofReal (Real.sqrt (-(g' x').det)) =
      ∫⁻ x in s, ENNReal.ofReal (Real.sqrt (-(g x).det)) := by
  rw [lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
    (fun x hx => (hd x hx).hasFDerivAt.hasFDerivWithinAt) hi]
  refine setLIntegral_congr_fun hs (fun x hx => ?_)
  have e : g' (φ x) = Matrix.of (cov2 (jac φ x) (g x)) := by
    ext σ τ; simp only [of_apply]; exact hg' x hx σ τ
  rw [det_fderiv φ x (hd x hx), e, ← ENNReal.ofReal_mul (abs_nonneg _), mul_comm,
    (sqrt_cov2_mul (jac φ x) (g x) (hdet x hx)).2]

/-- Under the hypotheses of the region clause of `Eq18`, √−g′ is integrable on φ(s) exactly when √−g is on s: the two
Bochner integrals are both the volume or both 0. -/
theorem eq18_integrableOn_iff (φ : Pt → Pt) (s : Set Pt) (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ)
    (hs : MeasurableSet s) (hd : ∀ x ∈ s, DifferentiableAt ℝ φ x) (hi : Set.InjOn φ s)
    (hdet : ∀ x ∈ s, (jac φ x).det ≠ 0) (hg' : ∀ x ∈ s, ∀ σ τ, g' (φ x) σ τ = cov2 (jac φ x) (g x) σ τ) :
    IntegrableOn (fun x' => Real.sqrt (-(g' x').det)) (φ '' s) ↔
      IntegrableOn (fun x => Real.sqrt (-(g x).det)) s := by
  rw [integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs
    (fun x hx => (hd x hx).hasFDerivAt.hasFDerivWithinAt) hi]
  refine integrableOn_congr_fun (fun x hx => ?_) hs
  have e : g' (φ x) = Matrix.of (cov2 (jac φ x) (g x)) := by
    ext σ τ; simp only [of_apply]; exact hg' x hx σ τ
  simp only [smul_eq_mul]
  rw [det_fderiv φ x (hd x hx), e, mul_comm]
  exact (sqrt_cov2_mul (jac φ x) (g x) (hdet x hx)).2

/-- The region clause of `Eq18` is the Bochner integral, 0 for a density that is not integrable: for η on all of Pt, ∫
√−g = 0 while ∫⁻ √−g = ∞. -/
theorem eq18_bochner_totalizes :
    (∫ _ in (Set.univ : Set Pt), Real.sqrt (-eta4.det)) = 0 ∧
    ∫⁻ _ in (Set.univ : Set Pt), ENNReal.ofReal (Real.sqrt (-eta4.det)) = ⊤ := by
  have h : Real.sqrt (-eta4.det) = 1 := by
    have : eta4.det = -1 := by simp [eta4, det_diagonal, Fin.prod_univ_four]
    rw [this, neg_neg, Real.sqrt_one]
  have hv : (volume : Measure Pt) Set.univ = ⊤ := measure_univ_of_isAddLeftInvariant volume
  refine ⟨?_, ?_⟩
  · rw [h, setIntegral_const, Measure.real, hv]; simp
  · rw [h, ENNReal.ofReal_one, setLIntegral_const, hv, one_mul]

set_option maxRecDepth 4000 in
/-- With the orientation kept, det J > 0, the print's signed factor is right: √g′ = det(∂x/∂x′) √g and √−g′ =
det(∂x/∂x′) √−g. -/
theorem sqrt_cov2_oriented (J g : Matrix (Fin 4) (Fin 4) ℝ) (hJ : 0 < J.det) :
    Real.sqrt (Matrix.of (cov2 J g)).det = J⁻¹.det * Real.sqrt g.det ∧
    Real.sqrt (-(Matrix.of (cov2 J g)).det) = J⁻¹.det * Real.sqrt (-g.det) := by
  have hpos : 0 < J⁻¹.det := by rw [det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_pos.mpr hJ
  have h := sqrt_cov2 J g
  have habs : |J⁻¹.det| = J⁻¹.det := abs_of_nonneg (a := J⁻¹.det) hpos.le
  rw [habs] at h
  exact h

end Einstein1916.Grundlage
