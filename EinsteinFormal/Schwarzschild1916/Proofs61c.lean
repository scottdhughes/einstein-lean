import EinsteinFormal.Schwarzschild1916.Statements61c
import EinsteinFormal.Schwarzschild1916.Proofs61b
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Proofs for Schwarzschild Geometric Vacuum Transport & Signature Covariance, leg 61c

Proves `EqGeometricVacuumTransport` (`EinsteinFormal.Schwarzschild1916.Statements61c`) **purely by geometric
curvature pullback** from `gEF α` (leg 61b, `eqEddingtonFinkelsteinRegular`) via `Core.Interop`:
* Project imports are `Statements61c` and `Proofs61b` ONLY (never `Proofs61`, never differentiating `gSchw` directly to compute
  its Ricci tensor; `Mathlib.Analysis.SpecialFunctions.Log.Deriv` supplies `log` derivatives).
* Derives `ricci (gSchw α) x = 0`, `ricciScalar (gSchw α) x = 0`, and `einsteinTensor (gSchw α) x = 0` across
  `schwExtDomain α x` using `pullbackMetric_ricci`, `pullbackMetric_ricciScalar`, and `pullbackMetric_einsteinTensor`.
* Transports vacuum identically to the time-first `(+,-,-,-)` convention (`einsteinToPhysLib (gEF α)`) and MTW
  `(-,+,+,+)` (`einsteinToMTW (gSchw α)`).
-/

set_option autoImplicit false

namespace Einstein1916.Schwarzschild

open Matrix Finset Set Filter Topology
open EinsteinFormal.Core

private lemma proj4_contDiffAt {k : ℕ∞} (i : Fin 4) (x : Point 4) :
    ContDiffAt ℝ k (fun z : Point 4 => z i) x :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).contDiff.contDiffAt

private lemma isOpen_schwExtDomain (α : ℝ) : IsOpen {x : Point 4 | schwExtDomain α x} := by
  have h0 : IsOpen {x : Point 4 | 0 < α} := isOpen_const
  have h1 : IsOpen {x : Point 4 | α < x 0} := isOpen_Ioi.preimage (continuous_apply 0)
  have h2 : IsOpen {x : Point 4 | Real.sin (x 1) ≠ 0} :=
    isOpen_ne_fun (Real.continuous_sin.comp (continuous_apply 1)) continuous_const
  exact h0.inter (h1.inter h2)

private lemma contDiffAt_gEF (α : ℝ) (y : Point 4) (hr : y 0 ≠ 0) (a b : Fin 4) :
    ContDiffAt ℝ 2 (fun w => gEF α w a b) y := by
  have hx0 : ContDiffAt ℝ 2 (fun w : Point 4 => w 0) y := proj4_contDiffAt 0 y
  have hx1 : ContDiffAt ℝ 2 (fun w : Point 4 => w 1) y := proj4_contDiffAt 1 y
  fin_cases a <;> fin_cases b <;> simp [gEF]
  all_goals
    first
    | exact contDiffAt_const
    | exact (hx0.pow 2).neg
    | exact ((hx0.pow 2).mul ((hx1.sin).pow 2)).neg
    | exact contDiffAt_const.sub (contDiffAt_const.div hx0 hr)

private lemma contDiffAt_efCoordMapExt (α : ℝ) (x : Point 4) (hα : 0 < α) (hr : α < x 0) (a : Fin 4) :
    ContDiffAt ℝ 3 (fun z => efCoordMapExt α z a) x := by
  have hx0 : ContDiffAt ℝ 3 (fun z : Point 4 => z 0) x := proj4_contDiffAt 0 x
  have hlin : ContDiffAt ℝ 3 (fun z : Point 4 => z 0 / α - 1) x :=
    (hx0.div_const α).sub contDiffAt_const
  have hne : x 0 / α - 1 ≠ 0 := by
    have : 1 < x 0 / α := (one_lt_div hα).mpr hr
    linarith
  have hlog : ContDiffAt ℝ 3 (fun z : Point 4 => Real.log (z 0 / α - 1)) x :=
    hlin.log hne
  fin_cases a
  · exact proj4_contDiffAt 0 x
  · exact proj4_contDiffAt 1 x
  · exact proj4_contDiffAt 2 x
  · exact ((proj4_contDiffAt 3 x).add hx0).add (contDiffAt_const.mul hlog)

private lemma det_efJac (α : ℝ) (x : Point 4) : (efJac α x).det = 1 := by
  rw [Matrix.det_succ_row_zero]
  simp [efJac, Fin.sum_univ_four, Matrix.submatrix_apply, Matrix.det_fin_three]

private lemma gSchw_symm (α : ℝ) (z : Point 4) (a b : Fin 4) : gSchw α z a b = gSchw α z b a := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma contDiffAt_gSchw (α : ℝ) (x : Point 4) (hα : 0 < α) (hr : α < x 0) (a b : Fin 4) :
    ContDiffAt ℝ 2 (fun z => gSchw α z a b) x := by
  have hx0 : ContDiffAt ℝ 2 (fun z : Point 4 => z 0) x := proj4_contDiffAt 0 x
  have hx1 : ContDiffAt ℝ 2 (fun z : Point 4 => z 1) x := proj4_contDiffAt 1 x
  have hr0 : x 0 ≠ 0 := (lt_trans hα hr).ne'
  have h1sub_ne : 1 - α / x 0 ≠ 0 := by
    have : α / x 0 < 1 := (div_lt_one (lt_trans hα hr)).mpr hr
    linarith
  have h1sub : ContDiffAt ℝ 2 (fun z : Point 4 => 1 - α / z 0) x :=
    contDiffAt_const.sub (contDiffAt_const.div hx0 hr0)
  fin_cases a <;> fin_cases b <;> simp [gSchw]
  all_goals
    first
    | exact contDiffAt_const
    | exact h1sub
    | exact (h1sub.inv h1sub_ne).neg
    | exact (hx0.pow 2).neg
    | exact ((hx0.pow 2).mul ((hx1.sin).pow 2)).neg

private lemma schw_pullback_part1 :
    ∀ α : ℝ, ∀ x : Point 4, schwExtDomain α x →
      pullbackMetric (efCoordMapExt α) (gEF α) =ᶠ[𝓝 x] gSchw α ∧
      (∀ μ ν : Fin 4, ricci (gSchw α) x μ ν = 0) ∧
      ricciScalar (gSchw α) x = 0 ∧
      (∀ μ ν : Fin 4, einsteinTensor (gSchw α) x μ ν = 0) := by
  intro α x hx
  rcases hx with ⟨hα, hr, hsin⟩
  have hev_pull : pullbackMetric (efCoordMapExt α) (gEF α) =ᶠ[𝓝 x] gSchw α := by
    filter_upwards [(isOpen_schwExtDomain α).mem_nhds ⟨hα, hr, hsin⟩] with z hz
    rcases hz with ⟨hαz, hrz, _⟩
    have h1 := eqEddingtonFinkelsteinRegular.1 α z hαz hrz
    have hJ : coordJac (efCoordMapExt α) z = efJac α z := by
      ext a μ
      exact h1.1 a μ
    dsimp only [pullbackMetric]
    rw [hJ]
    exact h1.2
  have hEF_chart : efChart (efCoordMapExt α x) := by
    refine ⟨lt_trans hα hr, hsin⟩
  have hEF_vac := (eqEddingtonFinkelsteinRegular.2 α (efCoordMapExt α x)).2.2 hEF_chart
  have hsym : ∀ᶠ w in 𝓝 (efCoordMapExt α x), ∀ a b, gEF α w a b = gEF α w b a :=
    Filter.Eventually.of_forall fun w a b => (eqEddingtonFinkelsteinRegular.2 α w).1 a b
  have hg_cd : ∀ a b, ContDiffAt ℝ 2 (fun w => gEF α w a b) (efCoordMapExt α x) :=
    contDiffAt_gEF α (efCoordMapExt α x) hEF_chart.1.ne'
  have hg_det : IsUnit (gEF α (efCoordMapExt α x)).det :=
    isUnit_iff_ne_zero.mpr hEF_vac.1
  have hφ3 : ∀ a, ContDiffAt ℝ 3 (fun z => efCoordMapExt α z a) x :=
    contDiffAt_efCoordMapExt α x hα hr
  have hJ_eq : coordJac (efCoordMapExt α) x = efJac α x := by
    ext a μ
    exact (eqEddingtonFinkelsteinRegular.1 α x hα hr).1 a μ
  have hJ_det : IsUnit (coordJac (efCoordMapExt α) x).det := by
    rw [hJ_eq, det_efJac]
    exact isUnit_one
  refine ⟨hev_pull, ?_, ?_, ?_⟩
  · intro μ ν
    rw [← ricci_congr_nhds hev_pull μ ν,
      pullbackMetric_ricci (efCoordMapExt α) (gEF α) x hsym hg_cd hg_det hφ3 hJ_det μ ν]
    simp [hEF_vac.2.2.1]
  · rw [← ricciScalar_congr_nhds hev_pull,
      pullbackMetric_ricciScalar (efCoordMapExt α) (gEF α) x hsym hg_cd hg_det hφ3 hJ_det]
    exact hEF_vac.2.2.2.1
  · intro μ ν
    rw [← einsteinTensor_congr_nhds hev_pull μ ν,
      pullbackMetric_einsteinTensor (efCoordMapExt α) (gEF α) x hsym hg_cd hg_det hφ3 hJ_det μ ν]
    simp [hEF_vac.2.2.2.2]

/-- Main theorem proving `EqGeometricVacuumTransport` (`EinsteinFormal.Schwarzschild1916.Statements61c`). -/
theorem eqGeometricVacuumTransport : EqGeometricVacuumTransport := by
  refine ⟨schw_pullback_part1, ?_, ?_⟩
  · intro α y hy μ ν
    have hEF_vac := (eqEddingtonFinkelsteinRegular.2 α (timePerm03.mulVec y)).2.2 hy
    have hsym : ∀ᶠ w in 𝓝 (timePerm03.mulVec y), ∀ a b, gEF α w a b = gEF α w b a :=
      Filter.Eventually.of_forall fun w a b => (eqEddingtonFinkelsteinRegular.2 α w).1 a b
    have hg_cd : ∀ a b, ContDiffAt ℝ 2 (fun w => gEF α w a b) (timePerm03.mulVec y) :=
      contDiffAt_gEF α (timePerm03.mulVec y) hy.1.ne'
    have hg_det : IsUnit (gEF α (timePerm03.mulVec y)).det :=
      isUnit_iff_ne_zero.mpr hEF_vac.1
    rw [einsteinToPhysLib_einsteinTensor (gEF α) y hsym hg_cd hg_det μ ν]
    simp [hEF_vac.2.2.2.2]
  · intro α y hy μ ν
    rcases schw_pullback_part1 α (timePerm03.mulVec y) hy with ⟨hev_pull, _, _, hG0⟩
    rcases hy with ⟨hα, hr, _hsin⟩
    have hsym : ∀ᶠ w in 𝓝 (timePerm03.mulVec y), ∀ a b, gSchw α w a b = gSchw α w b a :=
      Filter.Eventually.of_forall fun w a b => gSchw_symm α w a b
    have hg_cd : ∀ a b, ContDiffAt ℝ 2 (fun w => gSchw α w a b) (timePerm03.mulVec y) :=
      contDiffAt_gSchw α (timePerm03.mulVec y) hα hr
    have hEF_det : (gEF α (efCoordMapExt α (timePerm03.mulVec y))).det ≠ 0 :=
      ((eqEddingtonFinkelsteinRegular.2 α (efCoordMapExt α (timePerm03.mulVec y))).2.2
        ⟨lt_trans hα hr, _hsin⟩).1
    have hJ_det : (coordJac (efCoordMapExt α) (timePerm03.mulVec y)).det = 1 := by
      have hJ_eq : coordJac (efCoordMapExt α) (timePerm03.mulVec y) = efJac α (timePerm03.mulVec y) := by
        ext a m
        exact (eqEddingtonFinkelsteinRegular.1 α (timePerm03.mulVec y) hα hr).1 a m
      rw [hJ_eq, det_efJac]
    have hg_det : IsUnit (gSchw α (timePerm03.mulVec y)).det := by
      rw [← hev_pull.self_of_nhds, pullbackMetric, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
        hJ_det, one_mul, mul_one]
      exact isUnit_iff_ne_zero.mpr hEF_det
    rw [einsteinToMTW_einsteinTensor (gSchw α) y hsym hg_cd hg_det μ ν]
    simp [hG0]

end Einstein1916.Schwarzschild
