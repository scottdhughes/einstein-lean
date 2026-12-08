import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import EinsteinFormal.Core.CoordinateGR

/-!
# Mathlib Smooth-Manifold Bridge (`EinsteinFormal.Core.ManifoldBridge`)

Bridges Einstein's coordinate-based covariant `(0, 2)` tensor calculus (equation `(11)` of *Die Grundlage*, 1916)
and coordinate line-element energy `ds²/dλ² = g_{μν} (dx^μ/dλ)(dx^ν/dλ)` to Mathlib's intrinsic smooth-manifold
machinery (`ChartedSpace`, `IsManifold`, `TangentSpace`, `tangentBundleCore`, `mfderiv`).

Main results on any `C¹` `n`-manifold `M` modeled on `Point n = Fin n → ℝ`:
* `chartJac`: Jacobian matrix `∂(e₂ ∘ e₁⁻¹)_α / ∂x_μ (e₁ p)` of the chart transition at `p`.
* `coordVec`: representation of an intrinsic tangent vector `v : TangentSpace 𝓘(ℝ, Point n) p` in any chart `e`,
  proved to obey Einstein's contravariant transformation law `(7)` (`coordVec_change_apply`).
* `ChartCovTensor2`: chart-indexed `(0, 2)` tensor field obeying Einstein's covariant transformation law `(11)` on
  every chart overlap.
* `evalInChart_indep` & `toBilinearForm_eq_evalInChart`: every `ChartCovTensor2` canonically defines a
  chart-independent bilinear form on `TangentSpace 𝓘(ℝ, Point n) p`.
* `ofBilinearForm` + `toBilinearForm_ofBilinearForm` + `ofBilinearForm_toBilinearForm`: exact correspondence
  between coordinate-free bilinear form fields on `TangentSpace` and Einstein's chart-overlap `(11)` tensors.
* `coordVec_curveVelocity`, `curveEnergy_eq_intrinsic`, and `curveEnergy_chart_indep`: for every differentiable
  curve `γ : ℝ → M`, Einstein's coordinate quadratic form `g_{μν} (dx^μ/dλ)(dx^ν/dλ)` agrees across all charts
  containing `γ t` and equals the intrinsic `TangentSpace` pairing of `mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Point n) γ t 1`.
-/

namespace EinsteinFormal.Core

open Matrix Finset Set OpenPartialHomeomorph IsManifold
open scoped Manifold ContDiff Classical

section ManifoldBridge

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Point n) M]
  [IsManifold 𝓘(ℝ, Point n) 1 M]

/-- The tangent-bundle coordinate-change continuous linear map from chart `e₁` to chart `e₂` at `p : M`. -/
noncomputable def chartChangeLin (e₁ e₂ : atlas (Point n) M) (p : M) : Point n →L[ℝ] Point n :=
  (tangentBundleCore 𝓘(ℝ, Point n) M).coordChange e₁ e₂ p

/-- The `n × n` Jacobian matrix `∂(e₂ ∘ e₁⁻¹)_α / ∂x_μ` at `e₁ p`. -/
noncomputable def chartJac (e₁ e₂ : atlas (Point n) M) (p : M) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun α μ => (chartChangeLin e₁ e₂ p (Pi.single μ 1)) α

theorem chartChangeLin_apply (e₁ e₂ : atlas (Point n) M) (p : M) (v : Point n) (α : Fin n) :
    (chartChangeLin e₁ e₂ p v) α = ∑ μ : Fin n, chartJac e₁ e₂ p α μ * v μ := by
  have hv : v = ∑ μ : Fin n, v μ • (Pi.single μ (1 : ℝ) : Point n) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul]
  simp only [chartJac, Matrix.of_apply, mul_comm]

theorem chartChangeLin_self (e : atlas (Point n) M) {p : M} (hp : p ∈ e.1.source) (v : Point n) :
    chartChangeLin e e p v = v :=
  (tangentBundleCore 𝓘(ℝ, Point n) M).coordChange_self e p hp v

theorem chartChangeLin_comp (e₁ e₂ e₃ : atlas (Point n) M) {p : M}
    (hp₁ : p ∈ e₁.1.source) (hp₂ : p ∈ e₂.1.source) (hp₃ : p ∈ e₃.1.source) (v : Point n) :
    chartChangeLin e₂ e₃ p (chartChangeLin e₁ e₂ p v) = chartChangeLin e₁ e₃ p v :=
  (tangentBundleCore 𝓘(ℝ, Point n) M).coordChange_comp e₁ e₂ e₃ p ⟨⟨hp₁, hp₂⟩, hp₃⟩ v

theorem chartChangeLin_eq_fderiv (e₁ e₂ : atlas (Point n) M) (p : M) :
    chartChangeLin e₁ e₂ p = fderiv ℝ (e₂.1 ∘ e₁.1.symm) (e₁.1 p) := by
  unfold chartChangeLin
  rw [tangentBundleCore_coordChange]
  simp only [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, OpenPartialHomeomorph.extend_coe,
    OpenPartialHomeomorph.extend_coe_symm, range_id, fderivWithin_univ]
  rfl

/-- Coordinate representation of an intrinsic tangent vector `v : TangentSpace 𝓘(ℝ, Point n) p` in chart `e`. -/
noncomputable def coordVec (e : atlas (Point n) M) (p : M) (v : TangentSpace 𝓘(ℝ, Point n) p) : Point n :=
  chartChangeLin (achart (Point n) p) e p v

theorem coordVec_achart (p : M) (v : TangentSpace 𝓘(ℝ, Point n) p) :
    coordVec (achart (Point n) p) p v = v :=
  chartChangeLin_self (achart (Point n) p) (mem_chart_source (Point n) p) v

/-- Einstein's contravariant vector transformation law `(7)` between overlapping charts `e₁` and `e₂`. -/
theorem coordVec_change (e₁ e₂ : atlas (Point n) M) {p : M}
    (hp₁ : p ∈ e₁.1.source) (hp₂ : p ∈ e₂.1.source) (v : TangentSpace 𝓘(ℝ, Point n) p) :
    coordVec e₂ p v = chartChangeLin e₁ e₂ p (coordVec e₁ p v) :=
  (chartChangeLin_comp (achart (Point n) p) e₁ e₂ (mem_chart_source (Point n) p) hp₁ hp₂ v).symm

theorem coordVec_change_apply (e₁ e₂ : atlas (Point n) M) {p : M}
    (hp₁ : p ∈ e₁.1.source) (hp₂ : p ∈ e₂.1.source) (v : TangentSpace 𝓘(ℝ, Point n) p) (α : Fin n) :
    coordVec e₂ p v α = ∑ μ : Fin n, chartJac e₁ e₂ p α μ * coordVec e₁ p v μ := by
  rw [coordVec_change e₁ e₂ hp₁ hp₂ v, chartChangeLin_apply]

/-- A covariant `(0, 2)` tensor field on a smooth `n`-manifold `M` specified by coordinate matrices `comp e` in
each chart `e ∈ atlas (Point n) M`, obeying Einstein's `(11)` transformation law on every chart overlap. -/
structure ChartCovTensor2 (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Point n) M]
    [IsManifold 𝓘(ℝ, Point n) 1 M] where
  comp : atlas (Point n) M → Point n → Matrix (Fin n) (Fin n) ℝ
  cov2_law : ∀ (e₁ e₂ : atlas (Point n) M) (p : M), p ∈ e₁.1.source → p ∈ e₂.1.source →
    ∀ μ ν : Fin n,
      comp e₁ (e₁.1 p) μ ν =
        ∑ α : Fin n, ∑ β : Fin n, chartJac e₁ e₂ p α μ * chartJac e₁ e₂ p β ν * comp e₂ (e₂.1 p) α β

/-- Coordinate contraction `g_{μν} v^μ w^ν` of a `ChartCovTensor2` with two tangent vectors in chart `e`. -/
noncomputable def evalInChart (T : ChartCovTensor2 n M) (e : atlas (Point n) M) (p : M)
    (v w : TangentSpace 𝓘(ℝ, Point n) p) : ℝ :=
  ∑ μ : Fin n, ∑ ν : Fin n, T.comp e (e.1 p) μ ν * coordVec e p v μ * coordVec e p w ν

/-- Chart independence of the coordinate pairing `g_{μν} v^μ w^ν` under Einstein's `(11)` law. -/
theorem evalInChart_indep (T : ChartCovTensor2 n M) (e₁ e₂ : atlas (Point n) M) {p : M}
    (hp₁ : p ∈ e₁.1.source) (hp₂ : p ∈ e₂.1.source)
    (v w : TangentSpace 𝓘(ℝ, Point n) p) :
    evalInChart T e₁ p v w = evalInChart T e₂ p v w := by
  unfold evalInChart
  have hlhs :
      ∑ μ : Fin n, ∑ ν : Fin n, T.comp e₁ (e₁.1 p) μ ν * coordVec e₁ p v μ * coordVec e₁ p w ν
      = ∑ μ : Fin n, ∑ ν : Fin n, ∑ α : Fin n, ∑ β : Fin n,
          T.comp e₂ (e₂.1 p) α β * (chartJac e₁ e₂ p α μ * coordVec e₁ p v μ)
            * (chartJac e₁ e₂ p β ν * coordVec e₁ p w ν) := by
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
    rw [T.cov2_law e₁ e₂ p hp₁ hp₂ μ ν, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun β _ => by ring
  have hrhs :
      ∑ α : Fin n, ∑ β : Fin n, T.comp e₂ (e₂.1 p) α β * coordVec e₂ p v α * coordVec e₂ p w β
      = ∑ α : Fin n, ∑ β : Fin n, ∑ μ : Fin n, ∑ ν : Fin n,
          T.comp e₂ (e₂.1 p) α β * (chartJac e₁ e₂ p α μ * coordVec e₁ p v μ)
            * (chartJac e₁ e₂ p β ν * coordVec e₁ p w ν) := by
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [coordVec_change_apply e₁ e₂ hp₁ hp₂ v α, coordVec_change_apply e₁ e₂ hp₁ hp₂ w β]
    conv_lhs => arg 1; rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum]
  rw [hlhs, hrhs]
  calc ∑ μ : Fin n, ∑ ν : Fin n, ∑ α : Fin n, ∑ β : Fin n,
          T.comp e₂ (e₂.1 p) α β * (chartJac e₁ e₂ p α μ * coordVec e₁ p v μ)
            * (chartJac e₁ e₂ p β ν * coordVec e₁ p w ν)
      = ∑ μ : Fin n, ∑ α : Fin n, ∑ ν : Fin n, ∑ β : Fin n,
          T.comp e₂ (e₂.1 p) α β * (chartJac e₁ e₂ p α μ * coordVec e₁ p v μ)
            * (chartJac e₁ e₂ p β ν * coordVec e₁ p w ν) :=
        Finset.sum_congr rfl fun μ _ => Finset.sum_comm
    _ = ∑ α : Fin n, ∑ μ : Fin n, ∑ ν : Fin n, ∑ β : Fin n,
          T.comp e₂ (e₂.1 p) α β * (chartJac e₁ e₂ p α μ * coordVec e₁ p v μ)
            * (chartJac e₁ e₂ p β ν * coordVec e₁ p w ν) :=
        Finset.sum_comm
    _ = ∑ α : Fin n, ∑ μ : Fin n, ∑ β : Fin n, ∑ ν : Fin n,
          T.comp e₂ (e₂.1 p) α β * (chartJac e₁ e₂ p α μ * coordVec e₁ p v μ)
            * (chartJac e₁ e₂ p β ν * coordVec e₁ p w ν) :=
        Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun μ _ => Finset.sum_comm
    _ = ∑ α : Fin n, ∑ β : Fin n, ∑ μ : Fin n, ∑ ν : Fin n,
          T.comp e₂ (e₂.1 p) α β * (chartJac e₁ e₂ p α μ * coordVec e₁ p v μ)
            * (chartJac e₁ e₂ p β ν * coordVec e₁ p w ν) :=
        Finset.sum_congr rfl fun α _ => Finset.sum_comm

/-- Canonical intrinsic bilinear form on `TangentSpace 𝓘(ℝ, Point n) p` induced by a `ChartCovTensor2`. -/
noncomputable def ChartCovTensor2.toBilinearForm (T : ChartCovTensor2 n M) (p : M) :
    TangentSpace 𝓘(ℝ, Point n) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, Point n) p →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => evalInChart T (achart (Point n) p) p v w)
    (fun v₁ v₂ w => by
      simp only [evalInChart, coordVec_achart]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ν _ => by
        show T.comp (achart (Point n) p) ((achart (Point n) p).1 p) μ ν * (v₁ μ + v₂ μ) * w ν = _
        ring)
    (fun c v w => by
      simp only [evalInChart, coordVec_achart, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      refine Finset.sum_congr rfl fun ν _ => by
        show T.comp (achart (Point n) p) ((achart (Point n) p).1 p) μ ν * (c * v μ) * w ν = _
        ring)
    (fun v w₁ w₂ => by
      simp only [evalInChart, coordVec_achart]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ν _ => by
        show T.comp (achart (Point n) p) ((achart (Point n) p).1 p) μ ν * v μ * (w₁ ν + w₂ ν) = _
        ring)
    (fun c v w => by
      simp only [evalInChart, coordVec_achart, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      refine Finset.sum_congr rfl fun ν _ => by
        show T.comp (achart (Point n) p) ((achart (Point n) p).1 p) μ ν * v μ * (c * w ν) = _
        ring)

/-- In EVERY chart `e` containing `p`, the intrinsic bilinear form `T.toBilinearForm p` agrees with the
coordinate formula `evalInChart T e p`. -/
theorem toBilinearForm_eq_evalInChart (T : ChartCovTensor2 n M) (e : atlas (Point n) M) {p : M}
    (hp : p ∈ e.1.source) (v w : TangentSpace 𝓘(ℝ, Point n) p) :
    T.toBilinearForm p v w = evalInChart T e p v w :=
  evalInChart_indep T (achart (Point n) p) e (mem_chart_source (Point n) p) hp v w

/-- Explicit cast from coordinate vector `Point n` to `TangentSpace 𝓘(ℝ, Point n) p` (syntactically typed). -/
private def vecToTS (p : M) (v : Point n) : TangentSpace 𝓘(ℝ, Point n) p := v

/-- Helper: coordinate components of an intrinsic bilinear form field `B` in chart `e` at `x ∈ e.target`. -/
private noncomputable def ofBilinearFormComp
    (B : ∀ p : M, TangentSpace 𝓘(ℝ, Point n) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, Point n) p →ₗ[ℝ] ℝ)
    (e : atlas (Point n) M) (x : Point n) : Matrix (Fin n) (Fin n) ℝ :=
  if _ : x ∈ e.1.target then
    Matrix.of fun μ ν =>
      B (e.1.symm x)
        (vecToTS (e.1.symm x) (chartChangeLin e (achart (Point n) (e.1.symm x)) (e.1.symm x) (Pi.single μ 1)))
        (vecToTS (e.1.symm x) (chartChangeLin e (achart (Point n) (e.1.symm x)) (e.1.symm x) (Pi.single ν 1)))
  else 0

private lemma ofBilinearFormComp_at
    (B : ∀ p : M, TangentSpace 𝓘(ℝ, Point n) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, Point n) p →ₗ[ℝ] ℝ)
    (e : atlas (Point n) M) {p : M} (hp : p ∈ e.1.source) (μ ν : Fin n) :
    ofBilinearFormComp B e (e.1 p) μ ν =
      B p (vecToTS p (chartChangeLin e (achart (Point n) p) p (Pi.single μ 1)))
          (vecToTS p (chartChangeLin e (achart (Point n) p) p (Pi.single ν 1))) := by
  have ht : e.1 p ∈ e.1.target := e.1.map_source hp
  have hinv : e.1.symm (e.1 p) = p := e.1.left_inv hp
  simp only [ofBilinearFormComp, ht, ↓reduceDIte, Matrix.of_apply]
  generalize hq : e.1.symm (e.1 p) = q
  have hqp : q = p := hq ▸ hinv
  subst hqp
  rfl

/-- Converse construction: every intrinsic field of bilinear forms on `TangentSpace` produces a `ChartCovTensor2`
whose coordinate components obey Einstein's `(11)` transformation law on every chart overlap. -/
noncomputable def ofBilinearForm
    (B : ∀ p : M, TangentSpace 𝓘(ℝ, Point n) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, Point n) p →ₗ[ℝ] ℝ) :
    ChartCovTensor2 n M where
  comp := ofBilinearFormComp B
  cov2_law e₁ e₂ p hp₁ hp₂ μ ν := by
    rw [ofBilinearFormComp_at B e₁ hp₁ μ ν]
    have hch : ∀ k : Fin n,
        vecToTS p (chartChangeLin e₁ (achart (Point n) p) p (Pi.single k 1))
        = ∑ α : Fin n, chartJac e₁ e₂ p α k •
            vecToTS p (chartChangeLin e₂ (achart (Point n) p) p (Pi.single α 1)) := by
      intro k
      show chartChangeLin e₁ (achart (Point n) p) p (Pi.single k 1)
        = ∑ α : Fin n, chartJac e₁ e₂ p α k • chartChangeLin e₂ (achart (Point n) p) p (Pi.single α 1)
      rw [← chartChangeLin_comp e₁ e₂ (achart (Point n) p) hp₁ hp₂ (mem_chart_source (Point n) p)]
      have hvec : chartChangeLin e₁ e₂ p (Pi.single k 1)
          = ∑ α : Fin n, chartJac e₁ e₂ p α k • (Pi.single α (1 : ℝ) : Point n) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply, chartJac]
      rw [hvec, map_sum]
      refine Finset.sum_congr rfl fun α _ => map_smul _ _ _
    rw [hch μ, hch ν, map_sum (B p), LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [map_smul (B p), LinearMap.smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [map_smul, smul_eq_mul, ofBilinearFormComp_at B e₂ hp₂ α β]; ring

theorem toBilinearForm_ofBilinearForm
    (B : ∀ p : M, TangentSpace 𝓘(ℝ, Point n) p →ₗ[ℝ] TangentSpace 𝓘(ℝ, Point n) p →ₗ[ℝ] ℝ)
    (p : M) (v w : TangentSpace 𝓘(ℝ, Point n) p) :
    (ofBilinearForm B).toBilinearForm p v w = B p v w := by
  change evalInChart (ofBilinearForm B) (achart (Point n) p) p v w = B p v w
  unfold evalInChart
  have hp : p ∈ (achart (Point n) p).1.source := mem_chart_source (Point n) p
  simp only [ofBilinearForm, ofBilinearFormComp_at B (achart (Point n) p) hp,
    coordVec_achart, chartChangeLin_self _ hp]
  have hv : v = ∑ μ : Fin n, (v μ) • vecToTS p (Pi.single μ (1 : ℝ)) := by
    let v' : Point n := v
    have hv' : v' = ∑ μ : Fin n, (v' μ) • (Pi.single μ (1 : ℝ) : Point n) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    exact hv'
  have hw : w = ∑ ν : Fin n, (w ν) • vecToTS p (Pi.single ν (1 : ℝ)) := by
    let w' : Point n := w
    have hw' : w' = ∑ ν : Fin n, (w' ν) • (Pi.single ν (1 : ℝ) : Point n) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    exact hw'
  conv_rhs => rw [hv, hw]
  rw [map_sum (B p), LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [map_smul (B p), LinearMap.smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [map_smul, smul_eq_mul]; ring

theorem ofBilinearForm_toBilinearForm (T : ChartCovTensor2 n M) (e : atlas (Point n) M) {p : M}
    (hp : p ∈ e.1.source) :
    (ofBilinearForm T.toBilinearForm).comp e (e.1 p) = T.comp e (e.1 p) := by
  ext μ ν
  change ofBilinearFormComp T.toBilinearForm e (e.1 p) μ ν = T.comp e (e.1 p) μ ν
  rw [ofBilinearFormComp_at T.toBilinearForm e hp μ ν, toBilinearForm_eq_evalInChart T e hp]
  unfold evalInChart coordVec vecToTS
  have hret : ∀ k : Fin n,
      chartChangeLin (achart (Point n) p) e p (chartChangeLin e (achart (Point n) p) p (Pi.single k 1))
      = Pi.single k 1 := fun k => by
    rw [chartChangeLin_comp e (achart (Point n) p) e hp (mem_chart_source (Point n) p) hp,
        chartChangeLin_self e hp]
  simp only [hret μ, hret ν, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-! ## Curve velocity and chart-independence of Einstein's `ds²/dλ²` -/

/-- Intrinsic tangent velocity `dγ/dt(t) = mfderiv γ t 1 ∈ TangentSpace 𝓘(ℝ, Point n) (γ t)` of a curve `γ : ℝ → M`. -/
noncomputable def curveVelocity (γ : ℝ → M) (t : ℝ) : TangentSpace 𝓘(ℝ, Point n) (γ t) :=
  mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, Point n) γ t (1 : ℝ)

/-- In any chart `e` containing `γ t`, the coordinate components of `curveVelocity γ t` equal the ordinary
coordinate derivative `d(e ∘ γ)/dt(t)`. -/
theorem coordVec_curveVelocity (γ : ℝ → M) (t : ℝ) (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Point n) γ t)
    (e : atlas (Point n) M) (he : γ t ∈ e.1.source) :
    coordVec e (γ t) (curveVelocity γ t) = deriv (fun s => e.1 (γ s)) t := by
  have hdiff_ach : DifferentiableAt ℝ (chartAt (Point n) (γ t) ∘ γ) t := by
    have h1 := ((mdifferentiableAt_iff γ t).mp hγ).2
    simpa [writtenInExtChartAt, extChartAt, differentiableWithinAt_univ] using h1
  have hmf : curveVelocity γ t = deriv (fun s => chartAt (Point n) (γ t) (γ s)) t := by
    unfold curveVelocity mfderiv
    simp only [hγ, ↓reduceIte, modelWithCornersSelf_coe, range_id, fderivWithin_univ]
    change fderiv ℝ (chartAt (Point n) (γ t) ∘ γ) t 1 = deriv (fun s => chartAt (Point n) (γ t) (γ s)) t
    exact hdiff_ach.hasFDerivAt.hasDerivAt.deriv.symm
  unfold coordVec
  rw [hmf, chartChangeLin_eq_fderiv]
  have htrans_diff : DifferentiableAt ℝ (e.1 ∘ (chartAt (Point n) (γ t)).symm) (chartAt (Point n) (γ t) (γ t)) := by
    have hc := (𝓘(ℝ, Point n)).contDiffWithinAt_extendCoordChange' (n := 1)
      (subset_maximalAtlas (achart (Point n) (γ t)).2) (subset_maximalAtlas e.2)
      (mem_chart_source (Point n) (γ t)) he
    have hd := hc.differentiableWithinAt one_ne_zero
    simp only [modelWithCornersSelf_coe, OpenPartialHomeomorph.extend_coe, range_id,
      differentiableWithinAt_univ] at hd
    exact hd
  have hchain : HasDerivAt ((e.1 ∘ (chartAt (Point n) (γ t)).symm) ∘ (chartAt (Point n) (γ t) ∘ γ))
      (fderiv ℝ (e.1 ∘ (chartAt (Point n) (γ t)).symm) (chartAt (Point n) (γ t) (γ t))
        (deriv (fun s => chartAt (Point n) (γ t) (γ s)) t)) t := by
    exact htrans_diff.hasFDerivAt.comp_hasDerivAt t hdiff_ach.hasDerivAt
  have hev : ((e.1 ∘ (chartAt (Point n) (γ t)).symm) ∘ (chartAt (Point n) (γ t) ∘ γ))
      =ᶠ[nhds t] fun s => e.1 (γ s) := by
    have hmem : γ ⁻¹' (chartAt (Point n) (γ t)).source ∈ nhds t :=
      hγ.continuousAt.preimage_mem_nhds
        ((chartAt (Point n) (γ t)).open_source.mem_nhds (mem_chart_source (Point n) (γ t)))
    filter_upwards [hmem] with s hs
    simp only [Function.comp_apply, (chartAt (Point n) (γ t)).left_inv hs]
  exact (hchain.congr_of_eventuallyEq hev.symm).deriv.symm

/-- Einstein's coordinate line-element energy `g_{μν} (dx^μ/dλ)(dx^ν/dλ)` in any chart `e` containing `γ t` equals
the intrinsic `TangentSpace` pairing of `curveVelocity γ t`. -/
theorem curveEnergy_eq_intrinsic (T : ChartCovTensor2 n M) (γ : ℝ → M) (t : ℝ)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Point n) γ t)
    (e : atlas (Point n) M) (he : γ t ∈ e.1.source) :
    ∑ μ : Fin n, ∑ ν : Fin n,
        T.comp e (e.1 (γ t)) μ ν * deriv (fun s => e.1 (γ s)) t μ * deriv (fun s => e.1 (γ s)) t ν
      = T.toBilinearForm (γ t) (curveVelocity γ t) (curveVelocity γ t) := by
  rw [toBilinearForm_eq_evalInChart T e he]
  unfold evalInChart
  rw [coordVec_curveVelocity γ t hγ e he]

/-- Coordinate invariance of Einstein's `ds²/dλ²` across any two overlapping charts on a smooth manifold `M`. -/
theorem curveEnergy_chart_indep (T : ChartCovTensor2 n M) (γ : ℝ → M) (t : ℝ)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Point n) γ t)
    (e₁ e₂ : atlas (Point n) M) (he₁ : γ t ∈ e₁.1.source) (he₂ : γ t ∈ e₂.1.source) :
    ∑ μ : Fin n, ∑ ν : Fin n,
        T.comp e₁ (e₁.1 (γ t)) μ ν * deriv (fun s => e₁.1 (γ s)) t μ * deriv (fun s => e₁.1 (γ s)) t ν
      = ∑ μ : Fin n, ∑ ν : Fin n,
        T.comp e₂ (e₂.1 (γ t)) μ ν * deriv (fun s => e₂.1 (γ s)) t μ * deriv (fun s => e₂.1 (γ s)) t ν := by
  rw [curveEnergy_eq_intrinsic T γ t hγ e₁ he₁, curveEnergy_eq_intrinsic T γ t hγ e₂ he₂]

end ManifoldBridge

end EinsteinFormal.Core
