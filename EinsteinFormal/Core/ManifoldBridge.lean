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

/-- Matrix-inverse identity for overlapping chart Jacobians: `J(e₂ → e₁) · J(e₁ → e₂) = 1`. -/
theorem chartJac_mul_inv (e₁ e₂ : atlas (Point n) M) {p : M}
    (hp₁ : p ∈ e₁.1.source) (hp₂ : p ∈ e₂.1.source) :
    chartJac e₂ e₁ p * chartJac e₁ e₂ p = (1 : Matrix (Fin n) (Fin n) ℝ) := by
  ext α μ
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hcomp := chartChangeLin_comp e₁ e₂ e₁ hp₁ hp₂ hp₁ (Pi.single μ (1 : ℝ))
  rw [chartChangeLin_self e₁ hp₁] at hcomp
  have happ : (chartChangeLin e₂ e₁ p (chartChangeLin e₁ e₂ p (Pi.single μ (1 : ℝ)))) α =
      (Pi.single μ (1 : ℝ) : Point n) α := congrFun hcomp α
  rw [chartChangeLin_apply] at happ
  have h1 : ∀ β : Fin n, (chartChangeLin e₁ e₂ p (Pi.single μ (1 : ℝ))) β = chartJac e₁ e₂ p β μ :=
    fun β => rfl
  simp_rw [h1] at happ
  rw [happ, Pi.single_apply]

end ManifoldBridge

/-! ## Affine Connections, Christoffel Transformation Law, Parallel Transport & Geodesics -/

section ManifoldConnection

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Point n) M]
  [IsManifold 𝓘(ℝ, Point n) 2 M]

/-- Coordinate Jacobian entry `J^α_μ(x) = ∂(e₂ ∘ e₁⁻¹)_α / ∂x_μ (x)` as a function of chart coordinates `x`. -/
noncomputable def chartJacAt (e₁ e₂ : atlas (Point n) M) (x : Point n) (α μ : Fin n) : ℝ :=
  (fderiv ℝ (e₂.1 ∘ e₁.1.symm) x (Pi.single μ (1 : ℝ))) α

theorem chartJacAt_at (e₁ e₂ : atlas (Point n) M) (p : M) (α μ : Fin n) :
    chartJacAt e₁ e₂ (e₁.1 p) α μ = chartJac e₁ e₂ p α μ := by
  unfold chartJacAt chartJac
  rw [chartChangeLin_eq_fderiv]; rfl

/-- Second-order chart transition Hessian `∂²(e₂ ∘ e₁⁻¹)_α / (∂x_μ ∂x_ν)` evaluated at `e₁ p`. -/
noncomputable def chartHess (e₁ e₂ : atlas (Point n) M) (p : M) (α μ ν : Fin n) : ℝ :=
  pderiv (fun x => chartJacAt e₁ e₂ x α μ) ν (e₁.1 p)

/-- An affine connection on a `C²` manifold `M`, specified by chart-indexed Christoffel symbols
`comp e x μ ν σ = Γ^σ_{μν}(x)` obeying Einstein's inhomogeneous transformation law (*Grundlage*, eq. (22))
on every chart overlap. -/
structure ChartConnection (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (Point n) M]
    [IsManifold 𝓘(ℝ, Point n) 2 M] where
  comp : atlas (Point n) M → Point n → Fin n → Fin n → Fin n → ℝ
  christoffel_law : ∀ (e₁ e₂ : atlas (Point n) M) (p : M), p ∈ e₁.1.source → p ∈ e₂.1.source →
    ∀ α μ ν : Fin n,
      ∑ σ : Fin n, chartJac e₁ e₂ p α σ * comp e₁ (e₁.1 p) μ ν σ =
        (∑ β : Fin n, ∑ γ : Fin n,
          chartJac e₁ e₂ p β μ * chartJac e₁ e₂ p γ ν * comp e₂ (e₂.1 p) β γ α) +
        chartHess e₁ e₂ p α μ ν

/-- Coordinate covariant derivative along a curve `γ` in chart `e`:
`(DV/dt)^σ = dV^σ/dt + Σ_{μ,ν} Γ^σ_{μν}(e(γ t)) V^μ (dx^ν/dt)`. -/
noncomputable def covDerivAlong (Γ : ChartConnection n M) (e : atlas (Point n) M)
    (γ : ℝ → M) (V : ℝ → Point n) (t : ℝ) (σ : Fin n) : ℝ :=
  deriv V t σ +
    ∑ μ : Fin n, ∑ ν : Fin n,
      Γ.comp e (e.1 (γ t)) μ ν σ * V t μ * deriv (fun s => e.1 (γ s)) t ν

/-- Coordinate covariant acceleration `a^σ = d²x^σ/dt² + Σ_{μ,ν} Γ^σ_{μν}(x) (dx^μ/dt)(dx^ν/dt)`
of a curve `γ` in chart `e` (vanishing iff `γ` satisfies the geodesic equation `geodesicRHS`). -/
noncomputable def covAccel (Γ : ChartConnection n M) (e : atlas (Point n) M)
    (γ : ℝ → M) (t : ℝ) (σ : Fin n) : ℝ :=
  covDerivAlong Γ e γ (fun s => deriv (fun u => e.1 (γ u)) s) t σ

private lemma transition_contDiffAt2 (e₁ e₂ : atlas (Point n) M) {p : M}
    (hp₁ : p ∈ e₁.1.source) (hp₂ : p ∈ e₂.1.source) :
    ContDiffAt ℝ 2 (e₂.1 ∘ e₁.1.symm) (e₁.1 p) := by
  have hc := (𝓘(ℝ, Point n)).contDiffWithinAt_extendCoordChange' (n := 2)
    (subset_maximalAtlas e₁.2) (subset_maximalAtlas e₂.2) hp₁ hp₂
  have heq : ((𝓘(ℝ, Point n)).extendCoordChange e₁.1 e₂.1 : Point n → Point n) = e₂.1 ∘ e₁.1.symm := by
    funext x
    simp [ModelWithCorners.extendCoordChange]
  rw [heq] at hc
  simpa only [OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe, range_id,
    contDiffWithinAt_univ, Function.comp_apply, id_eq] using hc

private lemma chartJacAt_differentiableAt (e₁ e₂ : atlas (Point n) M) {p : M}
    (hp₁ : p ∈ e₁.1.source) (hp₂ : p ∈ e₂.1.source) (α μ : Fin n) :
    DifferentiableAt ℝ (fun x => chartJacAt e₁ e₂ x α μ) (e₁.1 p) := by
  have hc := transition_contDiffAt2 e₁ e₂ hp₁ hp₂
  have hfd : DifferentiableAt ℝ (fderiv ℝ (e₂.1 ∘ e₁.1.symm)) (e₁.1 p) :=
    (hc.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hconst : DifferentiableAt ℝ (fun _ : Point n => (Pi.single μ (1 : ℝ) : Point n)) (e₁.1 p) :=
    differentiableAt_const _
  have happ : DifferentiableAt ℝ (fun x => fderiv ℝ (e₂.1 ∘ e₁.1.symm) x (Pi.single μ (1 : ℝ))) (e₁.1 p) :=
    hfd.clm_apply hconst
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) α).differentiableAt.comp _ happ

private lemma deriv_chartJacAt_comp (e₁ e₂ : atlas (Point n) M) (γ : ℝ → M) (t : ℝ)
    (he₁ : γ t ∈ e₁.1.source) (he₂ : γ t ∈ e₂.1.source)
    (hx₁ : DifferentiableAt ℝ (fun s => e₁.1 (γ s)) t) (α μ : Fin n) :
    HasDerivAt (fun s => chartJacAt e₁ e₂ (e₁.1 (γ s)) α μ)
      (∑ ν : Fin n, chartHess e₁ e₂ (γ t) α μ ν * deriv (fun s => e₁.1 (γ s)) t ν) t := by
  have hjd := chartJacAt_differentiableAt e₁ e₂ he₁ he₂ α μ
  have hcomp := hjd.hasFDerivAt.comp_hasDerivAt t hx₁.hasDerivAt
  have heq : ∑ ν : Fin n, chartHess e₁ e₂ (γ t) α μ ν * deriv (fun s => e₁.1 (γ s)) t ν =
      fderiv ℝ (fun x => chartJacAt e₁ e₂ x α μ) (e₁.1 (γ t)) (deriv (fun s => e₁.1 (γ s)) t) := by
    set v : Point n := deriv (fun s => e₁.1 (γ s)) t
    have hv : v = ∑ ν : Fin n, v ν • (Pi.single ν (1 : ℝ) : Point n) := by
      ext k; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [hv, map_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    rw [map_smul, smul_eq_mul, mul_comm]
    rfl
  rw [heq]
  exact hcomp

private lemma deriv_apply_eq {f : ℝ → Point n} {t : ℝ} (hf : DifferentiableAt ℝ f t) (α : Fin n) :
    deriv (fun s => f s α) t = deriv f t α := by
  have hpr : HasFDerivAt (fun v : Point n => v α) (ContinuousLinearMap.proj α) (f t) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) α).hasFDerivAt
  have hc := hpr.comp_hasDerivAt t hf.hasDerivAt
  exact hc.deriv

/-- Exact contravariant vector transformation of covariant derivatives along a curve `γ` under any
`C²` chart change `e₁ → e₂` (`DV₂/dt = J · (DV₁/dt)`). -/
theorem covDerivAlong_change (Γ : ChartConnection n M) (e₁ e₂ : atlas (Point n) M)
    (γ : ℝ → M) (V₁ V₂ : ℝ → Point n) (t : ℝ)
    (he₁ : γ t ∈ e₁.1.source) (he₂ : γ t ∈ e₂.1.source)
    (hγ_cont : ContinuousAt γ t)
    (hx₁ : DifferentiableAt ℝ (fun s => e₁.1 (γ s)) t)
    (hV₁ : DifferentiableAt ℝ V₁ t) (hV₂ : DifferentiableAt ℝ V₂ t)
    (hV_law : ∀ᶠ s in nhds t, ∀ α : Fin n,
      V₂ s α = ∑ μ : Fin n, chartJacAt e₁ e₂ (e₁.1 (γ s)) α μ * V₁ s μ)
    (α : Fin n) :
    covDerivAlong Γ e₂ γ V₂ t α =
      ∑ σ : Fin n, chartJac e₁ e₂ (γ t) α σ * covDerivAlong Γ e₁ γ V₁ t σ := by
  -- Velocity law dx₂/dt = J · dx₁/dt
  have hx₂_ev : (fun s => e₂.1 (γ s)) =ᶠ[nhds t] fun s => (e₂.1 ∘ e₁.1.symm) (e₁.1 (γ s)) := by
    have hmem : γ ⁻¹' e₁.1.source ∈ nhds t := hγ_cont.preimage_mem_nhds (e₁.1.open_source.mem_nhds he₁)
    filter_upwards [hmem] with s hs
    simp only [Function.comp_apply, e₁.1.left_inv hs]
  have hφ_diff : DifferentiableAt ℝ (e₂.1 ∘ e₁.1.symm) (e₁.1 (γ t)) :=
    (transition_contDiffAt2 e₁ e₂ he₁ he₂).differentiableAt (by norm_num)
  have hx₂_deriv : deriv (fun s => e₂.1 (γ s)) t =
      chartChangeLin e₁ e₂ (γ t) (deriv (fun s => e₁.1 (γ s)) t) := by
    have hc := (hφ_diff.hasFDerivAt.comp_hasDerivAt t hx₁.hasDerivAt).congr_of_eventuallyEq hx₂_ev
    rw [hc.deriv, chartChangeLin_eq_fderiv]
  have hx₂_comp : ∀ γi : Fin n,
      deriv (fun s => e₂.1 (γ s)) t γi =
        ∑ ν : Fin n, chartJac e₁ e₂ (γ t) γi ν * deriv (fun s => e₁.1 (γ s)) t ν := fun γi => by
    rw [hx₂_deriv, chartChangeLin_apply]
  have hV₂_at : ∀ β : Fin n, V₂ t β = ∑ μ : Fin n, chartJac e₁ e₂ (γ t) β μ * V₁ t μ := by
    intro β
    have hself := hV_law.self_of_nhds β
    simpa [chartJacAt_at] using hself
  -- Differentiate V₂ s α = ∑ μ, chartJacAt ... * V₁ s μ
  have hdV₂_α : deriv V₂ t α =
      (∑ μ : Fin n, chartJac e₁ e₂ (γ t) α μ * deriv V₁ t μ) +
      (∑ μ : Fin n, ∑ ν : Fin n,
        chartHess e₁ e₂ (γ t) α μ ν * V₁ t μ * deriv (fun s => e₁.1 (γ s)) t ν) := by
    rw [← deriv_apply_eq hV₂ α]
    have hsum_d : HasDerivAt
        (fun s => ∑ μ : Fin n, chartJacAt e₁ e₂ (e₁.1 (γ s)) α μ * V₁ s μ)
        (∑ μ : Fin n,
          ((∑ ν : Fin n, chartHess e₁ e₂ (γ t) α μ ν * deriv (fun s => e₁.1 (γ s)) t ν) * V₁ t μ +
            chartJacAt e₁ e₂ (e₁.1 (γ t)) α μ * deriv (fun s => V₁ s μ) t)) t := by
      refine HasDerivAt.fun_sum fun μ _ => ?_
      have hV₁μ : HasDerivAt (fun s => V₁ s μ) (deriv (fun s => V₁ s μ) t) t :=
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) μ).differentiableAt.comp t hV₁).hasDerivAt
      exact (deriv_chartJacAt_comp e₁ e₂ γ t he₁ he₂ hx₁ α μ).mul hV₁μ
    have hev_α : (fun s => V₂ s α) =ᶠ[nhds t]
        fun s => ∑ μ : Fin n, chartJacAt e₁ e₂ (e₁.1 (γ s)) α μ * V₁ s μ := by
      filter_upwards [hV_law] with s hs; exact hs α
    rw [(hsum_d.congr_of_eventuallyEq hev_α).deriv, Finset.sum_add_distrib, add_comm]
    congr 1
    · refine Finset.sum_congr rfl fun μ _ => ?_
      rw [chartJacAt_at, deriv_apply_eq hV₁ μ]
    · refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun ν _ => by ring
  -- Now compare both sides using Γ.christoffel_law
  unfold covDerivAlong
  rw [hdV₂_α]
  have hrhs_split :
      ∑ σ : Fin n, chartJac e₁ e₂ (γ t) α σ *
          (deriv V₁ t σ + ∑ μ : Fin n, ∑ ν : Fin n,
            Γ.comp e₁ (e₁.1 (γ t)) μ ν σ * V₁ t μ * deriv (fun s => e₁.1 (γ s)) t ν) =
      (∑ σ : Fin n, chartJac e₁ e₂ (γ t) α σ * deriv V₁ t σ) +
      (∑ μ : Fin n, ∑ ν : Fin n,
        (∑ σ : Fin n, chartJac e₁ e₂ (γ t) α σ * Γ.comp e₁ (e₁.1 (γ t)) μ ν σ) *
          V₁ t μ * deriv (fun s => e₁.1 (γ s)) t ν) := by
    simp_rw [mul_add, Finset.sum_add_distrib]
    congr 1
    calc ∑ σ : Fin n, chartJac e₁ e₂ (γ t) α σ *
            ∑ μ : Fin n, ∑ ν : Fin n,
              Γ.comp e₁ (e₁.1 (γ t)) μ ν σ * V₁ t μ * deriv (fun s => e₁.1 (γ s)) t ν
        = ∑ σ : Fin n, ∑ μ : Fin n, ∑ ν : Fin n,
            (chartJac e₁ e₂ (γ t) α σ * Γ.comp e₁ (e₁.1 (γ t)) μ ν σ) *
              V₁ t μ * deriv (fun s => e₁.1 (γ s)) t ν := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν _ => by ring
      _ = ∑ μ : Fin n, ∑ σ : Fin n, ∑ ν : Fin n,
            (chartJac e₁ e₂ (γ t) α σ * Γ.comp e₁ (e₁.1 (γ t)) μ ν σ) *
              V₁ t μ * deriv (fun s => e₁.1 (γ s)) t ν := Finset.sum_comm
      _ = ∑ μ : Fin n, ∑ ν : Fin n, ∑ σ : Fin n,
            (chartJac e₁ e₂ (γ t) α σ * Γ.comp e₁ (e₁.1 (γ t)) μ ν σ) *
              V₁ t μ * deriv (fun s => e₁.1 (γ s)) t ν :=
          Finset.sum_congr rfl fun μ _ => Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.sum_mul, Finset.sum_mul]
  rw [hrhs_split]
  simp_rw [Γ.christoffel_law e₁ e₂ (γ t) he₁ he₂ α]
  have hsplit2 :
      ∑ μ : Fin n, ∑ ν : Fin n,
          ((∑ β : Fin n, ∑ γi : Fin n,
              chartJac e₁ e₂ (γ t) β μ * chartJac e₁ e₂ (γ t) γi ν *
                Γ.comp e₂ (e₂.1 (γ t)) β γi α) +
            chartHess e₁ e₂ (γ t) α μ ν) * V₁ t μ * deriv (fun s => e₁.1 (γ s)) t ν =
      (∑ μ : Fin n, ∑ ν : Fin n,
          (∑ β : Fin n, ∑ γi : Fin n,
              chartJac e₁ e₂ (γ t) β μ * chartJac e₁ e₂ (γ t) γi ν *
                Γ.comp e₂ (e₂.1 (γ t)) β γi α) * V₁ t μ * deriv (fun s => e₁.1 (γ s)) t ν) +
      (∑ μ : Fin n, ∑ ν : Fin n,
          chartHess e₁ e₂ (γ t) α μ ν * V₁ t μ * deriv (fun s => e₁.1 (γ s)) t ν) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
  rw [hsplit2, add_assoc]
  congr 1
  rw [add_comm]
  congr 1
  -- Match the Γ₂ double sum with the 4-fold reindexed sum
  have hΓ2 :
      ∑ β : Fin n, ∑ γi : Fin n,
          Γ.comp e₂ (e₂.1 (γ t)) β γi α * V₂ t β * deriv (fun s => e₂.1 (γ s)) t γi =
      ∑ β : Fin n, ∑ γi : Fin n, ∑ μ : Fin n, ∑ ν : Fin n,
          (chartJac e₁ e₂ (γ t) β μ * chartJac e₁ e₂ (γ t) γi ν *
            Γ.comp e₂ (e₂.1 (γ t)) β γi α) * V₁ t μ * deriv (fun s => e₁.1 (γ s)) t ν := by
    refine Finset.sum_congr rfl fun β _ => Finset.sum_congr rfl fun γi _ => ?_
    rw [hV₂_at β, hx₂_comp γi]
    conv_lhs => arg 1; rw [Finset.mul_sum]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => by ring
  rw [hΓ2]
  calc ∑ β : Fin n, ∑ γi : Fin n, ∑ μ : Fin n, ∑ ν : Fin n,
          (chartJac e₁ e₂ (γ t) β μ * chartJac e₁ e₂ (γ t) γi ν *
            Γ.comp e₂ (e₂.1 (γ t)) β γi α) * V₁ t μ * deriv (fun s => e₁.1 (γ s)) t ν
      = ∑ β : Fin n, ∑ μ : Fin n, ∑ γi : Fin n, ∑ ν : Fin n,
          (chartJac e₁ e₂ (γ t) β μ * chartJac e₁ e₂ (γ t) γi ν *
            Γ.comp e₂ (e₂.1 (γ t)) β γi α) * V₁ t μ * deriv (fun s => e₁.1 (γ s)) t ν :=
        Finset.sum_congr rfl fun β _ => Finset.sum_comm
    _ = ∑ μ : Fin n, ∑ β : Fin n, ∑ γi : Fin n, ∑ ν : Fin n,
          (chartJac e₁ e₂ (γ t) β μ * chartJac e₁ e₂ (γ t) γi ν *
            Γ.comp e₂ (e₂.1 (γ t)) β γi α) * V₁ t μ * deriv (fun s => e₁.1 (γ s)) t ν :=
        Finset.sum_comm
    _ = ∑ μ : Fin n, ∑ β : Fin n, ∑ ν : Fin n, ∑ γi : Fin n,
          (chartJac e₁ e₂ (γ t) β μ * chartJac e₁ e₂ (γ t) γi ν *
            Γ.comp e₂ (e₂.1 (γ t)) β γi α) * V₁ t μ * deriv (fun s => e₁.1 (γ s)) t ν :=
        Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun β _ => Finset.sum_comm
    _ = ∑ μ : Fin n, ∑ ν : Fin n, ∑ β : Fin n, ∑ γi : Fin n,
          (chartJac e₁ e₂ (γ t) β μ * chartJac e₁ e₂ (γ t) γi ν *
            Γ.comp e₂ (e₂.1 (γ t)) β γi α) * V₁ t μ * deriv (fun s => e₁.1 (γ s)) t ν :=
        Finset.sum_congr rfl fun μ _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]
        refine Finset.sum_congr rfl fun β _ => ?_
        rw [Finset.sum_mul, Finset.sum_mul]

/-- Exact contravariant transformation of covariant curve acceleration (`a₂ = J · a₁`) under any `C²`
chart change `e₁ → e₂`. -/
theorem covAccel_change (Γ : ChartConnection n M) (e₁ e₂ : atlas (Point n) M)
    (γ : ℝ → M) (t : ℝ)
    (he₁ : γ t ∈ e₁.1.source) (he₂ : γ t ∈ e₂.1.source)
    (hγ_cont : ContinuousAt γ t)
    (hx₁ : ∀ᶠ s in nhds t, DifferentiableAt ℝ (fun u => e₁.1 (γ u)) s)
    (hx₁' : DifferentiableAt ℝ (fun s => deriv (fun u => e₁.1 (γ u)) s) t)
    (hx₂' : DifferentiableAt ℝ (fun s => deriv (fun u => e₂.1 (γ u)) s) t)
    (α : Fin n) :
    covAccel Γ e₂ γ t α =
      ∑ σ : Fin n, chartJac e₁ e₂ (γ t) α σ * covAccel Γ e₁ γ t σ := by
  have hvel_law : ∀ᶠ s in nhds t, ∀ β : Fin n,
      deriv (fun u => e₂.1 (γ u)) s β =
        ∑ μ : Fin n, chartJacAt e₁ e₂ (e₁.1 (γ s)) β μ * deriv (fun u => e₁.1 (γ u)) s μ := by
    have hmem₁ : ∀ᶠ s in nhds t, γ s ∈ e₁.1.source :=
      hγ_cont.preimage_mem_nhds (e₁.1.open_source.mem_nhds he₁)
    have hmem₂ : ∀ᶠ s in nhds t, γ s ∈ e₂.1.source :=
      hγ_cont.preimage_mem_nhds (e₂.1.open_source.mem_nhds he₂)
    filter_upwards [hmem₁, hmem₁.eventually_nhds, hmem₂, hx₁] with s hs₁ hs₁_ev hs₂ hds
    have hx₂_ev : (fun u => e₂.1 (γ u)) =ᶠ[nhds s] fun u => (e₂.1 ∘ e₁.1.symm) (e₁.1 (γ u)) := by
      filter_upwards [hs₁_ev] with u hu
      simp only [Function.comp_apply, e₁.1.left_inv hu]
    have hφd : DifferentiableAt ℝ (e₂.1 ∘ e₁.1.symm) (e₁.1 (γ s)) :=
      (transition_contDiffAt2 e₁ e₂ hs₁ hs₂).differentiableAt (by norm_num)
    have hd := ((hφd.hasFDerivAt.comp_hasDerivAt s hds.hasDerivAt).congr_of_eventuallyEq hx₂_ev).deriv
    intro β
    rw [hd, ← chartChangeLin_eq_fderiv, chartChangeLin_apply]
    simp_rw [chartJacAt_at]
  exact covDerivAlong_change Γ e₁ e₂ γ _ _ t he₁ he₂ hγ_cont hx₁.self_of_nhds hx₁' hx₂' hvel_law α

/-- Chart-independence of parallel transport along a curve `γ`: `DV/dt = 0` in chart `e₁` if and only if
`DV/dt = 0` in any overlapping chart `e₂`. -/
theorem parallelTransport_chart_indep (Γ : ChartConnection n M) (e₁ e₂ : atlas (Point n) M)
    (γ : ℝ → M) (V₁ V₂ : ℝ → Point n) (t : ℝ)
    (he₁ : γ t ∈ e₁.1.source) (he₂ : γ t ∈ e₂.1.source)
    (hγ_cont : ContinuousAt γ t)
    (hx₁ : DifferentiableAt ℝ (fun s => e₁.1 (γ s)) t)
    (hx₂ : DifferentiableAt ℝ (fun s => e₂.1 (γ s)) t)
    (hV₁ : DifferentiableAt ℝ V₁ t) (hV₂ : DifferentiableAt ℝ V₂ t)
    (hV₁₂ : ∀ᶠ s in nhds t, ∀ α : Fin n,
      V₂ s α = ∑ μ : Fin n, chartJacAt e₁ e₂ (e₁.1 (γ s)) α μ * V₁ s μ)
    (hV₂₁ : ∀ᶠ s in nhds t, ∀ σ : Fin n,
      V₁ s σ = ∑ β : Fin n, chartJacAt e₂ e₁ (e₂.1 (γ s)) σ β * V₂ s β) :
    (∀ σ : Fin n, covDerivAlong Γ e₁ γ V₁ t σ = 0) ↔
    (∀ α : Fin n, covDerivAlong Γ e₂ γ V₂ t α = 0) := by
  constructor
  · intro h1 α
    rw [covDerivAlong_change Γ e₁ e₂ γ V₁ V₂ t he₁ he₂ hγ_cont hx₁ hV₁ hV₂ hV₁₂ α]
    simp [h1]
  · intro h2 σ
    rw [covDerivAlong_change Γ e₂ e₁ γ V₂ V₁ t he₂ he₁ hγ_cont hx₂ hV₂ hV₁ hV₂₁ σ]
    simp [h2]

/-- Chart-independence of the geodesic equation on any `C²` smooth manifold `M`:
`γ` is a geodesic at `t` in chart `e₁` if and only if it is a geodesic at `t` in any overlapping chart `e₂`. -/
theorem geodesic_chart_indep (Γ : ChartConnection n M) (e₁ e₂ : atlas (Point n) M)
    (γ : ℝ → M) (t : ℝ)
    (he₁ : γ t ∈ e₁.1.source) (he₂ : γ t ∈ e₂.1.source)
    (hγ_cont : ContinuousAt γ t)
    (hx₁ : ∀ᶠ s in nhds t, DifferentiableAt ℝ (fun u => e₁.1 (γ u)) s)
    (hx₂ : ∀ᶠ s in nhds t, DifferentiableAt ℝ (fun u => e₂.1 (γ u)) s)
    (hx₁' : DifferentiableAt ℝ (fun s => deriv (fun u => e₁.1 (γ u)) s) t)
    (hx₂' : DifferentiableAt ℝ (fun s => deriv (fun u => e₂.1 (γ u)) s) t) :
    (∀ σ : Fin n, covAccel Γ e₁ γ t σ = 0) ↔ (∀ α : Fin n, covAccel Γ e₂ γ t α = 0) := by
  constructor
  · intro h1 α
    rw [covAccel_change Γ e₁ e₂ γ t he₁ he₂ hγ_cont hx₁ hx₁' hx₂' α]
    simp [h1]
  · intro h2 σ
    rw [covAccel_change Γ e₂ e₁ γ t he₂ he₁ hγ_cont hx₂ hx₂' hx₁' σ]
    simp [h2]

end ManifoldConnection

end EinsteinFormal.Core
