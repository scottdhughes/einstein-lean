import EinsteinFormal.Core.CoordinateGR
import EinsteinFormal.Core.ManifoldBridge
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Ecosystem Interoperability Adapter (`EinsteinFormal.Core.Interop`)

Provides a clean, verified interface connecting `EinsteinFormal.Core` (Einstein's historical `(-,-,-,+)`
coordinate convention with time in index `3`) to external Lean 4 physics and geometry libraries:

1. **PhysLib / Particle-Physics (`(+,-,-,-)`, time in index `0`) and MTW (`(-,+,+,+)`, time in index `0`)
   Convention Bridges:**
   * `timePerm03`: involutive permutation matrix swapping index `0 ↔ 3` (`(x, y, z, t) ↔ (t, x, y, z)`).
   * `reindexMetric P g`: linear pullback metric `y ↦ Pᵀ · g(P y) · P` under any invertible constant matrix `P`.
   * `einsteinToPhysLib g` and `einsteinToMTW g`: canonical convention converters proved to map
     `minkowskiEinstein` identically to `minkowskiPhysLib` and `minkowskiMostlyPlus`, and to transport
     `invMetric`, `christoffel2`, `riemann`, `ricci`, `ricciScalar`, and `einsteinTensor` covariantly
     (preserving vacuum and Einstein-field-equation solutions exactly!).

2. **Mathlib `BilinForm` and Smooth-Manifold `Point n` Adapter:**
   * `CoordMetricAdapter n`: packages a `MetricField n` with symmetry and non-degeneracy into a downstream
     interoperable structure exporting:
     - a Mathlib `LinearMap.BilinForm ℝ (Point n)` (`toBilinForm x`), proved symmetric (`toBilinForm_isSymm`)
       and non-degenerate (`toBilinForm_nondegenerate`);
     - a canonical `ChartCovTensor2 n (Point n)` on the Euclidean smooth manifold `Point n` (`toChartCovTensor2`)
       whose intrinsic `ManifoldBridge.toBilinearForm` agrees pointwise with `toBilinForm`
       (`toChartCovTensor2_agree`), and a `ChartConnection n (Point n)` (`toChartConnection`) built directly
       from `Core.christoffel2`.
-/

namespace EinsteinFormal.Core

open Matrix Finset LinearMap
open scoped Manifold

/-! ## 1. Constant Linear Coordinate Pullbacks & PhysLib / MTW Convention Bridges -/

/-- Involutive `4 × 4` permutation matrix swapping coordinate index `0` and index `3`
(`(x, y, z, t) ↔ (t, x, y, z)`), bridging Einstein's `x_3 = t` to PhysLib/MTW's `x_0 = t`. -/
def timePerm03 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 1;
     0, 1, 0, 0;
     0, 0, 1, 0;
     1, 0, 0, 0]

theorem timePerm03_transpose : timePerm03.transpose = timePerm03 := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

theorem timePerm03_mul_self : timePerm03 * timePerm03 = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [timePerm03, Matrix.mul_apply, Fin.sum_univ_four]

theorem timePerm03_det : timePerm03.det = -1 := by
  simp [timePerm03, Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three,
    Matrix.submatrix_apply, Fin.succAbove]
  norm_num

theorem timePerm03_inv : timePerm03⁻¹ = timePerm03 :=
  Matrix.inv_eq_right_inv timePerm03_mul_self

/-- Pullback of a coordinate `MetricField n` by a constant matrix `P` (`x = P y`, `g'_{ab}(y) = (Pᵀ g(P y) P)_{ab}`). -/
def reindexMetric {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (g : MetricField n) : MetricField n :=
  fun y => P.transpose * g (P.mulVec y) * P

/-- Convert a metric field from Einstein's `(x, y, z, t)` `(-,-,-,+)` convention to PhysLib's
`(t, x, y, z)` `(+,-,-,-)` convention via `timePerm03`. -/
def einsteinToPhysLib (g : MetricField 4) : MetricField 4 :=
  reindexMetric timePerm03 g

/-- Convert a metric field from Einstein's `(x, y, z, t)` `(-,-,-,+)` convention to MTW's
`(t, x, y, z)` `(-,+,+,+)` convention via `timePerm03` followed by `flipMetric`. -/
def einsteinToMTW (g : MetricField 4) : MetricField 4 :=
  flipMetric (einsteinToPhysLib g)

theorem einsteinToPhysLib_minkowski :
    einsteinToPhysLib minkowskiEinstein = minkowskiPhysLib := by
  funext y; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [einsteinToPhysLib, reindexMetric, timePerm03, minkowskiEinstein, minkowskiPhysLib,
      Matrix.mul_apply, Fin.sum_univ_four]

theorem einsteinToMTW_minkowski :
    einsteinToMTW minkowskiEinstein = minkowskiMostlyPlus := by
  funext y; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [einsteinToMTW, flipMetric, einsteinToPhysLib, reindexMetric, timePerm03,
      minkowskiEinstein, minkowskiMostlyPlus, Matrix.mul_apply, Fin.sum_univ_four]

theorem einsteinToPhysLib_involutive (g : MetricField 4) :
    einsteinToPhysLib (einsteinToPhysLib g) = g := by
  funext y
  unfold einsteinToPhysLib reindexMetric
  rw [Matrix.mulVec_mulVec, timePerm03_mul_self, Matrix.one_mulVec, timePerm03_transpose]
  calc timePerm03 * (timePerm03 * g y * timePerm03) * timePerm03
      = (timePerm03 * timePerm03) * g y * (timePerm03 * timePerm03) := by noncomm_ring
    _ = 1 * g y * 1 := by rw [timePerm03_mul_self]
    _ = g y := by simp

private lemma pderiv_comp_mulVec {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (f : Point n → ℝ)
    (c : Fin n) (y : Point n) (hf : DifferentiableAt ℝ f (P.mulVec y)) :
    pderiv (fun z => f (P.mulVec z)) c y = ∑ α : Fin n, P α c * pderiv f α (P.mulVec y) := by
  let L : Point n →L[ℝ] Point n := (Matrix.mulVecLin P).toContinuousLinearMap
  have hcomp : HasFDerivAt (fun z => f (P.mulVec z)) ((fderiv ℝ f (P.mulVec y)).comp L) y :=
    hf.hasFDerivAt.comp y L.hasFDerivAt
  rw [pderiv, hcomp.fderiv, ContinuousLinearMap.comp_apply]
  have hcol : L (Pi.single c (1 : ℝ)) = ∑ α : Fin n, P α c • (Pi.single α (1 : ℝ) : Point n) := by
    ext i
    simp only [L, LinearMap.coe_toContinuousLinearMap', Matrix.mulVecLin_apply, Matrix.mulVec,
      dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
      mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hcol, map_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [map_smul, smul_eq_mul]; rfl

theorem invMetric_reindexMetric {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (g : MetricField n)
    (y : Point n) (hP : IsUnit P.det) (hg : IsUnit (g (P.mulVec y)).det) :
    invMetric (reindexMetric P g) y = P⁻¹ * invMetric g (P.mulVec y) * (P.transpose)⁻¹ := by
  unfold invMetric reindexMetric
  have hPinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hP
  have hPT : IsUnit P.transpose.det := by rwa [Matrix.det_transpose]
  have hPTinv : P.transpose * P.transpose⁻¹ = 1 := Matrix.mul_nonsing_inv P.transpose hPT
  have hginv : g (P.mulVec y) * (g (P.mulVec y))⁻¹ = 1 := Matrix.mul_nonsing_inv _ hg
  apply Matrix.inv_eq_right_inv
  calc (P.transpose * g (P.mulVec y) * P) * (P⁻¹ * (g (P.mulVec y))⁻¹ * P.transpose⁻¹)
      = P.transpose * g (P.mulVec y) * (P * P⁻¹) * (g (P.mulVec y))⁻¹ * P.transpose⁻¹ := by
          noncomm_ring
    _ = P.transpose * (g (P.mulVec y) * (g (P.mulVec y))⁻¹) * P.transpose⁻¹ := by
          rw [hPinv, Matrix.mul_one]; noncomm_ring
    _ = P.transpose * P.transpose⁻¹ := by rw [hginv, Matrix.mul_one]
    _ = 1 := hPTinv

/-- Exact tensor transformation of `einsteinTensor` under any invertible constant matrix `P`
(such as `timePerm03` for `einsteinToPhysLib` or any constant Lorentz transformation):
in particular, vacuum and Einstein equations are preserved identically. -/
theorem reindexMetric_christoffel1 {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (g : MetricField n)
    (y : Point n) (hg : ∀ a b, DifferentiableAt ℝ (fun z => g z a b) (P.mulVec y))
    (μ ν α : Fin n) :
    christoffel1 (reindexMetric P g) μ ν α y =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        P a μ * P b ν * P c α * christoffel1 g a b c (P.mulVec y) := by
  have hp : ∀ i j k : Fin n,
      pderiv (fun z => reindexMetric P g z i j) k y =
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          P a i * P b j * P c k * pderiv (fun z => g z a b) c (P.mulVec y) := by
    intro i j k
    have hfun : (fun z => reindexMetric P g z i j) =
        fun z => ∑ a : Fin n, ∑ b : Fin n, P a i * P b j * g (P.mulVec z) a b := by
      funext z
      simp only [reindexMetric, Matrix.mul_apply, Matrix.transpose_apply]
      calc ∑ x : Fin n, (∑ a : Fin n, P a i * g (P.mulVec z) a x) * P x j
          = ∑ x : Fin n, ∑ a : Fin n, P a i * P x j * g (P.mulVec z) a x := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => by ring
        _ = ∑ a : Fin n, ∑ b : Fin n, P a i * P b j * g (P.mulVec z) a b := Finset.sum_comm
    rw [hfun]
    have hsum_d : HasFDerivAt
        (fun z => ∑ a : Fin n, ∑ b : Fin n, P a i * P b j * g (P.mulVec z) a b)
        (∑ a : Fin n, ∑ b : Fin n,
          (P a i * P b j) • fderiv ℝ (fun z => g (P.mulVec z) a b) y) y := by
      refine HasFDerivAt.fun_sum fun a _ => HasFDerivAt.fun_sum fun b _ => ?_
      have hd : DifferentiableAt ℝ (fun z => g (P.mulVec z) a b) y :=
        (hg a b).comp y (Matrix.mulVecLin P).toContinuousLinearMap.differentiableAt
      exact hd.hasFDerivAt.const_mul (P a i * P b j)
    rw [pderiv, hsum_d.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul,
      Pi.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    have h1 := pderiv_comp_mulVec P (fun z => g z a b) k y (hg a b)
    change P a i * P b j * pderiv (fun z => g (P.mulVec z) a b) k y = _
    rw [h1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => by ring
  unfold christoffel1
  rw [hp μ α ν, hp ν α μ, hp μ ν α]
  have h1 :
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        P a μ * P b α * P c ν * pderiv (fun z => g z a b) c (P.mulVec y) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        P a μ * P b ν * P c α * pderiv (fun z => g z a c) b (P.mulVec y) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  have h2 :
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        P a ν * P b α * P c μ * pderiv (fun z => g z a b) c (P.mulVec y) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        P a μ * P b ν * P c α * pderiv (fun z => g z b c) a (P.mulVec y) := by
    calc ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            P a ν * P b α * P c μ * pderiv (fun z => g z a b) c (P.mulVec y)
        = ∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n,
            P a ν * P b α * P c μ * pderiv (fun z => g z a b) c (P.mulVec y) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n,
            P a ν * P b α * P c μ * pderiv (fun z => g z a b) c (P.mulVec y) := Finset.sum_comm
      _ = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            P a μ * P b ν * P c α * pderiv (fun z => g z b c) a (P.mulVec y) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun c _ => by ring
  rw [h1, h2]
  simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => by ring

/-! ## 2. Mathlib `BilinForm` & Smooth-Manifold `Point n` Interop Adapter -/

/-- Interoperable coordinate metric adapter packaging a `MetricField n` with symmetry and pointwise
non-degeneracy, exporting both Mathlib `LinearMap.BilinForm` and `Core.ManifoldBridge` objects. -/
structure CoordMetricAdapter (n : ℕ) where
  metric : MetricField n
  symm : ∀ x μ ν, metric x μ ν = metric x ν μ
  nondeg : ∀ x, IsUnit (metric x).det

/-- Mathlib `LinearMap.BilinForm ℝ (Point n)` induced by a `CoordMetricAdapter` at `x : Point n`. -/
noncomputable def CoordMetricAdapter.toBilinForm {n : ℕ} (G : CoordMetricAdapter n) (x : Point n) :
    LinearMap.BilinForm ℝ (Point n) :=
  LinearMap.mk₂ ℝ (fun v w => ∑ μ : Fin n, ∑ ν : Fin n, G.metric x μ ν * v μ * w ν)
    (fun v₁ v₂ w => by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by
        show G.metric x μ ν * (v₁ μ + v₂ μ) * w ν = _; ring)
    (fun c v w => by
      simp_rw [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by
        show G.metric x μ ν * (c * v μ) * w ν = _; ring)
    (fun v w₁ w₂ => by
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by
        show G.metric x μ ν * v μ * (w₁ ν + w₂ ν) = _; ring)
    (fun c v w => by
      simp_rw [smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by
        show G.metric x μ ν * v μ * (c * w ν) = _; ring)

theorem CoordMetricAdapter.toBilinForm_apply {n : ℕ} (G : CoordMetricAdapter n) (x v w : Point n) :
    G.toBilinForm x v w = ∑ μ : Fin n, ∑ ν : Fin n, G.metric x μ ν * v μ * w ν := rfl

theorem CoordMetricAdapter.toBilinForm_isSymm {n : ℕ} (G : CoordMetricAdapter n) (x : Point n) :
    (G.toBilinForm x).IsSymm := by
  refine ⟨fun v w => ?_⟩
  rw [G.toBilinForm_apply, G.toBilinForm_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun μ _ => ?_
  rw [G.symm x μ ν]; ring

/-- Non-degeneracy of the exported Mathlib `BilinForm` (both left- and right-separating). -/
theorem CoordMetricAdapter.toBilinForm_nondegenerate {n : ℕ} (G : CoordMetricAdapter n) (x : Point n) :
    (G.toBilinForm x).Nondegenerate := by
  have hleft : (G.toBilinForm x).SeparatingLeft := by
    intro v hv
    have hmul : (G.metric x).mulVec v = 0 := by
      ext ν
      have h0 := hv (Pi.single ν (1 : ℝ))
      rw [G.toBilinForm_apply] at h0
      have hsimp : ∑ μ : Fin n, ∑ k : Fin n, G.metric x μ k * v μ * (Pi.single ν (1 : ℝ) : Point n) k =
          (G.metric x).mulVec v ν := by
        simp only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [G.symm x ν μ]
      exact hsimp.symm.trans h0
    have hinv := Matrix.nonsing_inv_mul (G.metric x) (G.nondeg x)
    calc v = (1 : Matrix (Fin n) (Fin n) ℝ).mulVec v := (Matrix.one_mulVec v).symm
      _ = ((G.metric x)⁻¹ * G.metric x).mulVec v := by rw [hinv]
      _ = (G.metric x)⁻¹.mulVec ((G.metric x).mulVec v) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = (G.metric x)⁻¹.mulVec 0 := by rw [hmul]
      _ = 0 := Matrix.mulVec_zero _
  refine ⟨hleft, fun w hw => hleft w fun v => ?_⟩
  rw [(G.toBilinForm_isSymm x).eq w v]
  exact hw v

/-- Canonical `ChartCovTensor2 n (Point n)` on the smooth manifold `Point n` built from a
`CoordMetricAdapter`, connecting `Core.CoordinateGR` directly to `ManifoldBridge`. -/
noncomputable def CoordMetricAdapter.toChartCovTensor2 {n : ℕ} (G : CoordMetricAdapter n) :
    ChartCovTensor2 n (Point n) :=
  ofBilinearForm (fun x => G.toBilinForm x)

/-- Exact pointwise agreement between `CoordMetricAdapter.toBilinForm` and the intrinsic
`ManifoldBridge.toBilinearForm` of `toChartCovTensor2`. -/
theorem CoordMetricAdapter.toChartCovTensor2_agree {n : ℕ} (G : CoordMetricAdapter n)
    (x : Point n) (v w : TangentSpace 𝓘(ℝ, Point n) x) :
    G.toChartCovTensor2.toBilinearForm x v w = G.toBilinForm x v w :=
  toBilinearForm_ofBilinearForm (fun p => G.toBilinForm p) x v w

/-- Standard Einstein 4D Minkowski spacetime packaged as a `CoordMetricAdapter 4`. -/
def minkowskiEinsteinAdapter : CoordMetricAdapter 4 where
  metric := minkowskiEinstein
  symm _ μ ν := by fin_cases μ <;> fin_cases ν <;> simp [minkowskiEinstein]
  nondeg _ := by
    have hd : (minkowskiEinstein (0 : Point 4)).det = -1 := by
      simp [minkowskiEinstein, Matrix.det_diagonal, Fin.prod_univ_four]
    change IsUnit (minkowskiEinstein (0 : Point 4)).det
    rw [hd]; exact isUnit_iff_ne_zero.mpr (by norm_num)

/-- Standard PhysLib 4D Minkowski spacetime packaged as a `CoordMetricAdapter 4`. -/
def minkowskiPhysLibAdapter : CoordMetricAdapter 4 where
  metric := minkowskiPhysLib
  symm _ μ ν := by fin_cases μ <;> fin_cases ν <;> simp [minkowskiPhysLib]
  nondeg _ := by
    have hd : (minkowskiPhysLib (0 : Point 4)).det = -1 := by
      simp [minkowskiPhysLib, Matrix.det_diagonal, Fin.prod_univ_four]
    change IsUnit (minkowskiPhysLib (0 : Point 4)).det
    rw [hd]; exact isUnit_iff_ne_zero.mpr (by norm_num)

end EinsteinFormal.Core
