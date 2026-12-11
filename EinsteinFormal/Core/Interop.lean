import EinsteinFormal.Core.CoordinateGR
import EinsteinFormal.Core.ManifoldBridge
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Ecosystem Interoperability Adapter (`EinsteinFormal.Core.Interop`)

Provides a clean, verified interface connecting `EinsteinFormal.Core` (Einstein's historical `(-,-,-,+)`
coordinate convention with time in index `3`) to external Lean 4 physics and geometry libraries:

1. **PhysLib / Particle-Physics (`(+,-,-,-)`, time in index `0`) and MTW (`(-,+,+,+)`, time in index `0`)
   Convention Bridges:**
   * `timePerm03`: involutive permutation matrix swapping index `0 ↔ 3` (`(x, y, z, t) ↔ (t, y, z, x)`).
   * `reindexMetric P g`: linear pullback metric `y ↦ Pᵀ · g(P y) · P` under any invertible constant matrix `P`.
   * `einsteinToPhysLib g` and `einsteinToMTW g`: canonical convention converters proved to map
     `minkowskiEinstein` identically to `minkowskiPhysLib` and `minkowskiMostlyPlus`, and to transport
     `einsteinTensor` covariantly (`einsteinToPhysLib_einsteinTensor`, `einsteinToMTW_einsteinTensor`); transport of
     `invMetric`, `christoffel1`, `christoffel2`, `riemann`, `ricci`, `ricciScalar`, and `einsteinWithLambda`
     follows from the generic `invMetric_reindexMetric`/`reindexMetric_*` lemmas and the `*_flip` lemmas of
     `Core.CoordinateGR`, with no converter-level theorem stated (`einsteinToPhysLib` preserves `Λ` and
     `ricciScalar` at corresponding points and permutes tensor components under `timePerm03`; under
     `einsteinToMTW`'s `flipMetric` `g ↦ -g`, `ricci` and `einsteinTensor` (`Λ = 0`) are unchanged while
     `ricciScalar` negates and `einsteinWithLambda` maps `Λ ↦ -Λ`).

2. **General Nonlinear `C²`/`C³` Coordinate Pullbacks (`coordJac`, `pullbackMetric`):**
   * Proves `pullbackMetric_invMetric`, `pullbackMetric_christoffel1`, Einstein's inhomogeneous Christoffel law
     (`pullbackMetric_christoffel2`), covariant-derivative pullback (`pullbackMetric_covDerivCovec`,
     `pullbackMetric_covDerivTensor2`), and full curvature covariance (`pullbackMetric_riemann`, `pullbackMetric_ricci`,
     `pullbackMetric_ricciScalar`, `pullbackMetric_einsteinTensor`, `pullbackMetric_einsteinWithLambda`) via Ricci
     commutation without requiring an explicit global inverse map.

3. **Mathlib `BilinForm` and Smooth-Manifold `Point n` / `ChartConnection` Adapters:**
   * `CoordMetricAdapter n`: packages a `MetricField n` with symmetry and non-degeneracy into a downstream
     interoperable structure exporting:
     - a Mathlib `LinearMap.BilinForm ℝ (Point n)` (`toBilinForm x`), proved symmetric (`toBilinForm_isSymm`)
       and non-degenerate (`toBilinForm_nondegenerate`);
     - a canonical `ChartCovTensor2 n (Point n)` on `Point n` (`toChartCovTensor2`, `toChartCovTensor2_agree`),
       and a `ChartConnection n (Point n)` (`toChartConnection`, `toChartConnection_comp_achart`).
   * `ChartCovTensor2.toLeviCivitaConnection`: constructs the Levi-Civita `ChartConnection n M` on any `C²`
     smooth manifold `M` equipped with a `C¹` symmetric nondegenerate `ChartCovTensor2`, proving Einstein's
     inhomogeneous Christoffel law (22) directly from `pullbackMetric_christoffel2`.
-/

namespace EinsteinFormal.Core

open Matrix Finset LinearMap IsManifold OpenPartialHomeomorph
open scoped Manifold ContDiff Classical

/-! ## 1. Constant Linear Coordinate Pullbacks & PhysLib / MTW Convention Bridges -/

/-- Involutive `4 × 4` permutation matrix swapping coordinate index `0` and index `3`
(`(x, y, z, t) ↔ (t, y, z, x)`), bridging Einstein's `x_3 = t` to PhysLib/MTW's `x_0 = t`. -/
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
`(t, y, z, x)` `(+,-,-,-)` convention via `timePerm03` (retaining spatial isotropy). -/
def einsteinToPhysLib (g : MetricField 4) : MetricField 4 :=
  reindexMetric timePerm03 g

/-- Convert a metric field from Einstein's `(x, y, z, t)` `(-,-,-,+)` convention to MTW's
`(t, y, z, x)` `(-,+,+,+)` convention via `timePerm03` followed by `flipMetric`
(`g ↦ -g`, which leaves `ricci` and `einsteinTensor` unchanged while mapping `R ↦ -R` and `Λ ↦ -Λ`). -/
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

/-! ## 3. Coordinate Calculus Helpers for Arbitrary Dimension `n` -/

section CalculusHelpers

open Filter Topology

private lemma pderiv_add' {n : ℕ} {f h : Point n → ℝ} {c : Fin n} {x : Point n}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) :
    pderiv (fun z => f z + h z) c x = pderiv f c x + pderiv h c x := by
  simp only [pderiv, show (fun z => f z + h z) = f + h from rfl, fderiv_add hf hh,
    ContinuousLinearMap.add_apply]

private lemma pderiv_sub' {n : ℕ} {f h : Point n → ℝ} {c : Fin n} {x : Point n}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) :
    pderiv (fun z => f z - h z) c x = pderiv f c x - pderiv h c x := by
  simp only [pderiv, show (fun z => f z - h z) = f - h from rfl, fderiv_sub hf hh,
    ContinuousLinearMap.sub_apply]

private lemma pderiv_mul' {n : ℕ} {f h : Point n → ℝ} {c : Fin n} {x : Point n}
    (hf : DifferentiableAt ℝ f x) (hh : DifferentiableAt ℝ h x) :
    pderiv (fun z => f z * h z) c x = pderiv f c x * h x + f x * pderiv h c x := by
  have hd := (hf.hasFDerivAt.fun_mul hh.hasFDerivAt).fderiv
  simp only [pderiv, hd, ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul]
  ring

private lemma pderiv_sum' {n : ℕ} {ι : Type*} (s : Finset ι) (F : ι → Point n → ℝ)
    (c : Fin n) (x : Point n) (hF : ∀ i ∈ s, DifferentiableAt ℝ (F i) x) :
    pderiv (fun z => ∑ i ∈ s, F i z) c x = ∑ i ∈ s, pderiv (F i) c x := by
  have hfd : HasFDerivAt (fun z => ∑ i ∈ s, F i z) (∑ i ∈ s, fderiv ℝ (F i) x) x :=
    HasFDerivAt.fun_sum fun i hi => (hF i hi).hasFDerivAt
  simp only [pderiv, hfd.fderiv, ContinuousLinearMap.sum_apply]

theorem pderiv2_comm {n : ℕ} {f : Point n → ℝ} {x : Point n}
    (hf : ContDiffAt ℝ 2 f x) (a b : Fin n) :
    pderiv2 f a b x = pderiv2 f b a x := by
  have heq : ∀ c d : Fin n,
      pderiv2 f c d x = fderiv ℝ (fderiv ℝ f) x (Pi.single d (1 : ℝ)) (Pi.single c (1 : ℝ)) := by
    intro c d
    have hfd : DifferentiableAt ℝ (fderiv ℝ f) x :=
      (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hp : pderiv f c = fun z => fderiv ℝ f z (Pi.single c (1 : ℝ)) := rfl
    unfold pderiv2
    rw [hp, pderiv, fderiv_clm_apply hfd (differentiableAt_const _)]
    simp
  rw [heq a b, heq b a]
  exact (hf.isSymmSndFDerivAt (by simp)).eq _ _

/-- Jacobian matrix `J_{a μ}(x) = ∂(φ^a)/∂x^μ (x)` of a map `φ : Point n → Point n`. -/
noncomputable def coordJac {n : ℕ} (φ : Point n → Point n) (x : Point n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun a μ => pderiv (fun z => φ z a) μ x

/-- Nonlinear coordinate pullback metric `g'_{μν}(x) = (J(x)ᵀ g(φ(x)) J(x))_{μν}`. -/
noncomputable def pullbackMetric {n : ℕ} (φ : Point n → Point n) (g : MetricField n) : MetricField n :=
  fun x => (coordJac φ x).transpose * g (φ x) * coordJac φ x

theorem pderiv_comp_map {n : ℕ} (φ : Point n → Point n) (f : Point n → ℝ)
    (μ : Fin n) (x : Point n)
    (hφ : DifferentiableAt ℝ φ x) (hf : DifferentiableAt ℝ f (φ x)) :
    pderiv (fun z => f (φ z)) μ x = ∑ c : Fin n, coordJac φ x c μ * pderiv f c (φ x) := by
  have hcomp : HasFDerivAt (fun z => f (φ z)) ((fderiv ℝ f (φ x)).comp (fderiv ℝ φ x)) x :=
    hf.hasFDerivAt.comp x hφ.hasFDerivAt
  rw [pderiv, hcomp.fderiv, ContinuousLinearMap.comp_apply]
  set v : Point n := fderiv ℝ φ x (Pi.single μ (1 : ℝ))
  have hv_comp : ∀ c : Fin n, v c = coordJac φ x c μ := fun c => by
    have hpr : HasFDerivAt (fun w => φ w c)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) c).comp (fderiv ℝ φ x)) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) c).hasFDerivAt.comp x
        hφ.hasFDerivAt
    change (fderiv ℝ φ x (Pi.single μ (1 : ℝ))) c = pderiv (fun z => φ z c) μ x
    rw [pderiv, hpr.fderiv]
    rfl
  have hv_sum : v = ∑ c : Fin n, coordJac φ x c μ • (Pi.single c (1 : ℝ) : Point n) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply, hv_comp]
  conv_lhs => rw [hv_sum, map_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [map_smul, smul_eq_mul]; rfl

private lemma sum_ite_left {n : ℕ} (a : Fin n) (F : Fin n → ℝ) :
    ∑ i : Fin n, (if a = i then (1 : ℝ) else 0) * F i = F a := by
  simp [ite_mul]

private lemma sum_ite_right {n : ℕ} (a : Fin n) (F : Fin n → ℝ) :
    ∑ i : Fin n, (if i = a then (1 : ℝ) else 0) * F i = F a := by
  simp [ite_mul]

private lemma contDiffAt_finset_prod {n : ℕ} {k : ℕ∞} {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → Point n → ℝ) {x : Point n}
    (hf : ∀ i ∈ s, ContDiffAt ℝ k (f i) x) :
    ContDiffAt ℝ k (fun z => ∏ i ∈ s, f i z) x := by
  induction s using Finset.induction_on with
  | empty => simpa using contDiffAt_const
  | @insert a s ha ih =>
    have heq : (fun z => ∏ i ∈ insert a s, f i z) = fun z => f a z * ∏ i ∈ s, f i z := by
      funext z; exact Finset.prod_insert ha
    rw [heq]
    exact (hf a (Finset.mem_insert_self a s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma contDiffAt_det_n {n : ℕ} {k : ℕ∞} {M : Point n → Matrix (Fin n) (Fin n) ℝ} {x : Point n}
    (hM : ∀ i j, ContDiffAt ℝ k (fun z => M z i j) x) :
    ContDiffAt ℝ k (fun z => (M z).det) x := by
  have heq : (fun z => (M z).det) =
      fun z => ∑ σ : Equiv.Perm (Fin n), ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i : Fin n, M z (σ i) i := by
    funext z; exact Matrix.det_apply' (M z)
  rw [heq]
  exact ContDiffAt.sum fun σ _ =>
    contDiffAt_const.mul (contDiffAt_finset_prod Finset.univ (fun i z => M z (σ i) i) fun i _ => hM (σ i) i)

private lemma contDiffAt_inv_n {n : ℕ} {k : ℕ∞} {M : Point n → Matrix (Fin n) (Fin n) ℝ} {x : Point n}
    (hM : ∀ i j, ContDiffAt ℝ k (fun z => M z i j) x) (hdet : (M x).det ≠ 0) (a b : Fin n) :
    ContDiffAt ℝ k (fun z => (M z)⁻¹ a b) x := by
  have hcd_det := contDiffAt_det_n hM
  have hcd_adj : ContDiffAt ℝ k (fun z => (M z).adjugate a b) x := by
    have heq : (fun z => (M z).adjugate a b) = fun z => ((M z).updateRow b (Pi.single a 1)).det := by
      funext z; exact Matrix.adjugate_apply (M z) a b
    rw [heq]
    refine contDiffAt_det_n fun i j => ?_
    by_cases hi : i = b
    · subst hi; simp only [Matrix.updateRow_self]; exact contDiffAt_const
    · simp only [Matrix.updateRow_ne hi]; exact hM i j
  have heq : (fun z => (M z)⁻¹ a b) = fun z => (M z).det⁻¹ * (M z).adjugate a b := by
    funext z
    simp [Matrix.inv_def, Ring.inverse_eq_inv]
  rw [heq]
  exact (hcd_det.inv hdet).mul hcd_adj

private lemma differentiableAt_christoffel2_n {n : ℕ} {g : MetricField n} {x : Point n}
    (hg_cd : ∀ a b, ContDiffAt ℝ 2 (fun w => g w a b) x) (hg_det : (g x).det ≠ 0)
    (μ ν σ : Fin n) :
    DifferentiableAt ℝ (christoffel2 g μ ν σ) x := by
  have hcd_pd : ∀ a b c : Fin n, DifferentiableAt ℝ (fun w => pderiv (fun z => g z a b) c w) x := by
    intro a b c
    have hfd : DifferentiableAt ℝ (fderiv ℝ (fun z => g z a b)) x :=
      ((hg_cd a b).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    exact hfd.clm_apply (differentiableAt_const _)
  have hcd_c1 : ∀ α : Fin n, DifferentiableAt ℝ (fun w => christoffel1 g μ ν α w) x := fun α => by
    unfold christoffel1
    exact ((hcd_pd μ α ν).add (hcd_pd ν α μ) |>.sub (hcd_pd μ ν α)).const_mul _
  have hcd_inv : ∀ α : Fin n, DifferentiableAt ℝ (fun w => invMetric g w σ α) x := fun α =>
    (contDiffAt_inv_n (fun a b => (hg_cd a b).of_le (by norm_num)) hg_det σ α).differentiableAt one_ne_zero
  unfold christoffel2
  exact DifferentiableAt.fun_sum fun α _ => (hcd_inv α).mul (hcd_c1 α)

private lemma contDiffAt_coordJac {n : ℕ} {k : ℕ∞} (φ : Point n → Point n) {x : Point n}
    (hφ : ∀ a, ContDiffAt ℝ (k + 1) (fun z => φ z a) x) (a μ : Fin n) :
    ContDiffAt ℝ k (fun z => coordJac φ z a μ) x := by
  have hcd_f : ContDiffAt ℝ k (fderiv ℝ (fun z => φ z a)) x :=
    (hφ a).fderiv_right (m := k) le_rfl
  exact hcd_f.clm_apply contDiffAt_const

private lemma contDiffAt_map {n : ℕ} {k : ℕ∞} (φ : Point n → Point n) {x : Point n}
    (hφ : ∀ a, ContDiffAt ℝ k (fun z => φ z a) x) :
    ContDiffAt ℝ k φ x :=
  contDiffAt_pi.mpr hφ

end CalculusHelpers

/-! ## 4. General Nonlinear Pullback Geometry & Curvature Covariance -/

section NonlinearPullback

open Filter Topology

theorem pullbackMetric_symm {n : ℕ} (φ : Point n → Point n) (g : MetricField n) (x : Point n)
    (hsym : ∀ a b, g (φ x) a b = g (φ x) b a) (μ ν : Fin n) :
    pullbackMetric φ g x μ ν = pullbackMetric φ g x ν μ := by
  simp only [pullbackMetric, Matrix.mul_apply, Matrix.transpose_apply]
  have hL : (∑ j : Fin n, (∑ a : Fin n, coordJac φ x a μ * g (φ x) a j) * coordJac φ x j ν) =
      ∑ a : Fin n, ∑ b : Fin n, coordJac φ x a μ * coordJac φ x b ν * g (φ x) a b := by
    calc ∑ j : Fin n, (∑ a : Fin n, coordJac φ x a μ * g (φ x) a j) * coordJac φ x j ν
        = ∑ j : Fin n, ∑ a : Fin n, coordJac φ x a μ * coordJac φ x j ν * g (φ x) a j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
      _ = _ := Finset.sum_comm
  have hR : (∑ j : Fin n, (∑ b : Fin n, coordJac φ x b ν * g (φ x) b j) * coordJac φ x j μ) =
      ∑ b : Fin n, ∑ a : Fin n, coordJac φ x a μ * coordJac φ x b ν * g (φ x) b a := by
    calc ∑ j : Fin n, (∑ b : Fin n, coordJac φ x b ν * g (φ x) b j) * coordJac φ x j μ
        = ∑ j : Fin n, ∑ b : Fin n, coordJac φ x j μ * coordJac φ x b ν * g (φ x) b j := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => by ring
      _ = _ := Finset.sum_comm
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [hsym a b]

theorem pullbackMetric_invMetric {n : ℕ} (φ : Point n → Point n) (g : MetricField n) (x : Point n)
    (hJ : IsUnit (coordJac φ x).det) (hg : IsUnit (g (φ x)).det) :
    invMetric (pullbackMetric φ g) x =
      (coordJac φ x)⁻¹ * invMetric g (φ x) * ((coordJac φ x).transpose)⁻¹ := by
  unfold invMetric pullbackMetric
  set J := coordJac φ x
  have hJinv : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hJ
  have hJT : IsUnit J.transpose.det := by rwa [Matrix.det_transpose]
  have hJTinv : J.transpose * J.transpose⁻¹ = 1 := Matrix.mul_nonsing_inv J.transpose hJT
  have hginv : g (φ x) * (g (φ x))⁻¹ = 1 := Matrix.mul_nonsing_inv _ hg
  apply Matrix.inv_eq_right_inv
  calc (J.transpose * g (φ x) * J) * (J⁻¹ * (g (φ x))⁻¹ * J.transpose⁻¹)
      = J.transpose * g (φ x) * (J * J⁻¹) * (g (φ x))⁻¹ * J.transpose⁻¹ := by noncomm_ring
    _ = J.transpose * (g (φ x) * (g (φ x))⁻¹) * J.transpose⁻¹ := by
          rw [hJinv, Matrix.mul_one]; noncomm_ring
    _ = J.transpose * J.transpose⁻¹ := by rw [hginv, Matrix.mul_one]
    _ = 1 := hJTinv

private lemma pullbackMetric_entry_eq {n : ℕ} (φ : Point n → Point n) (g : MetricField n) (z : Point n)
    (i j : Fin n) :
    pullbackMetric φ g z i j =
      ∑ a : Fin n, ∑ b : Fin n, coordJac φ z a i * coordJac φ z b j * g (φ z) a b := by
  simp only [pullbackMetric, Matrix.mul_apply, Matrix.transpose_apply]
  calc ∑ x : Fin n, (∑ a : Fin n, coordJac φ z a i * g (φ z) a x) * coordJac φ z x j
      = ∑ x : Fin n, ∑ a : Fin n, coordJac φ z a i * coordJac φ z x j * g (φ z) a x := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by ring
    _ = ∑ a : Fin n, ∑ b : Fin n, coordJac φ z a i * coordJac φ z b j * g (φ z) a b :=
        Finset.sum_comm

private lemma pderiv_pullbackMetric {n : ℕ} (φ : Point n → Point n) (g : MetricField n) (x : Point n)
    (hg_diff : ∀ a b, DifferentiableAt ℝ (fun w => g w a b) (φ x))
    (hφ2 : ∀ a, ContDiffAt ℝ 2 (fun z => φ z a) x) (i j k : Fin n) :
    pderiv (fun z => pullbackMetric φ g z i j) k x =
      (∑ a : Fin n, ∑ b : Fin n,
        pderiv2 (fun z => φ z a) i k x * coordJac φ x b j * g (φ x) a b) +
      (∑ a : Fin n, ∑ b : Fin n,
        coordJac φ x a i * pderiv2 (fun z => φ z b) j k x * g (φ x) a b) +
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        coordJac φ x a i * coordJac φ x b j * coordJac φ x c k *
          pderiv (fun w => g w a b) c (φ x)) := by
  have heq : (fun z => pullbackMetric φ g z i j) =
      fun z => ∑ a : Fin n, ∑ b : Fin n,
        coordJac φ z a i * coordJac φ z b j * g (φ z) a b := funext fun z =>
    pullbackMetric_entry_eq φ g z i j
  have hφ_diff : DifferentiableAt ℝ φ x :=
    (contDiffAt_map φ hφ2).differentiableAt (by norm_num)
  have hJ_diff : ∀ a m : Fin n, DifferentiableAt ℝ (fun z => coordJac φ z a m) x := fun a m =>
    (contDiffAt_coordJac φ (k := 1) hφ2 a m).differentiableAt one_ne_zero
  have hg_comp : ∀ a b : Fin n, DifferentiableAt ℝ (fun z => g (φ z) a b) x := fun a b =>
    (hg_diff a b).comp x hφ_diff
  have hsum_inner : pderiv (fun z => ∑ a : Fin n, ∑ b : Fin n,
      coordJac φ z a i * coordJac φ z b j * g (φ z) a b) k x =
      ∑ a : Fin n, pderiv (fun z => ∑ b : Fin n, coordJac φ z a i * coordJac φ z b j * g (φ z) a b) k x :=
    pderiv_sum' Finset.univ (fun a z => ∑ b : Fin n, coordJac φ z a i * coordJac φ z b j * g (φ z) a b)
      k x fun a _ => DifferentiableAt.fun_sum fun b _ => ((hJ_diff a i).mul (hJ_diff b j)).mul (hg_comp a b)
  rw [heq, hsum_inner]
  have hinner : ∀ a : Fin n,
      pderiv (fun z => ∑ b : Fin n, coordJac φ z a i * coordJac φ z b j * g (φ z) a b) k x =
        (∑ b : Fin n, pderiv2 (fun z => φ z a) i k x * coordJac φ x b j * g (φ x) a b) +
        (∑ b : Fin n, coordJac φ x a i * pderiv2 (fun z => φ z b) j k x * g (φ x) a b) +
        (∑ b : Fin n, ∑ c : Fin n, coordJac φ x a i * coordJac φ x b j * coordJac φ x c k *
          pderiv (fun w => g w a b) c (φ x)) := by
    intro a
    rw [pderiv_sum' Finset.univ (fun b z => coordJac φ z a i * coordJac φ z b j * g (φ z) a b)
      k x fun b _ => ((hJ_diff a i).mul (hJ_diff b j)).mul (hg_comp a b)]
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [pderiv_mul' (f := fun z => coordJac φ z a i * coordJac φ z b j)
        (h := fun z => g (φ z) a b) ((hJ_diff a i).mul (hJ_diff b j)) (hg_comp a b),
      pderiv_mul' (f := fun z => coordJac φ z a i) (h := fun z => coordJac φ z b j)
        (hJ_diff a i) (hJ_diff b j),
      pderiv_comp_map φ (fun w => g w a b) k x hφ_diff (hg_diff a b)]
    change (pderiv2 (fun z => φ z a) i k x * coordJac φ x b j +
        coordJac φ x a i * pderiv2 (fun z => φ z b) j k x) * g (φ x) a b +
      coordJac φ x a i * coordJac φ x b j *
        (∑ c : Fin n, coordJac φ x c k * pderiv (fun w => g w a b) c (φ x)) = _
    rw [Finset.mul_sum, add_mul]
    refine congrArg (_ + ·) (Finset.sum_congr rfl fun c _ => by ring)
  simp_rw [hinner, Finset.sum_add_distrib]

theorem pullbackMetric_christoffel1 {n : ℕ} (φ : Point n → Point n) (g : MetricField n) (x : Point n)
    (hsym_x : ∀ a b, g (φ x) a b = g (φ x) b a)
    (hg_diff : ∀ a b, DifferentiableAt ℝ (fun w => g w a b) (φ x))
    (hφ2 : ∀ a, ContDiffAt ℝ 2 (fun z => φ z a) x) (μ ν τ : Fin n) :
    christoffel1 (pullbackMetric φ g) μ ν τ x =
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        coordJac φ x a μ * coordJac φ x b ν * coordJac φ x c τ *
          christoffel1 g a b c (φ x)) +
      ∑ a : Fin n, ∑ b : Fin n,
        pderiv2 (fun z => φ z a) μ ν x * coordJac φ x b τ * g (φ x) a b := by
  unfold christoffel1
  rw [pderiv_pullbackMetric φ g x hg_diff hφ2 μ τ ν,
      pderiv_pullbackMetric φ g x hg_diff hφ2 ν τ μ,
      pderiv_pullbackMetric φ g x hg_diff hφ2 μ ν τ]
  have hcomm : ∀ a i j, pderiv2 (fun z => φ z a) i j x = pderiv2 (fun z => φ z a) j i x :=
    fun a => pderiv2_comm (hφ2 a)
  have hterm_μν :
      (∑ a : Fin n, ∑ b : Fin n, coordJac φ x a μ * pderiv2 (fun z => φ z b) τ ν x * g (φ x) a b) =
      (∑ a : Fin n, ∑ b : Fin n, pderiv2 (fun z => φ z a) τ ν x * coordJac φ x b μ * g (φ x) a b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hsym_x b a]; ring
  have hterm_νμ :
      (∑ a : Fin n, ∑ b : Fin n, coordJac φ x a ν * pderiv2 (fun z => φ z b) τ μ x * g (φ x) a b) =
      (∑ a : Fin n, ∑ b : Fin n, pderiv2 (fun z => φ z a) τ μ x * coordJac φ x b ν * g (φ x) a b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hsym_x b a]; ring
  have hterm_sub :
      (∑ a : Fin n, ∑ b : Fin n, coordJac φ x a μ * pderiv2 (fun z => φ z b) ν τ x * g (φ x) a b) =
      (∑ a : Fin n, ∑ b : Fin n, pderiv2 (fun z => φ z a) ν τ x * coordJac φ x b μ * g (φ x) a b) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [hsym_x b a]; ring
  have hc1_1 :
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        coordJac φ x a ν * coordJac φ x b τ * coordJac φ x c μ * pderiv (fun w => g w a b) c (φ x)) =
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        coordJac φ x a μ * coordJac φ x b ν * coordJac φ x c τ * pderiv (fun w => g w b c) a (φ x)) := by
    calc ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            coordJac φ x a ν * coordJac φ x b τ * coordJac φ x c μ * pderiv (fun w => g w a b) c (φ x)
        = ∑ a : Fin n, ∑ c : Fin n, ∑ b : Fin n,
            coordJac φ x a ν * coordJac φ x b τ * coordJac φ x c μ * pderiv (fun w => g w a b) c (φ x) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
      _ = ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n,
            coordJac φ x a ν * coordJac φ x b τ * coordJac φ x c μ * pderiv (fun w => g w a b) c (φ x) :=
          Finset.sum_comm
      _ = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            coordJac φ x a μ * coordJac φ x b ν * coordJac φ x c τ * pderiv (fun w => g w b c) a (φ x) := by
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun c _ => by ring
  have hc1_2 :
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        coordJac φ x a μ * coordJac φ x b ν * coordJac φ x c τ * pderiv (fun w => g w a b) c (φ x)) =
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        coordJac φ x a μ * coordJac φ x b ν * coordJac φ x c τ * pderiv (fun w => g w a b) c (φ x)) := rfl
  have hc1_0 :
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        coordJac φ x a μ * coordJac φ x b τ * coordJac φ x c ν * pderiv (fun w => g w a b) c (φ x)) =
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        coordJac φ x a μ * coordJac φ x b ν * coordJac φ x c τ * pderiv (fun w => g w a c) b (φ x)) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  rw [hterm_μν, hterm_νμ, hterm_sub, hc1_0, hc1_1]
  simp_rw [hcomm _ _ τ, hcomm _ ν μ, hcomm _ _ ν]
  have hdg :
      (1 / 2 : ℝ) *
        ((∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            coordJac φ x a μ * coordJac φ x b ν * coordJac φ x c τ * pderiv (fun w => g w a c) b (φ x)) +
         (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            coordJac φ x a μ * coordJac φ x b ν * coordJac φ x c τ * pderiv (fun w => g w b c) a (φ x)) -
         (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            coordJac φ x a μ * coordJac φ x b ν * coordJac φ x c τ * pderiv (fun w => g w a b) c (φ x))) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        coordJac φ x a μ * coordJac φ x b ν * coordJac φ x c τ *
          ((1 / 2 : ℝ) * (pderiv (fun w => g w a c) b (φ x) + pderiv (fun w => g w b c) a (φ x) -
            pderiv (fun w => g w a b) c (φ x))) := by
    simp_rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => by ring
  have hhess :
      (1 / 2 : ℝ) *
        ((∑ a : Fin n, ∑ b : Fin n, pderiv2 (fun z => φ z a) μ ν x * coordJac φ x b τ * g (φ x) a b) +
         (∑ a : Fin n, ∑ b : Fin n, pderiv2 (fun z => φ z a) ν τ x * coordJac φ x b μ * g (φ x) a b) +
         ((∑ a : Fin n, ∑ b : Fin n, pderiv2 (fun z => φ z a) μ ν x * coordJac φ x b τ * g (φ x) a b) +
          (∑ a : Fin n, ∑ b : Fin n, pderiv2 (fun z => φ z a) μ τ x * coordJac φ x b ν * g (φ x) a b)) -
         ((∑ a : Fin n, ∑ b : Fin n, pderiv2 (fun z => φ z a) μ τ x * coordJac φ x b ν * g (φ x) a b) +
          (∑ a : Fin n, ∑ b : Fin n, pderiv2 (fun z => φ z a) ν τ x * coordJac φ x b μ * g (φ x) a b))) =
      ∑ a : Fin n, ∑ b : Fin n, pderiv2 (fun z => φ z a) μ ν x * coordJac φ x b τ * g (φ x) a b := by
    ring
  linarith [hdg, hhess]

/-- Einstein's inhomogeneous Christoffel transformation law (eq. 22 of *Die Grundlage*) proved directly
from differentiating `pullbackMetric φ g`. -/
theorem pullbackMetric_christoffel2 {n : ℕ} (φ : Point n → Point n) (g : MetricField n) (x : Point n)
    (hsym_x : ∀ a b, g (φ x) a b = g (φ x) b a)
    (hg_diff : ∀ a b, DifferentiableAt ℝ (fun w => g w a b) (φ x))
    (hg_det : IsUnit (g (φ x)).det)
    (hφ2 : ∀ a, ContDiffAt ℝ 2 (fun z => φ z a) x)
    (hJ_det : IsUnit (coordJac φ x).det)
    (α μ ν : Fin n) :
    ∑ σ : Fin n, coordJac φ x α σ * christoffel2 (pullbackMetric φ g) μ ν σ x =
      (∑ a : Fin n, ∑ b : Fin n,
        coordJac φ x a μ * coordJac φ x b ν * christoffel2 g a b α (φ x)) +
      pderiv2 (fun z => φ z α) μ ν x := by
  set J := coordJac φ x
  have hJJinv : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hJ_det
  have hJT_det : IsUnit J.transpose.det := by rwa [Matrix.det_transpose]
  have hJTinvJ : J.transpose⁻¹ * J.transpose = 1 := Matrix.nonsing_inv_mul J.transpose hJT_det
  have hgginv : invMetric g (φ x) * g (φ x) = 1 := Matrix.nonsing_inv_mul (g (φ x)) hg_det
  have hinv := pullbackMetric_invMetric φ g x hJ_det hg_det
  have hinv_entry : ∀ σ τ : Fin n,
      invMetric (pullbackMetric φ g) x σ τ =
        ∑ p : Fin n, ∑ q : Fin n, J⁻¹ σ p * invMetric g (φ x) p q * J.transpose⁻¹ q τ := by
    intro σ τ
    rw [hinv, Matrix.mul_apply]
    calc ∑ q : Fin n, (J⁻¹ * invMetric g (φ x)) σ q * J.transpose⁻¹ q τ
        = ∑ q : Fin n, (∑ p : Fin n, J⁻¹ σ p * invMetric g (φ x) p q) * J.transpose⁻¹ q τ := by
          refine Finset.sum_congr rfl fun q _ => by rw [Matrix.mul_apply]
      _ = ∑ q : Fin n, ∑ p : Fin n, J⁻¹ σ p * invMetric g (φ x) p q * J.transpose⁻¹ q τ := by
          refine Finset.sum_congr rfl fun q _ => Finset.sum_mul ..
      _ = ∑ p : Fin n, ∑ q : Fin n, J⁻¹ σ p * invMetric g (φ x) p q * J.transpose⁻¹ q τ :=
          Finset.sum_comm
  have hJcol : ∀ p : Fin n, ∑ σ : Fin n, J α σ * J⁻¹ σ p = if α = p then (1 : ℝ) else 0 := by
    intro p
    have h1 := congrFun (congrFun hJJinv α) p
    simpa [Matrix.mul_apply, Matrix.one_apply] using h1
  have hJTrow : ∀ q c : Fin n, ∑ τ : Fin n, J.transpose⁻¹ q τ * J c τ = if q = c then (1 : ℝ) else 0 := by
    intro q c
    have h1 := congrFun (congrFun hJTinvJ q) c
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h1
  have hLHS : ∑ σ : Fin n, J α σ * christoffel2 (pullbackMetric φ g) μ ν σ x =
      ∑ q : Fin n, invMetric g (φ x) α q *
        ∑ τ : Fin n, J.transpose⁻¹ q τ * christoffel1 (pullbackMetric φ g) μ ν τ x := by
    simp only [christoffel2]
    have hexp :
        (∑ σ : Fin n, J α σ * ∑ τ : Fin n,
            invMetric (pullbackMetric φ g) x σ τ * christoffel1 (pullbackMetric φ g) μ ν τ x) =
          ∑ p : Fin n, ∑ q : Fin n, (∑ σ : Fin n, J α σ * J⁻¹ σ p) * invMetric g (φ x) p q *
            ∑ τ : Fin n, J.transpose⁻¹ q τ * christoffel1 (pullbackMetric φ g) μ ν τ x := by
      calc ∑ σ : Fin n, J α σ * ∑ τ : Fin n,
              invMetric (pullbackMetric φ g) x σ τ * christoffel1 (pullbackMetric φ g) μ ν τ x
          = ∑ σ : Fin n, ∑ τ : Fin n, ∑ p : Fin n, ∑ q : Fin n,
              J α σ * J⁻¹ σ p * invMetric g (φ x) p q *
                (J.transpose⁻¹ q τ * christoffel1 (pullbackMetric φ g) μ ν τ x) := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun τ _ => ?_
            rw [hinv_entry σ τ, Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [Finset.sum_mul, Finset.mul_sum]
            refine Finset.sum_congr rfl fun q _ => by ring
        _ = ∑ σ : Fin n, ∑ p : Fin n, ∑ τ : Fin n, ∑ q : Fin n,
              J α σ * J⁻¹ σ p * invMetric g (φ x) p q *
                (J.transpose⁻¹ q τ * christoffel1 (pullbackMetric φ g) μ ν τ x) :=
            Finset.sum_congr rfl fun σ _ => Finset.sum_comm
        _ = ∑ σ : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ τ : Fin n,
              J α σ * J⁻¹ σ p * invMetric g (φ x) p q *
                (J.transpose⁻¹ q τ * christoffel1 (pullbackMetric φ g) μ ν τ x) :=
            Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ p : Fin n, ∑ σ : Fin n, ∑ q : Fin n, ∑ τ : Fin n,
              J α σ * J⁻¹ σ p * invMetric g (φ x) p q *
                (J.transpose⁻¹ q τ * christoffel1 (pullbackMetric φ g) μ ν τ x) :=
            Finset.sum_comm
        _ = ∑ p : Fin n, ∑ q : Fin n, ∑ σ : Fin n, ∑ τ : Fin n,
              J α σ * J⁻¹ σ p * invMetric g (φ x) p q *
                (J.transpose⁻¹ q τ * christoffel1 (pullbackMetric φ g) μ ν τ x) :=
            Finset.sum_congr rfl fun p _ => Finset.sum_comm
        _ = ∑ p : Fin n, ∑ q : Fin n, (∑ σ : Fin n, J α σ * J⁻¹ σ p) * invMetric g (φ x) p q *
              ∑ τ : Fin n, J.transpose⁻¹ q τ * christoffel1 (pullbackMetric φ g) μ ν τ x := by
            refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
            calc ∑ σ : Fin n, ∑ τ : Fin n, J α σ * J⁻¹ σ p * invMetric g (φ x) p q *
                    (J.transpose⁻¹ q τ * christoffel1 (pullbackMetric φ g) μ ν τ x)
                = ∑ σ : Fin n, (J α σ * J⁻¹ σ p * invMetric g (φ x) p q) *
                    ∑ τ : Fin n, J.transpose⁻¹ q τ * christoffel1 (pullbackMetric φ g) μ ν τ x := by
                  refine Finset.sum_congr rfl fun σ _ => by rw [Finset.mul_sum]
              _ = _ := by
                  rw [← Finset.sum_mul]
                  congr 1
                  rw [← Finset.sum_mul]
    rw [hexp]
    calc ∑ p : Fin n, ∑ q : Fin n, (∑ σ : Fin n, J α σ * J⁻¹ σ p) * invMetric g (φ x) p q *
            ∑ τ : Fin n, J.transpose⁻¹ q τ * christoffel1 (pullbackMetric φ g) μ ν τ x
        = ∑ p : Fin n, (if α = p then (1 : ℝ) else 0) * ∑ q : Fin n, invMetric g (φ x) p q *
            ∑ τ : Fin n, J.transpose⁻¹ q τ * christoffel1 (pullbackMetric φ g) μ ν τ x := by
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [hJcol p, Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ => by ring
      _ = ∑ q : Fin n, invMetric g (φ x) α q *
            ∑ τ : Fin n, J.transpose⁻¹ q τ * christoffel1 (pullbackMetric φ g) μ ν τ x :=
          sum_ite_left α _
  rw [hLHS]
  have hsub : ∀ τ : Fin n,
      christoffel1 (pullbackMetric φ g) μ ν τ x =
        (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          J a μ * J b ν * J c τ * christoffel1 g a b c (φ x)) +
        ∑ a : Fin n, ∑ b : Fin n,
          pderiv2 (fun z => φ z a) μ ν x * J b τ * g (φ x) a b :=
    fun τ => pullbackMetric_christoffel1 φ g x hsym_x hg_diff hφ2 μ ν τ
  simp_rw [hsub]
  have hpart1 :
      ∑ q : Fin n, invMetric g (φ x) α q *
        ∑ τ : Fin n, J.transpose⁻¹ q τ *
          ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            J a μ * J b ν * J c τ * christoffel1 g a b c (φ x) =
      ∑ a : Fin n, ∑ b : Fin n, J a μ * J b ν * christoffel2 g a b α (φ x) := by
    have hinner1 : ∀ q : Fin n,
        (∑ τ : Fin n, J.transpose⁻¹ q τ *
          ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            J a μ * J b ν * J c τ * christoffel1 g a b c (φ x)) =
          ∑ a : Fin n, ∑ b : Fin n, J a μ * J b ν * christoffel1 g a b q (φ x) := by
      intro q
      calc ∑ τ : Fin n, J.transpose⁻¹ q τ *
              ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
                J a μ * J b ν * J c τ * christoffel1 g a b c (φ x)
          = ∑ τ : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
              J.transpose⁻¹ q τ * J c τ * (J a μ * J b ν * christoffel1 g a b c (φ x)) := by
            refine Finset.sum_congr rfl fun τ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
        _ = ∑ a : Fin n, ∑ τ : Fin n, ∑ b : Fin n, ∑ c : Fin n,
              J.transpose⁻¹ q τ * J c τ * (J a μ * J b ν * christoffel1 g a b c (φ x)) :=
            Finset.sum_comm
        _ = ∑ a : Fin n, ∑ b : Fin n, ∑ τ : Fin n, ∑ c : Fin n,
              J.transpose⁻¹ q τ * J c τ * (J a μ * J b ν * christoffel1 g a b c (φ x)) :=
            Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
              (∑ τ : Fin n, J.transpose⁻¹ q τ * J c τ) * (J a μ * J b ν * christoffel1 g a b c (φ x)) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_mul]
        _ = ∑ a : Fin n, ∑ b : Fin n, J a μ * J b ν * christoffel1 g a b q (φ x) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            simp_rw [hJTrow q]
            exact sum_ite_left q (fun c => J a μ * J b ν * christoffel1 g a b c (φ x))
    simp_rw [hinner1, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    unfold christoffel2
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => by ring
  have hpart2 :
      ∑ q : Fin n, invMetric g (φ x) α q *
        ∑ τ : Fin n, J.transpose⁻¹ q τ *
          ∑ a : Fin n, ∑ b : Fin n,
            pderiv2 (fun z => φ z a) μ ν x * J b τ * g (φ x) a b =
      pderiv2 (fun z => φ z α) μ ν x := by
    have hinner2 : ∀ q : Fin n,
        (∑ τ : Fin n, J.transpose⁻¹ q τ *
          ∑ a : Fin n, ∑ b : Fin n,
            pderiv2 (fun z => φ z a) μ ν x * J b τ * g (φ x) a b) =
          ∑ a : Fin n, pderiv2 (fun z => φ z a) μ ν x * g (φ x) a q := by
      intro q
      calc ∑ τ : Fin n, J.transpose⁻¹ q τ *
              ∑ a : Fin n, ∑ b : Fin n,
                pderiv2 (fun z => φ z a) μ ν x * J b τ * g (φ x) a b
          = ∑ τ : Fin n, ∑ a : Fin n, ∑ b : Fin n,
              J.transpose⁻¹ q τ * J b τ * (pderiv2 (fun z => φ z a) μ ν x * g (φ x) a b) := by
            refine Finset.sum_congr rfl fun τ _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
        _ = ∑ a : Fin n, ∑ τ : Fin n, ∑ b : Fin n,
              J.transpose⁻¹ q τ * J b τ * (pderiv2 (fun z => φ z a) μ ν x * g (φ x) a b) :=
            Finset.sum_comm
        _ = ∑ a : Fin n, ∑ b : Fin n,
              (∑ τ : Fin n, J.transpose⁻¹ q τ * J b τ) * (pderiv2 (fun z => φ z a) μ ν x * g (φ x) a b) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul]
        _ = ∑ a : Fin n, pderiv2 (fun z => φ z a) μ ν x * g (φ x) a q := by
            refine Finset.sum_congr rfl fun a _ => ?_
            simp_rw [hJTrow q]
            exact sum_ite_left q (fun b => pderiv2 (fun z => φ z a) μ ν x * g (φ x) a b)
    have hgcol : ∀ a : Fin n, ∑ q : Fin n, invMetric g (φ x) α q * g (φ x) a q =
        if α = a then (1 : ℝ) else 0 := by
      intro a
      have h1 := congrFun (congrFun hgginv α) a
      have h2 : ∑ q : Fin n, invMetric g (φ x) α q * g (φ x) a q =
          ∑ q : Fin n, invMetric g (φ x) α q * g (φ x) q a := by
        refine Finset.sum_congr rfl fun q _ => ?_; rw [hsym_x a q]
      rw [h2]
      simpa [Matrix.mul_apply, Matrix.one_apply] using h1
    simp_rw [hinner2, Finset.mul_sum]
    rw [Finset.sum_comm]
    calc ∑ a : Fin n, ∑ q : Fin n, invMetric g (φ x) α q * (pderiv2 (fun z => φ z a) μ ν x * g (φ x) a q)
        = ∑ a : Fin n, (∑ q : Fin n, invMetric g (φ x) α q * g (φ x) a q) * pderiv2 (fun z => φ z a) μ ν x := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => by ring
      _ = pderiv2 (fun z => φ z α) μ ν x := by
          simp_rw [hgcol]
          exact sum_ite_left α (fun a => pderiv2 (fun z => φ z a) μ ν x)
  calc ∑ q : Fin n, invMetric g (φ x) α q *
          ∑ τ : Fin n, J.transpose⁻¹ q τ *
            ((∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
                J a μ * J b ν * J c τ * christoffel1 g a b c (φ x)) +
              ∑ a : Fin n, ∑ b : Fin n,
                pderiv2 (fun z => φ z a) μ ν x * J b τ * g (φ x) a b)
      = (∑ q : Fin n, invMetric g (φ x) α q *
          ∑ τ : Fin n, J.transpose⁻¹ q τ *
            ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
              J a μ * J b ν * J c τ * christoffel1 g a b c (φ x)) +
        (∑ q : Fin n, invMetric g (φ x) α q *
          ∑ τ : Fin n, J.transpose⁻¹ q τ *
            ∑ a : Fin n, ∑ b : Fin n,
              pderiv2 (fun z => φ z a) μ ν x * J b τ * g (φ x) a b) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← mul_add, ← Finset.sum_add_distrib]
        refine congrArg (invMetric g (φ x) α q * ·) (Finset.sum_congr rfl fun τ _ => by rw [← mul_add])
    _ = _ := by rw [hpart1, hpart2]

/-! ## 5. Local Germ Congruence, Ricci Identity & Curvature Covariance -/

lemma christoffel1_congr_nhds {n : ℕ} {g₁ g₂ : MetricField n} {x : Point n}
    (h : g₁ =ᶠ[𝓝 x] g₂) (μ ν α : Fin n) :
    christoffel1 g₁ μ ν α x = christoffel1 g₂ μ ν α x := by
  have hc : ∀ a b c : Fin n,
      pderiv (fun z => g₁ z a b) c x = pderiv (fun z => g₂ z a b) c x := fun a b c => by
    apply pderiv_congr_nhds
    filter_upwards [h] with z hz
    rw [hz]
  unfold christoffel1
  rw [hc μ α ν, hc ν α μ, hc μ ν α]

lemma christoffel2_congr_nhds {n : ℕ} {g₁ g₂ : MetricField n} {x : Point n}
    (h : g₁ =ᶠ[𝓝 x] g₂) (μ ν σ : Fin n) :
    christoffel2 g₁ μ ν σ x = christoffel2 g₂ μ ν σ x := by
  have hx : g₁ x = g₂ x := h.self_of_nhds
  unfold christoffel2 invMetric
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [hx, christoffel1_congr_nhds h μ ν α]

lemma riemann_congr_nhds {n : ℕ} {g₁ g₂ : MetricField n} {x : Point n}
    (h : g₁ =ᶠ[𝓝 x] g₂) (ρ μ σ τ : Fin n) :
    riemann g₁ x ρ μ σ τ = riemann g₂ x ρ μ σ τ := by
  have hc_ev : ∀ a b c : Fin n, christoffel2 g₁ a b c =ᶠ[𝓝 x] christoffel2 g₂ a b c := by
    intro a b c
    filter_upwards [h.eventually_nhds] with z hz
    exact christoffel2_congr_nhds hz a b c
  have hpd : ∀ a b c d : Fin n, pderiv (christoffel2 g₁ a b c) d x = pderiv (christoffel2 g₂ a b c) d x :=
    fun a b c d => pderiv_congr_nhds (hc_ev a b c)
  have h0 : ∀ a b c : Fin n, christoffel2 g₁ a b c x = christoffel2 g₂ a b c x :=
    fun a b c => (hc_ev a b c).self_of_nhds
  unfold riemann
  simp_rw [hpd, h0]

lemma ricci_congr_nhds {n : ℕ} {g₁ g₂ : MetricField n} {x : Point n}
    (h : g₁ =ᶠ[𝓝 x] g₂) (μ ν : Fin n) :
    ricci g₁ x μ ν = ricci g₂ x μ ν := by
  unfold ricci
  refine Finset.sum_congr rfl fun ρ _ => riemann_congr_nhds h ρ μ ν ρ

lemma ricciScalar_congr_nhds {n : ℕ} {g₁ g₂ : MetricField n} {x : Point n}
    (h : g₁ =ᶠ[𝓝 x] g₂) :
    ricciScalar g₁ x = ricciScalar g₂ x := by
  unfold ricciScalar invMetric
  simp_rw [h.self_of_nhds, ricci_congr_nhds h]

lemma einsteinTensor_congr_nhds {n : ℕ} {g₁ g₂ : MetricField n} {x : Point n}
    (h : g₁ =ᶠ[𝓝 x] g₂) (μ ν : Fin n) :
    einsteinTensor g₁ x μ ν = einsteinTensor g₂ x μ ν := by
  unfold einsteinTensor
  rw [ricci_congr_nhds h μ ν, ricciScalar_congr_nhds h, h.self_of_nhds]

/-- Ricci commutation identity on any symmetric `C²` nondegenerate metric field:
`∇_τ ∇_σ A_μ − ∇_σ ∇_τ A_μ = Σ_ρ R^ρ_{μστ} A_ρ`. -/
theorem covDeriv_comm_covec {n : ℕ} (g : MetricField n) (A : Point n → Fin n → ℝ) (x : Point n)
    (hsym : ∀ᶠ w in 𝓝 x, ∀ a b, g w a b = g w b a)
    (hg_cd : ∀ a b, ContDiffAt ℝ 2 (fun w => g w a b) x)
    (hg_det : (g x).det ≠ 0)
    (hA : ∀ a, ContDiffAt ℝ 2 (fun w => A w a) x)
    (μ σ τ : Fin n) :
    covDerivTensor2 g (fun z => Matrix.of (covDerivCovec g A z)) x μ σ τ -
      covDerivTensor2 g (fun z => Matrix.of (covDerivCovec g A z)) x μ τ σ =
      ∑ ρ : Fin n, riemann g x ρ μ σ τ * A x ρ := by
  rcases mem_nhds_iff.mp hsym with ⟨U, hU_sub, hU_open, hxU⟩
  have hsym_U : ∀ w ∈ U, ∀ a b, g w a b = g w b a := hU_sub
  have hc_sym : ∀ a b c : Fin n, christoffel2 g a b c x = christoffel2 g b a c x :=
    fun a b c => christoffel2_symm g hU_open hxU hsym_U a b c
  have hA_diff : ∀ a : Fin n, DifferentiableAt ℝ (fun w => A w a) x := fun a =>
    (hA a).differentiableAt (by norm_num)
  have hApd_diff : ∀ a b : Fin n, DifferentiableAt ℝ (pderiv (fun w => A w a) b) x := fun a b =>
    ((hA a).fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
      |>.clm_apply (differentiableAt_const _)
  have hc_diff : ∀ a b c : Fin n, DifferentiableAt ℝ (christoffel2 g a b c) x :=
    fun a b c => differentiableAt_christoffel2_n hg_cd hg_det a b c
  have hp_cd : ∀ i j : Fin n,
      pderiv (fun z => covDerivCovec g A z μ i) j x =
        pderiv2 (fun w => A w μ) i j x -
          ∑ ρ : Fin n, (pderiv (christoffel2 g μ i ρ) j x * A x ρ +
            christoffel2 g μ i ρ x * pderiv (fun w => A w ρ) j x) := by
    intro i j
    have hd_sub := pderiv_sub' (f := fun z => pderiv (fun w => A w μ) i z)
      (h := fun z => ∑ ρ : Fin n, christoffel2 g μ i ρ z * A z ρ) (c := j) (x := x)
      (hApd_diff μ i) (DifferentiableAt.fun_sum fun ρ _ => (hc_diff μ i ρ).mul (hA_diff ρ))
    have hd_sum := pderiv_sum' Finset.univ (fun ρ z => christoffel2 g μ i ρ z * A z ρ)
      j x fun ρ _ => (hc_diff μ i ρ).mul (hA_diff ρ)
    change pderiv (fun z => pderiv (fun w => A w μ) i z - ∑ ρ : Fin n, christoffel2 g μ i ρ z * A z ρ) j x = _
    rw [hd_sub, hd_sum]
    refine congrArg (_ - ·) (Finset.sum_congr rfl fun ρ _ => ?_)
    exact pderiv_mul' (hc_diff μ i ρ) (hA_diff ρ)
  change covDerivTensor2 g (fun z => Matrix.of (covDerivCovec g A z)) x μ σ τ -
      covDerivTensor2 g (fun z => Matrix.of (covDerivCovec g A z)) x μ τ σ = _
  unfold covDerivTensor2
  simp only [Matrix.of_apply]
  rw [hp_cd σ τ, hp_cd τ σ]
  simp only [covDerivCovec]
  have hp2 : pderiv2 (fun w => A w μ) σ τ x = pderiv2 (fun w => A w μ) τ σ x :=
    pderiv2_comm (hA μ) σ τ
  have h1 :
      (∑ ρ : Fin n, (pderiv (christoffel2 g μ σ ρ) τ x * A x ρ +
        christoffel2 g μ σ ρ x * pderiv (fun w => A w ρ) τ x)) =
      (∑ ρ : Fin n, pderiv (christoffel2 g μ σ ρ) τ x * A x ρ) +
        ∑ ρ : Fin n, christoffel2 g μ σ ρ x * pderiv (fun w => A w ρ) τ x :=
    Finset.sum_add_distrib
  have h2 :
      (∑ ρ : Fin n, (pderiv (christoffel2 g μ τ ρ) σ x * A x ρ +
        christoffel2 g μ τ ρ x * pderiv (fun w => A w ρ) σ x)) =
      (∑ ρ : Fin n, pderiv (christoffel2 g μ τ ρ) σ x * A x ρ) +
        ∑ ρ : Fin n, christoffel2 g μ τ ρ x * pderiv (fun w => A w ρ) σ x :=
    Finset.sum_add_distrib
  rw [h1, h2, hp2]
  have hσμ : ∀ α : Fin n, christoffel2 g τ μ α x = christoffel2 g μ τ α x := fun α => hc_sym τ μ α
  have hτμ : ∀ α : Fin n, christoffel2 g σ μ α x = christoffel2 g μ σ α x := fun α => hc_sym σ μ α
  have hτσ : ∀ α : Fin n, christoffel2 g τ σ α x = christoffel2 g σ τ α x := fun α => hc_sym τ σ α
  have hcanc1 :
      (∑ α : Fin n, christoffel2 g τ μ α x * (pderiv (fun z => A z α) σ x - ∑ ρ : Fin n, christoffel2 g α σ ρ x * A x ρ)) =
      (∑ α : Fin n, christoffel2 g μ τ α x * pderiv (fun z => A z α) σ x) -
        ∑ ρ : Fin n, (∑ α : Fin n, christoffel2 g μ τ α x * christoffel2 g α σ ρ x) * A x ρ := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, hσμ]
    congr 1
    calc ∑ α : Fin n, christoffel2 g μ τ α x * ∑ ρ : Fin n, christoffel2 g α σ ρ x * A x ρ
        = ∑ α : Fin n, ∑ ρ : Fin n, christoffel2 g μ τ α x * christoffel2 g α σ ρ x * A x ρ := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => by ring
      _ = ∑ ρ : Fin n, ∑ α : Fin n, christoffel2 g μ τ α x * christoffel2 g α σ ρ x * A x ρ :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun ρ _ => by rw [Finset.sum_mul]
  have hcanc2 :
      (∑ α : Fin n, christoffel2 g σ μ α x * (pderiv (fun z => A z α) τ x - ∑ ρ : Fin n, christoffel2 g α τ ρ x * A x ρ)) =
      (∑ α : Fin n, christoffel2 g μ σ α x * pderiv (fun z => A z α) τ x) -
        ∑ ρ : Fin n, (∑ α : Fin n, christoffel2 g μ σ α x * christoffel2 g α τ ρ x) * A x ρ := by
    simp_rw [mul_sub, Finset.sum_sub_distrib, hτμ]
    congr 1
    calc ∑ α : Fin n, christoffel2 g μ σ α x * ∑ ρ : Fin n, christoffel2 g α τ ρ x * A x ρ
        = ∑ α : Fin n, ∑ ρ : Fin n, christoffel2 g μ σ α x * christoffel2 g α τ ρ x * A x ρ := by
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => by ring
      _ = ∑ ρ : Fin n, ∑ α : Fin n, christoffel2 g μ σ α x * christoffel2 g α τ ρ x * A x ρ :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun ρ _ => by rw [Finset.sum_mul]
  have hcanc3 :
      (∑ α : Fin n, christoffel2 g τ σ α x * (pderiv (fun z => A z μ) α x - ∑ τ_1 : Fin n, christoffel2 g μ α τ_1 x * A x τ_1)) =
      (∑ α : Fin n, christoffel2 g σ τ α x * (pderiv (fun z => A z μ) α x - ∑ τ_1 : Fin n, christoffel2 g μ α τ_1 x * A x τ_1)) := by
    refine Finset.sum_congr rfl fun α _ => by rw [hτσ α]
  rw [hcanc1, hcanc2, hcanc3]
  have hsum_riem :
      ∑ ρ : Fin n, riemann g x ρ μ σ τ * A x ρ =
        (∑ ρ : Fin n, pderiv (christoffel2 g μ τ ρ) σ x * A x ρ) -
        (∑ ρ : Fin n, pderiv (christoffel2 g μ σ ρ) τ x * A x ρ) +
        (∑ ρ : Fin n, (∑ α : Fin n, christoffel2 g μ τ α x * christoffel2 g α σ ρ x) * A x ρ) -
        (∑ ρ : Fin n, (∑ α : Fin n, christoffel2 g μ σ α x * christoffel2 g α τ ρ x) * A x ρ) := by
    simp only [riemann, add_mul, sub_mul, neg_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib]
    ring
  rw [hsum_riem]
  ring

/-- Pullback of a covector field `A'_μ(z) = Σ_a J^a_μ(z) A_a(φ z)`. -/
noncomputable def pullbackCovec {n : ℕ} (φ : Point n → Point n) (A : Point n → Fin n → ℝ)
    (z : Point n) (μ : Fin n) : ℝ :=
  ∑ a : Fin n, coordJac φ z a μ * A (φ z) a

/-- Covariant derivative pullback for covector fields under any `C²` diffeomorphism germ. -/
theorem pullbackMetric_covDerivCovec {n : ℕ} (φ : Point n → Point n) (g : MetricField n)
    (A : Point n → Fin n → ℝ) (x : Point n)
    (hsym_x : ∀ a b, g (φ x) a b = g (φ x) b a)
    (hg_diff : ∀ a b, DifferentiableAt ℝ (fun w => g w a b) (φ x))
    (hg_det : IsUnit (g (φ x)).det)
    (hφ2 : ∀ a, ContDiffAt ℝ 2 (fun z => φ z a) x)
    (hJ_det : IsUnit (coordJac φ x).det)
    (hA_diff : ∀ a, DifferentiableAt ℝ (fun w => A w a) (φ x))
    (μ ν : Fin n) :
    covDerivCovec (pullbackMetric φ g) (pullbackCovec φ A) x μ ν =
      ∑ a : Fin n, ∑ b : Fin n,
        coordJac φ x a μ * coordJac φ x b ν * covDerivCovec g A (φ x) a b := by
  have hφ_diff : DifferentiableAt ℝ φ x :=
    (contDiffAt_map φ hφ2).differentiableAt (by norm_num)
  have hJ_diff : ∀ a m : Fin n, DifferentiableAt ℝ (fun z => coordJac φ z a m) x := fun a m =>
    (contDiffAt_coordJac φ (k := 1) hφ2 a m).differentiableAt one_ne_zero
  have hA_comp : ∀ a : Fin n, DifferentiableAt ℝ (fun z => A (φ z) a) x := fun a =>
    (hA_diff a).comp x hφ_diff
  have hpd_A' : pderiv (fun z => pullbackCovec φ A z μ) ν x =
      (∑ a : Fin n, pderiv2 (fun z => φ z a) μ ν x * A (φ x) a) +
      ∑ a : Fin n, ∑ b : Fin n,
        coordJac φ x a μ * coordJac φ x b ν * pderiv (fun w => A w a) b (φ x) := by
    unfold pullbackCovec
    rw [pderiv_sum' Finset.univ (fun a z => coordJac φ z a μ * A (φ z) a) ν x
      fun a _ => (hJ_diff a μ).mul (hA_comp a)]
    calc ∑ a : Fin n, pderiv (fun z => coordJac φ z a μ * A (φ z) a) ν x
        = ∑ a : Fin n, (pderiv (fun z => coordJac φ z a μ) ν x * A (φ x) a +
            coordJac φ x a μ * pderiv (fun z => A (φ z) a) ν x) := by
          refine Finset.sum_congr rfl fun a _ =>
            pderiv_mul' (f := fun z => coordJac φ z a μ) (h := fun z => A (φ z) a)
              (hJ_diff a μ) (hA_comp a)
      _ = (∑ a : Fin n, pderiv2 (fun z => φ z a) μ ν x * A (φ x) a) +
          ∑ a : Fin n, coordJac φ x a μ * pderiv (fun z => A (φ z) a) ν x := Finset.sum_add_distrib
      _ = _ := by
          congr 1
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [pderiv_comp_map φ (fun w => A w a) ν x hφ_diff (hA_diff a), Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
  have hchr :
      (∑ τ : Fin n, christoffel2 (pullbackMetric φ g) μ ν τ x * pullbackCovec φ A x τ) =
      (∑ a : Fin n, pderiv2 (fun z => φ z a) μ ν x * A (φ x) a) +
      ∑ a : Fin n, ∑ b : Fin n, coordJac φ x a μ * coordJac φ x b ν *
        ∑ c : Fin n, christoffel2 g a b c (φ x) * A (φ x) c := by
    unfold pullbackCovec
    calc ∑ τ : Fin n, christoffel2 (pullbackMetric φ g) μ ν τ x *
            ∑ c : Fin n, coordJac φ x c τ * A (φ x) c
        = ∑ τ : Fin n, ∑ c : Fin n,
            coordJac φ x c τ * christoffel2 (pullbackMetric φ g) μ ν τ x * A (φ x) c := by
          refine Finset.sum_congr rfl fun τ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ => by ring
      _ = ∑ c : Fin n, (∑ τ : Fin n, coordJac φ x c τ * christoffel2 (pullbackMetric φ g) μ ν τ x) * A (φ x) c := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => by rw [Finset.sum_mul]
      _ = ∑ c : Fin n,
            ((∑ a : Fin n, ∑ b : Fin n,
                coordJac φ x a μ * coordJac φ x b ν * christoffel2 g a b c (φ x)) +
              pderiv2 (fun z => φ z c) μ ν x) * A (φ x) c := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [pullbackMetric_christoffel2 φ g x hsym_x hg_diff hg_det hφ2 hJ_det c μ ν]
      _ = (∑ a : Fin n, pderiv2 (fun z => φ z a) μ ν x * A (φ x) a) +
            ∑ c : Fin n, ∑ a : Fin n, ∑ b : Fin n,
              coordJac φ x a μ * coordJac φ x b ν * (christoffel2 g a b c (φ x) * A (φ x) c) := by
          simp_rw [add_mul, Finset.sum_add_distrib, add_comm]
          congr 1
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b _ => by ring
      _ = (∑ a : Fin n, pderiv2 (fun z => φ z a) μ ν x * A (φ x) a) +
            ∑ a : Fin n, ∑ b : Fin n, coordJac φ x a μ * coordJac φ x b ν *
              ∑ c : Fin n, christoffel2 g a b c (φ x) * A (φ x) c := by
          congr 1
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => by rw [Finset.mul_sum]
  unfold covDerivCovec
  rw [hpd_A', hchr]
  have hdiff_eq :
      ∑ a : Fin n, ∑ b : Fin n,
        coordJac φ x a μ * coordJac φ x b ν *
          (pderiv (fun w => A w a) b (φ x) - ∑ c : Fin n, christoffel2 g a b c (φ x) * A (φ x) c) =
      (∑ a : Fin n, ∑ b : Fin n,
        coordJac φ x a μ * coordJac φ x b ν * pderiv (fun w => A w a) b (φ x)) -
      (∑ a : Fin n, ∑ b : Fin n,
        coordJac φ x a μ * coordJac φ x b ν * ∑ c : Fin n, christoffel2 g a b c (φ x) * A (φ x) c) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hdiff_eq]; ring

/-- Covariant derivative pullback for any rank-`(0, 2)` tensor field `T`. -/
theorem pullbackMetric_covDerivTensor2 {n : ℕ} (φ : Point n → Point n) (g T : MetricField n) (x : Point n)
    (hsym_x : ∀ a b, g (φ x) a b = g (φ x) b a)
    (hg_diff : ∀ a b, DifferentiableAt ℝ (fun w => g w a b) (φ x))
    (hg_det : IsUnit (g (φ x)).det)
    (hφ2 : ∀ a, ContDiffAt ℝ 2 (fun z => φ z a) x)
    (hJ_det : IsUnit (coordJac φ x).det)
    (hT_diff : ∀ a b, DifferentiableAt ℝ (fun w => T w a b) (φ x))
    (μ ν σ : Fin n) :
    covDerivTensor2 (pullbackMetric φ g) (pullbackMetric φ T) x μ ν σ =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        coordJac φ x a μ * coordJac φ x b ν * coordJac φ x c σ *
          covDerivTensor2 g T (φ x) a b c := by
  have hcomm : ∀ a i j, pderiv2 (fun z => φ z a) i j x = pderiv2 (fun z => φ z a) j i x :=
    fun a => pderiv2_comm (hφ2 a)
  have hchr : ∀ i j : Fin n,
      ∑ τ : Fin n, christoffel2 (pullbackMetric φ g) i j τ x * pullbackMetric φ T x τ ν =
        (∑ a : Fin n, ∑ b : Fin n, pderiv2 (fun z => φ z a) i j x * coordJac φ x b ν * T (φ x) a b) +
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          coordJac φ x a i * coordJac φ x b j * coordJac φ x c ν *
            ∑ d : Fin n, christoffel2 g a b d (φ x) * T (φ x) d c := by
    intro i j
    simp_rw [pullbackMetric_entry_eq φ T x _ ν]
    calc ∑ τ : Fin n, christoffel2 (pullbackMetric φ g) i j τ x *
            ∑ d : Fin n, ∑ c : Fin n, coordJac φ x d τ * coordJac φ x c ν * T (φ x) d c
        = ∑ d : Fin n,
            (∑ τ : Fin n, coordJac φ x d τ * christoffel2 (pullbackMetric φ g) i j τ x) *
              ∑ c : Fin n, coordJac φ x c ν * T (φ x) d c := by
          calc ∑ τ : Fin n, christoffel2 (pullbackMetric φ g) i j τ x *
                  ∑ d : Fin n, ∑ c : Fin n, coordJac φ x d τ * coordJac φ x c ν * T (φ x) d c
              = ∑ τ : Fin n, ∑ d : Fin n,
                  coordJac φ x d τ * christoffel2 (pullbackMetric φ g) i j τ x *
                    ∑ c : Fin n, coordJac φ x c ν * T (φ x) d c := by
                refine Finset.sum_congr rfl fun τ _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun d _ => ?_
                rw [Finset.mul_sum]; symm; rw [Finset.mul_sum]; symm
                refine Finset.sum_congr rfl fun c _ => by ring
            _ = ∑ d : Fin n, ∑ τ : Fin n,
                  coordJac φ x d τ * christoffel2 (pullbackMetric φ g) i j τ x *
                    ∑ c : Fin n, coordJac φ x c ν * T (φ x) d c := Finset.sum_comm
            _ = _ := by
                refine Finset.sum_congr rfl fun d _ => by rw [Finset.sum_mul]
      _ = (∑ d : Fin n, pderiv2 (fun z => φ z d) i j x * ∑ c : Fin n, coordJac φ x c ν * T (φ x) d c) +
            ∑ d : Fin n,
              (∑ a : Fin n, ∑ b : Fin n, coordJac φ x a i * coordJac φ x b j * christoffel2 g a b d (φ x)) *
                ∑ c : Fin n, coordJac φ x c ν * T (φ x) d c := by
          simp_rw [pullbackMetric_christoffel2 φ g x hsym_x hg_diff hg_det hφ2 hJ_det _ i j,
            add_mul, Finset.sum_add_distrib, add_comm]
      _ = (∑ a : Fin n, ∑ b : Fin n, pderiv2 (fun z => φ z a) i j x * coordJac φ x b ν * T (φ x) a b) +
            ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
              coordJac φ x a i * coordJac φ x b j * coordJac φ x c ν *
                ∑ d : Fin n, christoffel2 g a b d (φ x) * T (φ x) d c := by
          congr 1
          · refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
          · calc ∑ d : Fin n,
                    (∑ a : Fin n, ∑ b : Fin n, coordJac φ x a i * coordJac φ x b j * christoffel2 g a b d (φ x)) *
                      ∑ c : Fin n, coordJac φ x c ν * T (φ x) d c
                = ∑ d : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
                    coordJac φ x a i * coordJac φ x b j * coordJac φ x c ν *
                      (christoffel2 g a b d (φ x) * T (φ x) d c) := by
                  refine Finset.sum_congr rfl fun d _ => ?_
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring
              _ = ∑ a : Fin n, ∑ d : Fin n, ∑ b : Fin n, ∑ c : Fin n, _ := Finset.sum_comm
              _ = ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n, ∑ c : Fin n, _ :=
                  Finset.sum_congr rfl fun a _ => Finset.sum_comm
              _ = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, _ :=
                  Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
              _ = _ := by
                  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                    Finset.sum_congr rfl fun c _ => by rw [Finset.mul_sum]
  have hchr2 : ∀ i j : Fin n,
      ∑ τ : Fin n, christoffel2 (pullbackMetric φ g) i j τ x * pullbackMetric φ T x μ τ =
        (∑ a : Fin n, ∑ b : Fin n, coordJac φ x a μ * pderiv2 (fun z => φ z b) i j x * T (φ x) a b) +
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          coordJac φ x a μ * coordJac φ x b i * coordJac φ x c j *
            ∑ d : Fin n, christoffel2 g b c d (φ x) * T (φ x) a d := by
    intro i j
    simp_rw [pullbackMetric_entry_eq φ T x μ _]
    calc ∑ τ : Fin n, christoffel2 (pullbackMetric φ g) i j τ x *
            ∑ a : Fin n, ∑ d : Fin n, coordJac φ x a μ * coordJac φ x d τ * T (φ x) a d
        = ∑ d : Fin n,
            (∑ τ : Fin n, coordJac φ x d τ * christoffel2 (pullbackMetric φ g) i j τ x) *
              ∑ a : Fin n, coordJac φ x a μ * T (φ x) a d := by
          calc ∑ τ : Fin n, christoffel2 (pullbackMetric φ g) i j τ x *
                  ∑ a : Fin n, ∑ d : Fin n, coordJac φ x a μ * coordJac φ x d τ * T (φ x) a d
              = ∑ τ : Fin n, ∑ a : Fin n, ∑ d : Fin n,
                  coordJac φ x d τ * christoffel2 (pullbackMetric φ g) i j τ x *
                    (coordJac φ x a μ * T (φ x) a d) := by
                refine Finset.sum_congr rfl fun τ _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
            _ = ∑ τ : Fin n, ∑ d : Fin n, ∑ a : Fin n, _ :=
                Finset.sum_congr rfl fun τ _ => Finset.sum_comm
            _ = ∑ d : Fin n, ∑ τ : Fin n, ∑ a : Fin n, _ := Finset.sum_comm
            _ = ∑ d : Fin n,
                  (∑ τ : Fin n, coordJac φ x d τ * christoffel2 (pullbackMetric φ g) i j τ x) *
                    ∑ a : Fin n, coordJac φ x a μ * T (φ x) a d := by
                refine Finset.sum_congr rfl fun d _ => ?_
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun τ _ => by rw [Finset.mul_sum]
      _ = (∑ d : Fin n, pderiv2 (fun z => φ z d) i j x * ∑ a : Fin n, coordJac φ x a μ * T (φ x) a d) +
            ∑ d : Fin n,
              (∑ b : Fin n, ∑ c : Fin n, coordJac φ x b i * coordJac φ x c j * christoffel2 g b c d (φ x)) *
                ∑ a : Fin n, coordJac φ x a μ * T (φ x) a d := by
          simp_rw [pullbackMetric_christoffel2 φ g x hsym_x hg_diff hg_det hφ2 hJ_det _ i j,
            add_mul, Finset.sum_add_distrib, add_comm]
      _ = (∑ a : Fin n, ∑ b : Fin n, coordJac φ x a μ * pderiv2 (fun z => φ z b) i j x * T (φ x) a b) +
            ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
              coordJac φ x a μ * coordJac φ x b i * coordJac φ x c j *
                ∑ d : Fin n, christoffel2 g b c d (φ x) * T (φ x) a d := by
          congr 1
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by ring
          · calc ∑ d : Fin n,
                    (∑ b : Fin n, ∑ c : Fin n, coordJac φ x b i * coordJac φ x c j * christoffel2 g b c d (φ x)) *
                      ∑ a : Fin n, coordJac φ x a μ * T (φ x) a d
                = ∑ d : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ a : Fin n,
                    coordJac φ x a μ * coordJac φ x b i * coordJac φ x c j *
                      (christoffel2 g b c d (φ x) * T (φ x) a d) := by
                  refine Finset.sum_congr rfl fun d _ => ?_
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_
                  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun c _ => ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => by ring
              _ = ∑ d : Fin n, ∑ b : Fin n, ∑ a : Fin n, ∑ c : Fin n, _ :=
                  Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
              _ = ∑ d : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, _ :=
                  Finset.sum_congr rfl fun d _ => Finset.sum_comm
              _ = ∑ a : Fin n, ∑ d : Fin n, ∑ b : Fin n, ∑ c : Fin n, _ := Finset.sum_comm
              _ = ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n, ∑ c : Fin n, _ :=
                  Finset.sum_congr rfl fun a _ => Finset.sum_comm
              _ = ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ d : Fin n, _ :=
                  Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_comm
              _ = _ := by
                  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                    Finset.sum_congr rfl fun c _ => by rw [Finset.mul_sum]
  have hrhs_split :
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        coordJac φ x a μ * coordJac φ x b ν * coordJac φ x c σ *
          covDerivTensor2 g T (φ x) a b c =
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        coordJac φ x a μ * coordJac φ x b ν * coordJac φ x c σ * pderiv (fun z => T z a b) c (φ x)) -
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        coordJac φ x a μ * coordJac φ x b ν * coordJac φ x c σ *
          ∑ d : Fin n, christoffel2 g c a d (φ x) * T (φ x) d b) -
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        coordJac φ x a μ * coordJac φ x b ν * coordJac φ x c σ *
          ∑ d : Fin n, christoffel2 g c b d (φ x) * T (φ x) a d) := by
    simp only [covDerivTensor2, mul_sub, Finset.sum_sub_distrib]
  have hreidx1 :
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        coordJac φ x a σ * coordJac φ x b μ * coordJac φ x c ν *
          ∑ d : Fin n, christoffel2 g a b d (φ x) * T (φ x) d c) =
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        coordJac φ x a μ * coordJac φ x b ν * coordJac φ x c σ *
          ∑ d : Fin n, christoffel2 g c a d (φ x) * T (φ x) d b) := by
    calc ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
            coordJac φ x a σ * coordJac φ x b μ * coordJac φ x c ν *
              ∑ d : Fin n, christoffel2 g a b d (φ x) * T (φ x) d c
        = ∑ b : Fin n, ∑ a : Fin n, ∑ c : Fin n,
            coordJac φ x a σ * coordJac φ x b μ * coordJac φ x c ν *
              ∑ d : Fin n, christoffel2 g a b d (φ x) * T (φ x) d c := Finset.sum_comm
      _ = ∑ b : Fin n, ∑ c : Fin n, ∑ a : Fin n,
            coordJac φ x b μ * coordJac φ x c ν * coordJac φ x a σ *
              ∑ d : Fin n, christoffel2 g a b d (φ x) * T (φ x) d c := by
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring
  have hreidx2 :
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        coordJac φ x a μ * coordJac φ x b σ * coordJac φ x c ν *
          ∑ d : Fin n, christoffel2 g b c d (φ x) * T (φ x) a d) =
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        coordJac φ x a μ * coordJac φ x b ν * coordJac φ x c σ *
          ∑ d : Fin n, christoffel2 g c b d (φ x) * T (φ x) a d) := by
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  change covDerivTensor2 (pullbackMetric φ g) (pullbackMetric φ T) x μ ν σ = _
  rw [hrhs_split]
  conv_lhs => unfold covDerivTensor2
  rw [pderiv_pullbackMetric φ T x hT_diff hφ2 μ ν σ, hchr σ μ, hchr2 σ ν, hreidx1, hreidx2]
  simp_rw [hcomm _ μ σ, hcomm _ ν σ]
  ring

theorem pullbackMetric_riemann_jac {n : ℕ} (φ : Point n → Point n) (g : MetricField n) (x : Point n)
    (hsym : ∀ᶠ w in 𝓝 (φ x), ∀ a b, g w a b = g w b a)
    (hg_cd : ∀ a b, ContDiffAt ℝ 2 (fun w => g w a b) (φ x))
    (hg_det : IsUnit (g (φ x)).det)
    (hφ3 : ∀ a, ContDiffAt ℝ 3 (fun z => φ z a) x)
    (hJ_det : IsUnit (coordJac φ x).det)
    (d μ σ τ : Fin n) :
    ∑ ρ : Fin n, coordJac φ x d ρ * riemann (pullbackMetric φ g) x ρ μ σ τ =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        coordJac φ x a μ * coordJac φ x b σ * coordJac φ x c τ *
          riemann g (φ x) d a b c := by
  let A : Point n → Fin n → ℝ := fun _ a => if a = d then 1 else 0
  have hA_cd : ∀ a, ContDiffAt ℝ 2 (fun w => A w a) (φ x) := fun _ => contDiffAt_const
  have hφ_cd : ContDiffAt ℝ 3 φ x := contDiffAt_map φ hφ3
  have hφ_cont : ContinuousAt φ x := hφ_cd.continuousAt
  have hg_cd_ev : ∀ᶠ w in 𝓝 (φ x), ∀ a b, ContDiffAt ℝ 2 (fun z => g z a b) w :=
    Filter.eventually_all.mpr fun a => Filter.eventually_all.mpr fun b =>
      (hg_cd a b).eventually (by simp)
  have hJ_det_ev : ∀ᶠ z in 𝓝 x, IsUnit (coordJac φ z).det := by
    have hcd_J : ∀ a m : Fin n, ContDiffAt ℝ 2 (fun z => coordJac φ z a m) x := fun a m =>
      contDiffAt_coordJac φ (k := 2) hφ3 a m
    have hcont_det : ContinuousAt (fun z => (coordJac φ z).det) x :=
      (contDiffAt_det_n hcd_J).continuousAt
    have hne : ∀ᶠ z in 𝓝 x, (coordJac φ z).det ≠ 0 :=
      hcont_det.eventually_ne hJ_det.ne_zero
    filter_upwards [hne] with z hz
    exact isUnit_iff_ne_zero.mpr hz
  have hg_det_ev : ∀ᶠ w in 𝓝 (φ x), IsUnit (g w).det := by
    have hcont_det : ContinuousAt (fun w => (g w).det) (φ x) :=
      (contDiffAt_det_n hg_cd).continuousAt
    have hne : ∀ᶠ w in 𝓝 (φ x), (g w).det ≠ 0 :=
      hcont_det.eventually_ne hg_det.ne_zero
    filter_upwards [hne] with w hw
    exact isUnit_iff_ne_zero.mpr hw
  have hhsym_pull : ∀ᶠ z in 𝓝 x, ∀ μ' ν', pullbackMetric φ g z μ' ν' = pullbackMetric φ g z ν' μ' := by
    filter_upwards [hφ_cont.eventually hsym] with z hz μ' ν'
    exact pullbackMetric_symm φ g z hz μ' ν'
  have hpull_cd : ∀ μ' ν', ContDiffAt ℝ 2 (fun z => pullbackMetric φ g z μ' ν') x := by
    intro μ' ν'
    have heq : (fun z => pullbackMetric φ g z μ' ν') =
        fun z => ∑ a : Fin n, ∑ b : Fin n, coordJac φ z a μ' * coordJac φ z b ν' * g (φ z) a b :=
      funext fun z => pullbackMetric_entry_eq φ g z μ' ν'
    rw [heq]
    refine ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => ?_
    have hJa := contDiffAt_coordJac φ (k := 2) hφ3 a μ'
    have hJb := contDiffAt_coordJac φ (k := 2) hφ3 b ν'
    have hgab := (hg_cd a b).comp x (hφ_cd.of_le (by norm_num))
    exact (hJa.mul hJb).mul hgab
  have hpull_det : (pullbackMetric φ g x).det ≠ 0 := by
    rw [pullbackMetric, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact mul_ne_zero (mul_ne_zero hJ_det.ne_zero hg_det.ne_zero) hJ_det.ne_zero
  have hA'_cd : ∀ μ', ContDiffAt ℝ 2 (fun z => pullbackCovec φ A z μ') x := fun μ' => by
    unfold pullbackCovec
    refine ContDiffAt.sum fun a _ => ?_
    exact (contDiffAt_coordJac φ (k := 2) hφ3 a μ').mul contDiffAt_const
  have hcomm_pull := covDeriv_comm_covec (pullbackMetric φ g) (pullbackCovec φ A) x
    hhsym_pull hpull_cd hpull_det hA'_cd μ σ τ
  have hcomm_g := covDeriv_comm_covec g A (φ x) hsym hg_cd hg_det.ne_zero hA_cd
  have hφ3_ev : ∀ᶠ z in 𝓝 x, ∀ a, ContDiffAt ℝ 3 (fun w => φ w a) z :=
    Filter.eventually_all.mpr fun a => (hφ3 a).eventually (by simp)
  have hev_DA : (fun z => Matrix.of (covDerivCovec (pullbackMetric φ g) (pullbackCovec φ A) z)) =ᶠ[𝓝 x]
      pullbackMetric φ (fun w => Matrix.of (covDerivCovec g A w)) := by
    filter_upwards [hφ_cont.eventually hsym, hφ_cont.eventually hg_cd_ev,
      hφ_cont.eventually hg_det_ev, hφ3_ev, hJ_det_ev] with z hz_sym hz_gcd hz_gdet hz_φ hz_Jdet
    ext μ' ν'
    simp only [Matrix.of_apply]
    rw [pullbackMetric_entry_eq]
    exact pullbackMetric_covDerivCovec φ g A z hz_sym
      (fun a b => (hz_gcd a b).differentiableAt (by norm_num)) hz_gdet
      (fun a => (hz_φ a).of_le (by norm_num)) hz_Jdet (fun _ => differentiableAt_const _) μ' ν'
  have hT_diff : ∀ a b, DifferentiableAt ℝ (fun w => (Matrix.of (covDerivCovec g A w)) a b) (φ x) := by
    intro a b
    have hc_diff : ∀ c : Fin n, DifferentiableAt ℝ (christoffel2 g a b c) (φ x) := fun c =>
      differentiableAt_christoffel2_n hg_cd hg_det.ne_zero a b c
    have heq_f : (fun w => (Matrix.of (covDerivCovec g A w)) a b) =
        fun w => (0 : ℝ) - ∑ c : Fin n, christoffel2 g a b c w * A w c := by
      funext w
      simp [covDerivCovec, A, pderiv_const]
    rw [heq_f]
    exact (differentiableAt_const _).sub
      (DifferentiableAt.fun_sum fun c _ => (hc_diff c).mul (differentiableAt_const _))
  have hcov2_congr : ∀ s t : Fin n,
      covDerivTensor2 (pullbackMetric φ g) (fun z => Matrix.of (covDerivCovec (pullbackMetric φ g) (pullbackCovec φ A) z)) x μ s t =
      covDerivTensor2 (pullbackMetric φ g) (pullbackMetric φ (fun w => Matrix.of (covDerivCovec g A w))) x μ s t := by
    intro s t
    unfold covDerivTensor2
    have hpd_eq : pderiv (fun z => Matrix.of (covDerivCovec (pullbackMetric φ g) (pullbackCovec φ A) z) μ s) t x =
        pderiv (fun z => pullbackMetric φ (fun w => Matrix.of (covDerivCovec g A w)) z μ s) t x := by
      apply pderiv_congr_nhds
      filter_upwards [hev_DA] with z hz
      rw [hz]
    have h0_eq : Matrix.of (covDerivCovec (pullbackMetric φ g) (pullbackCovec φ A) x) =
        pullbackMetric φ (fun w => Matrix.of (covDerivCovec g A w)) x := hev_DA.self_of_nhds
    dsimp only
    rw [hpd_eq, h0_eq]
  rw [hcov2_congr σ τ, hcov2_congr τ σ] at hcomm_pull
  rw [pullbackMetric_covDerivTensor2 φ g (fun w => Matrix.of (covDerivCovec g A w)) x
      (hsym.self_of_nhds) (fun a b => (hg_cd a b).differentiableAt (by norm_num)) hg_det
      (fun a => (hφ3 a).of_le (by norm_num)) hJ_det hT_diff μ σ τ,
    pullbackMetric_covDerivTensor2 φ g (fun w => Matrix.of (covDerivCovec g A w)) x
      (hsym.self_of_nhds) (fun a b => (hg_cd a b).differentiableAt (by norm_num)) hg_det
      (fun a => (hφ3 a).of_le (by norm_num)) hJ_det hT_diff μ τ σ] at hcomm_pull
  have hdiff_swap :
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        coordJac φ x a μ * coordJac φ x b σ * coordJac φ x c τ *
          covDerivTensor2 g (fun w => Matrix.of (covDerivCovec g A w)) (φ x) a b c) -
      (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        coordJac φ x a μ * coordJac φ x b τ * coordJac φ x c σ *
          covDerivTensor2 g (fun w => Matrix.of (covDerivCovec g A w)) (φ x) a b c) =
      ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        coordJac φ x a μ * coordJac φ x b σ * coordJac φ x c τ *
          riemann g (φ x) d a b c := by
    have hswap :
        (∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          coordJac φ x a μ * coordJac φ x b τ * coordJac φ x c σ *
            covDerivTensor2 g (fun w => Matrix.of (covDerivCovec g A w)) (φ x) a b c) =
        ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          coordJac φ x a μ * coordJac φ x b σ * coordJac φ x c τ *
            covDerivTensor2 g (fun w => Matrix.of (covDerivCovec g A w)) (φ x) a c b := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
    rw [hswap, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← mul_sub, hcomm_g a b c]
    simp [A, mul_ite, mul_one, mul_zero]
  have hA'_lhs :
      ∑ ρ : Fin n, riemann (pullbackMetric φ g) x ρ μ σ τ * pullbackCovec φ A x ρ =
        ∑ ρ : Fin n, coordJac φ x d ρ * riemann (pullbackMetric φ g) x ρ μ σ τ := by
    refine Finset.sum_congr rfl fun ρ _ => ?_
    simp [pullbackCovec, A, mul_ite, mul_one, mul_zero]; ring
  rw [hA'_lhs, hdiff_swap] at hcomm_pull
  exact hcomm_pull.symm

/-- General contravariant `(1,3)` coordinate transformation law for the Riemann curvature tensor. -/
theorem pullbackMetric_riemann {n : ℕ} (φ : Point n → Point n) (g : MetricField n) (x : Point n)
    (hsym : ∀ᶠ w in 𝓝 (φ x), ∀ a b, g w a b = g w b a)
    (hg_cd : ∀ a b, ContDiffAt ℝ 2 (fun w => g w a b) (φ x))
    (hg_det : IsUnit (g (φ x)).det)
    (hφ3 : ∀ a, ContDiffAt ℝ 3 (fun z => φ z a) x)
    (hJ_det : IsUnit (coordJac φ x).det)
    (ρ μ σ τ : Fin n) :
    riemann (pullbackMetric φ g) x ρ μ σ τ =
      ∑ d : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        (coordJac φ x)⁻¹ ρ d * coordJac φ x a μ * coordJac φ x b σ * coordJac φ x c τ *
          riemann g (φ x) d a b c := by
  set J := coordJac φ x
  have hJinvJ : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hJ_det
  have hinv_row : ∀ ρ' ρ'' : Fin n, ∑ d : Fin n, J⁻¹ ρ' d * J d ρ'' = if ρ' = ρ'' then (1 : ℝ) else 0 := by
    intro ρ' ρ''
    have h1 := congrFun (congrFun hJinvJ ρ') ρ''
    simpa [Matrix.mul_apply, Matrix.one_apply] using h1
  calc riemann (pullbackMetric φ g) x ρ μ σ τ
      = ∑ ρ' : Fin n, (if ρ = ρ' then (1 : ℝ) else 0) * riemann (pullbackMetric φ g) x ρ' μ σ τ := by
        simp [ite_mul]
    _ = ∑ ρ' : Fin n, (∑ d : Fin n, J⁻¹ ρ d * J d ρ') * riemann (pullbackMetric φ g) x ρ' μ σ τ := by
        simp_rw [hinv_row]
    _ = ∑ d : Fin n, J⁻¹ ρ d * ∑ ρ' : Fin n, J d ρ' * riemann (pullbackMetric φ g) x ρ' μ σ τ := by
        calc ∑ ρ' : Fin n, (∑ d : Fin n, J⁻¹ ρ d * J d ρ') * riemann (pullbackMetric φ g) x ρ' μ σ τ
            = ∑ ρ' : Fin n, ∑ d : Fin n, J⁻¹ ρ d * (J d ρ' * riemann (pullbackMetric φ g) x ρ' μ σ τ) := by
              refine Finset.sum_congr rfl fun ρ' _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun d _ => by ring
          _ = ∑ d : Fin n, ∑ ρ' : Fin n, J⁻¹ ρ d * (J d ρ' * riemann (pullbackMetric φ g) x ρ' μ σ τ) :=
              Finset.sum_comm
          _ = _ := Finset.sum_congr rfl fun d _ => by rw [Finset.mul_sum]
    _ = ∑ d : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          J⁻¹ ρ d * J a μ * J b σ * J c τ * riemann g (φ x) d a b c := by
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [pullbackMetric_riemann_jac φ g x hsym hg_cd hg_det hφ3 hJ_det d μ σ τ, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun c _ => by ring

/-- Exact `(0,2)` tensor transformation of the Ricci tensor under any `C³` coordinate pullback. -/
theorem pullbackMetric_ricci {n : ℕ} (φ : Point n → Point n) (g : MetricField n) (x : Point n)
    (hsym : ∀ᶠ w in 𝓝 (φ x), ∀ a b, g w a b = g w b a)
    (hg_cd : ∀ a b, ContDiffAt ℝ 2 (fun w => g w a b) (φ x))
    (hg_det : IsUnit (g (φ x)).det)
    (hφ3 : ∀ a, ContDiffAt ℝ 3 (fun z => φ z a) x)
    (hJ_det : IsUnit (coordJac φ x).det)
    (μ ν : Fin n) :
    ricci (pullbackMetric φ g) x μ ν =
      ∑ a : Fin n, ∑ b : Fin n,
        coordJac φ x a μ * coordJac φ x b ν * ricci g (φ x) a b := by
  set J := coordJac φ x
  have hJJinv : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hJ_det
  have hcontract : ∀ c d : Fin n, ∑ ρ : Fin n, J c ρ * J⁻¹ ρ d = if c = d then (1 : ℝ) else 0 := by
    intro c d
    have h1 := congrFun (congrFun hJJinv c) d
    simpa [Matrix.mul_apply, Matrix.one_apply] using h1
  unfold ricci
  simp_rw [pullbackMetric_riemann φ g x hsym hg_cd hg_det hφ3 hJ_det _ μ ν _]
  calc ∑ ρ : Fin n, ∑ d : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
          J⁻¹ ρ d * J a μ * J b ν * J c ρ * riemann g (φ x) d a b c
      = ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n, ∑ c : Fin n,
          (∑ ρ : Fin n, J c ρ * J⁻¹ ρ d) * (J a μ * J b ν * riemann g (φ x) d a b c) := by
        calc ∑ ρ : Fin n, ∑ d : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
                J⁻¹ ρ d * J a μ * J b ν * J c ρ * riemann g (φ x) d a b c
            = ∑ d : Fin n, ∑ ρ : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, _ := Finset.sum_comm
          _ = ∑ d : Fin n, ∑ a : Fin n, ∑ ρ : Fin n, ∑ b : Fin n, ∑ c : Fin n, _ :=
              Finset.sum_congr rfl fun d _ => Finset.sum_comm
          _ = ∑ d : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ ρ : Fin n, ∑ c : Fin n, _ :=
              Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = ∑ d : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ ρ : Fin n, _ :=
              Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun a _ =>
                Finset.sum_congr rfl fun b _ => Finset.sum_comm
          _ = ∑ a : Fin n, ∑ d : Fin n, ∑ b : Fin n, ∑ c : Fin n, ∑ ρ : Fin n, _ := Finset.sum_comm
          _ = ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n, ∑ c : Fin n, ∑ ρ : Fin n, _ :=
              Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
                Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => ?_
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun ρ _ => by ring
    _ = ∑ a : Fin n, ∑ b : Fin n, J a μ * J b ν * ∑ d : Fin n, riemann g (φ x) d a b d := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        calc ∑ d : Fin n, ∑ c : Fin n,
                (∑ ρ : Fin n, J c ρ * J⁻¹ ρ d) * (J a μ * J b ν * riemann g (φ x) d a b c)
            = ∑ d : Fin n, J a μ * J b ν * riemann g (φ x) d a b d := by
              refine Finset.sum_congr rfl fun d _ => ?_
              simp_rw [hcontract _ d]
              exact sum_ite_right d (fun c => J a μ * J b ν * riemann g (φ x) d a b c)
          _ = J a μ * J b ν * ∑ d : Fin n, riemann g (φ x) d a b d := by rw [Finset.mul_sum]

/-- Invariance of the Ricci scalar under any `C³` coordinate pullback. -/
theorem pullbackMetric_ricciScalar {n : ℕ} (φ : Point n → Point n) (g : MetricField n) (x : Point n)
    (hsym : ∀ᶠ w in 𝓝 (φ x), ∀ a b, g w a b = g w b a)
    (hg_cd : ∀ a b, ContDiffAt ℝ 2 (fun w => g w a b) (φ x))
    (hg_det : IsUnit (g (φ x)).det)
    (hφ3 : ∀ a, ContDiffAt ℝ 3 (fun z => φ z a) x)
    (hJ_det : IsUnit (coordJac φ x).det) :
    ricciScalar (pullbackMetric φ g) x = ricciScalar g (φ x) := by
  set J := coordJac φ x
  have hJT_det : IsUnit J.transpose.det := by rwa [Matrix.det_transpose]
  have hJJinv : J * J⁻¹ = 1 := Matrix.mul_nonsing_inv J hJ_det
  have hJTinvJT : J.transpose⁻¹ * J.transpose = 1 := Matrix.nonsing_inv_mul J.transpose hJT_det
  have hL : ∀ a p : Fin n, ∑ μ : Fin n, J⁻¹ μ p * J a μ = if a = p then (1 : ℝ) else 0 := by
    intro a p
    have h := congrFun (congrFun hJJinv a) p
    calc ∑ μ : Fin n, J⁻¹ μ p * J a μ = ∑ μ : Fin n, J a μ * J⁻¹ μ p :=
          Finset.sum_congr rfl fun μ _ => mul_comm _ _
      _ = if a = p then (1 : ℝ) else 0 := by
          simpa [Matrix.mul_apply, Matrix.one_apply] using h
  have hR : ∀ q b : Fin n, ∑ ν : Fin n, J.transpose⁻¹ q ν * J b ν = if q = b then (1 : ℝ) else 0 := by
    intro q b
    have h := congrFun (congrFun hJTinvJT q) b
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h
  have hinv := pullbackMetric_invMetric φ g x hJ_det hg_det
  have hinv_entry : ∀ μ ν : Fin n,
      invMetric (pullbackMetric φ g) x μ ν =
        ∑ p : Fin n, ∑ q : Fin n, J⁻¹ μ p * invMetric g (φ x) p q * J.transpose⁻¹ q ν := by
    intro μ ν
    rw [hinv, Matrix.mul_apply]
    calc ∑ q : Fin n, (J⁻¹ * invMetric g (φ x)) μ q * J.transpose⁻¹ q ν
        = ∑ q : Fin n, (∑ p : Fin n, J⁻¹ μ p * invMetric g (φ x) p q) * J.transpose⁻¹ q ν := by
          refine Finset.sum_congr rfl fun q _ => by rw [Matrix.mul_apply]
      _ = ∑ q : Fin n, ∑ p : Fin n, J⁻¹ μ p * invMetric g (φ x) p q * J.transpose⁻¹ q ν := by
          refine Finset.sum_congr rfl fun q _ => Finset.sum_mul ..
      _ = ∑ p : Fin n, ∑ q : Fin n, J⁻¹ μ p * invMetric g (φ x) p q * J.transpose⁻¹ q ν :=
          Finset.sum_comm
  unfold ricciScalar
  simp_rw [hinv_entry, pullbackMetric_ricci φ g x hsym hg_cd hg_det hφ3 hJ_det]
  calc ∑ μ : Fin n, ∑ ν : Fin n,
          (∑ p : Fin n, ∑ q : Fin n, J⁻¹ μ p * invMetric g (φ x) p q * J.transpose⁻¹ q ν) *
          (∑ a : Fin n, ∑ b : Fin n, J a μ * J b ν * ricci g (φ x) a b)
      = ∑ p : Fin n, ∑ q : Fin n, ∑ a : Fin n, ∑ b : Fin n,
          (∑ μ : Fin n, J⁻¹ μ p * J a μ) * (∑ ν : Fin n, J.transpose⁻¹ q ν * J b ν) *
            (invMetric g (φ x) p q * ricci g (φ x) a b) := by
        calc ∑ μ : Fin n, ∑ ν : Fin n,
                (∑ p : Fin n, ∑ q : Fin n, J⁻¹ μ p * invMetric g (φ x) p q * J.transpose⁻¹ q ν) *
                (∑ a : Fin n, ∑ b : Fin n, J a μ * J b ν * ricci g (φ x) a b)
            = ∑ μ : Fin n, ∑ ν : Fin n, ∑ p : Fin n, ∑ q : Fin n, ∑ a : Fin n, ∑ b : Fin n,
                (J⁻¹ μ p * J a μ) * (J.transpose⁻¹ q ν * J b ν) *
                  (invMetric g (φ x) p q * ricci g (φ x) a b) := by
              refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
          _ = ∑ μ : Fin n, ∑ p : Fin n, ∑ ν : Fin n, ∑ q : Fin n, ∑ a : Fin n, ∑ b : Fin n, _ :=
              Finset.sum_congr rfl fun μ _ => Finset.sum_comm
          _ = ∑ p : Fin n, ∑ μ : Fin n, ∑ ν : Fin n, ∑ q : Fin n, ∑ a : Fin n, ∑ b : Fin n, _ :=
              Finset.sum_comm
          _ = ∑ p : Fin n, ∑ μ : Fin n, ∑ q : Fin n, ∑ ν : Fin n, ∑ a : Fin n, ∑ b : Fin n, _ :=
              Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun μ _ => Finset.sum_comm
          _ = ∑ p : Fin n, ∑ q : Fin n, ∑ μ : Fin n, ∑ ν : Fin n, ∑ a : Fin n, ∑ b : Fin n, _ :=
              Finset.sum_congr rfl fun p _ => Finset.sum_comm
          _ = ∑ p : Fin n, ∑ q : Fin n, ∑ μ : Fin n, ∑ a : Fin n, ∑ ν : Fin n, ∑ b : Fin n, _ :=
              Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
                Finset.sum_congr rfl fun μ _ => Finset.sum_comm
          _ = ∑ p : Fin n, ∑ q : Fin n, ∑ a : Fin n, ∑ μ : Fin n, ∑ ν : Fin n, ∑ b : Fin n, _ :=
              Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => Finset.sum_comm
          _ = ∑ p : Fin n, ∑ q : Fin n, ∑ a : Fin n, ∑ μ : Fin n, ∑ b : Fin n, ∑ ν : Fin n, _ :=
              Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
                Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun μ _ => Finset.sum_comm
          _ = ∑ p : Fin n, ∑ q : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ μ : Fin n, ∑ ν : Fin n, _ :=
              Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
                Finset.sum_congr rfl fun a _ => Finset.sum_comm
          _ = _ := by
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
                Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              rw [Finset.sum_mul, Finset.sum_mul]
              refine Finset.sum_congr rfl fun μ _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
    _ = ∑ p : Fin n, ∑ q : Fin n, invMetric g (φ x) p q * ricci g (φ x) p q := by
        refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        have ha : ∀ a : Fin n,
            (∑ μ : Fin n, J⁻¹ μ p * J a μ) *
              ∑ b : Fin n, (∑ ν : Fin n, J.transpose⁻¹ q ν * J b ν) *
                (invMetric g (φ x) p q * ricci g (φ x) a b) =
            (if a = p then (1 : ℝ) else 0) * (invMetric g (φ x) p q * ricci g (φ x) a q) := by
          intro a
          rw [hL a p]
          congr 1
          simp_rw [hR q]
          exact sum_ite_left q (fun b => invMetric g (φ x) p q * ricci g (φ x) a b)
        have hstep :
            ∑ a : Fin n, ∑ b : Fin n,
              (∑ μ : Fin n, J⁻¹ μ p * J a μ) * (∑ ν : Fin n, J.transpose⁻¹ q ν * J b ν) *
                (invMetric g (φ x) p q * ricci g (φ x) a b) =
            ∑ a : Fin n, (if a = p then (1 : ℝ) else 0) * (invMetric g (φ x) p q * ricci g (φ x) a q) := by
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [← ha a, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by ring
        rw [hstep]
        exact sum_ite_right p (fun a => invMetric g (φ x) p q * ricci g (φ x) a q)

/-- Exact `(0,2)` tensor transformation of `einsteinTensor` under any `C³` coordinate pullback. -/
theorem pullbackMetric_einsteinTensor {n : ℕ} (φ : Point n → Point n) (g : MetricField n) (x : Point n)
    (hsym : ∀ᶠ w in 𝓝 (φ x), ∀ a b, g w a b = g w b a)
    (hg_cd : ∀ a b, ContDiffAt ℝ 2 (fun w => g w a b) (φ x))
    (hg_det : IsUnit (g (φ x)).det)
    (hφ3 : ∀ a, ContDiffAt ℝ 3 (fun z => φ z a) x)
    (hJ_det : IsUnit (coordJac φ x).det)
    (μ ν : Fin n) :
    einsteinTensor (pullbackMetric φ g) x μ ν =
      ∑ a : Fin n, ∑ b : Fin n,
        coordJac φ x a μ * coordJac φ x b ν * einsteinTensor g (φ x) a b := by
  unfold einsteinTensor
  rw [pullbackMetric_ricci φ g x hsym hg_cd hg_det hφ3 hJ_det μ ν,
      pullbackMetric_ricciScalar φ g x hsym hg_cd hg_det hφ3 hJ_det,
      pullbackMetric_entry_eq φ g x μ ν]
  simp_rw [mul_sub, Finset.sum_sub_distrib]
  congr 1
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => by ring

/-- Exact `(0,2)` tensor transformation of `einsteinWithLambda` under any `C³` coordinate pullback. -/
theorem pullbackMetric_einsteinWithLambda {n : ℕ} (Λ : ℝ) (φ : Point n → Point n)
    (g : MetricField n) (x : Point n)
    (hsym : ∀ᶠ w in 𝓝 (φ x), ∀ a b, g w a b = g w b a)
    (hg_cd : ∀ a b, ContDiffAt ℝ 2 (fun w => g w a b) (φ x))
    (hg_det : IsUnit (g (φ x)).det)
    (hφ3 : ∀ a, ContDiffAt ℝ 3 (fun z => φ z a) x)
    (hJ_det : IsUnit (coordJac φ x).det)
    (μ ν : Fin n) :
    einsteinWithLambda Λ (pullbackMetric φ g) x μ ν =
      ∑ a : Fin n, ∑ b : Fin n,
        coordJac φ x a μ * coordJac φ x b ν * einsteinWithLambda Λ g (φ x) a b := by
  unfold einsteinWithLambda
  rw [pullbackMetric_einsteinTensor φ g x hsym hg_cd hg_det hφ3 hJ_det μ ν,
      pullbackMetric_entry_eq φ g x μ ν, Finset.mul_sum]
  simp_rw [mul_add, Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => by ring

end NonlinearPullback

/-! ## 6. Linear Reindexing Curvature Covariance & PhysLib / MTW Transport -/

section LinearReindexCovariance

open Filter Topology

theorem coordJac_mulVec {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (x : Point n) :
    coordJac (fun z => P.mulVec z) x = P := by
  ext a μ
  let L : Point n →L[ℝ] ℝ :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) a).comp
      (Matrix.mulVecLin P).toContinuousLinearMap)
  have hfun : (fun z : Point n => P.mulVec z a) = fun z => L z := rfl
  change pderiv (fun z : Point n => P.mulVec z a) μ x = P a μ
  rw [hfun, pderiv, L.hasFDerivAt.fderiv]
  simp [L]

theorem reindexMetric_eq_pullbackMetric {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (g : MetricField n) :
    reindexMetric P g = pullbackMetric (fun z => P.mulVec z) g := by
  funext y
  simp [reindexMetric, pullbackMetric, coordJac_mulVec]

private lemma contDiffAt_mulVec_coord {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (x : Point n) (a : Fin n) :
    ContDiffAt ℝ 3 (fun z : Point n => P.mulVec z a) x :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) a).comp
    (Matrix.mulVecLin P).toContinuousLinearMap).contDiff.contDiffAt

theorem reindexMetric_christoffel2 {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (g : MetricField n)
    (y : Point n) (hsym : ∀ a b, g (P.mulVec y) a b = g (P.mulVec y) b a)
    (hg_diff : ∀ a b, DifferentiableAt ℝ (fun w => g w a b) (P.mulVec y))
    (hg_det : IsUnit (g (P.mulVec y)).det) (hP : IsUnit P.det) (α μ ν : Fin n) :
    ∑ σ : Fin n, P α σ * christoffel2 (reindexMetric P g) μ ν σ y =
      ∑ a : Fin n, ∑ b : Fin n, P a μ * P b ν * christoffel2 g a b α (P.mulVec y) := by
  rw [reindexMetric_eq_pullbackMetric]
  have h := pullbackMetric_christoffel2 (fun z => P.mulVec z) g y hsym hg_diff hg_det
    (fun a => (contDiffAt_mulVec_coord P y a).of_le (by norm_num))
    (by rwa [coordJac_mulVec]) α μ ν
  have hp2 : pderiv2 (fun z : Point n => P.mulVec z α) μ ν y = 0 := by
    let L : Point n →L[ℝ] ℝ :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) α).comp
        (Matrix.mulVecLin P).toContinuousLinearMap)
    have hpd : pderiv (fun z : Point n => P.mulVec z α) μ = fun _ => L (Pi.single μ 1) := by
      funext z; simp [pderiv, show (fun w : Point n => P.mulVec w α) = fun w => L w from rfl,
        L.hasFDerivAt.fderiv]
    unfold pderiv2
    rw [hpd, pderiv_const]
  simpa [coordJac_mulVec, hp2] using h

theorem reindexMetric_riemann {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (g : MetricField n) (y : Point n)
    (hsym : ∀ᶠ w in 𝓝 (P.mulVec y), ∀ a b, g w a b = g w b a)
    (hg_cd : ∀ a b, ContDiffAt ℝ 2 (fun w => g w a b) (P.mulVec y))
    (hg_det : IsUnit (g (P.mulVec y)).det) (hP : IsUnit P.det) (ρ μ σ τ : Fin n) :
    riemann (reindexMetric P g) y ρ μ σ τ =
      ∑ d : Fin n, ∑ a : Fin n, ∑ b : Fin n, ∑ c : Fin n,
        P⁻¹ ρ d * P a μ * P b σ * P c τ * riemann g (P.mulVec y) d a b c := by
  rw [reindexMetric_eq_pullbackMetric]
  simpa [coordJac_mulVec] using pullbackMetric_riemann (fun z => P.mulVec z) g y hsym hg_cd hg_det
    (contDiffAt_mulVec_coord P y) (by rwa [coordJac_mulVec]) ρ μ σ τ

theorem reindexMetric_ricci {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (g : MetricField n) (y : Point n)
    (hsym : ∀ᶠ w in 𝓝 (P.mulVec y), ∀ a b, g w a b = g w b a)
    (hg_cd : ∀ a b, ContDiffAt ℝ 2 (fun w => g w a b) (P.mulVec y))
    (hg_det : IsUnit (g (P.mulVec y)).det) (hP : IsUnit P.det) (μ ν : Fin n) :
    ricci (reindexMetric P g) y μ ν =
      ∑ a : Fin n, ∑ b : Fin n, P a μ * P b ν * ricci g (P.mulVec y) a b := by
  rw [reindexMetric_eq_pullbackMetric]
  simpa [coordJac_mulVec] using pullbackMetric_ricci (fun z => P.mulVec z) g y hsym hg_cd hg_det
    (contDiffAt_mulVec_coord P y) (by rwa [coordJac_mulVec]) μ ν

theorem reindexMetric_ricciScalar {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (g : MetricField n) (y : Point n)
    (hsym : ∀ᶠ w in 𝓝 (P.mulVec y), ∀ a b, g w a b = g w b a)
    (hg_cd : ∀ a b, ContDiffAt ℝ 2 (fun w => g w a b) (P.mulVec y))
    (hg_det : IsUnit (g (P.mulVec y)).det) (hP : IsUnit P.det) :
    ricciScalar (reindexMetric P g) y = ricciScalar g (P.mulVec y) := by
  rw [reindexMetric_eq_pullbackMetric]
  exact pullbackMetric_ricciScalar (fun z => P.mulVec z) g y hsym hg_cd hg_det
    (contDiffAt_mulVec_coord P y) (by rwa [coordJac_mulVec])

theorem reindexMetric_einsteinTensor {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (g : MetricField n)
    (y : Point n)
    (hsym : ∀ᶠ w in 𝓝 (P.mulVec y), ∀ a b, g w a b = g w b a)
    (hg_cd : ∀ a b, ContDiffAt ℝ 2 (fun w => g w a b) (P.mulVec y))
    (hg_det : IsUnit (g (P.mulVec y)).det) (hP : IsUnit P.det) (μ ν : Fin n) :
    einsteinTensor (reindexMetric P g) y μ ν =
      ∑ a : Fin n, ∑ b : Fin n, P a μ * P b ν * einsteinTensor g (P.mulVec y) a b := by
  rw [reindexMetric_eq_pullbackMetric]
  simpa [coordJac_mulVec] using pullbackMetric_einsteinTensor (fun z => P.mulVec z) g y hsym hg_cd hg_det
    (contDiffAt_mulVec_coord P y) (by rwa [coordJac_mulVec]) μ ν

theorem reindexMetric_einsteinWithLambda {n : ℕ} (Λ : ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (g : MetricField n) (y : Point n)
    (hsym : ∀ᶠ w in 𝓝 (P.mulVec y), ∀ a b, g w a b = g w b a)
    (hg_cd : ∀ a b, ContDiffAt ℝ 2 (fun w => g w a b) (P.mulVec y))
    (hg_det : IsUnit (g (P.mulVec y)).det) (hP : IsUnit P.det) (μ ν : Fin n) :
    einsteinWithLambda Λ (reindexMetric P g) y μ ν =
      ∑ a : Fin n, ∑ b : Fin n, P a μ * P b ν * einsteinWithLambda Λ g (P.mulVec y) a b := by
  rw [reindexMetric_eq_pullbackMetric]
  simpa [coordJac_mulVec] using pullbackMetric_einsteinWithLambda Λ (fun z => P.mulVec z) g y hsym hg_cd hg_det
    (contDiffAt_mulVec_coord P y) (by rwa [coordJac_mulVec]) μ ν

private lemma isUnit_timePerm03_det : IsUnit timePerm03.det := by
  rw [timePerm03_det]; exact isUnit_iff_ne_zero.mpr (by norm_num)

theorem einsteinToPhysLib_einsteinTensor (g : MetricField 4) (y : Point 4)
    (hsym : ∀ᶠ w in 𝓝 (timePerm03.mulVec y), ∀ a b, g w a b = g w b a)
    (hg_cd : ∀ a b, ContDiffAt ℝ 2 (fun w => g w a b) (timePerm03.mulVec y))
    (hg_det : IsUnit (g (timePerm03.mulVec y)).det) (μ ν : Fin 4) :
    einsteinTensor (einsteinToPhysLib g) y μ ν =
      ∑ a : Fin 4, ∑ b : Fin 4,
        timePerm03 a μ * timePerm03 b ν * einsteinTensor g (timePerm03.mulVec y) a b :=
  reindexMetric_einsteinTensor timePerm03 g y hsym hg_cd hg_det isUnit_timePerm03_det μ ν

theorem einsteinToMTW_einsteinTensor (g : MetricField 4) (y : Point 4)
    (hsym : ∀ᶠ w in 𝓝 (timePerm03.mulVec y), ∀ a b, g w a b = g w b a)
    (hg_cd : ∀ a b, ContDiffAt ℝ 2 (fun w => g w a b) (timePerm03.mulVec y))
    (hg_det : IsUnit (g (timePerm03.mulVec y)).det) (μ ν : Fin 4) :
    einsteinTensor (einsteinToMTW g) y μ ν =
      ∑ a : Fin 4, ∑ b : Fin 4,
        timePerm03 a μ * timePerm03 b ν * einsteinTensor g (timePerm03.mulVec y) a b := by
  unfold einsteinToMTW
  rw [einsteinTensor_flip]
  exact einsteinToPhysLib_einsteinTensor g y hsym hg_cd hg_det μ ν

end LinearReindexCovariance

/-! ## 7. Smooth-Manifold Levi-Civita `ChartConnection` Bridge -/

section LeviCivitaManifoldBridge

open Filter Topology

private lemma pderiv_coord_eq_fderiv_apply {n : ℕ} {f : Point n → Point n} {x : Point n}
    (hf : DifferentiableAt ℝ f x) (α μ : Fin n) :
    pderiv (fun z => f z α) μ x = (fderiv ℝ f x (Pi.single μ 1)) α := by
  have hpr : HasFDerivAt (fun w => f w α)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) α).comp (fderiv ℝ f x)) x :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) α).hasFDerivAt.comp x hf.hasFDerivAt
  rw [pderiv, hpr.fderiv]
  rfl

private lemma transition_contDiffAt2' {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Point n) M]
    [IsManifold 𝓘(ℝ, Point n) 2 M] (e₁ e₂ : atlas (Point n) M) {p : M}
    (hp₁ : p ∈ e₁.1.source) (hp₂ : p ∈ e₂.1.source) :
    ContDiffAt ℝ 2 (e₂.1 ∘ e₁.1.symm) (e₁.1 p) := by
  have hc := (𝓘(ℝ, Point n)).contDiffWithinAt_extendCoordChange' (n := 2)
    (subset_maximalAtlas e₁.2) (subset_maximalAtlas e₂.2) hp₁ hp₂
  have heq : ((𝓘(ℝ, Point n)).extendCoordChange e₁.1 e₂.1 : Point n → Point n) = e₂.1 ∘ e₁.1.symm := by
    funext x; simp [ModelWithCorners.extendCoordChange]
  rw [heq] at hc
  simpa only [OpenPartialHomeomorph.extend_coe, modelWithCornersSelf_coe, Set.range_id,
    contDiffWithinAt_univ, Function.comp_apply, id_eq] using hc

private lemma chartJac_eq_coordJac {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Point n) M]
    [IsManifold 𝓘(ℝ, Point n) 2 M] (e₁ e₂ : atlas (Point n) M) {p : M}
    (hp₁ : p ∈ e₁.1.source) (hp₂ : p ∈ e₂.1.source) :
    chartJac e₁ e₂ p = coordJac (e₂.1 ∘ e₁.1.symm) (e₁.1 p) := by
  have hf : DifferentiableAt ℝ (e₂.1 ∘ e₁.1.symm) (e₁.1 p) :=
    (transition_contDiffAt2' e₁ e₂ hp₁ hp₂).differentiableAt (by norm_num)
  ext α μ
  unfold chartJac coordJac
  simp only [Matrix.of_apply]
  rw [chartChangeLin_eq_fderiv, pderiv_coord_eq_fderiv_apply hf α μ]

private lemma chartJac_isUnit_det {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Point n) M]
    [IsManifold 𝓘(ℝ, Point n) 2 M] (e₁ e₂ : atlas (Point n) M) {p : M}
    (hp₁ : p ∈ e₁.1.source) (hp₂ : p ∈ e₂.1.source) :
    IsUnit (chartJac e₁ e₂ p).det := by
  have hmul : chartJac e₂ e₁ p * chartJac e₁ e₂ p = 1 := chartJac_mul_inv e₁ e₂ hp₁ hp₂
  have hdet : (chartJac e₂ e₁ p).det * (chartJac e₁ e₂ p).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  exact isUnit_iff_exists_inv.mpr ⟨(chartJac e₂ e₁ p).det, by rw [mul_comm, hdet]⟩

private lemma chartHess_eq_pderiv2 {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Point n) M]
    [IsManifold 𝓘(ℝ, Point n) 2 M] (e₁ e₂ : atlas (Point n) M) {p : M}
    (hp₁ : p ∈ e₁.1.source) (hp₂ : p ∈ e₂.1.source) (α μ ν : Fin n) :
    chartHess e₁ e₂ p α μ ν = pderiv2 (fun z => (e₂.1 ∘ e₁.1.symm) z α) μ ν (e₁.1 p) := by
  have hcd_ev : ∀ᶠ z in 𝓝 (e₁.1 p), ContDiffAt ℝ 2 (e₂.1 ∘ e₁.1.symm) z :=
    (transition_contDiffAt2' e₁ e₂ hp₁ hp₂).eventually (by simp)
  unfold chartHess pderiv2
  apply pderiv_congr_nhds
  filter_upwards [hcd_ev] with z hz
  unfold chartJacAt
  exact (pderiv_coord_eq_fderiv_apply (hz.differentiableAt (by norm_num)) α μ).symm

/-- Construct the canonical Levi-Civita `ChartConnection n M` on any `C²` smooth manifold `M` equipped
with a `ChartCovTensor2` whose chart coordinate representatives are pointwise symmetric, non-degenerate,
and differentiable. Proves Einstein's inhomogeneous Christoffel law (22) directly via
`pullbackMetric_christoffel2`. -/
noncomputable def ChartCovTensor2.toLeviCivitaConnection {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Point n) M] [IsManifold 𝓘(ℝ, Point n) 2 M]
    (T : ChartCovTensor2 n M)
    (hsym : ∀ (e : atlas (Point n) M) (p : M), p ∈ e.1.source → ∀ μ ν, T.comp e (e.1 p) μ ν = T.comp e (e.1 p) ν μ)
    (hdet : ∀ (e : atlas (Point n) M) (p : M), p ∈ e.1.source → IsUnit (T.comp e (e.1 p)).det)
    (hdiff : ∀ (e : atlas (Point n) M) (p : M), p ∈ e.1.source → ∀ μ ν, DifferentiableAt ℝ (fun z => T.comp e z μ ν) (e.1 p)) :
    ChartConnection n M where
  comp e x μ ν σ := christoffel2 (T.comp e) μ ν σ x
  christoffel_law e₁ e₂ p hp₁ hp₂ α μ ν := by
    have hcont : ContinuousAt e₁.1.symm (e₁.1 p) := e₁.1.continuousAt_symm (e₁.1.map_source hp₁)
    have hopen : IsOpen (e₁.1.source ∩ e₂.1.source) := e₁.1.open_source.inter e₂.1.open_source
    have hpre : e₁.1.symm ⁻¹' (e₁.1.source ∩ e₂.1.source) ∈ 𝓝 (e₁.1 p) :=
      hcont.preimage_mem_nhds (hopen.mem_nhds ((e₁.1.left_inv hp₁).symm ▸ ⟨hp₁, hp₂⟩))
    have htarg : e₁.1.target ∈ 𝓝 (e₁.1 p) := e₁.1.open_target.mem_nhds (e₁.1.map_source hp₁)
    have hev_pull : T.comp e₁ =ᶠ[𝓝 (e₁.1 p)] pullbackMetric (e₂.1 ∘ e₁.1.symm) (T.comp e₂) := by
      filter_upwards [htarg, hpre] with z hz_targ hz_pre
      rcases hz_pre with ⟨hq₁, hq₂⟩
      set q := e₁.1.symm z
      have hzq : z = e₁.1 q := (e₁.1.right_inv hz_targ).symm
      rw [hzq]
      ext a b
      rw [T.cov2_law e₁ e₂ q hq₁ hq₂ a b, pullbackMetric_entry_eq]
      simp only [Function.comp_apply, e₁.1.left_inv hq₁]
      rw [chartJac_eq_coordJac e₁ e₂ hq₁ hq₂]
    simp_rw [christoffel2_congr_nhds hev_pull μ ν]
    have hφ2 : ∀ a, ContDiffAt ℝ 2 (fun z => (e₂.1 ∘ e₁.1.symm) z a) (e₁.1 p) := fun a =>
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) a).contDiff.contDiffAt.comp _
        (transition_contDiffAt2' e₁ e₂ hp₁ hp₂)
    have hpull := pullbackMetric_christoffel2 (e₂.1 ∘ e₁.1.symm) (T.comp e₂) (e₁.1 p)
      (by simpa [e₁.1.left_inv hp₁] using hsym e₂ p hp₂)
      (by simpa [e₁.1.left_inv hp₁] using hdiff e₂ p hp₂)
      (by simpa [e₁.1.left_inv hp₁] using hdet e₂ p hp₂)
      hφ2
      (by rw [← chartJac_eq_coordJac e₁ e₂ hp₁ hp₂]; exact chartJac_isUnit_det e₁ e₂ hp₁ hp₂)
      α μ ν
    have hJ : coordJac (e₂.1 ∘ e₁.1.symm) (e₁.1 p) = chartJac e₁ e₂ p :=
      (chartJac_eq_coordJac e₁ e₂ hp₁ hp₂).symm
    have hhess : pderiv2 (fun z => (e₂.1 ∘ e₁.1.symm) z α) μ ν (e₁.1 p) = chartHess e₁ e₂ p α μ ν :=
      (chartHess_eq_pderiv2 e₁ e₂ hp₁ hp₂ α μ ν).symm
    rw [← hJ, ← hhess]
    simpa [Function.comp_apply, e₁.1.left_inv hp₁] using hpull

private lemma adapter_comp_eq_pullback {n : ℕ} (G : CoordMetricAdapter n)
    (e : atlas (Point n) (Point n)) {p : Point n} (hp : p ∈ e.1.source) :
    G.toChartCovTensor2.comp e =ᶠ[𝓝 (e.1 p)] pullbackMetric e.1.symm G.metric := by
  have hcont : ContinuousAt e.1.symm (e.1 p) := e.1.continuousAt_symm (e.1.map_source hp)
  have htarg : e.1.target ∈ 𝓝 (e.1 p) := e.1.open_target.mem_nhds (e.1.map_source hp)
  have hsrc : e.1.symm ⁻¹' e.1.source ∈ 𝓝 (e.1 p) :=
    hcont.preimage_mem_nhds (e.1.open_source.mem_nhds ((e.1.left_inv hp).symm ▸ hp))
  filter_upwards [htarg, hsrc] with z hz_targ hz_src
  set q : Point n := e.1.symm z
  have hzq : z = e.1 q := (e.1.right_inv hz_targ).symm
  have hq_ach : q ∈ (achart (Point n) q).1.source := mem_chart_source (Point n) q
  have hcomp_law := G.toChartCovTensor2.cov2_law e (achart (Point n) q) q hz_src hq_ach
  ext μ ν
  rw [← hzq] at hcomp_law
  rw [hcomp_law μ ν, pullbackMetric_entry_eq]
  have hach_id : G.toChartCovTensor2.comp (achart (Point n) q) ((achart (Point n) q).1 q) = G.metric q := by
    ext a b
    let va : TangentSpace 𝓘(ℝ, Point n) q := Pi.single a (1 : ℝ)
    let vb : TangentSpace 𝓘(ℝ, Point n) q := Pi.single b (1 : ℝ)
    have h1 := G.toChartCovTensor2_agree q va vb
    have h2 : evalInChart G.toChartCovTensor2 (achart (Point n) q) q va vb =
        G.toChartCovTensor2.comp (achart (Point n) q) ((achart (Point n) q).1 q) a b := by
      unfold evalInChart
      rw [coordVec_achart q va, coordVec_achart q vb]
      simp [va, vb, Pi.single_apply]
    have h3 : G.toBilinForm q va vb = G.metric q a b := by
      simp [CoordMetricAdapter.toBilinForm_apply, va, vb, Pi.single_apply]
    exact h2.symm.trans (h1.trans h3)
  have hJac_q : chartJac e (achart (Point n) q) q = coordJac e.1.symm z := by
    have hq_src : q ∈ e.1.source := hz_src
    have hdiff : DifferentiableAt ℝ ((achart (Point n) q).1 ∘ e.1.symm) z := by
      simpa [← hzq] using (transition_contDiffAt2' e (achart (Point n) q) hq_src hq_ach).differentiableAt (by norm_num)
    ext α μ
    unfold chartJac coordJac
    simp only [Matrix.of_apply]
    rw [chartChangeLin_eq_fderiv, ← hzq, ← pderiv_coord_eq_fderiv_apply hdiff α μ]
    rfl
  simp_rw [hach_id, hJac_q]
  rfl

/-- Canonical `ChartConnection n (Point n)` induced by any `CoordMetricAdapter n` with differentiable
coordinate metric components, connecting `Core.CoordinateGR` directly to `ManifoldBridge.ChartConnection`. -/
noncomputable def CoordMetricAdapter.toChartConnection {n : ℕ} (G : CoordMetricAdapter n)
    (hG : ∀ x a b, DifferentiableAt ℝ (fun w => G.metric w a b) x) :
    ChartConnection n (Point n) :=
  G.toChartCovTensor2.toLeviCivitaConnection
    (fun e p hp μ ν => by
      have hev := (adapter_comp_eq_pullback G e hp).self_of_nhds
      rw [hev]
      exact pullbackMetric_symm e.1.symm G.metric (e.1 p) (G.symm _) μ ν)
    (fun e p hp => by
      have hev := (adapter_comp_eq_pullback G e hp).self_of_nhds
      rw [hev, pullbackMetric, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      have hJ : coordJac e.1.symm (e.1 p) = chartJac e (achart (Point n) p) p := by
        have hdiff : DifferentiableAt ℝ ((achart (Point n) p).1 ∘ e.1.symm) (e.1 p) :=
          (transition_contDiffAt2' e (achart (Point n) p) hp (mem_chart_source (Point n) p)).differentiableAt (by norm_num)
        ext α μ
        unfold chartJac coordJac
        simp only [Matrix.of_apply]
        rw [chartChangeLin_eq_fderiv, ← pderiv_coord_eq_fderiv_apply hdiff α μ]
        rfl
      have hJ_unit : IsUnit (coordJac e.1.symm (e.1 p)).det := by
        rw [hJ]; exact chartJac_isUnit_det e (achart (Point n) p) hp (mem_chart_source (Point n) p)
      exact (hJ_unit.mul (G.nondeg _)).mul hJ_unit)
    (fun e p hp μ ν => by
      have hev := adapter_comp_eq_pullback G e hp
      have hsym_eq : (fun z => G.toChartCovTensor2.comp e z μ ν) =ᶠ[𝓝 (e.1 p)]
          fun z => pullbackMetric e.1.symm G.metric z μ ν := by
        filter_upwards [hev] with z hz; exact congrFun (congrFun hz μ) ν
      rw [Filter.EventuallyEq.differentiableAt_iff hsym_eq]
      have heq : (fun z => pullbackMetric e.1.symm G.metric z μ ν) =
          fun z => ∑ a : Fin n, ∑ b : Fin n,
            coordJac e.1.symm z a μ * coordJac e.1.symm z b ν * G.metric (e.1.symm z) a b :=
        funext fun z => pullbackMetric_entry_eq e.1.symm G.metric z μ ν
      rw [heq]
      have hsymm_cd2 : ContDiffAt ℝ 2 e.1.symm (e.1 p) :=
        transition_contDiffAt2' e (achart (Point n) p) hp (mem_chart_source (Point n) p)
      have hsymm_diff : DifferentiableAt ℝ e.1.symm (e.1 p) :=
        hsymm_cd2.differentiableAt (by norm_num)
      have hJ_diff : ∀ a m : Fin n, DifferentiableAt ℝ (fun z => coordJac e.1.symm z a m) (e.1 p) := by
        intro a m
        have hcd := contDiffAt_coordJac e.1.symm (k := 1)
          (fun c => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) c).contDiff.contDiffAt.comp _ hsymm_cd2)
          a m
        exact hcd.differentiableAt one_ne_zero
      exact DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
        ((hJ_diff a μ).mul (hJ_diff b ν)).mul ((hG _ a b).comp _ hsymm_diff))

theorem CoordMetricAdapter.toChartConnection_comp_achart {n : ℕ} (G : CoordMetricAdapter n)
    (hG : ∀ x a b, DifferentiableAt ℝ (fun w => G.metric w a b) x)
    (x : Point n) (μ ν σ : Fin n) :
    (G.toChartConnection hG).comp (achart (Point n) x) x μ ν σ = christoffel2 G.metric μ ν σ x := by
  change christoffel2 (G.toChartCovTensor2.comp (achart (Point n) x)) μ ν σ x = _
  have hev := adapter_comp_eq_pullback G (achart (Point n) x) (mem_chart_source (Point n) x)
  have hpull_id : pullbackMetric (achart (Point n) x).1.symm G.metric = G.metric := by
    funext z
    have hsymm_id : ((achart (Point n) x).1.symm : Point n → Point n) = fun w => w := rfl
    have hJac_id : coordJac (fun w : Point n => w) z = (1 : Matrix (Fin n) (Fin n) ℝ) := by
      have h := coordJac_mulVec (1 : Matrix (Fin n) (Fin n) ℝ) z
      simpa [Matrix.one_mulVec] using h
    rw [pullbackMetric, hsymm_id, hJac_id]
    simp
  simp only [show ((achart (Point n) x).1 x) = x from rfl, hpull_id] at hev
  exact christoffel2_congr_nhds hev μ ν σ

end LeviCivitaManifoldBridge


end EinsteinFormal.Core
