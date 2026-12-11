import EinsteinFormal.Brownsche1905.Statements65
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Proofs for Einstein (1905), *Über die von der molekularkinetischen Theorie der Wärme geforderte Bewegung von in ruhenden Flüssigkeiten suspendierten Teilchen*, leg 65

Proves all three statements of `EinsteinFormal.Brownsche1905.Statements65`:
* `eqStokesEinstein1905`
* `eqDiffusionKernel1905`
* `eqMeanSqDisplacement1905`
-/

set_option autoImplicit false

namespace Einstein1905.Brownsche

open Filter Topology MeasureTheory

/-! ## 1. § 3: Stokes–Einstein diffusion coefficient -/

theorem eqStokesEinstein1905 : EqStokesEinstein1905 := by
  intro R T N k P D K x ν hR hT hN hk hP hν hν' hosm
  have hden : 0 < 6 * Real.pi * k * P := by positivity
  have hd_osm : deriv (fun y => osmoticPressure R T N (ν y)) x = (R * T / N) * deriv ν x := by
    have hfn : (fun y => osmoticPressure R T N (ν y)) = fun y => (R * T / N) * ν y := rfl
    rw [hfn]
    exact (hν.hasDerivAt.const_mul (R * T / N)).deriv
  rw [hd_osm] at hosm
  have hflux : ν x * stokesVelocity K k P = stokesEinsteinD R T N k P * deriv ν x := by
    unfold stokesVelocity stokesEinsteinD
    have hKν : ν x * K = (R * T / N) * deriv ν x := by linarith
    calc ν x * (K / (6 * Real.pi * k * P))
        = (ν x * K) / (6 * Real.pi * k * P) := by ring
      _ = ((R * T / N) * deriv ν x) / (6 * Real.pi * k * P) := by rw [hKν]
      _ = ((R * T / N) / (6 * Real.pi * k * P)) * deriv ν x := by ring
  rw [hflux]
  constructor
  · intro h
    exact (mul_right_cancel₀ hν' h).symm
  · intro h
    rw [h]

/-! ## 2. § 4: Exact 1D diffusion PDE `∂f/∂t = D ∂²f/∂x²` for the Gaussian kernel -/

theorem eqDiffusionKernel1905 : EqDiffusionKernel1905 := by
  intro n D x t hD ht
  have hc : 0 < 4 * Real.pi * D * t := by positivity
  have h4Dt : 0 < 4 * D * t := by positivity
  have hsqrt_pos : 0 < Real.sqrt (4 * Real.pi * D * t) := Real.sqrt_pos.mpr hc
  have hsqrt_sq : Real.sqrt (4 * Real.pi * D * t) ^ 2 = 4 * Real.pi * D * t :=
    Real.sq_sqrt hc.le
  -- Time derivative `∂f/∂t`
  have hd_sqrt : HasDerivAt (fun τ : ℝ => Real.sqrt (4 * Real.pi * D * τ))
      (2 * Real.pi * D / Real.sqrt (4 * Real.pi * D * t)) t := by
    have hlin : HasDerivAt (fun τ : ℝ => 4 * Real.pi * D * τ) (4 * Real.pi * D) t := by
      convert (hasDerivAt_id' t).const_mul (4 * Real.pi * D) using 1; ring
    have hpow : HasDerivAt (fun u : ℝ => u ^ ((1 : ℝ) / 2))
        ((1 / 2 : ℝ) * (4 * Real.pi * D * t) ^ ((1 : ℝ) / 2 - 1)) (4 * Real.pi * D * t) :=
      Real.hasDerivAt_rpow_const (Or.inl hc.ne')
    have hcomp : HasDerivAt (fun τ : ℝ => (4 * Real.pi * D * τ) ^ ((1 : ℝ) / 2))
        ((1 / 2 : ℝ) * (4 * Real.pi * D * t) ^ ((1 : ℝ) / 2 - 1) * (4 * Real.pi * D)) t := by
      simpa only [Function.comp_def] using hpow.comp t hlin
    have hfn : (fun τ : ℝ => Real.sqrt (4 * Real.pi * D * τ)) =
        fun τ : ℝ => (4 * Real.pi * D * τ) ^ ((1 : ℝ) / 2) := by
      funext τ; exact Real.sqrt_eq_rpow _
    have hcomp' : HasDerivAt (fun τ : ℝ => Real.sqrt (4 * Real.pi * D * τ))
        ((1 / 2 : ℝ) * (4 * Real.pi * D * t) ^ ((1 : ℝ) / 2 - 1) * (4 * Real.pi * D)) t := by
      rwa [hfn]
    convert hcomp' using 1
    have hneg : (4 * Real.pi * D * t) ^ ((1 : ℝ) / 2 - 1) = (Real.sqrt (4 * Real.pi * D * t))⁻¹ := by
      rw [Real.rpow_sub hc, Real.rpow_one, ← Real.sqrt_eq_rpow, div_eq_iff hc.ne',
        eq_inv_mul_iff_mul_eq₀ hsqrt_pos.ne', Real.mul_self_sqrt hc.le]
    rw [hneg]
    field_simp [hsqrt_pos.ne']
    ring
  have hd_pref : HasDerivAt (fun τ : ℝ => n / Real.sqrt (4 * Real.pi * D * τ))
      (-(n / (2 * t * Real.sqrt (4 * Real.pi * D * t)))) t := by
    convert (hasDerivAt_const t n).div hd_sqrt hsqrt_pos.ne' using 1
    field_simp [hsqrt_pos.ne', ht.ne', hD.ne', Real.pi_ne_zero]
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hd_exp_t : HasDerivAt (fun τ : ℝ => Real.exp (-(x ^ 2) / (4 * D * τ)))
      ((x ^ 2 / (4 * D * t ^ 2)) * Real.exp (-(x ^ 2) / (4 * D * t))) t := by
    have hlin : HasDerivAt (fun τ : ℝ => 4 * D * τ) (4 * D) t := by
      convert (hasDerivAt_id' t).const_mul (4 * D) using 1; ring
    have harg : HasDerivAt (fun τ : ℝ => -(x ^ 2) / (4 * D * τ)) (x ^ 2 / (4 * D * t ^ 2)) t := by
      convert (hasDerivAt_const t (-(x ^ 2))).div hlin h4Dt.ne' using 1
      field_simp [hD.ne', ht.ne']
      ring
    have hexp : HasDerivAt (fun τ : ℝ => Real.exp (-(x ^ 2) / (4 * D * τ)))
        (Real.exp (-(x ^ 2) / (4 * D * t)) * (x ^ 2 / (4 * D * t ^ 2))) t := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_exp _).comp t harg
    convert hexp using 1; ring
  have hd_t : HasDerivAt (fun τ : ℝ => brownianDensity n D x τ)
      ((n / Real.sqrt (4 * Real.pi * D * t)) * Real.exp (-(x ^ 2) / (4 * D * t)) *
        (x ^ 2 / (4 * D * t ^ 2) - 1 / (2 * t))) t := by
    have hfn : (fun τ => brownianDensity n D x τ) =
        fun τ => (n / Real.sqrt (4 * Real.pi * D * τ)) * Real.exp (-(x ^ 2) / (4 * D * τ)) := rfl
    rw [hfn]
    convert hd_pref.mul hd_exp_t using 1
    field_simp [hsqrt_pos.ne', hD.ne', ht.ne']
    ring
  -- Spatial derivatives `∂f/∂x` and `∂²f/∂x²`
  set A := n / Real.sqrt (4 * Real.pi * D * t)
  have hd_x1 : ∀ y : ℝ, HasDerivAt (fun z : ℝ => brownianDensity n D z t)
      (A * (-(y / (2 * D * t))) * Real.exp (-(y ^ 2) / (4 * D * t))) y := fun y => by
    have harg : HasDerivAt (fun z : ℝ => -(z ^ 2) / (4 * D * t)) (-(y / (2 * D * t))) y := by
      convert (((hasDerivAt_id' y).pow 2).neg).div_const (4 * D * t) using 1
      field_simp [hD.ne', ht.ne']
      ring
    have hexp : HasDerivAt (fun z : ℝ => Real.exp (-(z ^ 2) / (4 * D * t)))
        (Real.exp (-(y ^ 2) / (4 * D * t)) * (-(y / (2 * D * t)))) y := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_exp _).comp y harg
    have hfn : (fun z => brownianDensity n D z t) =
        fun z => A * Real.exp (-(z ^ 2) / (4 * D * t)) := rfl
    rw [hfn]
    convert hexp.const_mul A using 1
    ring
  have hdx1_eq : (fun y : ℝ => deriv (fun z : ℝ => brownianDensity n D z t) y) =
      fun y : ℝ => (A * (-(y / (2 * D * t)))) * Real.exp (-(y ^ 2) / (4 * D * t)) := by
    funext y; exact (hd_x1 y).deriv
  have hd_x2 : HasDerivAt
      (fun y : ℝ => (A * (-(y / (2 * D * t)))) * Real.exp (-(y ^ 2) / (4 * D * t)))
      (A * Real.exp (-(x ^ 2) / (4 * D * t)) * (x ^ 2 / (4 * D ^ 2 * t ^ 2) - 1 / (2 * D * t))) x := by
    have h1 : HasDerivAt (fun y : ℝ => A * (-(y / (2 * D * t)))) (-(A / (2 * D * t))) x := by
      convert (((hasDerivAt_id' x).div_const (2 * D * t)).neg).const_mul A using 1
      ring
    have harg : HasDerivAt (fun y : ℝ => -(y ^ 2) / (4 * D * t)) (-(x / (2 * D * t))) x := by
      convert (((hasDerivAt_id' x).pow 2).neg).div_const (4 * D * t) using 1
      field_simp [hD.ne', ht.ne']
      ring
    have h2 : HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2) / (4 * D * t)))
        (Real.exp (-(x ^ 2) / (4 * D * t)) * (-(x / (2 * D * t)))) x := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_exp _).comp x harg
    convert h1.mul h2 using 1
    field_simp [hD.ne', ht.ne']
    ring
  rw [hd_t.deriv, hdx1_eq, hd_x2.deriv]
  dsimp only [A]
  field_simp [hsqrt_pos.ne', hD.ne', ht.ne']

/-! ## 3. § 4: Exact Gaussian normalization and mean-squared displacement `⟨x²⟩ = 2 D t` -/

private lemma integrable_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    Integrable (fun x : ℝ => x ^ 2 * Real.exp (-b * x ^ 2)) := by
  have hdom : Integrable (fun x : ℝ => (2 / b) * Real.exp (-(b / 2) * x ^ 2)) :=
    (integrable_exp_neg_mul_sq (half_pos hb)).const_mul (2 / b)
  refine hdom.mono' (by fun_prop) (Filter.Eventually.of_forall fun x => ?_)
  have hnn : 0 ≤ x ^ 2 * Real.exp (-b * x ^ 2) := by positivity
  rw [Real.norm_of_nonneg hnn]
  have hexp_le : (b / 2) * x ^ 2 ≤ Real.exp ((b / 2) * x ^ 2) := by
    linarith [Real.add_one_le_exp ((b / 2) * x ^ 2)]
  have hx2_le : x ^ 2 ≤ (2 / b) * Real.exp ((b / 2) * x ^ 2) := by
    have hmul := mul_le_mul_of_nonneg_left hexp_le (by positivity : 0 ≤ 2 / b)
    have hlhs : (2 / b) * ((b / 2) * x ^ 2) = x ^ 2 := by field_simp [hb.ne']
    linarith
  have hprod := mul_le_mul_of_nonneg_right hx2_le (Real.exp_pos (-b * x ^ 2)).le
  calc x ^ 2 * Real.exp (-b * x ^ 2)
      ≤ (2 / b) * Real.exp ((b / 2) * x ^ 2) * Real.exp (-b * x ^ 2) := hprod
    _ = (2 / b) * (Real.exp ((b / 2) * x ^ 2) * Real.exp (-b * x ^ 2)) := by ring
    _ = (2 / b) * Real.exp ((b / 2) * x ^ 2 + (-b * x ^ 2)) := by rw [Real.exp_add]
    _ = (2 / b) * Real.exp (-(b / 2) * x ^ 2) := by ring_nf

private lemma tendsto_mul_exp_neg_mul_sq_atTop {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ => x * Real.exp (-b * x ^ 2)) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun x : ℝ => (b * x)⁻¹) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
    rw [Real.norm_of_nonneg (by positivity)]
    have h1 : b * x ^ 2 ≤ Real.exp (b * x ^ 2) := by linarith [Real.add_one_le_exp (b * x ^ 2)]
    have h2 : Real.exp (-b * x ^ 2) ≤ (b * x ^ 2)⁻¹ := by
      rw [show -b * x ^ 2 = -(b * x ^ 2) by ring, Real.exp_neg]
      exact inv_anti₀ (by positivity) h1
    calc x * Real.exp (-b * x ^ 2) ≤ x * (b * x ^ 2)⁻¹ :=
          mul_le_mul_of_nonneg_left h2 hx.le
      _ = (b * x)⁻¹ := by field_simp [hb.ne', hx.ne']
  · exact tendsto_inv_atTop_zero.comp (tendsto_id.const_mul_atTop hb)

private lemma tendsto_mul_exp_neg_mul_sq_atBot {b : ℝ} (hb : 0 < b) :
    Tendsto (fun x : ℝ => x * Real.exp (-b * x ^ 2)) atBot (𝓝 0) := by
  have htop := (tendsto_mul_exp_neg_mul_sq_atTop hb).neg
  have hcomp := htop.comp tendsto_neg_atBot_atTop
  simpa [Function.comp_def, neg_sq] using hcomp

private lemma integral_sq_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) :
    ∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2) = (1 / (2 * b)) * Real.sqrt (Real.pi / b) := by
  let F : ℝ → ℝ := fun x => -(1 / (2 * b)) * (x * Real.exp (-b * x ^ 2))
  let f' : ℝ → ℝ := fun x => x ^ 2 * Real.exp (-b * x ^ 2) - (1 / (2 * b)) * Real.exp (-b * x ^ 2)
  have hderiv : ∀ x : ℝ, HasDerivAt F (f' x) x := fun x => by
    have harg : HasDerivAt (fun y : ℝ => -b * y ^ 2) (-2 * b * x) x := by
      convert ((hasDerivAt_id' x).pow 2).const_mul (-b) using 1; ring
    have hexp : HasDerivAt (fun y : ℝ => Real.exp (-b * y ^ 2))
        (Real.exp (-b * x ^ 2) * (-2 * b * x)) x := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_exp _).comp x harg
    have hprod : HasDerivAt (fun y : ℝ => y * Real.exp (-b * y ^ 2))
        (1 * Real.exp (-b * x ^ 2) + x * (Real.exp (-b * x ^ 2) * (-2 * b * x))) x :=
      (hasDerivAt_id' x).mul hexp
    convert hprod.const_mul (-(1 / (2 * b))) using 1
    dsimp only [f']
    field_simp [hb.ne']
    ring
  have hf'_int : Integrable f' :=
    (integrable_sq_mul_exp_neg_mul_sq hb).sub
      ((integrable_exp_neg_mul_sq hb).const_mul (1 / (2 * b)))
  have hbot : Tendsto F atBot (𝓝 0) := by
    simpa [F] using (tendsto_mul_exp_neg_mul_sq_atBot hb).const_mul (-(1 / (2 * b)))
  have htop : Tendsto F atTop (𝓝 0) := by
    simpa [F] using (tendsto_mul_exp_neg_mul_sq_atTop hb).const_mul (-(1 / (2 * b)))
  have hzero : ∫ x : ℝ, f' x = 0 := by
    simpa using MeasureTheory.integral_of_hasDerivAt_of_tendsto hderiv hf'_int hbot htop
  have hsub : ∫ x : ℝ, f' x =
      (∫ x : ℝ, x ^ 2 * Real.exp (-b * x ^ 2)) -
      (1 / (2 * b)) * ∫ x : ℝ, Real.exp (-b * x ^ 2) := by
    dsimp only [f']
    rw [MeasureTheory.integral_sub (integrable_sq_mul_exp_neg_mul_sq hb)
      ((integrable_exp_neg_mul_sq hb).const_mul (1 / (2 * b))),
      MeasureTheory.integral_const_mul]
  rw [integral_gaussian b] at hsub
  linarith

theorem eqMeanSqDisplacement1905 : EqMeanSqDisplacement1905 := by
  refine ⟨?_, ?_⟩
  · intro n D t hD ht
    set b : ℝ := (4 * D * t)⁻¹
    have hb : 0 < b := by positivity
    have h4pi : Real.pi / b = 4 * Real.pi * D * t := by
      dsimp only [b]; field_simp [hD.ne', ht.ne']
    have hsqrt_pos : 0 < Real.sqrt (4 * Real.pi * D * t) := Real.sqrt_pos.mpr (by positivity)
    have hfn1 : (fun x : ℝ => brownianDensity n D x t) =
        fun x : ℝ => (n / Real.sqrt (4 * Real.pi * D * t)) * Real.exp (-b * x ^ 2) := by
      funext x
      unfold brownianDensity
      dsimp only [b]
      congr 2
      ring
    have hnorm : (∫ x : ℝ, brownianDensity n D x t) = n := by
      rw [hfn1, MeasureTheory.integral_const_mul, integral_gaussian b, h4pi]
      field_simp [hsqrt_pos.ne']
    have hfn2 : (fun x : ℝ => x ^ 2 * brownianDensity n D x t) =
        fun x : ℝ => (n / Real.sqrt (4 * Real.pi * D * t)) * (x ^ 2 * Real.exp (-b * x ^ 2)) := by
      funext x
      unfold brownianDensity
      dsimp only [b]
      have hexp : -(x ^ 2) / (4 * D * t) = -(4 * D * t)⁻¹ * x ^ 2 := by ring
      rw [hexp]
      ring
    have hmom2 : (∫ x : ℝ, x ^ 2 * brownianDensity n D x t) = 2 * D * t * n := by
      rw [hfn2, MeasureTheory.integral_const_mul, integral_sq_mul_exp_neg_mul_sq hb, h4pi]
      dsimp only [b]
      field_simp [hsqrt_pos.ne', hD.ne', ht.ne']
      ring
    refine ⟨hnorm, hmom2, ?_⟩
    intro hn
    rw [hnorm, hmom2]
    field_simp [hn]
  · intro R T N k P t hR hT hN hk hP ht
    unfold stokesEinsteinD
    have harg : 2 * ((R * T / N) / (6 * Real.pi * k * P)) * t =
        t * ((R * T / N) / (3 * Real.pi * k * P)) := by
      field_simp [hN.ne', hk.ne', hP.ne', Real.pi_ne_zero]
      ring
    rw [harg, Real.sqrt_mul ht.le]

end Einstein1905.Brownsche
