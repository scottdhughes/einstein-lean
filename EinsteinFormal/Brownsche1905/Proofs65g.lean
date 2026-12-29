import EinsteinFormal.Brownsche1905.Statements65g
import EinsteinFormal.Brownsche1905.Proofs65
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.Probability.CDF
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Proofs: diffusion from one point (1905), leg 65g

The characteristic function of `f(·, t)` satisfies `∂/∂t = −D k²` (test functions `cos kx`, `sin kx`, cut off far out). So `f(·, t) dx / n` is the
convolution of one probability measure `ν` with the normal distribution of variance `2Dt`. As `f(x, t) → 0` at each `x ≠ 0`, the distribution function of `ν`
has the derivative `0` there, and `ν` is the unit mass at `0`.
-/

namespace Einstein1905.Brownsche

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped NNReal ENNReal

variable {n D : ℝ} {f : ℝ → ℝ → ℝ}

/-! ### The equation against a test function -/

private lemma continuous_space (H : PointSource n D f) {t : ℝ} (ht : 0 < t) : Continuous fun x => f x t :=
  continuous_iff_continuousAt.2 fun x => (H.1 x t ht).2.1.continuousAt

private lemma contDiff_one_deriv {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) : ContDiff ℝ 1 (deriv g) :=
  ((contDiff_succ_iff_deriv (n := 1)).1 (by simpa [one_add_one_eq_two] using hg)).2.2

private lemma weak_form (hD : 0 < D) (H : PointSource n D f) {g : ℝ → ℝ} (hg : ContDiff ℝ 2 g) (hc : HasCompactSupport g) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => ∫ x, f x s * g x) (D * ∫ x, f x t * deriv (deriv g) x) t := by
  have hg1 : ContDiff ℝ 1 (deriv g) := contDiff_one_deriv hg
  have hgc : Continuous g := hg.continuous
  have hg1c : Continuous (deriv g) := hg1.continuous
  have hg2c : Continuous (deriv (deriv g)) := hg1.continuous_deriv le_rfl
  have hgt : Continuous fun x => deriv (f x) t :=
    H.2.1.comp_continuous (f := fun x : ℝ => (x, t)) (by fun_prop) fun _ => ht
  -- differentiation under the integral
  have hK : IsCompact (tsupport g ×ˢ Icc (t / 2) (2 * t)) := hc.isCompact.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (H.2.1.mono fun p hp => lt_of_lt_of_le (by linarith : 0 < t / 2) hp.2.1)
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (F := fun s x => f x s * g x)
    (F' := fun s x => deriv (f x) s * g x) (bound := fun x => C * |g x|) (x₀ := t) (s := Icc (t / 2) (2 * t))
    (Icc_mem_nhds (by linarith) (by linarith))
    ((lt_mem_nhds ht).mono fun s hs => ((continuous_space H hs).mul hgc).aestronglyMeasurable)
    (((continuous_space H ht).mul hgc).integrable_of_hasCompactSupport hc.mul_left)
    (hgt.mul hgc).aestronglyMeasurable
    (Eventually.of_forall fun x s hs => by
      rw [norm_mul, Real.norm_eq_abs (g x)]
      by_cases hx : x ∈ tsupport g
      · exact mul_le_mul_of_nonneg_right (hC (x, s) ⟨hx, hs⟩) (abs_nonneg _)
      · simp [image_eq_zero_of_notMem_tsupport hx])
    ((hgc.abs.integrable_of_hasCompactSupport hc.abs).const_mul C)
    (Eventually.of_forall fun x s hs => ((H.1 x s (by linarith [hs.1])).1.hasDerivAt).mul_const (g x))
  -- two integrations by parts
  have hfxx : Continuous (deriv (deriv fun y => f y t)) := by
    have : (deriv (deriv fun y => f y t)) = fun x => D⁻¹ * deriv (f x) t := by
      ext x; rw [(H.1 x t ht).2.2.2, inv_mul_cancel_left₀ hD.ne']
    rw [this]; exact hgt.const_mul _ |> fun h => by simpa using h
  have hfx : Continuous (deriv fun y => f y t) := continuous_iff_continuousAt.2 fun x => (H.1 x t ht).2.2.1.continuousAt
  have p1 : ∫ x, g x * deriv (deriv fun y => f y t) x = -∫ x, deriv g x * deriv (fun y => f y t) x :=
    integral_mul_deriv_eq_deriv_mul_of_integrable (u := g) (v := deriv fun y => f y t) (u' := deriv g) (v' := deriv (deriv fun y => f y t))
      (fun x _ => (hg.differentiable (by norm_num) x).hasDerivAt) (fun x _ => (H.1 x t ht).2.2.1.hasDerivAt)
      ((hgc.mul hfxx).integrable_of_hasCompactSupport hc.mul_right)
      ((hg1c.mul hfx).integrable_of_hasCompactSupport hc.deriv.mul_right)
      ((hgc.mul hfx).integrable_of_hasCompactSupport hc.mul_right)
  have p2 : ∫ x, deriv g x * deriv (fun y => f y t) x = -∫ x, deriv (deriv g) x * f x t :=
    integral_mul_deriv_eq_deriv_mul_of_integrable (u := deriv g) (v := fun y => f y t) (u' := deriv (deriv g)) (v' := deriv fun y => f y t)
      (fun x _ => (hg1.differentiable one_ne_zero x).hasDerivAt) (fun x _ => (H.1 x t ht).2.1.hasDerivAt)
      ((hg1c.mul hfx).integrable_of_hasCompactSupport hc.deriv.mul_right)
      ((hg2c.mul (continuous_space H ht)).integrable_of_hasCompactSupport hc.deriv.deriv.mul_right)
      ((hg1c.mul (continuous_space H ht)).integrable_of_hasCompactSupport hc.deriv.mul_right)
  have e : ∫ x, deriv (f x) t * g x = D * ∫ x, f x t * deriv (deriv g) x := by
    calc ∫ x, deriv (f x) t * g x = ∫ x, D * (g x * deriv (deriv fun y => f y t) x) := by
          congr 1; ext x; rw [(H.1 x t ht).2.2.2]; ring
      _ = D * ∫ x, f x t * deriv (deriv g) x := by
          rw [integral_const_mul, p1, p2, neg_neg]; congr 2; ext x; ring
  rw [← e]; exact key.2

/-! ### Waves -/

/-- `e^{Dk²t} ∫ f(x, t) w(x) dx` does not depend on `t`, for `w'' = −k² w` with `w`, `w'` bounded. -/
private lemma wave_const (hD : 0 < D) (H : PointSource n D f) (h0 : ∀ x t, 0 < t → 0 ≤ f x t) {w : ℝ → ℝ} {k K : ℝ} (hw : ContDiff ℝ 2 w)
    (b0 : ∀ x, |w x| ≤ 1) (b1 : ∀ x, |deriv w x| ≤ K) (b2 : ∀ x, deriv (deriv w) x = -k ^ 2 * w x) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) :
    Real.exp (D * k ^ 2 * t) * ∫ x, f x t * w x = Real.exp (D * k ^ 2 * s) * ∫ x, f x s * w x := by
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩
  have hχ : ContDiff ℝ 2 (χ : ℝ → ℝ) := χ.contDiff
  have hχ1 : ContDiff ℝ 1 (deriv χ) := contDiff_one_deriv hχ
  have hw1 : ContDiff ℝ 1 (deriv w) := contDiff_one_deriv hw
  obtain ⟨C1, hC1⟩ := χ.hasCompactSupport.deriv.exists_bound_of_continuous hχ1.continuous
  obtain ⟨C2, hC2⟩ := χ.hasCompactSupport.deriv.deriv.exists_bound_of_continuous (hχ1.continuous_deriv le_rfl)
  have hK : 0 ≤ K := (abs_nonneg _).trans (b1 0)
  have hC1' : 0 ≤ C1 := (norm_nonneg _).trans (hC1 0)
  have hC2' : 0 ≤ C2 := (norm_nonneg _).trans (hC2 0)
  have ht : 0 < t := hs.trans_le hst
  -- the cut-off wave
  let g : ℝ → ℝ → ℝ := fun ε x => χ (ε * x) * w x
  have d1 : ∀ ε x, HasDerivAt (g ε) (ε * deriv χ (ε * x) * w x + χ (ε * x) * deriv w x) x := fun ε x => by
    have h1 : HasDerivAt (fun x => χ (ε * x)) (deriv χ (ε * x) * ε) x :=
      ((hχ.differentiable (by norm_num) (ε * x)).hasDerivAt).comp x (by simpa using (hasDerivAt_id x).const_mul ε)
    convert h1.mul (hw.differentiable (by norm_num) x).hasDerivAt using 1; ring
  have d1' : ∀ ε, deriv (g ε) = fun x => ε * deriv χ (ε * x) * w x + χ (ε * x) * deriv w x := fun ε => funext fun x => (d1 ε x).deriv
  have d2 : ∀ ε x, deriv (deriv (g ε)) x + k ^ 2 * g ε x = ε * (ε * deriv (deriv χ) (ε * x) * w x + 2 * deriv χ (ε * x) * deriv w x) := fun ε x => by
    have hl : HasDerivAt (fun x => ε * x) ε x := by simpa using (hasDerivAt_id x).const_mul ε
    have h1 : HasDerivAt (fun x => χ (ε * x)) (deriv χ (ε * x) * ε) x := ((hχ.differentiable (by norm_num) (ε * x)).hasDerivAt).comp x hl
    have h2 : HasDerivAt (fun x => deriv χ (ε * x)) (deriv (deriv χ) (ε * x) * ε) x := ((hχ1.differentiable one_ne_zero (ε * x)).hasDerivAt).comp x hl
    have h3 := ((h2.const_mul ε).mul (hw.differentiable (by norm_num) x).hasDerivAt).add (h1.mul (hw1.differentiable one_ne_zero x).hasDerivAt)
    rw [d1']
    have h4 := h3.deriv
    simp only [Pi.add_def, Pi.mul_def] at h4
    rw [h4, b2]; simp only [g]; ring
  have hg : ∀ ε, ContDiff ℝ 2 (g ε) := fun ε => (hχ.comp (contDiff_const.mul contDiff_id)).mul hw
  have hgc : ∀ ε, 0 < ε → HasCompactSupport (g ε) := fun ε hε =>
    (χ.hasCompactSupport.comp_homeomorph (Homeomorph.mulLeft₀ ε hε.ne')).mul_right
  -- the bound for the derivative in time
  have hint : ∀ r, 0 < r → Integrable fun x => f x r := fun r hr => (H.2.2.1 r hr).1
  have hfin : ∀ r, 0 < r → ∀ v : ℝ → ℝ, Continuous v → ∀ B, (∀ x, |v x| ≤ B) → Integrable fun x => f x r * v x := fun r hr v hv B hB =>
    (hint r hr).mul_bdd (c := B) hv.aestronglyMeasurable (Eventually.of_forall hB)
  have bound : ∀ ε, 0 < ε → ε ≤ 1 → |Real.exp (D * k ^ 2 * t) * (∫ x, f x t * g ε x) - Real.exp (D * k ^ 2 * s) * ∫ x, f x s * g ε x| ≤
      ε * (Real.exp (D * k ^ 2 * t) * (D * ((C2 + 2 * C1 * K) * n)) * (t - s)) := by
    intro ε hε hε1
    have hder : ∀ r ∈ Icc s t, HasDerivWithinAt (fun r => Real.exp (D * k ^ 2 * r) * ∫ x, f x r * g ε x)
        (Real.exp (D * k ^ 2 * r) * (D * ∫ x, f x r * (deriv (deriv (g ε)) x + k ^ 2 * g ε x))) (Icc s t) r := by
      intro r hr
      have hr0 : 0 < r := hs.trans_le hr.1
      have a1 := weak_form hD H (hg ε) (hgc ε hε) hr0
      have a2 : HasDerivAt (fun r => Real.exp (D * k ^ 2 * r)) (Real.exp (D * k ^ 2 * r) * (D * k ^ 2)) r := by
        simpa using ((hasDerivAt_id r).const_mul (D * k ^ 2)).exp
      have i1 : Integrable fun x => f x r * deriv (deriv (g ε)) x := by
        exact ((continuous_space H hr0).mul ((contDiff_one_deriv (hg ε)).continuous_deriv le_rfl)).integrable_of_hasCompactSupport
          (hgc ε hε).deriv.deriv.mul_left
      have i2 : Integrable fun x => f x r * g ε x :=
        ((continuous_space H hr0).mul (hg ε).continuous).integrable_of_hasCompactSupport (hgc ε hε).mul_left
      have a3 : ∫ x, f x r * (deriv (deriv (g ε)) x + k ^ 2 * g ε x) = (∫ x, f x r * deriv (deriv (g ε)) x) + k ^ 2 * ∫ x, f x r * g ε x := by
        rw [← integral_const_mul, ← integral_add i1 (i2.const_mul _)]; congr 1; ext x; ring
      convert (a2.mul a1).hasDerivWithinAt using 1
      rw [a3]; ring
    have hle : ∀ r ∈ Icc s t, ‖Real.exp (D * k ^ 2 * r) * (D * ∫ x, f x r * (deriv (deriv (g ε)) x + k ^ 2 * g ε x))‖ ≤
        ε * (Real.exp (D * k ^ 2 * t) * (D * ((C2 + 2 * C1 * K) * n))) := by
      intro r hr
      have hr0 : 0 < r := hs.trans_le hr.1
      have b : ‖∫ x, f x r * (deriv (deriv (g ε)) x + k ^ 2 * g ε x)‖ ≤ ε * ((C2 + 2 * C1 * K) * n) := by
        have := norm_integral_le_of_norm_le (μ := volume) (f := fun x => f x r * (deriv (deriv (g ε)) x + k ^ 2 * g ε x))
          (g := fun x => f x r * (ε * (C2 + 2 * C1 * K))) ((hint r hr0).mul_const _) (Eventually.of_forall fun x => by
            rw [norm_mul, Real.norm_of_nonneg (h0 x r hr0), d2]
            refine mul_le_mul_of_nonneg_left ?_ (h0 x r hr0)
            rw [norm_mul, Real.norm_of_nonneg hε.le]
            refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) hε.le
            · rw [norm_mul, norm_mul, Real.norm_of_nonneg hε.le]
              calc ε * ‖deriv (deriv χ) (ε * x)‖ * ‖w x‖ ≤ 1 * C2 * 1 := by
                    gcongr
                    · exact hC2 _
                    · exact b0 x
                _ = C2 := by ring
            · rw [norm_mul, norm_mul]
              calc ‖(2 : ℝ)‖ * ‖deriv χ (ε * x)‖ * ‖deriv w x‖ ≤ 2 * C1 * K := by
                    gcongr
                    · simp
                    · exact hC1 _
                    · exact b1 x)
        refine this.trans (le_of_eq ?_)
        rw [integral_mul_const, (H.2.2.1 r hr0).2]; ring
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg hD.le]
      calc Real.exp (D * k ^ 2 * r) * (D * ‖∫ x, f x r * (deriv (deriv (g ε)) x + k ^ 2 * g ε x)‖)
          ≤ Real.exp (D * k ^ 2 * t) * (D * (ε * ((C2 + 2 * C1 * K) * n))) := by
            gcongr; exact hr.2
        _ = _ := by ring
    have := (convex_Icc s t).norm_image_sub_le_of_norm_hasDerivWithin_le hder hle (left_mem_Icc.2 hst) (right_mem_Icc.2 hst)
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (sub_nonneg.2 hst)] at this
    linarith
  -- the cut-off is removed
  have lim : ∀ r, 0 < r → Tendsto (fun m : ℕ => ∫ x, f x r * g (1 / ((m : ℝ) + 1)) x) atTop (𝓝 (∫ x, f x r * w x)) := by
    intro r hr
    refine tendsto_integral_of_dominated_convergence (fun x => f x r) (fun m => ((continuous_space H hr).mul (hg _).continuous).aestronglyMeasurable)
      (hint r hr) (fun m => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
    · rw [norm_mul, Real.norm_of_nonneg (h0 x r hr)]
      refine mul_le_of_le_one_right (h0 x r hr) ?_
      rw [norm_mul, Real.norm_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans (b0 x)
    · refine Tendsto.const_mul _ ?_
      have h1 : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1) * x) atTop (𝓝 0) := by simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const x
      have h2 : Tendsto (fun m : ℕ => χ (1 / ((m : ℝ) + 1) * x)) atTop (𝓝 1) := by
        have := (hχ.continuous.tendsto 0).comp h1
        rwa [show (χ : ℝ → ℝ) 0 = 1 from χ.one_of_mem_closedBall (by simp [χ])] at this
      simpa [g] using h2.mul_const (w x)
  have hz : Tendsto (fun m : ℕ => 1 / ((m : ℝ) + 1) * (Real.exp (D * k ^ 2 * t) * (D * ((C2 + 2 * C1 * K) * n)) * (t - s))) atTop (𝓝 0) := by
    simpa using tendsto_one_div_add_atTop_nhds_zero_nat.mul_const (Real.exp (D * k ^ 2 * t) * (D * ((C2 + 2 * C1 * K) * n)) * (t - s))
  have hl := (((lim t ht).const_mul (Real.exp (D * k ^ 2 * t))).sub ((lim s hs).const_mul (Real.exp (D * k ^ 2 * s)))).abs
  have := le_of_tendsto_of_tendsto' hl hz fun m => bound _ (by positivity) (by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
  exact sub_eq_zero.1 (abs_nonpos_iff.1 this)

/-! ### The displacements as a probability law -/

private noncomputable def law (n : ℝ) (f : ℝ → ℝ → ℝ) (t : ℝ) : Measure ℝ := volume.withDensity fun x => ENNReal.ofReal (f x t / n)

private lemma law_prob (hn : 0 < n) (H : PointSource n D f) (h0 : ∀ x t, 0 < t → 0 ≤ f x t) {t : ℝ} (ht : 0 < t) :
    IsProbabilityMeasure (law n f t) := ⟨by
  rw [law, withDensity_apply _ .univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal ((H.2.2.1 t ht).1.div_const n)
    (Eventually.of_forall fun x => div_nonneg (h0 x t ht) hn.le), integral_div, (H.2.2.1 t ht).2, div_self hn.ne', ENNReal.ofReal_one]⟩

private lemma charFun_law (hn : 0 < n) (H : PointSource n D f) (h0 : ∀ x t, 0 < t → 0 ≤ f x t) {t : ℝ} (ht : 0 < t) (k : ℝ) :
    charFun (law n f t) k = (((∫ x, f x t * Real.cos (k * x)) / n : ℝ) : ℂ) + (((∫ x, f x t * Real.sin (k * x)) / n : ℝ) : ℂ) * Complex.I := by
  have hc := continuous_space H ht
  have i1 : Integrable fun x => f x t * Real.cos (k * x) / n :=
    ((H.2.2.1 t ht).1.mul_bdd (c := 1) (by fun_prop) (Eventually.of_forall fun x => Real.abs_cos_le_one _)).div_const n
  have i2 : Integrable fun x => f x t * Real.sin (k * x) / n :=
    ((H.2.2.1 t ht).1.mul_bdd (c := 1) (by fun_prop) (Eventually.of_forall fun x => Real.abs_sin_le_one _)).div_const n
  have e : ∀ x : ℝ, (ENNReal.ofReal (f x t / n)).toReal • Complex.exp (k * x * Complex.I) =
      ((f x t * Real.cos (k * x) / n : ℝ) : ℂ) + ((f x t * Real.sin (k * x) / n : ℝ) : ℂ) * Complex.I := fun x => by
    rw [ENNReal.toReal_ofReal (div_nonneg (h0 x t ht) hn.le), Complex.real_smul,
      show (k : ℂ) * x * Complex.I = ((k * x : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    push_cast; ring
  have a1 : ∫ x, ((f x t * Real.cos (k * x) / n : ℝ) : ℂ) = (((∫ x, f x t * Real.cos (k * x)) / n : ℝ) : ℂ) := by
    rw [integral_complex_ofReal, integral_div]
  have a2 : ∫ x, ((f x t * Real.sin (k * x) / n : ℝ) : ℂ) * Complex.I = (((∫ x, f x t * Real.sin (k * x)) / n : ℝ) : ℂ) * Complex.I := by
    rw [integral_mul_const, integral_complex_ofReal, integral_div]
  have j1 : Integrable fun x => ((f x t * Real.cos (k * x) / n : ℝ) : ℂ) := i1.ofReal
  have j2 : Integrable fun x => ((f x t * Real.sin (k * x) / n : ℝ) : ℂ) * Complex.I := i2.ofReal.mul_const _
  rw [charFun_apply_real, law, integral_withDensity_eq_integral_toReal_smul (hc.div_const n).measurable.ennreal_ofReal
    (Eventually.of_forall fun x => ENNReal.ofReal_lt_top), integral_congr_ae (Eventually.of_forall e), integral_add j1 j2, a1, a2]

private lemma charFun_evol (hn : 0 < n) (hD : 0 < D) (H : PointSource n D f) (h0 : ∀ x t, 0 < t → 0 ≤ f x t) {s t : ℝ} (hs : 0 < s) (hst : s ≤ t)
    (k : ℝ) : (Real.exp (D * k ^ 2 * t) : ℂ) * charFun (law n f t) k = (Real.exp (D * k ^ 2 * s) : ℂ) * charFun (law n f s) k := by
  have dl : ∀ x : ℝ, HasDerivAt (fun x => k * x) k x := fun x => by simpa using (hasDerivAt_id x).const_mul k
  have dc : deriv (fun x => Real.cos (k * x)) = fun x => -k * Real.sin (k * x) := funext fun x => by
    have h : HasDerivAt (fun x => Real.cos (k * x)) (-Real.sin (k * x) * k) x := (Real.hasDerivAt_cos (k * x)).comp x (dl x)
    rw [h.deriv]; ring
  have ds : deriv (fun x => Real.sin (k * x)) = fun x => k * Real.cos (k * x) := funext fun x => by
    have h : HasDerivAt (fun x => Real.sin (k * x)) (Real.cos (k * x) * k) x := (Real.hasDerivAt_sin (k * x)).comp x (dl x)
    rw [h.deriv]; ring
  have c := wave_const (k := k) (K := |k|) hD H h0 (w := fun x => Real.cos (k * x)) (by fun_prop) (fun x => Real.abs_cos_le_one _)
    (fun x => by rw [dc, abs_mul, abs_neg]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
    (fun x => by rw [dc, deriv_const_mul_field, ds]; ring) hs hst
  have d := wave_const (k := k) (K := |k|) hD H h0 (w := fun x => Real.sin (k * x)) (by fun_prop) (fun x => Real.abs_sin_le_one _)
    (fun x => by rw [ds, abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
    (fun x => by rw [ds, deriv_const_mul_field, dc]; ring) hs hst
  rw [charFun_law hn H h0 (hs.trans_le hst), charFun_law hn H h0 hs, mul_add, mul_add, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_mul,
    ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_div_assoc', mul_div_assoc', mul_div_assoc', mul_div_assoc', c, d]

/-- The law at the time `t` is the convolution of a probability measure `ν`, the same for all `t`, with the normal distribution of variance `2Dt`. -/
private lemma exists_start (hn : 0 < n) (hD : 0 < D) (H : PointSource n D f) (h0 : ∀ x t, 0 < t → 0 ≤ f x t) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ∀ t, 0 < t → law n f t = ν ∗ gaussianReal 0 (2 * D * t).toNNReal := by
  let τ : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have hτ : ∀ m, 0 < τ m := fun m => by positivity
  have hτ1 : ∀ m, τ m ≤ 1 := fun m => by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  let P : ℕ → ProbabilityMeasure ℝ := fun m => ⟨law n f (τ m), law_prob hn H h0 (hτ m)⟩
  let A : ℝ → ℂ := fun k => (Real.exp (D * k ^ 2 * 1) : ℂ) * charFun (law n f 1) k
  have hp1 : IsProbabilityMeasure (law n f 1) := law_prob hn H h0 one_pos
  have hA : Continuous A := by
    refine Continuous.mul (by fun_prop) ?_
    rw [show (charFun (law n f 1)) = fun k => charFun (law n f 1) k from rfl]
    simp_rw [charFun_law hn H h0 one_pos]
    have : ∀ g : ℝ → ℝ, Continuous g → (∀ x, |g x| ≤ 1) → Continuous fun k : ℝ => ∫ x, f x 1 * g (k * x) := fun g hg hb =>
      continuous_of_dominated (bound := fun x => |f x 1|) (fun k => ((continuous_space H one_pos).mul (by fun_prop)).aestronglyMeasurable)
        (fun k => Eventually.of_forall fun x => by
          rw [norm_mul]; exact mul_le_of_le_one_right (norm_nonneg _) (hb _)) (H.2.2.1 1 one_pos).1.abs (Eventually.of_forall fun x => by fun_prop)
    exact ((Complex.continuous_ofReal.comp ((this _ Real.continuous_cos Real.abs_cos_le_one).div_const n))).add
      ((Complex.continuous_ofReal.comp ((this _ Real.continuous_sin Real.abs_sin_le_one).div_const n)).mul continuous_const)
  have hlim : ∀ k, Tendsto (fun m => charFun (P m : Measure ℝ) k) atTop (𝓝 (A k)) := by
    intro k
    have e : ∀ m, charFun (P m : Measure ℝ) k = (Real.exp (-(D * k ^ 2 * τ m)) : ℂ) * A k := fun m => by
      simp only [A, charFun_evol hn hD H h0 (hτ m) (hτ1 m) k]
      rw [← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one, one_mul]; rfl
    simp_rw [e]
    have : Tendsto (fun m => Real.exp (-(D * k ^ 2 * τ m))) atTop (𝓝 1) := by
      have h := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (D * k ^ 2)).neg
      have h' := (Real.continuous_exp.tendsto _).comp h
      simp only [mul_zero, neg_zero, Real.exp_zero] at h'
      exact h'
    simpa using ((Complex.continuous_ofReal.tendsto _).comp this).mul_const (A k)
  have htight : IsTightMeasureSet {((μ : ProbabilityMeasure ℝ) : Measure ℝ) | μ ∈ range P} := by
    have := isTightMeasureSet_of_tendsto_charFun (μ := fun m => (P m : Measure ℝ)) hA.continuousAt hlim
    convert this using 1
    ext μ; simp
  obtain ⟨ν, -, hν⟩ := (isCompact_closure_of_isTightMeasureSet htight).exists_mapClusterPt (f := atTop) (u := P)
    (tendsto_principal.2 (Eventually.of_forall fun m => subset_closure (mem_range_self m)))
  obtain ⟨U, hU, hUν⟩ := mapClusterPt_iff_ultrafilter.1 hν
  have hνA : ∀ k, charFun (ν : Measure ℝ) k = A k := fun k => by
    refine tendsto_nhds_unique ?_ ((hlim k).mono_left hU)
    rw [ProbabilityMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ] at hUν
    simp_rw [charFun_eq_integral_innerProbChar]
    exact hUν (BoundedContinuousFunction.innerProbChar k)
  refine ⟨ν, inferInstance, fun t ht => ?_⟩
  have := law_prob hn H h0 ht
  refine Measure.ext_of_charFun (funext fun k => ?_)
  rw [charFun_conv, hνA, charFun_gaussianReal, Real.coe_toNNReal _ (by positivity)]
  have key : (Real.exp (D * k ^ 2 * t) : ℂ) * charFun (law n f t) k = A k := by
    rcases le_total t 1 with h | h
    · exact (charFun_evol hn hD H h0 ht h k).symm
    · exact charFun_evol hn hD H h0 one_pos h k
  rw [← key, mul_right_comm, Complex.ofReal_exp, ← Complex.exp_add]
  have : ((D * k ^ 2 * t : ℝ) : ℂ) + (k * ((0 : ℝ) : ℂ) * Complex.I - ((2 * D * t : ℝ) : ℂ) * k ^ 2 / 2) = 0 := by push_cast; ring
  rw [this, Complex.exp_zero, one_mul]

/-! ### The density -/

private lemma pdf_le (v : ℝ≥0) (z : ℝ) : gaussianPDFReal 0 v z ≤ (√(2 * Real.pi * v))⁻¹ := by
  rw [gaussianPDFReal]
  exact mul_le_of_le_one_right (by positivity)
    (Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg (z - 0)]) (by positivity)))

private lemma conv_gaussian (ν : Measure ℝ) [IsProbabilityMeasure ν] {v : ℝ≥0} (hv : v ≠ 0) :
    ν ∗ gaussianReal 0 v = volume.withDensity fun x => ENNReal.ofReal (∫ y, gaussianPDFReal 0 v (x - y) ∂ν) := by
  have hm : Measurable fun p : ℝ × ℝ => gaussianPDFReal 0 v (p.1 - p.2) := (measurable_gaussianPDFReal 0 v).comp (measurable_fst.sub measurable_snd)
  have hb := pdf_le v
  have hi : ∀ x, Integrable (fun y => gaussianPDFReal 0 v (x - y)) ν := fun x =>
    Integrable.of_bound (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ((√(2 * Real.pi * v))⁻¹) (Eventually.of_forall fun y => by
      rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]; exact hb _)
  ext B hB
  rw [← lintegral_indicator_one hB, Measure.lintegral_conv (measurable_one.indicator hB), gaussianReal_of_var_ne_zero _ hv, withDensity_apply _ hB]
  calc ∫⁻ y, ∫⁻ z, B.indicator 1 (y + z) ∂(volume.withDensity (gaussianPDF 0 v)) ∂ν
      = ∫⁻ y, (∫⁻ x, B.indicator 1 x * ENNReal.ofReal (gaussianPDFReal 0 v (x - y))) ∂ν := by
        refine lintegral_congr fun y => ?_
        have hy1 : Measurable fun z => B.indicator (1 : ℝ → ℝ≥0∞) (y + z) := (measurable_one.indicator hB).comp (measurable_const_add y)
        rw [lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF 0 v) hy1,
          ← lintegral_add_right_eq_self (μ := volume) (fun x => B.indicator 1 x * ENNReal.ofReal (gaussianPDFReal 0 v (x - y))) y]
        refine lintegral_congr fun z => ?_
        simp only [Pi.mul_apply, gaussianPDF, add_sub_cancel_right]
        rw [mul_comm, add_comm z y]
    _ = ∫⁻ x, (∫⁻ y, B.indicator 1 x * ENNReal.ofReal (gaussianPDFReal 0 v (x - y)) ∂ν) := by
        refine lintegral_lintegral_swap (Measurable.aemeasurable ?_)
        exact ((measurable_one.indicator hB).comp measurable_snd).mul (hm.comp measurable_swap).ennreal_ofReal
    _ = ∫⁻ x in B, ENNReal.ofReal (∫ y, gaussianPDFReal 0 v (x - y) ∂ν) := by
        rw [← lintegral_indicator hB]
        refine lintegral_congr fun x => ?_
        have hx1 : Measurable fun y => ENNReal.ofReal (gaussianPDFReal 0 v (x - y)) :=
          (hm.comp (measurable_const.prodMk measurable_id : Measurable fun y : ℝ => (x, y))).ennreal_ofReal
        rw [lintegral_const_mul _ hx1, ← ofReal_integral_eq_lintegral_ofReal (hi x) (Eventually.of_forall fun y => gaussianPDFReal_nonneg _ _ _)]
        by_cases hx : x ∈ B <;> simp [hx]

private lemma density_eq (hn : 0 < n) (hD : 0 < D) (H : PointSource n D f) (h0 : ∀ x t, 0 < t → 0 ≤ f x t) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    {t : ℝ} (ht : 0 < t) (hν : law n f t = ν ∗ gaussianReal 0 (2 * D * t).toNNReal) (x : ℝ) :
    f x t / n = ∫ y, gaussianPDFReal 0 (2 * D * t).toNNReal (x - y) ∂ν := by
  set v := (2 * D * t).toNNReal with hvdef
  have hv : v ≠ 0 := by simpa [hvdef] using by positivity
  have hcg : Continuous (gaussianPDFReal 0 v) := by rw [gaussianPDFReal_def]; fun_prop
  have hb := pdf_le v
  have hc1 : Continuous fun x => f x t / n := (continuous_space H ht).div_const n
  have hc2 : Continuous fun x => ∫ y, gaussianPDFReal 0 v (x - y) ∂ν :=
    continuous_of_dominated (bound := fun _ => (√(2 * Real.pi * v))⁻¹) (fun x => (hcg.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (fun x => Eventually.of_forall fun y => by rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]; exact hb _) (integrable_const _)
      (Eventually.of_forall fun y => hcg.comp (continuous_id.sub continuous_const))
  rw [conv_gaussian ν hv, law] at hν
  have ae := (withDensity_eq_iff_of_sigmaFinite hc1.measurable.ennreal_ofReal.aemeasurable hc2.measurable.ennreal_ofReal.aemeasurable).1 hν
  have ae' : (fun x => f x t / n) =ᵐ[volume] fun x => ∫ y, gaussianPDFReal 0 v (x - y) ∂ν := ae.mono fun x hx =>
    (ENNReal.ofReal_eq_ofReal_iff (div_nonneg (h0 x t ht) hn.le) (integral_nonneg fun y => gaussianPDFReal_nonneg _ _ _)).1 hx
  exact congrFun ((Continuous.ae_eq_iff_eq volume hc1 hc2).1 ae') x

/-! ### The starting point -/

private lemma start_eq_dirac (hn : 0 < n) (hD : 0 < D) (H : PointSource n D f) (h0 : ∀ x t, 0 < t → 0 ≤ f x t) {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hν : ∀ t, 0 < t → law n f t = ν ∗ gaussianReal 0 (2 * D * t).toNNReal) : ν = Measure.dirac 0 := by
  -- the mass near `x` is bounded by `f` at a small time
  have near : ∀ x r, 0 < r → r⁻¹ * ν.real (Icc (x - r) (x + r)) ≤ √Real.pi * Real.exp 1 / n * f x (r ^ 2 / (4 * D)) := by
    intro x r hr
    have ht : 0 < r ^ 2 / (4 * D) := by positivity
    have hd := density_eq hn hD H h0 ht (hν _ ht) x
    have hvr : ((2 * D * (r ^ 2 / (4 * D))).toNNReal : ℝ) = r ^ 2 / 2 := by
      rw [Real.coe_toNNReal _ (by positivity)]; field_simp; ring
    set v := (2 * D * (r ^ 2 / (4 * D))).toNNReal
    have hcg : Continuous (gaussianPDFReal 0 v) := by rw [gaussianPDFReal_def]; fun_prop
    have hs : √(2 * Real.pi * (v : ℝ)) = √Real.pi * r := by
      rw [hvr, show 2 * Real.pi * (r ^ 2 / 2) = Real.pi * r ^ 2 by ring, Real.sqrt_mul Real.pi_pos.le, Real.sqrt_sq hr.le]
    have low : ∀ y ∈ Icc (x - r) (x + r), (√Real.pi * r)⁻¹ * Real.exp (-1) ≤ gaussianPDFReal 0 v (x - y) := fun y hy => by
      rw [gaussianPDFReal, hs, hvr]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
      rw [le_div_iff₀ (by positivity)]
      nlinarith [sq_le_sq' (show -r ≤ x - y by linarith [hy.2]) (show x - y ≤ r by linarith [hy.1])]
    have hint : Integrable (fun y => gaussianPDFReal 0 v (x - y)) ν :=
      Integrable.of_bound (hcg.comp (continuous_const.sub continuous_id)).aestronglyMeasurable ((√(2 * Real.pi * v))⁻¹) (Eventually.of_forall fun y => by
        rw [Real.norm_of_nonneg (gaussianPDFReal_nonneg _ _ _)]; exact pdf_le v _)
    have h1 : (√Real.pi * r)⁻¹ * Real.exp (-1) * ν.real (Icc (x - r) (x + r)) ≤ f x (r ^ 2 / (4 * D)) / n := by
      rw [hd]
      calc (√Real.pi * r)⁻¹ * Real.exp (-1) * ν.real (Icc (x - r) (x + r)) = ∫ y in Icc (x - r) (x + r), (√Real.pi * r)⁻¹ * Real.exp (-1) ∂ν := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ ∫ y in Icc (x - r) (x + r), gaussianPDFReal 0 v (x - y) ∂ν :=
            setIntegral_mono_on (integrableOn_const (by finiteness)) hint.integrableOn measurableSet_Icc low
        _ ≤ ∫ y, gaussianPDFReal 0 v (x - y) ∂ν := setIntegral_le_integral hint (Eventually.of_forall fun y => gaussianPDFReal_nonneg _ _ _)
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ √Real.pi * Real.exp 1 by positivity)
    calc r⁻¹ * ν.real (Icc (x - r) (x + r)) = √Real.pi * Real.exp 1 * ((√Real.pi * r)⁻¹ * Real.exp (-1) * ν.real (Icc (x - r) (x + r))) := by
          rw [Real.exp_neg]; field_simp
      _ ≤ _ := h2
      _ = _ := by ring
  have flat : ∀ x, x ≠ 0 → HasDerivAt (cdf ν) 0 x := by
    intro x hx
    rw [hasDerivAt_iff_tendsto_slope]
    have ht : Tendsto (fun y => |y - x| ^ 2 / (4 * D)) (𝓝[≠] x) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun y hy => ?_⟩
      · have : Continuous fun y => |y - x| ^ 2 / (4 * D) := by fun_prop
        simpa using (this.tendsto x).mono_left nhdsWithin_le_nhds
      · have : 0 < |y - x| := abs_pos.2 (sub_ne_zero.2 hy)
        exact mem_Ioi.2 (by positivity)
    have hl := ((H.2.2.2 x hx).comp ht).const_mul (√Real.pi * Real.exp 1 / n)
    rw [mul_zero] at hl
    refine squeeze_zero_norm' (eventually_mem_nhdsWithin.mono fun y hy => ?_) hl
    have hr : 0 < |y - x| := abs_pos.2 (sub_ne_zero.2 hy)
    refine le_trans ?_ (near x |y - x| hr)
    rw [slope_def_field, norm_div, Real.norm_eq_abs (y - x), div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hr.le)
    have mono : ∀ a b, a ≤ b → x - |y - x| ≤ a → b ≤ x + |y - x| → |cdf ν b - cdf ν a| ≤ ν.real (Icc (x - |y - x|) (x + |y - x|)) := fun a b hab ha hb => by
      rw [abs_of_nonneg (sub_nonneg.2 (monotone_cdf ν hab)), cdf_eq_real, cdf_eq_real, ← measureReal_sdiff (Iic_subset_Iic.2 hab) measurableSet_Iic]
      refine measureReal_mono fun z hz => ⟨?_, hz.1.trans hb⟩
      exact ha.trans (not_le.1 hz.2).le
    rcases le_total x y with h | h
    · exact mono x y h (by linarith) (by rw [abs_of_nonneg (sub_nonneg.2 h)]; linarith)
    · rw [Real.norm_eq_abs, abs_sub_comm]
      exact mono y x h (by rw [abs_of_nonpos (sub_nonpos.2 h)]; linarith) (by linarith)
  have hpos : ∀ x, 0 < x → cdf ν x = 1 := by
    intro x hx
    have hc : ∀ y ∈ Ioi (0 : ℝ), cdf ν y = cdf ν x := fun y hy =>
      isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi (fun z hz => (flat z (ne_of_gt hz)).differentiableAt.differentiableWithinAt)
        (fun z hz => (flat z (ne_of_gt hz)).deriv) hy hx
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' ((eventually_gt_atTop 0).mono fun y hy => (hc y hy).symm)) (tendsto_cdf_atTop ν)
  have hneg : ∀ x, x < 0 → cdf ν x = 0 := by
    intro x hx
    have hc : ∀ y ∈ Iio (0 : ℝ), cdf ν y = cdf ν x := fun y hy =>
      isOpen_Iio.is_const_of_deriv_eq_zero isPreconnected_Iio (fun z hz => (flat z (ne_of_lt hz)).differentiableAt.differentiableWithinAt)
        (fun z hz => (flat z (ne_of_lt hz)).deriv) hy hx
    exact tendsto_nhds_unique (tendsto_const_nhds.congr' ((eventually_lt_atBot 0).mono fun y hy => (hc y hy).symm)) (tendsto_cdf_atBot ν)
  have hzero : cdf ν 0 = 1 := by
    have h1 : Tendsto (cdf ν) (𝓝[>] 0) (𝓝 (cdf ν 0)) := ((cdf ν).right_continuous 0).mono Ioi_subset_Ici_self
    exact tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (eventually_mem_nhdsWithin.mono fun y hy => (hpos y hy).symm))
  refine Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun x => ?_)
  rw [cdf_eq_real (Measure.dirac 0), measureReal_def, Measure.dirac_apply' _ measurableSet_Iic]
  rcases lt_trichotomy x 0 with h | h | h
  · simp [hneg x h, h]
  · simp [h, hzero]
  · simp [hpos x h, h.le]

private lemma unique_solution (hn : 0 < n) (hD : 0 < D) (H : PointSource n D f) (h0 : ∀ x t, 0 < t → 0 ≤ f x t) {x t : ℝ} (ht : 0 < t) :
    f x t = brownianDensity n D x t := by
  obtain ⟨ν, hp, hν⟩ := exists_start hn hD H h0
  have hd := density_eq hn hD H h0 ht (hν t ht) x
  rw [start_eq_dirac hn hD H h0 hν, integral_dirac, gaussianPDFReal, Real.coe_toNNReal _ (by positivity), div_eq_iff hn.ne'] at hd
  rw [hd, brownianDensity, show 2 * Real.pi * (2 * D * t) = 4 * Real.pi * D * t by ring, show 2 * (2 * D * t) = 4 * D * t by ring, sub_zero, sub_zero]
  ring

/-! ### Two solutions: `(1 + c x/t)` times the normal density -/

private lemma density_pdf {x t : ℝ} (hD : 0 < D) (ht : 0 < t) : brownianDensity n D x t = n * gaussianPDFReal 0 (2 * D * t).toNNReal x := by
  rw [gaussianPDFReal, Real.coe_toNNReal _ (by positivity), brownianDensity, show 2 * Real.pi * (2 * D * t) = 4 * Real.pi * D * t by ring,
    show 2 * (2 * D * t) = 4 * D * t by ring, sub_zero]
  ring

private lemma density_dx (x t : ℝ) : HasDerivAt (fun y => brownianDensity n D y t) (-(2 * x) / (4 * D * t) * brownianDensity n D x t) x := by
  have h : HasDerivAt (fun y : ℝ => -(y ^ 2) / (4 * D * t)) (-(2 * x) / (4 * D * t)) x := by
    simpa using ((hasDerivAt_pow 2 x).neg).div_const (4 * D * t)
  unfold brownianDensity
  convert (h.exp).const_mul (n / √(4 * Real.pi * D * t)) using 1; ring

private lemma density_dt (hD : 0 < D) {x t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun s => brownianDensity n D x s) ((x ^ 2 / (4 * D * t ^ 2) - 1 / (2 * t)) * brownianDensity n D x t) t := by
  have hp : 0 < 4 * Real.pi * D * t := by positivity
  have h1 : HasDerivAt (fun s => 4 * Real.pi * D * s) (4 * Real.pi * D) t := by simpa using (hasDerivAt_id t).const_mul (4 * Real.pi * D)
  have h2 := (h1.sqrt hp.ne').inv (Real.sqrt_ne_zero'.2 hp)
  have h3 : HasDerivAt (fun s => -(x ^ 2) / (4 * D * s)) (x ^ 2 / (4 * D * t ^ 2)) t := by
    have h4 : HasDerivAt (fun s => 4 * D * s) (4 * D) t := by simpa using (hasDerivAt_id t).const_mul (4 * D)
    convert (hasDerivAt_const t (-(x ^ 2))).div h4 (by positivity) using 1
    field_simp; ring
  have h5 := (h2.const_mul n).mul h3.exp
  have e : (fun s => brownianDensity n D x s) = (fun s => n * (√(4 * Real.pi * D * s))⁻¹) * fun s => Real.exp (-(x ^ 2) / (4 * D * s)) := by
    ext s; simp [brownianDensity, div_eq_mul_inv]
  rw [e]
  refine h5.congr_deriv ?_
  simp only [Pi.inv_apply]
  rw [Real.sq_sqrt hp.le, brownianDensity]
  field_simp; ring

private noncomputable def tilt (n D c x t : ℝ) : ℝ := (1 + c * x / t) * brownianDensity n D x t

private lemma tilt_dt (hD : 0 < D) (c x : ℝ) {t : ℝ} (ht : 0 < t) : HasDerivAt (tilt n D c x)
    ((-(c * x) / t ^ 2 + (1 + c * x / t) * (x ^ 2 / (4 * D * t ^ 2) - 1 / (2 * t))) * brownianDensity n D x t) t := by
  have h : HasDerivAt (fun s => 1 + c * x / s) (-(c * x) / t ^ 2) t := by
    simpa using ((hasDerivAt_const t (c * x)).div (hasDerivAt_id t) ht.ne').const_add 1
  exact (h.mul (density_dt (n := n) (x := x) hD ht)).congr_deriv (by ring)

private lemma tilt_dx (c t x : ℝ) : HasDerivAt (fun y => tilt n D c y t)
    ((c / t + (1 + c * x / t) * (-(2 * x) / (4 * D * t))) * brownianDensity n D x t) x := by
  have h : HasDerivAt (fun y => 1 + c * y / t) (c / t) x := by
    simpa using (((hasDerivAt_id x).const_mul c).div_const t).const_add 1
  exact (h.mul (density_dx (n := n) (D := D) x t)).congr_deriv (by ring)

private lemma tilt_dxx (c t x : ℝ) : HasDerivAt (deriv fun y => tilt n D c y t)
    ((c / t * (-(2 * x) / (4 * D * t)) + (1 + c * x / t) * (-2 / (4 * D * t)) + (c / t + (1 + c * x / t) * (-(2 * x) / (4 * D * t))) *
      (-(2 * x) / (4 * D * t))) * brownianDensity n D x t) x := by
  have e : (deriv fun y => tilt n D c y t) = fun y => (c / t + (1 + c * y / t) * (-(2 * y) / (4 * D * t))) * brownianDensity n D y t :=
    funext fun y => (tilt_dx c t y).deriv
  have h : HasDerivAt (fun y => 1 + c * y / t) (c / t) x := by
    simpa using (((hasDerivAt_id x).const_mul c).div_const t).const_add 1
  have h' : HasDerivAt (fun y : ℝ => -(2 * y) / (4 * D * t)) (-2 / (4 * D * t)) x := by
    simpa using (((hasDerivAt_id x).const_mul 2).neg).div_const (4 * D * t)
  rw [e]
  exact (((h.mul h').const_add (c / t)).mul (density_dx (n := n) (D := D) x t)).congr_deriv (by simp only [Pi.mul_apply]; ring)

private lemma tilt_cont (hD : 0 < D) (c : ℝ) : ContinuousOn (fun p : ℝ × ℝ => deriv (tilt n D c p.1) p.2) {p | 0 < p.2} := by
  refine ContinuousOn.congr (f := fun p : ℝ × ℝ => (-(c * p.1) / p.2 ^ 2 + (1 + c * p.1 / p.2) * (p.1 ^ 2 / (4 * D * p.2 ^ 2) - 1 / (2 * p.2))) *
    (n / √(4 * Real.pi * D * p.2) * Real.exp (-(p.1 ^ 2) / (4 * D * p.2)))) ?_ fun p hp => (tilt_dt hD c p.1 hp).deriv
  have a : ContinuousOn (fun p : ℝ × ℝ => p.1) {p | 0 < p.2} := continuous_fst.continuousOn
  have b : ContinuousOn (fun p : ℝ × ℝ => p.2) {p | 0 < p.2} := continuous_snd.continuousOn
  have h2 : ∀ p ∈ {p : ℝ × ℝ | 0 < p.2}, p.2 ≠ 0 := fun p hp => ne_of_gt hp
  have q1 : ContinuousOn (fun p : ℝ × ℝ => -(c * p.1) / p.2 ^ 2) {p | 0 < p.2} :=
    (continuousOn_const.mul a).neg.div (b.pow 2) fun p hp => pow_ne_zero 2 (h2 p hp)
  have q2 : ContinuousOn (fun p : ℝ × ℝ => 1 + c * p.1 / p.2) {p | 0 < p.2} := continuousOn_const.add ((continuousOn_const.mul a).div b h2)
  have q3 : ContinuousOn (fun p : ℝ × ℝ => p.1 ^ 2 / (4 * D * p.2 ^ 2) - 1 / (2 * p.2)) {p | 0 < p.2} :=
    ((a.pow 2).div (continuousOn_const.mul (b.pow 2)) fun p hp => mul_ne_zero (by positivity) (pow_ne_zero 2 (h2 p hp))).sub
      (continuousOn_const.div (continuousOn_const.mul b) fun p hp => mul_ne_zero two_ne_zero (h2 p hp))
  have q4 : ContinuousOn (fun p : ℝ × ℝ => n / √(4 * Real.pi * D * p.2)) {p | 0 < p.2} :=
    continuousOn_const.div (Real.continuous_sqrt.comp_continuousOn (continuousOn_const.mul b)) fun p hp =>
      Real.sqrt_ne_zero'.2 (mul_pos (by positivity) hp)
  have q5 : ContinuousOn (fun p : ℝ × ℝ => Real.exp (-(p.1 ^ 2) / (4 * D * p.2))) {p | 0 < p.2} :=
    Real.continuous_exp.comp_continuousOn ((a.pow 2).neg.div (continuousOn_const.mul b) fun p hp => mul_ne_zero (by positivity) (h2 p hp))
  exact (q1.add (q2.mul q3)).mul (q4.mul q5)

private lemma tilt_total (hD : 0 < D) (c : ℝ) {t : ℝ} (ht : 0 < t) : Integrable (fun x => tilt n D c x t) ∧ ∫ x, tilt n D c x t = n := by
  have hv : (2 * D * t).toNNReal ≠ 0 := by simpa using by positivity
  have hb : 0 < 1 / (4 * D * t) := by positivity
  have i0 : Integrable fun x => brownianDensity n D x t := by
    simp_rw [density_pdf (n := n) hD ht]; exact (integrable_gaussianPDFReal _ _).const_mul n
  have e0 : ∫ x, brownianDensity n D x t = n := by
    simp_rw [density_pdf (n := n) hD ht]; rw [integral_const_mul, integral_gaussianPDFReal_eq_one _ hv, mul_one]
  have i1 : Integrable fun x => c / t * (x * brownianDensity n D x t) := by
    refine (((integrable_mul_exp_neg_mul_sq hb).const_mul (n / √(4 * Real.pi * D * t))).congr (Eventually.of_forall fun x => ?_)).const_mul (c / t)
    simp only [brownianDensity]
    rw [show -(1 / (4 * D * t)) * x ^ 2 = -(x ^ 2) / (4 * D * t) by ring]; ring
  have e1 : ∫ x, c / t * (x * brownianDensity n D x t) = 0 := by
    have h := integral_neg_eq_self (fun x => c / t * (x * brownianDensity n D x t)) volume
    have h' : ∀ x, c / t * (-x * brownianDensity n D (-x) t) = -(c / t * (x * brownianDensity n D x t)) := fun x => by
      rw [brownianDensity, brownianDensity, neg_sq]; ring
    simp_rw [h'] at h
    rw [integral_neg] at h; linarith
  have e : (fun x => tilt n D c x t) = fun x => brownianDensity n D x t + c / t * (x * brownianDensity n D x t) := by
    ext x; rw [tilt]; ring
  rw [e]
  exact ⟨i0.add i1, by rw [integral_add i0 i1, e0, e1, add_zero]⟩

private lemma tilt_start (hD : 0 < D) (c : ℝ) {x : ℝ} (hx : x ≠ 0) : Tendsto (tilt n D c x) (𝓝[>] 0) (𝓝 0) := by
  have hb : 0 < x ^ 2 / (4 * D) := by positivity
  have l1 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / 2) _ hb
  have l2 := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3 / 2) _ hb
  have l := ((l1.add (l2.const_mul (c * x))).const_mul (n / √(4 * Real.pi * D))).comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ))
  rw [mul_zero, add_zero, mul_zero] at l
  refine l.congr' (eventually_mem_nhdsWithin.mono fun t ht => ?_)
  have ht : 0 < t := ht
  have r1 : (t⁻¹) ^ (1 / 2 : ℝ) = (√t)⁻¹ := by rw [← Real.sqrt_eq_rpow, Real.sqrt_inv]
  have r2 : (t⁻¹) ^ (3 / 2 : ℝ) = t⁻¹ * (√t)⁻¹ := by
    rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add (inv_pos.2 ht), Real.rpow_one, r1]
  have r3 : -(x ^ 2 / (4 * D)) * t⁻¹ = -(x ^ 2) / (4 * D * t) := by rw [neg_mul, ← div_eq_mul_inv, div_div, neg_div]
  have r4 : √(4 * Real.pi * D * t) = √(4 * Real.pi * D) * √t := Real.sqrt_mul (by positivity) t
  rw [Function.comp_apply, r1, r2, r3, tilt, brownianDensity, r4]
  simp only [div_eq_mul_inv, mul_inv]; ring

private lemma tilt_pointSource (hD : 0 < D) (c : ℝ) : PointSource n D (tilt n D c) := by
  refine ⟨fun x t ht => ⟨(tilt_dt hD c x ht).differentiableAt, (tilt_dx c t x).differentiableAt, (tilt_dxx c t x).differentiableAt, ?_⟩,
    tilt_cont hD c, fun t ht => tilt_total hD c ht, fun x hx => tilt_start hD c hx⟩
  rw [(tilt_dt hD c x ht).deriv, (tilt_dxx c t x).deriv, ← mul_assoc]
  congr 1; field_simp; ring

theorem eqPointSource1905 : EqPointSource1905 := by
  intro n D hn hD
  have h0 : tilt n D 0 = brownianDensity n D := by ext x t; simp [tilt]
  refine ⟨⟨h0 ▸ tilt_pointSource hD 0, fun x t ht => ?_⟩, fun f H hf x t ht => unique_solution hn hD H hf ht,
    tilt n D 1, tilt_pointSource hD 1, 1, 1, one_pos, ?_⟩
  · unfold brownianDensity; positivity
  · have : 0 < brownianDensity n D 1 1 := by unfold brownianDensity; positivity
    rw [tilt]; intro h; norm_num at h; linarith

end Einstein1905.Brownsche
