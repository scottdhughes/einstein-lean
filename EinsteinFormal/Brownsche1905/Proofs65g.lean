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

end Einstein1905.Brownsche
