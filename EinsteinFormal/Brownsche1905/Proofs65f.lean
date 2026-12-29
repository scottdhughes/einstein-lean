import EinsteinFormal.Brownsche1905.Statements65f
import EinsteinFormal.Brownsche1905.Proofs65
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.LConvolution
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.CentralLimitTheorem
import Mathlib.Probability.HasLawExists

/-!
# Proofs: the diffusion equation from the displacements of the particles (1905), leg 65f
-/

namespace Einstein1905.Brownsche

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

/-! ### The distribution at the time `t + τ` -/

theorem eqJumpStep1905 : EqJumpStep1905 := by
  intro S _ μ X J n f φ hμ hn hf hf0 hφ hφ0 hX hJ hXJ lX lJ B hB
  have hf1 : Measurable fun x => ENNReal.ofReal (f x / n) := (hf.div_const n).ennreal_ofReal
  have hφ1 : Measurable fun Δ => ENNReal.ofReal (φ Δ) := hφ.ennreal_ofReal
  let G : ℝ → ℝ≥0∞ := fun x => ∫⁻ Δ, ENNReal.ofReal (f (x - Δ) * φ Δ)
  have hF : Measurable fun p : ℝ × ℝ => ENNReal.ofReal (f (p.1 - p.2) * φ p.2) :=
    ((hf.comp (measurable_fst.sub measurable_snd)).mul (hφ.comp measurable_snd)).ennreal_ofReal
  have hG : Measurable G := hF.lintegral_prod_right'
  have law : μ.map (X + J) = volume.withDensity fun x => ENNReal.ofReal n⁻¹ * G x := by
    rw [add_comm X J, hXJ.symm.map_add_eq_map_conv_map₀ hJ hX, lJ, lX, conv_withDensity_eq_lconvolution hφ1 hf1]
    congr 1; ext x
    have hx : Measurable fun Δ => ENNReal.ofReal (f (x - Δ) * φ Δ) := hF.comp (measurable_const.prodMk measurable_id : Measurable fun Δ : ℝ => (x, Δ))
    rw [lconvolution_def, ← lintegral_const_mul _ hx]
    refine lintegral_congr fun Δ => ?_
    rw [← ENNReal.ofReal_mul (hφ0 Δ), ← ENNReal.ofReal_mul (inv_nonneg.2 hn.le), neg_add_eq_sub]
    congr 1; ring
  have hmass : ENNReal.ofReal n⁻¹ * ∫⁻ x in B, G x = μ {s | X s + J s ∈ B} := by
    have := congrArg (fun ρ : Measure ℝ => ρ B) law
    simp only [withDensity_apply _ hB] at this
    rw [lintegral_const_mul _ hG, Measure.map_apply_of_aemeasurable (hX.add hJ) hB] at this
    exact this.symm
  have hfin : ∫⁻ x in B, G x ≠ ∞ := fun h => by
    rw [h, ENNReal.mul_top (by simpa using hn)] at hmass
    exact measure_ne_top μ _ hmass.symm
  have hin : ∀ x, ∫ Δ, f (x - Δ) * φ Δ = (G x).toReal := fun x =>
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun Δ => mul_nonneg (hf0 _) (hφ0 _))
      ((hf.comp (measurable_const.sub measurable_id)).mul hφ).aestronglyMeasurable
  have main : n * (μ {s | X s + J s ∈ B}).toReal = ∫ x in B, ∫ Δ, f (x - Δ) * φ Δ := by
    simp_rw [hin]
    rw [integral_toReal hG.aemeasurable (ae_lt_top hG hfin), ← hmass, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2 hn.le), ← mul_assoc,
      mul_inv_cancel₀ hn.ne', one_mul]
  refine ⟨main, fun he => main.trans ?_⟩
  congr 1; ext x
  rw [← integral_neg_eq_self (fun Δ => f (x - Δ) * φ Δ)]
  simp only [sub_neg_eq_add, he]

/-! ### The expansion in powers of `Δ` -/

variable {φ : ℝ → ℝ} {δ : ℝ}

private lemma integrable_mul_law (hφ : JumpLaw φ) (h0 : ∀ Δ, δ < |Δ| → φ Δ = 0) {g : ℝ → ℝ} (hg : ContinuousOn g (Icc (-δ) δ)) :
    Integrable fun Δ => g Δ * φ Δ := by
  have h : IntegrableOn (fun Δ => g Δ * φ Δ) (Icc (-δ) δ) := hφ.2.1.integrableOn.continuousOn_mul hg isCompact_Icc
  refine (integrableOn_iff_integrable_of_support_subset fun Δ hΔ => ?_).1 h
  by_contra hc
  exact hΔ (by simp only [h0 Δ (not_le.1 fun hle => hc (abs_le.1 hle)), mul_zero])

private lemma odd_moment (he : ∀ Δ, φ (-Δ) = φ Δ) (j : ℕ) : ∫ Δ, Δ ^ (2 * j + 1) * φ Δ = 0 := by
  have h := integral_neg_eq_self (fun Δ => Δ ^ (2 * j + 1) * φ Δ) volume
  have h' : ∀ Δ, (-Δ) ^ (2 * j + 1) * φ (-Δ) = -(Δ ^ (2 * j + 1) * φ Δ) := fun Δ => by rw [he, Odd.neg_pow ⟨j, rfl⟩]; ring
  simp_rw [h'] at h
  rw [integral_neg] at h; linarith

private lemma even_moment_le (hφ : JumpLaw φ) (h0 : ∀ Δ, δ < |Δ| → φ Δ = 0) (j : ℕ) :
    ∫ Δ, Δ ^ (2 * j + 2) * φ Δ ≤ δ ^ 2 * ∫ Δ, Δ ^ (2 * j) * φ Δ := by
  rw [← integral_const_mul]
  refine integral_mono (integrable_mul_law hφ h0 (by fun_prop)) ((integrable_mul_law hφ h0 (by fun_prop)).const_mul _) fun Δ => ?_
  by_cases h : δ < |Δ|
  · simp [h0 Δ h]
  · have h1 : Δ ^ 2 ≤ δ ^ 2 := sq_le_sq' (abs_le.1 (not_lt.1 h)).1 (abs_le.1 (not_lt.1 h)).2
    have h2 : 0 ≤ Δ ^ (2 * j) * φ Δ := mul_nonneg (by rw [pow_mul]; positivity) (hφ.1 Δ)
    calc Δ ^ (2 * j + 2) * φ Δ = Δ ^ 2 * (Δ ^ (2 * j) * φ Δ) := by ring
      _ ≤ δ ^ 2 * (Δ ^ (2 * j) * φ Δ) := mul_le_mul_of_nonneg_right h1 h2

theorem eqJumpExpansion1905 : EqJumpExpansion1905 := by
  intro φ δ hφ hδ h0
  refine ⟨odd_moment hφ.2.2.2, even_moment_le hφ h0, fun g x r hr hs => ?_⟩
  have all : HasSum (fun k : ℕ => iteratedDeriv k g x * ∫ Δ, Δ ^ k / (k.factorial : ℝ) * φ Δ) (∫ Δ, g (x + Δ) * φ Δ) := by
    have hi : ∀ k : ℕ, Integrable fun Δ => iteratedDeriv k g x * (Δ ^ k / (k.factorial : ℝ) * φ Δ) := fun k =>
      (integrable_mul_law hφ h0 (by fun_prop)).const_mul _
    have hsum : Summable fun k : ℕ => ∫ Δ, ‖iteratedDeriv k g x * (Δ ^ k / (k.factorial : ℝ) * φ Δ)‖ := by
      refine Summable.of_nonneg_of_le (fun k => integral_nonneg fun Δ => norm_nonneg _) (fun k => ?_)
        ((hs δ (by rwa [abs_of_pos hδ])).summable.abs)
      calc ∫ Δ, ‖iteratedDeriv k g x * (Δ ^ k / (k.factorial : ℝ) * φ Δ)‖ ≤ ∫ Δ, |δ ^ k / (k.factorial : ℝ) * iteratedDeriv k g x| * φ Δ := by
            refine integral_mono (hi k).norm (hφ.2.1.const_mul _) fun Δ => ?_
            by_cases h : δ < |Δ|
            · simp [h0 Δ h]
            · simp only [Real.norm_eq_abs, abs_mul, abs_div, abs_pow, abs_of_nonneg (hφ.1 Δ), abs_of_pos hδ]
              rw [← mul_assoc, mul_comm |iteratedDeriv k g x|]
              gcongr
              · exact hφ.1 Δ
              · exact not_lt.1 h
        _ = |δ ^ k / (k.factorial : ℝ) * iteratedDeriv k g x| := by rw [integral_const_mul, hφ.2.2.1, mul_one]
    have h := hasSum_integral_of_summable_integral_norm hi hsum
    simp_rw [integral_const_mul] at h
    convert h using 1
    refine integral_congr_ae (Eventually.of_forall fun Δ => ?_)
    by_cases hΔ : δ < |Δ|
    · simp [h0 Δ hΔ]
    · simp only
      rw [← (hs Δ ((not_lt.1 hΔ).trans_lt hr)).tsum_eq, ← tsum_mul_right]
      exact tsum_congr fun k => by ring
  refine ⟨all, ?_⟩
  have hinj : Function.Injective fun j : ℕ => 2 * j := fun a b h => by simpa using h
  refine (hinj.hasSum_iff fun k hk => ?_).2 all
  obtain ⟨j, rfl⟩ : ∃ j, k = 2 * j + 1 := (Nat.even_or_odd' k).elim fun j hj => ⟨j, hj.resolve_left fun h => hk ⟨j, h.symm⟩⟩
  have : ∫ Δ, Δ ^ (2 * j + 1) / ((2 * j + 1).factorial : ℝ) * φ Δ = 0 := by
    simp_rw [div_mul_eq_mul_div]
    rw [integral_div, odd_moment hφ.2.2.2, zero_div]
  rw [this, mul_zero]

/-! ### Equation (1): the error for one `τ` -/

private lemma taylor_at {g : ℝ → ℝ} {n : ℕ} {x₀ x : ℝ} (h : ∀ y ∈ uIcc x₀ x, ContDiffAt ℝ (n + 1) g y) :
    ∃ y ∈ uIcc x₀ x, g x - ∑ k ∈ Finset.range (n + 1), iteratedDeriv k g x₀ * (x - x₀) ^ k / (k.factorial : ℝ) =
      iteratedDeriv (n + 1) g y * (x - x₀) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
  rcases eq_or_ne x₀ x with rfl | hx
  · refine ⟨x₀, left_mem_uIcc, ?_⟩
    rw [Finset.sum_range_succ', Finset.sum_eq_zero fun k _ => by simp]
    simp
  · obtain ⟨y, hy, e⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hx fun z hz => (h z hz).contDiffWithinAt
    refine ⟨y, Ioo_subset_Icc_self hy, ?_⟩
    rw [← e, taylor_within_apply]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : ((k : ℕ) : WithTop ℕ∞) ≤ n + 1 := by exact_mod_cast (Finset.mem_range.1 hk).le
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hx) ((h x₀ left_mem_uIcc).of_le hk') left_mem_uIcc, smul_eq_mul]
    field_simp

private lemma second_moment {τ : ℝ} (hτ : 0 < τ) (φ : ℝ → ℝ) : ∫ Δ, Δ ^ 2 * φ Δ = 2 * τ * jumpD φ τ := by
  have : ∫ Δ, Δ ^ 2 / 2 * φ Δ = (∫ Δ, Δ ^ 2 * φ Δ) / 2 := by rw [← integral_div]; congr 1; ext Δ; ring
  rw [jumpD, this]; field_simp

private lemma iter_two (g : ℝ → ℝ) : iteratedDeriv 2 g = deriv (deriv g) := by rw [iteratedDeriv_succ, iteratedDeriv_one]

private lemma one_step (f : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (x t τ δ A B : ℝ) (hφ : JumpLaw φ) (hτ : 0 < τ) (hδ : 0 < δ) (h0 : ∀ Δ, δ < |Δ| → φ Δ = 0)
    (hA : ∀ s ∈ Icc t (t + τ), ContDiffAt ℝ 2 (f x) s ∧ |iteratedDeriv 2 (f x) s| ≤ A)
    (hB : ∀ y ∈ Icc (x - δ) (x + δ), ContDiffAt ℝ 4 (fun y => f y t) y ∧ |iteratedDeriv 4 (fun y => f y t) y| ≤ B)
    (hf : f x (t + τ) = ∫ Δ, f (x + Δ) t * φ Δ) :
    |deriv (f x) t - jumpD φ τ * deriv (deriv fun y => f y t) x| ≤ A * τ / 2 + B * jumpD φ τ * δ ^ 2 / 12 := by
  set v : ℝ → ℝ := fun y => f y t with hv
  -- the time `t + τ`
  obtain ⟨s, hs, e1⟩ := taylor_at (g := f x) (n := 1) (x₀ := t) (x := t + τ) fun y hy =>
    by simpa [one_add_one_eq_two] using (hA y (by rwa [uIcc_of_le (by linarith)] at hy)).1
  rw [uIcc_of_le (by linarith)] at hs
  have ha := (hA s hs).2
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero, iteratedDeriv_one, add_sub_cancel_left] at e1
  norm_num at e1
  -- the place `x + Δ`
  let P : ℝ → ℝ := fun Δ => ∑ k ∈ Finset.range 4, iteratedDeriv k v x * Δ ^ k / (k.factorial : ℝ)
  have hR : ∀ Δ, |(v (x + Δ) - P Δ) * φ Δ| ≤ B / 24 * (Δ ^ 4 * φ Δ) := fun Δ => by
    by_cases hΔ : δ < |Δ|
    · simp [h0 Δ hΔ]
    · have hΔ' := abs_le.1 (not_lt.1 hΔ)
      have sub : uIcc x (x + Δ) ⊆ Icc (x - δ) (x + δ) := uIcc_subset_Icc ⟨by linarith, by linarith⟩ ⟨by linarith [hΔ'.1], by linarith [hΔ'.2]⟩
      obtain ⟨y, hy, e⟩ := taylor_at (g := v) (n := 3) (x₀ := x) (x := x + Δ) fun y hy => by
        have := (hB y (sub hy)).1
        norm_num; exact this
      rw [add_sub_cancel_left] at e
      have hy' := (hB y (sub hy)).2
      rw [abs_mul, abs_of_nonneg (hφ.1 Δ), e, abs_div, abs_mul, abs_of_nonneg (show 0 ≤ Δ ^ (3 + 1) from Even.pow_nonneg ⟨2, rfl⟩ Δ)]
      have : |((3 + 1).factorial : ℝ)| = 24 := by norm_num [Nat.factorial]
      rw [this, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (hφ.1 Δ)
      have h4 : 0 ≤ Δ ^ 4 := Even.pow_nonneg ⟨2, rfl⟩ Δ
      have := mul_le_mul_of_nonneg_right hy' h4
      norm_num at this ⊢; linarith
  have hPc : Continuous P := continuous_finsetSum _ fun k _ => (continuous_const.mul (continuous_pow k)).div_const _
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x ⟨by linarith, by linarith⟩).2
  have hvc : ContinuousOn (fun Δ => v (x + Δ)) (Icc (-δ) δ) := fun Δ hΔ =>
    ((hB (x + Δ) ⟨by linarith [hΔ.1], by linarith [hΔ.2]⟩).1.continuousAt.comp (f := fun Δ => x + Δ) (by fun_prop)).continuousWithinAt
  have iv := integrable_mul_law hφ h0 hvc
  have iP := integrable_mul_law (g := P) hφ h0 hPc.continuousOn
  have m1 : ∫ Δ, Δ * φ Δ = 0 := by simpa using odd_moment hφ.2.2.2 0
  have m3 : ∫ Δ, Δ ^ 3 * φ Δ = 0 := by simpa using odd_moment hφ.2.2.2 1
  have m2 := second_moment hτ φ
  have i1 := integrable_mul_law (g := fun Δ => Δ) hφ h0 continuousOn_id
  have i2 := integrable_mul_law (g := fun Δ => Δ ^ 2) hφ h0 (continuous_pow 2).continuousOn
  have i3 := integrable_mul_law (g := fun Δ => Δ ^ 3) hφ h0 (continuous_pow 3).continuousOn
  have hP : ∫ Δ, P Δ * φ Δ = v x + τ * jumpD φ τ * deriv (deriv v) x := by
    have e : (fun Δ => P Δ * φ Δ) = fun Δ => v x * φ Δ + (deriv v x * (Δ * φ Δ) + (deriv (deriv v) x / 2 * (Δ ^ 2 * φ Δ) +
        iteratedDeriv 3 v x / 6 * (Δ ^ 3 * φ Δ))) := by
      ext Δ
      simp only [P, Finset.sum_range_succ, Finset.sum_range_zero, iteratedDeriv_zero, iteratedDeriv_one, iter_two]
      norm_num [Nat.factorial]; ring
    have j3 : Integrable fun Δ => deriv (deriv v) x / 2 * (Δ ^ 2 * φ Δ) + iteratedDeriv 3 v x / 6 * (Δ ^ 3 * φ Δ) := (i2.const_mul _).add (i3.const_mul _)
    have j2 : Integrable fun Δ => deriv v x * (Δ * φ Δ) + (deriv (deriv v) x / 2 * (Δ ^ 2 * φ Δ) + iteratedDeriv 3 v x / 6 * (Δ ^ 3 * φ Δ)) :=
      (i1.const_mul _).add j3
    rw [e, integral_add (hφ.2.1.const_mul _) j2, integral_add (i1.const_mul _) j3, integral_add (i2.const_mul _) (i3.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul, hφ.2.2.1, m1, m2, m3]
    ring
  have hrem : |(∫ Δ, v (x + Δ) * φ Δ) - ∫ Δ, P Δ * φ Δ| ≤ B / 24 * (δ ^ 2 * (2 * τ * jumpD φ τ)) := by
    rw [← integral_sub iv iP, ← m2]
    have hm := even_moment_le hφ h0 1
    norm_num at hm
    have i4 := (integrable_mul_law (g := fun Δ => Δ ^ 4) hφ h0 (continuous_pow 4).continuousOn).const_mul (B / 24)
    have hR' : ∀ Δ, ‖v (x + Δ) * φ Δ - P Δ * φ Δ‖ ≤ B / 24 * (Δ ^ 4 * φ Δ) := fun Δ => by rw [← sub_mul]; exact hR Δ
    calc |∫ Δ, (v (x + Δ) * φ Δ - P Δ * φ Δ)| ≤ ∫ Δ, B / 24 * (Δ ^ 4 * φ Δ) := norm_integral_le_of_norm_le i4 (Eventually.of_forall hR')
      _ = B / 24 * ∫ Δ, Δ ^ 4 * φ Δ := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hm (by positivity)
  rw [hP, show ∫ Δ, v (x + Δ) * φ Δ = f x (t + τ) from hf.symm] at hrem
  have key : τ * (deriv (f x) t - jumpD φ τ * deriv (deriv v) x) =
      (f x (t + τ) - (v x + τ * jumpD φ τ * deriv (deriv v) x)) - iteratedDeriv 2 (f x) s * τ ^ 2 / 2 := by
    have : v x = f x t := rfl
    rw [this]; linarith
  have h1 : τ * |deriv (f x) t - jumpD φ τ * deriv (deriv v) x| ≤ τ * (A * τ / 2 + B * jumpD φ τ * δ ^ 2 / 12) := by
    rw [← abs_of_pos hτ, ← abs_mul, abs_of_pos hτ, key]
    have h2 : |iteratedDeriv 2 (f x) s * τ ^ 2 / 2| ≤ A * τ ^ 2 / 2 := by
      rw [abs_div, abs_mul, abs_of_nonneg (sq_nonneg τ), abs_two]
      have := mul_le_mul_of_nonneg_right ha (sq_nonneg τ)
      linarith
    exact (abs_sub _ _).trans ((add_le_add hrem h2).trans (le_of_eq (by ring)))
  exact le_of_mul_le_mul_left h1 hτ

/-! ### Equation (1): the limit `τ → 0` -/

private lemma peano {v : ℝ → ℝ} {x : ℝ} (hv : ContDiffAt ℝ 2 v x) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ, 0 < δ ∧ ∀ Δ, |Δ| ≤ δ → |v (x + Δ) - v x - deriv v x * Δ - deriv (deriv v) x * Δ ^ 2 / 2| ≤ ε * Δ ^ 2 := by
  obtain ⟨u, hu, hvu⟩ := hv.contDiffOn (m := 2) le_rfl (by simp)
  obtain ⟨r, hr, hru⟩ := Metric.mem_nhds_iff.1 hu
  have hx : x ∈ Metric.ball x r := Metric.mem_ball_self hr
  have h := taylor_isLittleO (n := 2) (convex_ball x r) hx (by exact_mod_cast hvu.mono hru)
  rw [Metric.isOpen_ball.nhdsWithin_eq hx] at h
  obtain ⟨d, hd, hd'⟩ := Metric.eventually_nhds_iff.1 (h.bound hε)
  refine ⟨d / 2, by positivity, fun Δ hΔ => ?_⟩
  have := hd' (y := x + Δ) (by rw [Real.dist_eq, add_sub_cancel_left]; linarith)
  have uo := Metric.isOpen_ball (x := x) (ε := r) |>.uniqueDiffOn (𝕜 := ℝ)
  rw [taylor_within_apply, add_sub_cancel_left, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_zero,
    iteratedDerivWithin_eq_iteratedDeriv uo (hv.of_le (by norm_num)) hx, iteratedDerivWithin_eq_iteratedDeriv uo (hv.of_le (by norm_num)) hx,
    iteratedDerivWithin_eq_iteratedDeriv uo (hv.of_le (by norm_num)) hx, iter_two, iteratedDeriv_one, iteratedDeriv_zero, Real.norm_eq_abs,
    Real.norm_eq_abs, abs_of_nonneg (sq_nonneg Δ)] at this
  refine le_trans (le_of_eq ?_) this
  congr 1; norm_num [Nat.factorial]; ring

private lemma limit_step (f : ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (x t D M : ℝ) (hφ : ∀ τ, 0 < τ → JumpLaw (φ τ) ∧ Integrable fun Δ => Δ ^ 2 * φ τ Δ)
    (hD : Tendsto (fun τ => jumpD (φ τ) τ) (𝓝[>] 0) (𝓝 D))
    (htail : ∀ δ, 0 < δ → Tendsto (fun τ => 1 / τ * ∫ Δ in {Δ | δ < |Δ|}, Δ ^ 2 * φ τ Δ) (𝓝[>] 0) (𝓝 0))
    (hm : Measurable fun y => f y t) (hM : ∀ y, |f y t| ≤ M) (hv : ContDiffAt ℝ 2 (fun y => f y t) x) (ht : DifferentiableAt ℝ (f x) t)
    (hf : ∀ᶠ τ in 𝓝[>] 0, f x (t + τ) = ∫ Δ, f (x + Δ) t * φ τ Δ) : deriv (f x) t = D * deriv (deriv fun y => f y t) x := by
  set v : ℝ → ℝ := fun y => f y t with hvdef
  set a := deriv v x
  set b := deriv (deriv v) x
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM x)
  let R : ℝ → ℝ := fun Δ => v (x + Δ) - v x - a * Δ - b * Δ ^ 2 / 2
  have hRm : Measurable R := by
    have : Measurable fun Δ => v (x + Δ) := hm.comp (measurable_const_add x)
    fun_prop
  -- the bound for one `ε`
  have est : ∀ ε, 0 < ε → |deriv (f x) t - D * b| ≤ ε * (2 * D) := by
    intro ε hε
    obtain ⟨δ, hδ, hnear⟩ := peano hv hε
    let K := 2 * M / δ ^ 2 + |a| / δ + |b| / 2
    have hK : 0 ≤ K := by positivity
    have hfar : ∀ Δ, δ < |Δ| → |R Δ| ≤ K * Δ ^ 2 := fun Δ hΔ => by
      have h0 : 0 < |Δ| := hδ.trans hΔ
      have h1 : |R Δ| ≤ 2 * M + |a| * |Δ| + |b| * |Δ| ^ 2 / 2 := by
        have e1 : |a * Δ| = |a| * |Δ| := abs_mul _ _
        have e2 : |b * Δ ^ 2 / 2| = |b| * |Δ| ^ 2 / 2 := by rw [abs_div, abs_mul, abs_pow, abs_two]
        have := abs_sub (v (x + Δ) - v x - a * Δ) (b * Δ ^ 2 / 2)
        have := abs_sub (v (x + Δ) - v x) (a * Δ)
        have := abs_sub (v (x + Δ)) (v x)
        linarith [hM (x + Δ), hM x]
      have h2 : 2 * M ≤ 2 * M / δ ^ 2 * |Δ| ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ.le hΔ.le 2) (by positivity)
      have h3 : |a| * |Δ| ≤ |a| / δ * |Δ| ^ 2 := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hδ, mul_assoc, pow_two]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hΔ.le h0.le) (abs_nonneg a)
      rw [← sq_abs Δ]; simp only [K]; linarith
    have bound : ∀ᶠ τ in 𝓝[>] (0 : ℝ), |τ⁻¹ • (f x (t + τ) - f x t) - jumpD (φ τ) τ * b| ≤
        ε * (2 * jumpD (φ τ) τ) + K * (1 / τ * ∫ Δ in {Δ | δ < |Δ|}, Δ ^ 2 * φ τ Δ) := by
      filter_upwards [hf, eventually_mem_nhdsWithin] with τ hτf hτ
      have hτ : 0 < τ := hτ
      obtain ⟨hφτ, i2⟩ := hφ τ hτ
      have hS : MeasurableSet {Δ : ℝ | δ < |Δ|} := measurableSet_lt measurable_const continuous_abs.measurable
      have i1 : Integrable fun Δ => Δ * φ τ Δ := by
        refine (hφτ.2.1.add i2).mono' (measurable_id.aestronglyMeasurable.mul hφτ.2.1.1) (Eventually.of_forall fun Δ => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφτ.1 Δ), Pi.add_apply]
        have : |Δ| ≤ 1 + Δ ^ 2 := by rw [← sq_abs]; nlinarith [sq_nonneg (|Δ| - 1), abs_nonneg Δ]
        nlinarith [hφτ.1 Δ]
      have iv : Integrable fun Δ => v (x + Δ) * φ τ Δ :=
        hφτ.2.1.bdd_mul (hm.comp (measurable_const_add x)).aestronglyMeasurable (Eventually.of_forall fun Δ => hM (x + Δ))
      have m1 : ∫ Δ, Δ * φ τ Δ = 0 := by simpa using odd_moment hφτ.2.2.2 0
      have m2 := second_moment hτ (φ τ)
      have j1 : Integrable fun Δ => v (x + Δ) * φ τ Δ - v x * φ τ Δ := iv.sub (hφτ.2.1.const_mul _)
      have j2 : Integrable fun Δ => v (x + Δ) * φ τ Δ - v x * φ τ Δ - a * (Δ * φ τ Δ) := j1.sub (i1.const_mul _)
      have eR : (fun Δ => R Δ * φ τ Δ) = fun Δ => v (x + Δ) * φ τ Δ - v x * φ τ Δ - a * (Δ * φ τ Δ) - b / 2 * (Δ ^ 2 * φ τ Δ) := by
        ext Δ; simp only [R]; ring
      have hint : ∫ Δ, R Δ * φ τ Δ = f x (t + τ) - f x t - τ * (jumpD (φ τ) τ * b) := by
        rw [eR, integral_sub j2 (i2.const_mul _), integral_sub j1 (i1.const_mul _), integral_sub iv (hφτ.2.1.const_mul _), integral_const_mul,
          integral_const_mul, integral_const_mul, hφτ.2.2.1, m1, m2, ← hτf]
        simp only [hvdef]; ring
      have hle : |∫ Δ, R Δ * φ τ Δ| ≤ ε * (2 * τ * jumpD (φ τ) τ) + K * ∫ Δ in {Δ | δ < |Δ|}, Δ ^ 2 * φ τ Δ := by
        rw [← m2, ← integral_indicator hS, ← integral_const_mul, ← integral_const_mul, ← integral_add (i2.const_mul _) ((i2.indicator hS).const_mul _)]
        have jb : Integrable fun Δ => ε * (Δ ^ 2 * φ τ Δ) + K * {Δ : ℝ | δ < |Δ|}.indicator (fun Δ => Δ ^ 2 * φ τ Δ) Δ :=
          (i2.const_mul _).add ((i2.indicator hS).const_mul _)
        refine norm_integral_le_of_norm_le (f := fun Δ => R Δ * φ τ Δ) jb (Eventually.of_forall fun Δ => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hφτ.1 Δ)]
        have hn : 0 ≤ Δ ^ 2 * φ τ Δ := mul_nonneg (sq_nonneg _) (hφτ.1 Δ)
        by_cases hΔ : δ < |Δ|
        · rw [indicator_of_mem (show Δ ∈ {Δ : ℝ | δ < |Δ|} from hΔ)]
          have := mul_le_mul_of_nonneg_right (hfar Δ hΔ) (hφτ.1 Δ)
          have : 0 ≤ ε * (Δ ^ 2 * φ τ Δ) := by positivity
          linarith
        · rw [indicator_of_notMem (show Δ ∉ {Δ : ℝ | δ < |Δ|} from hΔ), mul_zero, add_zero, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hnear Δ (not_lt.1 hΔ)) (hφτ.1 Δ)
      have e : τ⁻¹ • (f x (t + τ) - f x t) - jumpD (φ τ) τ * b = τ⁻¹ * ∫ Δ, R Δ * φ τ Δ := by
        rw [hint, smul_eq_mul]; field_simp
      rw [e, abs_mul, abs_of_pos (inv_pos.2 hτ)]
      refine (mul_le_mul_of_nonneg_left hle (inv_pos.2 hτ).le).trans (le_of_eq ?_)
      field_simp
    have l1 := ((hasDerivAt_iff_tendsto_slope_zero.1 ht.hasDerivAt).mono_left (nhdsWithin_mono 0 (s := Ioi (0 : ℝ)) fun y hy => ne_of_gt (mem_Ioi.1 hy)))
    have l := (l1.sub (hD.mul_const b)).abs
    have l' := ((hD.const_mul 2).const_mul ε).add ((htail δ hδ).const_mul K)
    rw [mul_zero, add_zero] at l'
    exact le_of_tendsto_of_tendsto l l' bound
  by_contra hne
  have hpos : 0 < |deriv (f x) t - D * b| := abs_pos.2 (sub_ne_zero.2 hne)
  have h1 := est 1 one_pos
  have hDp : 0 < D := by linarith
  have h2 := est (|deriv (f x) t - D * b| / (4 * D)) (by positivity)
  have : |deriv (f x) t - D * b| / (4 * D) * (2 * D) = |deriv (f x) t - D * b| / 2 := by field_simp; norm_num
  linarith

/-! ### The normal density as the law of the displacements -/

/-- `brownianDensity n D x t` is `n` times the density of the normal distribution with the mean `0` and the variance `2Dt`. -/
lemma normal_pdf {n D x t : ℝ} (hD : 0 < D) (ht : 0 < t) : brownianDensity n D x t = n * gaussianPDFReal 0 (2 * D * t).toNNReal x := by
  rw [gaussianPDFReal, Real.coe_toNNReal _ (by positivity), brownianDensity, show 2 * Real.pi * (2 * D * t) = 4 * Real.pi * D * t by ring,
    show 2 * (2 * D * t) = 4 * D * t by ring, sub_zero]
  ring

private lemma normal_law {D τ : ℝ} (hD : 0 < D) (hτ : 0 < τ) :
    JumpLaw (fun Δ => brownianDensity 1 D Δ τ) ∧ Integrable (fun Δ => Δ ^ 2 * brownianDensity 1 D Δ τ) ∧ jumpD (fun Δ => brownianDensity 1 D Δ τ) τ = D := by
  have hv : (2 * D * τ).toNNReal ≠ 0 := by simpa using by positivity
  have m := (eqMeanSqDisplacement1905.1 1 D τ hD hτ).2.1
  refine ⟨⟨fun Δ => by unfold brownianDensity; positivity, ?_, (eqMeanSqDisplacement1905.1 1 D τ hD hτ).1,
    fun Δ => by simp only [brownianDensity, neg_sq]⟩, ?_, ?_⟩
  · simp_rw [normal_pdf (n := 1) hD hτ]; exact (integrable_gaussianPDFReal _ _).const_mul 1
  · by_contra h
    rw [integral_undef h] at m
    have : 0 < 2 * D * τ * 1 := by positivity
    linarith
  · have h := second_moment hτ fun Δ => brownianDensity 1 D Δ τ
    rw [m] at h
    have : 2 * τ * D = 2 * τ * jumpD (fun Δ => brownianDensity 1 D Δ τ) τ := by linarith
    exact (mul_left_cancel₀ (by positivity) this).symm

private lemma normal_tail {D δ : ℝ} (hD : 0 < D) (hδ : 0 < δ) :
    Tendsto (fun τ => 1 / τ * ∫ Δ in {Δ | δ < |Δ|}, Δ ^ 2 * brownianDensity 1 D Δ τ) (𝓝[>] 0) (𝓝 0) := by
  have hS : MeasurableSet {Δ : ℝ | δ < |Δ|} := measurableSet_lt measurable_const continuous_abs.measurable
  have l : Tendsto (fun τ : ℝ => 32 * √2 * D ^ 2 / δ ^ 2 * τ) (𝓝[>] 0) (𝓝 0) := by
    have : Continuous fun τ : ℝ => 32 * √2 * D ^ 2 / δ ^ 2 * τ := by fun_prop
    simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
  refine squeeze_zero' ?_ ?_ l
  · filter_upwards [eventually_mem_nhdsWithin] with τ hτ
    have hτ : 0 < τ := hτ
    exact mul_nonneg (by positivity) (integral_nonneg fun Δ => by unfold brownianDensity; positivity)
  · filter_upwards [eventually_mem_nhdsWithin] with τ hτ
    have hτ : 0 < τ := hτ
    have i1 := (normal_law hD hτ).2.1
    have i2 := (normal_law hD (show 0 < 2 * τ by positivity)).2.1
    have pt : ∀ Δ ∈ {Δ : ℝ | δ < |Δ|}, Δ ^ 2 * brownianDensity 1 D Δ τ ≤ 8 * D * τ * √2 / δ ^ 2 * (Δ ^ 2 * brownianDensity 1 D Δ (2 * τ)) := by
      intro Δ hΔ
      have h1 : δ ^ 2 ≤ Δ ^ 2 := by rw [← sq_abs Δ]; exact pow_le_pow_left₀ hδ.le (le_of_lt hΔ) 2
      set y := Δ ^ 2 / (8 * D * τ) with hy
      have h2 : y ≤ Real.exp y := by linarith [Real.add_one_le_exp y]
      have e1 : -(Δ ^ 2) / (4 * D * τ) = -y + -y := by rw [hy]; field_simp; ring
      have e2 : -(Δ ^ 2) / (4 * D * (2 * τ)) = -y := by rw [hy]; field_simp; ring
      have e3 : √(4 * Real.pi * D * (2 * τ)) = √(4 * Real.pi * D * τ) * √2 := by
        rw [← Real.sqrt_mul (by positivity)]; congr 1; ring
      have h3 : δ ^ 2 * Real.exp (-y) ≤ 8 * D * τ := by
        have h4 : δ ^ 2 ≤ 8 * D * τ * y := by rw [hy]; field_simp; exact h1
        calc δ ^ 2 * Real.exp (-y) ≤ 8 * D * τ * Real.exp y * Real.exp (-y) := by
              gcongr; exact h4.trans (by gcongr)
          _ = 8 * D * τ := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      have hs : 0 < √(4 * Real.pi * D * τ) := Real.sqrt_pos.2 (by positivity)
      rw [brownianDensity, brownianDensity, e1, e2, e3, Real.exp_add]
      have e4 : 8 * D * τ * √2 / δ ^ 2 * (Δ ^ 2 * (1 / (√(4 * Real.pi * D * τ) * √2) * Real.exp (-y))) =
          Δ ^ 2 * (1 / √(4 * Real.pi * D * τ) * (Real.exp (-y) * (8 * D * τ / δ ^ 2))) := by
        have : √2 ≠ 0 := by positivity
        field_simp
      rw [e4]
      gcongr
      rw [le_div_iff₀ (by positivity)]; linarith
    have m2 := (eqMeanSqDisplacement1905.1 1 D (2 * τ) hD (by positivity)).2.1
    calc 1 / τ * ∫ Δ in {Δ | δ < |Δ|}, Δ ^ 2 * brownianDensity 1 D Δ τ
        ≤ 1 / τ * ∫ Δ, 8 * D * τ * √2 / δ ^ 2 * (Δ ^ 2 * brownianDensity 1 D Δ (2 * τ)) := by
          refine mul_le_mul_of_nonneg_left ((setIntegral_mono_on i1.integrableOn (i2.const_mul _).integrableOn hS pt).trans ?_) (by positivity)
          exact setIntegral_le_integral (i2.const_mul _) (Eventually.of_forall fun Δ => by simp only [brownianDensity, Pi.zero_apply]; positivity)
      _ = 32 * √2 * D ^ 2 / δ ^ 2 * τ := by
          rw [integral_const_mul, m2]; field_simp; ring

private lemma normal_step {D t τ : ℝ} (hD : 0 < D) (ht : 0 < t) (hτ : 0 < τ) (n x : ℝ) :
    brownianDensity n D x (t + τ) = ∫ Δ, brownianDensity n D (x + Δ) t * brownianDensity 1 D Δ τ := by
  have hs : 0 < t * τ / (t + τ) := by positivity
  have e : ∀ Δ, brownianDensity n D (x + Δ) t * brownianDensity 1 D Δ τ =
      brownianDensity n D x (t + τ) * brownianDensity 1 D (Δ + x * τ / (t + τ)) (t * τ / (t + τ)) := by
    intro Δ
    have e1 : √(4 * Real.pi * D * t) * √(4 * Real.pi * D * τ) = √(4 * Real.pi * D * (t + τ)) * √(4 * Real.pi * D * (t * τ / (t + τ))) := by
      rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]; congr 1; field_simp
    have e2 : -((x + Δ) ^ 2) / (4 * D * t) + -(Δ ^ 2) / (4 * D * τ) =
        -(x ^ 2) / (4 * D * (t + τ)) + -((Δ + x * τ / (t + τ)) ^ 2) / (4 * D * (t * τ / (t + τ))) := by
      field_simp; ring
    simp only [brownianDensity]
    rw [mul_mul_mul_comm, ← Real.exp_add, div_mul_div_comm, e1, e2, Real.exp_add, ← div_mul_div_comm]; ring
  simp_rw [e]
  rw [integral_const_mul, integral_add_right_eq_self (fun Δ => brownianDensity 1 D Δ (t * τ / (t + τ))), (eqMeanSqDisplacement1905.1 1 D _ hD hs).1, mul_one]

theorem eqDiffusionFromJumps1905 : EqDiffusionFromJumps1905 :=
  ⟨one_step, limit_step, fun _ hD => ⟨fun _ hτ => normal_law hD hτ, fun _ hδ => normal_tail hD hδ, fun n x _ _ ht hτ => normal_step hD ht hτ n x⟩⟩

/-! ### Many displacements -/

private lemma law_prob {φ : ℝ → ℝ} (hφ : JumpLaw φ) : IsProbabilityMeasure (volume.withDensity fun Δ => ENNReal.ofReal (φ Δ)) := ⟨by
  rw [withDensity_apply _ .univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal hφ.2.1 (Eventually.of_forall hφ.1), hφ.2.2.1,
    ENNReal.ofReal_one]⟩

private lemma jumpD_pos {φ : ℝ → ℝ} {τ : ℝ} (hφ : JumpLaw φ) (h2 : Integrable fun Δ => Δ ^ 2 * φ Δ) (hτ : 0 < τ) : 0 < jumpD φ τ := by
  have hn : 0 ≤ᵐ[volume] fun Δ => Δ ^ 2 * φ Δ := Eventually.of_forall fun Δ => mul_nonneg (sq_nonneg _) (hφ.1 Δ)
  have h0 : 0 ≤ ∫ Δ, Δ ^ 2 * φ Δ := integral_nonneg_of_ae hn
  rcases h0.eq_or_lt with h | h
  · exfalso
    have hz := (integral_eq_zero_iff_of_nonneg_ae hn h2).1 h.symm
    have hne : ∀ᵐ Δ : ℝ, Δ ≠ 0 := by simp [ae_iff, measure_singleton]
    have : φ =ᵐ[volume] 0 := by
      filter_upwards [hz, hne] with Δ h1 h2
      exact (mul_eq_zero.1 h1).resolve_left (pow_ne_zero 2 h2)
    have h1 := hφ.2.2.1
    rw [integral_congr_ae this] at h1
    simp at h1
  · rw [second_moment hτ] at h
    exact pos_of_mul_pos_right h (by positivity)

theorem eqManyJumps1905 : EqManyJumps1905 := by
  intro S _ μ J φ τ hμ hφ h2 hτ hJ hind hlaw
  have hD := jumpD_pos hφ h2 hτ
  set D := jumpD φ τ with hDdef
  have hφm : AEMeasurable (fun Δ => ENNReal.ofReal (φ Δ)) volume := hφ.2.1.1.aemeasurable.ennreal_ofReal
  have mean : ∀ (g : ℝ → ℝ), Measurable g → ∀ i, ∫ s, g (J i s) ∂μ = ∫ Δ, g Δ * φ Δ := fun g hg i => by
    rw [← integral_map (hJ i) hg.aestronglyMeasurable, hlaw i, integral_withDensity_eq_integral_toReal_smul₀ hφm
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun Δ => ?_)
    simp only [ENNReal.toReal_ofReal (hφ.1 Δ), smul_eq_mul, mul_comm]
  have m1 : ∀ i, ∫ s, J i s ∂μ = 0 := fun i => by
    rw [mean (fun Δ => Δ) measurable_id i]; simpa using odd_moment hφ.2.2.2 0
  have m2 : ∀ i, ∫ s, J i s ^ 2 ∂μ = 2 * τ * D := fun i => by
    rw [mean (fun Δ => Δ ^ 2) (measurable_id.pow_const 2) i, second_moment hτ]
  have L2 : ∀ i, MemLp (J i) 2 μ := fun i => by
    rw [memLp_two_iff_integrable_sq (hJ i).aestronglyMeasurable]
    by_contra h
    have := m2 i
    rw [integral_undef h] at this
    have : 0 < 2 * τ * D := by positivity
    linarith
  have var : ∀ i, variance (J i) μ = 2 * τ * D := fun i => by rw [variance_of_integral_eq_zero (hJ i) (m1 i), m2 i]
  refine ⟨hD, fun m => ?_, fun g hg hC => ?_⟩
  · have hs : variance (∑ i ∈ Finset.range m, J i) μ = m * (2 * τ * D) := by
      rw [IndepFun.variance_sum (fun i _ => L2 i) fun i _ j _ hij => hind.indepFun hij]
      simp [var]
    have h0 : ∫ s, (∑ i ∈ Finset.range m, J i) s ∂μ = 0 := by
      simp only [Finset.sum_apply]
      rw [integral_finsetSum _ fun i _ => (L2 i).integrable one_le_two]
      simp [m1]
    rw [variance_of_integral_eq_zero (Finset.aemeasurable_sum _ fun i _ => hJ i) h0] at hs
    simp only [Finset.sum_apply] at hs
    rw [hs]; ring
  · obtain ⟨C, hC⟩ := hC
    have hsτ : √τ ≠ 0 := Real.sqrt_ne_zero'.2 hτ
    let X : ℕ → S → ℝ := fun i s => (√τ)⁻¹ * J i s
    have hv : variance (X 0) μ = 2 * D * 1 := by
      simp only [X]
      rw [variance_const_mul, var, inv_pow, Real.sq_sqrt hτ.le]; field_simp
    have hid : ∀ i, IdentDistrib (X i) (X 0) μ μ := fun i =>
      (IdentDistrib.mk (hJ i) (hJ 0) (by rw [hlaw i, hlaw 0])).comp (measurable_const_mul (√τ)⁻¹)
    have clt := tendstoInDistribution_inv_sqrt_mul_sum_sub (P := μ) (X := X) (Y := id) (P' := gaussianReal 0 (variance (X 0) μ).toNNReal)
      HasLaw.id ((L2 0).const_mul _) (hind.comp (fun _ x => (√τ)⁻¹ * x) fun _ => measurable_const_mul _) hid
    have hXm : ∀ i, AEMeasurable (X i) μ := fun i => (hJ i).const_mul _
    have h := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ (fun m => clt.forall_aemeasurable m) clt.aemeasurable_limit).1 clt
      (BoundedContinuousFunction.ofNormedAddCommGroup g hg C hC)
    have hX0 : ∫ s, X 0 s ∂μ = 0 := by simp only [X]; rw [integral_const_mul, m1, mul_zero]
    have hvne : (2 * D * 1).toNNReal ≠ 0 := by simpa using hD
    simp only [BoundedContinuousFunction.coe_ofNormedAddCommGroup, id, hX0, mul_zero, sub_zero, hv] at h
    rw [integral_gaussianReal_eq_integral_smul hvne] at h
    convert h using 2 with m
    · refine integral_congr_ae (Eventually.of_forall fun s => ?_)
      simp only [X]
      rw [← Finset.mul_sum, Real.sqrt_mul (Nat.cast_nonneg m), div_eq_inv_mul, mul_inv, mul_assoc]
    · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [normal_pdf (n := 1) hD one_pos, smul_eq_mul]; ring

/-- The conditions of `EqJumpStep1905` can be met for every `f ≥ 0` with `∫ f(x) dx = n > 0` and every law `φ`, both measurable. -/
theorem jump_step_exists (n : ℝ) (f φ : ℝ → ℝ) (hn : 0 < n) (hf0 : ∀ x, 0 ≤ f x) (hf : Integrable f) (hfn : ∫ x, f x = n) (hφ : JumpLaw φ) :
    ∃ (S : Type) (_ : MeasurableSpace S) (μ : Measure S) (X J : S → ℝ), IsProbabilityMeasure μ ∧ AEMeasurable X μ ∧ AEMeasurable J μ ∧ IndepFun X J μ ∧
      μ.map X = volume.withDensity (fun x => ENNReal.ofReal (f x / n)) ∧ μ.map J = volume.withDensity (fun Δ => ENNReal.ofReal (φ Δ)) := by
  have p1 : IsProbabilityMeasure (volume.withDensity fun x => ENNReal.ofReal (f x / n)) := ⟨by
    rw [withDensity_apply _ .univ, Measure.restrict_univ, ← ofReal_integral_eq_lintegral_ofReal (hf.div_const n)
      (Eventually.of_forall fun x => div_nonneg (hf0 x) hn.le), integral_div, hfn, div_self hn.ne', ENNReal.ofReal_one]⟩
  have p2 := law_prob hφ
  refine ⟨ℝ × ℝ, inferInstance, (volume.withDensity fun x => ENNReal.ofReal (f x / n)).prod (volume.withDensity fun Δ => ENNReal.ofReal (φ Δ)),
    Prod.fst, Prod.snd, inferInstance, measurable_fst.aemeasurable, measurable_snd.aemeasurable, ?_, by simp, by simp⟩
  exact indepFun_prod (X := id) (Y := id) measurable_id measurable_id

/-- The conditions of `EqManyJumps1905` can be met for every law `φ`: there are independent displacements with this law. -/
theorem jumps_exist (φ : ℝ → ℝ) (hφ : JumpLaw φ) :
    ∃ (S : Type) (_ : MeasurableSpace S) (μ : Measure S) (J : ℕ → S → ℝ), IsProbabilityMeasure μ ∧ (∀ i, AEMeasurable (J i) μ) ∧ iIndepFun J μ ∧
      ∀ i, μ.map (J i) = volume.withDensity (fun Δ => ENNReal.ofReal (φ Δ)) := by
  have := law_prob hφ
  obtain ⟨S, m, μ, J, hJ, hl, hi, hp⟩ := exists_iid ℕ (volume.withDensity fun Δ => ENNReal.ofReal (φ Δ))
  exact ⟨S, m, μ, J, hp, fun i => (hJ i).aemeasurable, hi, fun i => (hl i).map_eq⟩

end Einstein1905.Brownsche
