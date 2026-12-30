import EinsteinFormal.EinsteinRosen1935.Statements76e
import EinsteinFormal.EinsteinRosen1935.Bridge76d
import Mathlib.Analysis.ODE.Gronwall

/-!
# Proof for Einstein & Rosen (1935), § 3: note 4, leg 76e

* `eqUsualSignBridge1935`
-/

set_option autoImplicit false

namespace Einstein1935.EinsteinRosen

open Matrix Finset Filter Topology
open EinsteinFormal.Core

/-! ## 1. The bridge for `m > 0`, `ε² < 2m²` -/

private lemma outer_facts {m ε : ℝ} (hm : 0 < m) (hε : ε ^ 2 < 2 * m ^ 2) :
    0 < rOuter m ε ∧ 0 < 2 * rOuter m ε - 2 * m ∧ rOuter m ε * (2 * rOuter m ε - 2 * m) = rOuter m ε ^ 2 - ε ^ 2 / 2 := by
  have h0 : 0 < m ^ 2 - ε ^ 2 / 2 := by linarith
  have h1 := Real.sq_sqrt h0.le
  have h2 := Real.sqrt_pos.2 h0
  unfold rOuter
  exact ⟨by linarith, by linarith, by linear_combination h1⟩

private lemma outer_bridge {m ε : ℝ} (hm : 0 < m) (hε : ε ^ 2 < 2 * m ^ 2) :
    0 < rOuter m ε ∧ chargeFactor m (-ε ^ 2) (rOuter m ε) = 0 ∧
    (∀ x : Point 4, x 0 ≠ 0 →
      let r : ℝ → ℝ := fun u => rOuter m ε + u ^ 2
      (radialJac (deriv r (x 0)))ᵀ * gCharge m (-ε ^ 2) (radialMap r x) * radialJac (deriv r (x 0)) = gChargeOuter m ε x ∧
      potCharge ε (radialMap r x) = potChargeOuter m ε x) ∧
    (∀ x : Point 4,
      (∀ μ ν : Fin 4, ContDiffAt ℝ ⊤ (fun z => gChargeOuter m ε z μ ν) x) ∧
      (∀ μ : Fin 4, ContDiffAt ℝ ⊤ (fun z => potChargeOuter m ε z μ) x) ∧
      (∀ μ : Fin 4, maxwellStar (gChargeOuter m ε) (potChargeOuter m ε) x μ = 0) ∧
      (∀ i k : Fin 4, fieldStarSign (-1) (gChargeOuter m ε) (potChargeOuter m ε) x i k = 0) ∧
      (x 0 = 0 → gChargeOuter m ε x 3 3 = 0 ∧ (gChargeOuter m ε x).det = 0)) := by
  obtain ⟨ha, hb, hab⟩ := outer_facts hm hε
  have hr : ∀ u : ℝ, rOuter m ε + u ^ 2 ≠ 0 := fun u => by positivity
  have hq : ∀ u : ℝ, 2 * rOuter m ε - 2 * m + u ^ 2 ≠ 0 := fun u => by positivity
  refine ⟨ha, ?_, fun x hx => ?_, fun x => ?_⟩
  · have := ha.ne'
    unfold chargeFactor
    field_simp
    linear_combination 2 * hab
  · intro r
    have hd : deriv r (x 0) = 2 * x 0 := (d_shift (rOuter m ε) (x 0)).deriv
    have h1 := hr (x 0)
    have h2 := hq (x 0)
    have hf : chargeFactor m (-ε ^ 2) (r (x 0)) = x 0 ^ 2 * (2 * rOuter m ε - 2 * m + x 0 ^ 2) / (rOuter m ε + x 0 ^ 2) ^ 2 := by
      change chargeFactor m (-ε ^ 2) (rOuter m ε + x 0 ^ 2) = _
      unfold chargeFactor
      field_simp
      linear_combination 2 * hab
    refine ⟨?_, pot_radial _ _ _⟩
    rw [gCharge, pull_static, hd, hf, gChargeOuter, gStatic]
    have e : (2 * x 0) ^ 2 * (1 / (x 0 ^ 2 * (2 * rOuter m ε - 2 * m + x 0 ^ 2) / (rOuter m ε + x 0 ^ 2) ^ 2))
        = 4 * (rOuter m ε + x 0 ^ 2) ^ 2 / (2 * rOuter m ε - 2 * m + x 0 ^ 2) := by field_simp; ring
    rw [e]
  · refine bridge_all (-1) ?_ (by fun_prop) ?_ ?_ (fun u => ?_) (fun u => pow_ne_zero 2 (hr u)) (fun u => ?_)
      (fun z hu hs => eqs_seam ha hb (by linarith) z hu hs) x
    · exact ContDiff.div (by fun_prop) (by fun_prop) hq
    · exact ContDiff.div (by fun_prop) (by fun_prop) fun u => pow_ne_zero 2 (hr u)
    · exact ContDiff.div contDiff_const (by fun_prop) hr
    · exact div_ne_zero (mul_ne_zero four_ne_zero (pow_ne_zero 2 (hr u))) (hq u)
    · simp [hr u, hq u]

/-! ## 2. The other values of `m` and `ε` -/

private lemma factor_pos {m ε r : ℝ} (h : m ≤ 0 ∨ 2 * m ^ 2 < ε ^ 2) (hr : 0 < r) : 0 < chargeFactor m (-ε ^ 2) r := by
  have e : chargeFactor m (-ε ^ 2) r = ((r - m) ^ 2 + (ε ^ 2 / 2 - m ^ 2)) / r ^ 2 := by unfold chargeFactor; field_simp; ring
  rw [e]
  refine div_pos ?_ (by positivity)
  rcases h with h | h
  · nlinarith [mul_nonneg hr.le (neg_nonneg.2 h), sq_nonneg ε, pow_pos hr 2]
  · nlinarith [sq_nonneg (r - m)]

/-- A function with `h(0) = 0` and `|h h′| ≤ K h²` near `0` vanishes near `0`. -/
private lemma zero_near {h h' : ℝ → ℝ} {K : ℝ} (hd : ∀ᶠ u in 𝓝 0, HasDerivAt h (h' u) u) (h0 : h 0 = 0)
    (hb : ∀ᶠ u in 𝓝 0, |h u * h' u| ≤ K * h u ^ 2) : ∀ᶠ u in 𝓝 0, h u = 0 := by
  obtain ⟨δ, hδ, H⟩ := Metric.eventually_nhds_iff.1 (hd.and hb)
  have key : ∀ s : ℝ, |s| = 1 → ∀ t ∈ Set.Icc (0 : ℝ) (δ / 2), h (s * t) ^ 2 = 0 := by
    intro s hs
    have hin : ∀ t ∈ Set.Icc (0 : ℝ) (δ / 2), dist (s * t) 0 < δ := fun t ht => by
      rw [Real.dist_0_eq_abs, abs_mul, hs, one_mul, abs_of_nonneg ht.1]; linarith [ht.2]
    have hder : ∀ t ∈ Set.Icc (0 : ℝ) (δ / 2), HasDerivAt (fun t => h (s * t) ^ 2) (2 * s * (h (s * t) * h' (s * t))) t := fun t ht => by
      have h1 : HasDerivAt (fun t : ℝ => s * t) s t := by simpa using (hasDerivAt_id' t).const_mul s
      have h2 : HasDerivAt (fun t : ℝ => h (s * t)) (h' (s * t) * s) t := (H (hin t ht)).1.comp t h1
      exact (h2.pow 2).congr_deriv (by push_cast; ring)
    refine eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := 2 * K)
      (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hder t (Set.Ico_subset_Icc_self ht)).hasDerivWithinAt) (by simp [h0]) fun t ht => ?_
    have h2 := (H (hin t (Set.Ico_subset_Icc_self ht))).2
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, hs, abs_of_nonneg (sq_nonneg (h (s * t))), abs_two]
    linarith
  refine Metric.eventually_nhds_iff.2 ⟨δ / 2, by positivity, fun u hu => ?_⟩
  rw [Real.dist_0_eq_abs] at hu
  rcases le_total 0 u with hp | hp
  · have := key 1 abs_one u ⟨hp, by rw [abs_of_nonneg hp] at hu; exact hu.le⟩
    simpa using this
  · have := key (-1) (by simp) (-u) ⟨by linarith, by rw [abs_of_nonpos hp] at hu; exact hu.le⟩
    simpa using this

private lemma no_seam {m ε : ℝ} (hm : 0 < m) (hε : ε ^ 2 = 2 * m ^ 2) {ρ A : ℝ → ℝ} (hρ : ∀ᶠ u in 𝓝 0, DifferentiableAt ℝ ρ u)
    (hA : ContinuousAt A 0) (h0 : chargeFactor m (-ε ^ 2) (ρ 0) = 0)
    (hlaw : ∀ᶠ u in 𝓝 0, chargeFactor m (-ε ^ 2) (ρ u) ≠ 0 → A u = deriv ρ u ^ 2 / chargeFactor m (-ε ^ 2) (ρ u)) :
    ∀ᶠ u in 𝓝 0, ρ u = m := by
  have hf : ∀ r : ℝ, r ≠ 0 → chargeFactor m (-ε ^ 2) r = (r - m) ^ 2 / r ^ 2 := fun r hr => by
    unfold chargeFactor; rw [hε]; field_simp; ring
  have hr0 : ρ 0 ≠ 0 := fun h => by simp [chargeFactor, h] at h0
  have hm0 : ρ 0 = m := by
    rw [hf _ hr0, div_eq_zero_iff] at h0
    rcases h0 with h0 | h0
    · exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)
    · exact absurd h0 (pow_ne_zero 2 hr0)
  have hρc : ContinuousAt ρ 0 := hρ.self_of_nhds.continuousAt
  have h1 : ∀ᶠ u in 𝓝 0, m / 2 < ρ u := hρc.eventually (lt_mem_nhds (by rw [hm0]; linarith))
  have h2 : ∀ᶠ u in 𝓝 0, A u < A 0 + 1 := hA.eventually (gt_mem_nhds (by linarith))
  -- `ρ′² = A (ρ − m)²/ρ² ≤ K² (ρ − m)²` where `ρ ≠ m`
  set K : ℝ := Real.sqrt (4 * (|A 0| + 1) / m ^ 2) with hK
  have hK2 : K ^ 2 = 4 * (|A 0| + 1) / m ^ 2 := Real.sq_sqrt (by positivity)
  have hz := zero_near (h := fun u => ρ u - m) (h' := deriv ρ) (K := K) (hρ.mono fun u hu => hu.hasDerivAt.sub_const m) (by simp [hm0]) ?_
  · exact hz.mono fun u hu => sub_eq_zero.1 hu
  filter_upwards [h1, h2, hlaw] with u h1 h2 h3
  have hu : ρ u ≠ 0 := by linarith
  rcases eq_or_ne (ρ u) m with hc | hc
  · simp [hc]
  have hs : ρ u - m ≠ 0 := sub_ne_zero.2 hc
  have h4 := h3 (by rw [hf _ hu]; exact div_ne_zero (pow_ne_zero 2 hs) (pow_ne_zero 2 hu))
  rw [hf _ hu] at h4
  have h5 : deriv ρ u ^ 2 = A u / ρ u ^ 2 * (ρ u - m) ^ 2 := by rw [h4]; field_simp
  have h6 : A u / ρ u ^ 2 ≤ K ^ 2 := by
    rw [hK2, div_le_div_iff₀ (by positivity) (by positivity)]
    have h7 : A u ≤ |A 0| + 1 := by linarith [le_abs_self (A 0)]
    have h8 : m ^ 2 ≤ 4 * ρ u ^ 2 := by nlinarith
    have h9 := mul_le_mul_of_nonneg_right h7 (sq_nonneg m)
    have h10 := mul_le_mul_of_nonneg_left h8 (show 0 ≤ |A 0| + 1 by positivity)
    linarith
  have h7 : |deriv ρ u| ≤ K * |ρ u - m| := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |> abs_le.2
    rw [h5, mul_pow, sq_abs]
    exact mul_le_mul_of_nonneg_right h6 (sq_nonneg _)
  calc |(ρ u - m) * deriv ρ u| = |ρ u - m| * |deriv ρ u| := abs_mul _ _
    _ ≤ |ρ u - m| * (K * |ρ u - m|) := mul_le_mul_of_nonneg_left h7 (abs_nonneg _)
    _ = K * (ρ u - m) ^ 2 := by rw [← sq_abs (ρ u - m)]; ring

theorem eqUsualSignBridge1935 : EqUsualSignBridge1935 := by
  refine ⟨fun n g φ x hg hd i k => ?_, fun m ε hm hε => outer_bridge hm hε, fun m ε h r hr => factor_pos h hr,
    fun m ε hm hε ρ A hρ hA h0 hlaw => no_seam hm hε hρ hA h0 hlaw⟩
  rw [fieldSign_eq (-1) φ hg hd]
  ring

end Einstein1935.EinsteinRosen
