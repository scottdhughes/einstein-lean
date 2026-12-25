import EinsteinFormal.FLRWSingularity.Proofs79b
import EinsteinFormal.FLRWSingularity.Statements79c

/-!
# Proofs of the statements of leg 79c

Proves `EinsteinFormal.FLRWSingularity.Statements79c`.
* With `F = a²/a'` along the geodesic, `F' ≤ −(2+q)E` and `F > 0`, so `(2+q)E(S − s) ≤ F(s) ≤ (2+q)E(Smax − s)`. Since
  `(log a)' = −E/F`, comparing with the logarithms of the two profiles gives `NullScaleFactorBounds`.
* `NullScaleFactorClose` follows from it because `x ↦ x^(1/(2+q))` is subadditive.
* `PowerLawSharp` is checked on the explicit curve.
-/

set_option autoImplicit false

namespace EinsteinFormal.FLRWSingularity

open Set
open EinsteinFormal.Core
open Einstein1935.FLRW

theorem nullScaleFactorBounds : NullScaleFactorBounds := by
  intro κ k a ρ p tb t₀ hκ h γ S hc hg q hq0 hq τ E Smax s hs
  have h0 : (0 : ℝ) ∈ Ico 0 S := left_mem_Ico.2 hc.pos
  have hE : 0 < E := mul_pos (h.pos _ (hc.mem 0 h0)) (neg_pos.2 (hc.past 0 h0))
  have hb : 0 < 2 + q := by linarith
  have ha : ∀ u ∈ Ico 0 S, 0 < a (γ u 3) := fun u hu => h.pos _ (hc.mem u hu)
  have hv : ∀ u ∈ Ico 0 S, 0 < deriv a (γ u 3) :=
    fun u hu => h.expanding.trans_le (h.deriv_ge hκ (hc.mem u hu))
  have hmax : S ≤ Smax := pastNullBoundDeceleration κ k a ρ p tb t₀ hκ h γ S hc hg q hq0 hq
  have hmax0 : 0 < Smax := hc.pos.trans_le hmax
  have ht : ∀ u ∈ Ico 0 S, HasDerivAt (fun u => γ u 3) (deriv (fun u => γ u 3) u) u :=
    fun u hu => ((differentiableAt_pi.1 (hc.diff u hu)) 3).hasDerivAt
  have hen : ∀ u ∈ Ico 0 S, a (γ u 3) * deriv (fun u => γ u 3) u = -E :=
    fun u hu => nullEnergy_eq h hc hg hu
  -- `F = a²/a'` and `F' ≤ -(2+q)E`
  let F : ℝ → ℝ := fun u => a (γ u 3) ^ 2 / deriv a (γ u 3)
  have hF : ∀ u ∈ Ico 0 S, 0 < F u := fun u hu => div_pos (pow_pos (ha u hu) 2) (hv u hu)
  have hdF : ∀ u ∈ Ico 0 S, HasDerivAt F ((2 * a (γ u 3) * deriv a (γ u 3) * deriv a (γ u 3) -
      a (γ u 3) ^ 2 * deriv (deriv a) (γ u 3)) / deriv a (γ u 3) ^ 2 * deriv (fun u => γ u 3) u) u := by
    intro u hu
    have hsm := h.smooth _ (hc.mem u hu)
    have h1 := (hsm.differentiableAt (by norm_num)).hasDerivAt
    have h2 := ((h1.fun_pow 2).fun_div (diff_deriv hsm).hasDerivAt (hv u hu).ne').comp u (ht u hu)
    refine h2.congr_deriv ?_
    norm_num
  have hle : ∀ u ∈ Ico 0 S, deriv F u ≤ -((2 + q) * E) := by
    intro u hu
    have hr : (2 + q) * a (γ u 3) ≤ (2 * a (γ u 3) * deriv a (γ u 3) * deriv a (γ u 3) -
      a (γ u 3) ^ 2 * deriv (deriv a) (γ u 3)) / deriv a (γ u 3) ^ 2 := by
      rw [le_div_iff₀ (pow_pos (hv u hu) 2)]
      linarith only [mul_le_mul_of_nonneg_left (hq u hu) (ha u hu).le]
    rw [(hdF u hu).deriv]
    refine (mul_le_mul_of_nonpos_right hr (hc.past u hu).le).trans_eq ?_
    rw [mul_assoc, hen u hu, mul_neg]
  have hmv : ∀ u ∈ Ico 0 S, ∀ v ∈ Ico 0 S, u ≤ v → F v - F u ≤ -((2 + q) * E) * (v - u) :=
    (convex_Ico (0 : ℝ) S).image_sub_le_mul_sub_of_deriv_le
      (fun u hu => (hdF u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hdF u (interior_subset hu)).differentiableAt.differentiableWithinAt)
      (fun u hu => hle u (interior_subset hu))
  have hF0 : F 0 = (2 + q) * E * Smax := by
    have := (hv 0 h0).ne'
    simp only [F, Smax, τ]
    field_simp
  have hup : ∀ u ∈ Ico 0 S, F u ≤ (2 + q) * E * (Smax - u) := fun u hu => by
    linarith only [hmv 0 h0 u hu hu.1, hF0]
  have hlow : ∀ u ∈ Ico 0 S, (2 + q) * E * (S - u) ≤ F u := fun u hu => by
    have hC := mul_pos hb hE
    by_contra hbad
    push Not at hbad
    have hw : u + F u / ((2 + q) * E) ∈ Ico 0 S := by
      refine ⟨add_nonneg hu.1 (div_pos (hF u hu) hC).le, ?_⟩
      have := (div_lt_iff₀' hC).2 hbad
      linarith
    have := hmv u hu _ hw (by linarith only [div_pos (hF u hu) hC])
    rw [add_sub_cancel_left, neg_mul, mul_div_cancel₀ _ hC.ne'] at this
    linarith only [this, hF _ hw]
  -- `(log a)' = -E/F`
  have hlog : ∀ u ∈ Ico 0 S, HasDerivAt (fun u => Real.log (a (γ u 3))) (-(E / F u)) u := by
    intro u hu
    have h1 := ((h.smooth _ (hc.mem u hu)).differentiableAt (by norm_num)).hasDerivAt
    refine ((h1.comp u (ht u hu)).log (ha u hu).ne').congr_deriv ?_
    have := (hv u hu).ne'
    have := (ha u hu).ne'
    have he := hen u hu
    simp only [F, Function.comp]
    field_simp
    linear_combination he
  have hlg : ∀ T : ℝ, ∀ u, 0 < T - u →
      HasDerivAt (fun u => 1 / (2 + q) * Real.log (T - u)) (-(1 / ((2 + q) * (T - u)))) u := by
    intro T u hu
    refine ((((hasDerivAt_id u).const_sub T).log hu.ne').const_mul (1 / (2 + q))).congr_deriv ?_
    simp only [id]
    field_simp
  have hcmp : ∀ T : ℝ, 0 < T → s < T → Real.log (1 - s / T) = Real.log (T - s) - Real.log T := by
    intro T hT hsT
    rw [← Real.log_div (by linarith) hT.ne']; congr 1; field_simp
  have sub : Icc 0 s ⊆ Ico 0 S := fun u hu => ⟨hu.1, hu.2.trans_lt hs.2⟩
  have hae : a (γ s 3) / a τ = Real.exp (Real.log (a (γ s 3)) - Real.log (a τ)) := by
    rw [Real.exp_sub, Real.exp_log (ha s hs), Real.exp_log (ha 0 h0)]
  have e0 : s ∈ Icc 0 s := right_mem_Icc.2 hs.1
  have e1 : (0 : ℝ) ∈ Icc 0 s := left_mem_Icc.2 hs.1
  constructor
  · have hpos : 0 < 1 - s / S := by rw [sub_pos, div_lt_one hc.pos]; exact hs.2
    have hd := fun u hu => (hlog u (sub hu)).fun_sub (hlg S u (by linarith [(sub hu).2]))
    have hm := monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt) (fun u hu => by
        have hu' := sub (interior_subset hu)
        have hp : 0 < S - u := by linarith [hu'.2]
        rw [(hd u (interior_subset hu)).deriv]
        have : E / F u ≤ 1 / ((2 + q) * (S - u)) := by
          rw [div_le_div_iff₀ (hF u hu') (mul_pos hb hp)]
          linarith only [hlow u hu']
        linarith) e1 e0 hs.1
    rw [hae, Real.rpow_def_of_pos hpos, Real.exp_le_exp, hcmp S hc.pos hs.2]
    simp only [sub_zero] at hm
    linarith only [hm]
  · have hsT : s < Smax := hs.2.trans_le hmax
    have hpos : 0 < 1 - s / Smax := by rw [sub_pos, div_lt_one hmax0]; exact hsT
    have hd := fun u hu => (hlog u (sub hu)).fun_sub (hlg Smax u (by linarith [(sub hu).2]))
    have hm := antitoneOn_of_deriv_nonpos (convex_Icc 0 s)
      (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
      (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt) (fun u hu => by
        have hu' := sub (interior_subset hu)
        have hp : 0 < Smax - u := by linarith [hu'.2]
        rw [(hd u (interior_subset hu)).deriv]
        have : 1 / ((2 + q) * (Smax - u)) ≤ E / F u := by
          rw [div_le_div_iff₀ (mul_pos hb hp) (hF u hu')]
          linarith only [hup u hu']
        linarith) e1 e0 hs.1
    rw [hae, Real.rpow_def_of_pos hpos, Real.exp_le_exp, hcmp Smax hmax0 hsT]
    simp only [sub_zero] at hm
    linarith only [hm]

theorem nullScaleFactorClose : NullScaleFactorClose := by
  intro κ k a ρ p tb t₀ hκ h γ S hc hg q hq0 hq τ E Smax s hs
  obtain ⟨h1, h2⟩ := nullScaleFactorBounds κ k a ρ p tb t₀ hκ h γ S hc hg q hq0 hq s hs
  have hmax : S ≤ Smax := pastNullBoundDeceleration κ k a ρ p tb t₀ hκ h γ S hc hg q hq0 hq
  have hS := hc.pos
  have hM : 0 < Smax := hS.trans_le hmax
  have hb : 0 ≤ 1 / (2 + q) := by positivity
  have hb1 : 1 / (2 + q) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  have hx : 0 ≤ 1 - s / S := sub_nonneg.2 ((div_le_one hS).2 hs.2.le)
  have he : 0 ≤ 1 - S / Smax := sub_nonneg.2 ((div_le_one hM).2 hmax)
  have hy : 0 ≤ s / S := div_nonneg hs.1 hS.le
  have hsplit : 1 - s / Smax = (1 - s / S) + s / S * (1 - S / Smax) := by field_simp; ring
  have h3 : (1 - s / Smax) ^ (1 / (2 + q)) ≤ (1 - s / S) ^ (1 / (2 + q)) + (1 - S / Smax) ^ (1 / (2 + q)) := by
    rw [hsplit]
    refine (Real.rpow_add_le_add_rpow hx (mul_nonneg hy he) hb hb1).trans (add_le_add_right ?_ _)
    exact Real.rpow_le_rpow (mul_nonneg hy he) (mul_le_of_le_one_left he (by linarith)) hb
  rw [abs_sub_le_iff]
  exact ⟨(sub_nonpos.2 h2).trans (Real.rpow_nonneg he _), by linarith only [h1, h3]⟩

theorem powerLawSharp : PowerLawSharp := by
  intro κ t₀ e q hκ ht he hq n a ρ S T γ
  have hn : 0 < n := by positivity
  have hn1 : n < 1 := by simp only [n]; rw [div_lt_one (by linarith)]; linarith
  have hnq : n * (1 + q) = 1 := by simp only [n]; field_simp
  have hn' : 0 < n + 1 := by linarith
  have hda : ∀ t : ℝ, 0 < t → HasDerivAt a (n * t ^ n / t) t := fun t h => by
    refine (Real.hasDerivAt_rpow_const (p := n) (Or.inl h.ne')).congr_deriv ?_
    rw [Real.rpow_sub_one h.ne']; ring
  have hdda : ∀ t : ℝ, 0 < t → deriv (deriv a) t = n * (n - 1) * t ^ n / t ^ 2 := fun t h => by
    have hev : deriv a =ᶠ[nhds t] fun u => n * u ^ n / u := by
      filter_upwards [lt_mem_nhds h] with u hu using (hda u hu).deriv
    rw [hev.deriv_eq]
    refine ((((hda t h).const_mul n).fun_div (hasDerivAt_id t) h.ne').congr_deriv ?_).deriv
    simp only [id, a]; field_simp
  have hS : 0 < S := by positivity
  have hw : ∀ s, s < S → 0 < t₀ ^ (n + 1) - (n + 1) * e * s := fun s hs => by
    have := (lt_div_iff₀ (by positivity : 0 < (n + 1) * e)).1 hs
    linarith
  have hT : ∀ s, s < S → 0 < T s := fun s hs => Real.rpow_pos_of_pos (hw s hs) _
  have hTp : ∀ s, s < S → T s ^ n * T s = t₀ ^ (n + 1) - (n + 1) * e * s := fun s hs => by
    rw [← Real.rpow_add_one (hT s hs).ne', ← Real.rpow_mul (hw s hs).le, one_div, inv_mul_cancel₀ hn'.ne',
      Real.rpow_one]
  have hT0 : T 0 = t₀ := by
    simp only [T]; rw [mul_zero, sub_zero, ← Real.rpow_mul ht.le, mul_one_div, div_self hn'.ne', Real.rpow_one]
  have hdw : ∀ s : ℝ, HasDerivAt (fun s => t₀ ^ (n + 1) - (n + 1) * e * s) (-((n + 1) * e)) s := fun s => by
    simpa using ((hasDerivAt_id s).const_mul ((n + 1) * e)).const_sub (t₀ ^ (n + 1))
  have hdT : ∀ s, s < S → HasDerivAt T (-e / T s ^ n) s := fun s hs => by
    refine ((hdw s).rpow_const (p := 1 / (n + 1)) (Or.inl (hw s hs).ne')).congr_deriv ?_
    rw [Real.rpow_sub_one (hw s hs).ne', ← hTp s hs]
    have h1 : (T s ^ n * T s) ^ (1 / (n + 1)) = T s := by rw [hTp s hs]
    rw [h1]
    have := (hT s hs).ne'
    have := (Real.rpow_pos_of_pos (hT s hs) n).ne'
    field_simp
  have hdR : ∀ s, s < S → HasDerivAt (fun s => 1 + (t₀ ^ (1 - n) - T s ^ (1 - n)) / (1 - n))
      (e / (T s ^ n) ^ 2) s := fun s hs => by
    have h1 : 1 - n ≠ 0 := by linarith
    refine (((((hdT s hs).rpow_const (p := 1 - n) (Or.inl (hT s hs).ne')).const_sub _).div_const (1 - n)).const_add
      1).congr_deriv ?_
    rw [show 1 - n - 1 = -n by ring, Real.rpow_neg (hT s hs).le]
    have := (Real.rpow_pos_of_pos (hT s hs) n).ne'
    field_simp
  have hsmT : ∀ s, s < S → ContDiffAt ℝ 2 T s := fun s hs => by
    have c1 : ContDiffAt ℝ 2 (fun s => t₀ ^ (n + 1) - (n + 1) * e * s) s := by fun_prop
    exact c1.rpow_const_of_ne (hw s hs).ne'
  have hsm : ∀ s, s < S → ContDiffAt ℝ 2 γ s := fun s hs => by
    refine contDiffAt_pi.2 fun i => ?_
    fin_cases i
    · exact contDiffAt_const.add
        ((contDiffAt_const.sub ((hsmT s hs).rpow_const_of_ne (hT s hs).ne')).div_const _)
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact hsmT s hs
  have e3 : ∀ s, s < S → deriv (fun u => γ u 3) s = -e / T s ^ n := fun s hs => (hdT s hs).deriv
  have e0 : ∀ s, s < S → deriv (fun u => γ u 0) s = e / (T s ^ n) ^ 2 := fun s hs => (hdR s hs).deriv
  have e1 : ∀ s, deriv (fun u => γ u 1) s = 0 := fun s => deriv_const s (Real.pi / 2)
  have e2 : ∀ s, deriv (fun u => γ u 2) s = 0 := fun s => deriv_const s (0 : ℝ)
  have hle : ∀ s ∈ Ico 0 S, T s ≤ t₀ := fun s hs => by
    rw [← hT0]
    refine Real.rpow_le_rpow (hw s hs.2).le ?_ (by positivity)
    have := mul_nonneg (by positivity : 0 ≤ (n + 1) * e) hs.1
    linarith
  have hr0 : ∀ s ∈ Ico 0 S, 0 < γ s 0 := fun s hs => by
    have h1 : T s ^ (1 - n) ≤ t₀ ^ (1 - n) := Real.rpow_le_rpow (hT s hs.2).le (hle s hs) (by linarith)
    have : 0 ≤ (t₀ ^ (1 - n) - T s ^ (1 - n)) / (1 - n) := div_nonneg (by linarith) (by linarith)
    show 0 < 1 + (t₀ ^ (1 - n) - T s ^ (1 - n)) / (1 - n)
    linarith
  have hch : ∀ s ∈ Ico 0 S, rwLorentzianChart 0 a (γ s) := fun s hs =>
    ⟨(Real.rpow_pos_of_pos (hT s hs.2) n).ne', (hr0 s hs).ne', by simp, by
      show Real.sin (Real.pi / 2) ≠ 0
      simp⟩
  have hU : ExpandingUniverse κ 0 a ρ (fun t => (2 * q - 1) / 3 * ρ t) 0 t₀ := by
    refine ⟨ht, fun t h => Real.contDiffAt_rpow_const_of_ne h.1.ne', fun t h => Real.rpow_pos_of_pos h.1 _, ?_,
      fun x hx hm => ?_, fun t h => ?_⟩
    · rw [(hda t₀ ht).deriv]; positivity
    · have h3 := hm.1
      have hp := Real.rpow_pos_of_pos h3 n
      refine einstein_of (Real.contDiffAt_rpow_const_of_ne h3.ne') hx ?_ ?_
      · unfold RWEq1
        rw [(hda _ h3).deriv]; simp only [ρ, a]; field_simp; ring
      · unfold RWEq2
        rw [(hda _ h3).deriv, hdda _ h3]; simp only [ρ, a]; field_simp
        linear_combination 2 * n * (x 3 ^ n) ^ 2 * hnq
    · have := h.1
      have h2 : ρ t + 3 * ((2 * q - 1) / 3 * ρ t) = 2 * q * ρ t := by ring
      show 0 ≤ ρ t + 3 * ((2 * q - 1) / 3 * ρ t)
      rw [h2]; positivity
  refine ⟨hU, ⟨hS, fun s hs => (hsm s hs.2).differentiableAt (by norm_num), hch,
    fun s hs => ⟨hT s hs.2, hle s hs⟩, fun s hs => ?_, fun s hs => ?_⟩, fun s hs => ?_, hT0, ?_, fun t h => ?_, ?_,
    fun s hs => ?_⟩
  · have hp := Real.rpow_pos_of_pos (hT s hs.2) n
    rw [speedSq_gRW, e0 s hs.2, e1, e2, e3 s hs.2]
    show _ - (T s ^ n) ^ 2 * _ = _
    field_simp
    ring
  · rw [e3 s hs.2]
    exact div_neg_of_neg_of_pos (neg_lt_zero.2 he) (Real.rpow_pos_of_pos (hT s hs.2) n)
  · have h3 := hT s hs.2
    have hp := Real.rpow_pos_of_pos h3 n
    have hc := hch s hs
    have hev : ∀ᶠ u in nhds s, u < S := eventually_lt_nhds hs.2
    have hTn : HasDerivAt (fun u => T u ^ n) (n * T s ^ n / T s * (-e / T s ^ n)) s :=
      (hda _ h3).comp s (hdT s hs.2)
    have d3 : deriv (deriv fun u => γ u 3) s = -(n * e ^ 2 / (T s * (T s ^ n) ^ 2)) := by
      rw [Filter.EventuallyEq.deriv_eq (hev.mono e3)]
      refine (((hasDerivAt_const s (-e)).fun_div hTn hp.ne').congr_deriv ?_).deriv
      field_simp
      ring
    have d0 : deriv (deriv fun u => γ u 0) s = 2 * n * e ^ 2 / (T s * (T s ^ n) ^ 3) := by
      rw [Filter.EventuallyEq.deriv_eq (hev.mono e0)]
      refine (((hasDerivAt_const s e).fun_div (hTn.fun_pow 2) (pow_pos hp 2).ne').congr_deriv ?_).deriv
      field_simp
      ring
    have d1 : deriv (deriv fun u => γ u 1) s = 0 := by
      rw [show (deriv fun u => γ u 1) = fun _ => 0 from funext e1]; simp
    have d2 : deriv (deriv fun u => γ u 2) s = 0 := by
      rw [show (deriv fun u => γ u 2) = fun _ => 0 from funext e2]; simp
    have g3 : γ s 3 = T s := rfl
    have ga : a (T s) = T s ^ n := rfl
    refine ⟨hsm s hs.2, fun σ => ?_⟩
    simp only [christoffel2_gRW_eq' 0 a (γ s) (hda _ h3).differentiableAt hc.1 (rwChart_of hc), Fin.sum_univ_four,
      e1, e2, e0 s hs.2, e3 s hs.2, mul_zero, zero_mul, add_zero]
    fin_cases σ
    · simp [rwChr, d0, g3, (hda _ h3).deriv, ga]
      field_simp; ring
    · simp [rwChr, d1]
    · simp [rwChr, d2]
    · simp [rwChr, d3, g3, (hda _ h3).deriv, ga]
      field_simp; ring
  · rw [e3 0 hS, hT0]
    have := (Real.rpow_pos_of_pos ht n).ne'
    simp only [a]; field_simp
  · rw [(hda t h).deriv, hdda t h]
    have := (Real.rpow_pos_of_pos h n).ne'
    simp only [a]; field_simp
    linear_combination hnq
  · rw [(hda t₀ ht).deriv]
    have hp := Real.rpow_pos_of_pos ht n
    simp only [S, a]
    rw [Real.rpow_add_one ht.ne']
    have h2 : (2 + q) * n = n + 1 := by linear_combination hnq
    rw [← h2]; field_simp
  · have h3 := hT s hs.2
    have h1 : 1 - s / S = (T s / t₀) ^ (n + 1) := by
      rw [Real.div_rpow h3.le ht.le, Real.rpow_add_one h3.ne', hTp s hs.2]
      have := (Real.rpow_pos_of_pos ht (n + 1)).ne'
      simp only [S]; field_simp
    show T s ^ n / t₀ ^ n = _
    rw [h1, ← Real.rpow_mul (div_pos h3 ht).le, Real.div_rpow h3.le ht.le]
    have : (n + 1) * (1 / (2 + q)) = n := by
      have : 2 + q ≠ 0 := by linarith
      field_simp; linear_combination -hnq
    rw [this]

end EinsteinFormal.FLRWSingularity
