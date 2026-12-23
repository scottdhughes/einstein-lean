import EinsteinFormal.FLRWSingularity.Proofs79
import EinsteinFormal.FLRWSingularity.Statements79b

/-!
# Proofs of the statements of leg 79b

Proves `EinsteinFormal.FLRWSingularity.Statements79b`.
* `a·dt/ds = −E` along the geodesic and `a` lies below its tangents, so the area under the tangent decreases at a rate of at
  least `E` and stays positive: this bounds the affine length (`length_le_of_drop`).
* With the deceleration parameter the decreasing quantity is `a²/a'`.
* `CoastingSharp` is checked on the explicit curve.
-/

set_option autoImplicit false

namespace EinsteinFormal.FLRWSingularity

open Set
open EinsteinFormal.Core
open Einstein1935.FLRW

variable {κ k : ℝ} {a ρ p : ℝ → ℝ} {tb t₀ S : ℝ} {γ : ℝ → Point 4}

/-- `E = a·|dt/ds|` at the start of the geodesic. -/
noncomputable def nullEnergy (a : ℝ → ℝ) (γ : ℝ → Point 4) : ℝ :=
  a (γ 0 3) * -deriv (fun u => γ u 3) 0

private theorem nullEnergy_pos (h : ExpandingUniverse κ k a ρ p tb t₀)
    (hc : PastCurve k a tb t₀ 0 γ S) : 0 < nullEnergy a γ := by
  have h0 : (0 : ℝ) ∈ Ico 0 S := left_mem_Ico.2 hc.pos
  exact mul_pos (h.pos _ (hc.mem 0 h0)) (neg_pos.2 (hc.past 0 h0))

/-- `a·dt/ds = −E` along the whole geodesic. -/
theorem nullEnergy_eq (h : ExpandingUniverse κ k a ρ p tb t₀)
    (hc : PastCurve k a tb t₀ 0 γ S)
    (hg : ∀ s ∈ Ico 0 S, IsGeodesicAt (gRW k a) γ s)
    {s : ℝ} (hs : s ∈ Ico 0 S) :
    a (γ s 3) * deriv (fun u => γ u 3) s = -nullEnergy a γ := by
  have sub : Icc 0 s ⊆ Ico 0 S := fun u hu => ⟨hu.1, hu.2.trans_lt hs.2⟩
  have he := constant_of_has_deriv_right_zero
    (f := fun u => a (γ u 3) * deriv (fun z => γ z 3) u) (a := 0) (b := s)
    (fun u hu => (energy_const h hc hg (sub hu)).continuousAt.continuousWithinAt)
    (fun u hu => (energy_const h hc hg (sub (Ico_subset_Icc_self hu))).hasDerivWithinAt)
    s (right_mem_Icc.2 hs.1)
  rw [he]
  unfold nullEnergy
  ring

/-- If `F > 0` on `[0, S)` and `F' ≤ −c < 0`, then `S ≤ F(0)/c`. -/
private theorem length_le_of_drop {F : ℝ → ℝ} {c : ℝ} (hS : 0 < S) (hC : 0 < c)
    (hp : ∀ s ∈ Ico 0 S, 0 < F s)
    (hd : ∀ s ∈ Ico 0 S, DifferentiableAt ℝ F s)
    (hle : ∀ s ∈ Ico 0 S, deriv F s ≤ -c) : S ≤ F 0 / c := by
  have h0 : (0 : ℝ) ∈ Ico 0 S := left_mem_Ico.2 hS
  by_contra hbad
  have hu : F 0 / c ∈ Ico 0 S := ⟨(div_pos (hp 0 h0) hC).le, not_le.mp hbad⟩
  have hmv := (convex_Ico (0 : ℝ) S).image_sub_le_mul_sub_of_deriv_le
    (f := F) (C := -c)
    (fun u h' => (hd u h').continuousAt.continuousWithinAt)
    (fun u h' => (hd u (interior_subset h')).differentiableWithinAt)
    (fun u h' => hle u (interior_subset h')) 0 h0 _ hu hu.1
  rw [sub_zero, neg_mul, mul_div_cancel₀ (F 0) hC.ne'] at hmv
  linarith only [hmv, hp _ hu]

/-- A universe on `(tb, t₀]` is one on `(tb, τ]` for `τ ≤ t₀`. -/
theorem ExpandingUniverse.restrict (h : ExpandingUniverse κ k a ρ p tb t₀) (hκ : 0 < κ) {τ : ℝ}
    (hm : τ ∈ Ioc tb t₀) : ExpandingUniverse κ k a ρ p tb τ :=
  have hsub : Ioc tb τ ⊆ Ioc tb t₀ := fun _ ht => ⟨ht.1, ht.2.trans hm.2⟩
  ⟨hm.1, fun t ht => h.smooth t (hsub ht), fun t ht => h.pos t (hsub ht), h.expanding.trans_le (h.deriv_ge hκ hm),
    fun x hx ht => h.einstein x hx (hsub ht), fun t ht => h.energy t (hsub ht)⟩

/-- A `PastCurve` stays at times `≤ γ 0 3`. -/
theorem PastCurve.le_start {q : ℝ} (hc : PastCurve k a tb t₀ q γ S) {s : ℝ} (hs : s ∈ Ico 0 S) :
    γ s 3 ≤ γ 0 3 := by
  have hd : ∀ s ∈ Ico 0 S, DifferentiableAt ℝ (fun u => γ u 3) s :=
    fun s hs => (differentiableAt_pi.1 (hc.diff s hs)) 3
  exact antitoneOn_of_deriv_nonpos (f := fun s => γ s 3) (convex_Ico 0 S)
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hd s (interior_subset hs)).differentiableWithinAt)
    (fun s hs => (hc.past s (interior_subset hs)).le) (left_mem_Ico.2 hc.pos) hs hs.1

theorem pastNullBoundSharp : PastNullBoundSharp := by
  intro κ k a ρ p tb t₀ hκ h γ S hc hg τ E
  have hE : 0 < E := nullEnergy_pos h hc
  have hm : τ ∈ Ioc tb t₀ := hc.mem 0 (left_mem_Ico.2 hc.pos)
  have hu := h.restrict hκ hm
  have hv : 0 < deriv a τ := hu.expanding
  constructor
  · let B := a τ - deriv a τ * (τ - tb)
    have hB : 0 ≤ B := by
      have ha := (le_div_iff₀ hv).mp (finiteAge κ k a ρ p tb τ hκ hu)
      dsimp only [B]; linarith only [ha]
    let F : ℝ → ℝ := fun s => B * (γ s 3 - tb) + deriv a τ / 2 * ((γ s 3 - tb) * (γ s 3 - tb))
    have hdF : ∀ s ∈ Ico 0 S, HasDerivAt F
        ((B + deriv a τ * (γ s 3 - tb)) * deriv (fun u => γ u 3) s) s := fun s hs => by
      have hd := (((differentiableAt_pi.1 (hc.diff s hs)) 3).hasDerivAt).sub_const tb
      exact ((hd.const_mul B).fun_add ((hd.fun_mul hd).const_mul (deriv a τ / 2))).congr_deriv (by ring)
    have key := length_le_of_drop (F := F) hc.pos hE (fun s hs => ?_)
      (fun s hs => (hdF s hs).differentiableAt) (fun s hs => ?_)
    · refine key.trans_eq (congrArg (· / E) ?_)
      dsimp only [F, B, τ]; ring
    · have hd := sub_pos.mpr (hc.mem s hs).1
      exact add_pos_of_nonneg_of_pos (mul_nonneg hB hd.le) (mul_pos (half_pos hv) (mul_pos hd hd))
    · have ht : a (γ s 3) ≤ B + deriv a τ * (γ s 3 - tb) := by
        dsimp only [B]; linarith only [hu.tangent hκ ⟨(hc.mem s hs).1, hc.le_start hs⟩]
      rw [(hdF s hs).deriv]
      exact (mul_le_mul_of_nonpos_right ht (hc.past s hs).le).trans_eq (nullEnergy_eq h hc hg hs)
  · rw [← div_div (a τ ^ 2) (2 * deriv a τ) E]
    refine div_le_div_of_nonneg_right ?_ hE.le
    rw [le_div_iff₀ (mul_pos two_pos hv)]
    linarith only [sq_nonneg (a τ - deriv a τ * (τ - tb))]

theorem pastNullBoundDeceleration : PastNullBoundDeceleration := by
  intro κ k a ρ p tb t₀ hκ h γ S hc hg q hq0 hq τ E
  let F : ℝ → ℝ := fun s => (a (γ s 3) * a (γ s 3)) / deriv a (γ s 3)
  let R : ℝ → ℝ := fun t =>
    ((deriv a t * a t + a t * deriv a t) * deriv a t -
      (a t * a t) * deriv (deriv a) t) / (deriv a t) ^ 2
  have hv : ∀ s ∈ Ico 0 S, 0 < deriv a (γ s 3) :=
    fun s hs => h.expanding.trans_le (h.deriv_ge hκ (hc.mem s hs))
  have hp : ∀ s ∈ Ico 0 S, 0 < F s := by
    intro s hs
    have ha := h.pos _ (hc.mem s hs)
    exact div_pos (mul_pos ha ha) (hv s hs)
  have hd : ∀ s ∈ Ico 0 S, HasDerivAt F (R (γ s 3) * deriv (fun u => γ u 3) s) s := by
    intro s hs
    have ht : DifferentiableAt ℝ (fun u => γ u 3) s := (differentiableAt_pi.1 (hc.diff s hs)) 3
    have hsmooth := h.smooth _ (hc.mem s hs)
    have ha := (hsmooth.differentiableAt (by norm_num)).hasDerivAt
    have hv' := (diff_deriv hsmooth).hasDerivAt
    exact ((ha.fun_mul ha).fun_div hv' (hv s hs).ne').comp s ht.hasDerivAt
  have hle : ∀ s ∈ Ico 0 S, deriv F s ≤ -((2 + q) * nullEnergy a γ) := by
    intro s hs
    have hr : (2 + q) * a (γ s 3) ≤ R (γ s 3) := by
      dsimp only [R]
      rw [le_div_iff₀ (pow_pos (hv s hs) 2)]
      linarith only [mul_le_mul_of_nonneg_left (hq s hs) (h.pos _ (hc.mem s hs)).le]
    rw [(hd s hs).deriv]
    refine (mul_le_mul_of_nonpos_right hr (hc.past s hs).le).trans_eq ?_
    rw [mul_assoc, nullEnergy_eq h hc hg hs, mul_neg]
  have hC := mul_pos (show 0 < 2 + q by linarith only [hq0]) (nullEnergy_pos h hc)
  have key := length_le_of_drop hc.pos hC hp (fun s hs => (hd s hs).differentiableAt) hle
  refine key.trans_eq ?_
  dsimp only [F, τ, E, nullEnergy]
  rw [div_div, sq]
  congr 1; ring

/-- The time coordinate of the curve of `CoastingSharp` and its logarithm. -/
private theorem hasDerivAt_coasting {t₀ e s : ℝ} (ht : 0 < t₀) (hw : 0 < t₀ ^ 2 - 2 * e * s) :
    HasDerivAt (fun s => Real.sqrt (t₀ ^ 2 - 2 * e * s)) (-e / Real.sqrt (t₀ ^ 2 - 2 * e * s)) s ∧
    HasDerivAt (fun s => 1 + Real.log (t₀ / Real.sqrt (t₀ ^ 2 - 2 * e * s))) (e / (t₀ ^ 2 - 2 * e * s)) s := by
  have h1 : HasDerivAt (fun s => t₀ ^ 2 - 2 * e * s) (-(2 * e)) s := by
    simpa using ((hasDerivAt_id s).const_mul (2 * e)).const_sub (t₀ ^ 2)
  have hr := Real.sqrt_pos.2 hw
  have hsq := Real.sq_sqrt hw.le
  have h2 : HasDerivAt (fun s => Real.sqrt (t₀ ^ 2 - 2 * e * s)) (-e / Real.sqrt (t₀ ^ 2 - 2 * e * s)) s :=
    (h1.sqrt hw.ne').congr_deriv (by field_simp)
  refine ⟨h2, ?_⟩
  have h3 := (((hasDerivAt_const s t₀).fun_div h2 hr.ne').log (div_pos ht hr).ne').const_add 1
  refine h3.congr_deriv ?_
  generalize Real.sqrt (t₀ ^ 2 - 2 * e * s) = R at hr hsq
  rw [← hsq]
  field_simp
  ring

theorem coastingSharp : CoastingSharp := by
  intro κ t₀ e hκ ht he ρ S γ
  have hdid : deriv (id : ℝ → ℝ) = fun _ => 1 := by funext s; simp
  have hS : 0 < S := by positivity
  have hw : ∀ s, s < S → 0 < t₀ ^ 2 - 2 * e * s := fun s hs => by
    have := (lt_div_iff₀ (by positivity : (0:ℝ) < 2 * e)).1 hs
    linarith
  have hsm : ∀ s, s < S → ContDiffAt ℝ 2 γ s := fun s hs => by
    have h0 := hw s hs
    have hr := Real.sqrt_pos.2 h0
    have c1 : ContDiffAt ℝ 2 (fun s => t₀ ^ 2 - 2 * e * s) s := by fun_prop
    have c2 := c1.sqrt h0.ne'
    refine contDiffAt_pi.2 fun i => ?_
    fin_cases i
    · exact contDiffAt_const.add ((contDiffAt_const.div c2 hr.ne').log (div_pos ht hr).ne')
    · exact contDiffAt_const
    · exact contDiffAt_const
    · exact c2
  have e3 : ∀ s, s < S → deriv (fun u => γ u 3) s = -e / Real.sqrt (t₀ ^ 2 - 2 * e * s) :=
    fun s hs => (hasDerivAt_coasting ht (hw s hs)).1.deriv
  have e0 : ∀ s, s < S → deriv (fun u => γ u 0) s = e / (t₀ ^ 2 - 2 * e * s) :=
    fun s hs => (hasDerivAt_coasting ht (hw s hs)).2.deriv
  have e1 : ∀ s, deriv (fun u => γ u 1) s = 0 := fun s => deriv_const s (Real.pi / 2)
  have e2 : ∀ s, deriv (fun u => γ u 2) s = 0 := fun s => deriv_const s (0 : ℝ)
  have hle : ∀ s ∈ Ico 0 S, Real.sqrt (t₀ ^ 2 - 2 * e * s) ≤ t₀ := fun s hs => by
    rw [Real.sqrt_le_left ht.le]
    have := mul_nonneg (by positivity : (0:ℝ) ≤ 2 * e) hs.1
    linarith
  have hr0 : ∀ s ∈ Ico 0 S, 0 < γ s 0 := fun s hs => by
    have hr := Real.sqrt_pos.2 (hw s hs.2)
    have : 0 ≤ Real.log (t₀ / Real.sqrt (t₀ ^ 2 - 2 * e * s)) :=
      Real.log_nonneg ((one_le_div hr).2 (hle s hs))
    show 0 < 1 + Real.log (t₀ / Real.sqrt (t₀ ^ 2 - 2 * e * s))
    linarith
  have hch : ∀ s ∈ Ico 0 S, rwLorentzianChart 0 id (γ s) := fun s hs =>
    ⟨(Real.sqrt_pos.2 (hw s hs.2)).ne', (hr0 s hs).ne', by simp, by
      show Real.sin (Real.pi / 2) ≠ 0
      simp⟩
  have hg0 : γ 0 3 = t₀ := by
    show Real.sqrt (t₀ ^ 2 - 2 * e * 0) = t₀
    rw [mul_zero, sub_zero, Real.sqrt_sq ht.le]
  have hU : ExpandingUniverse κ 0 id ρ (fun t => -(ρ t / 3)) 0 t₀ := by
    refine ⟨ht, fun t _ => contDiffAt_id, fun t h => h.1, by simp, fun x hx hm => ?_, fun t _ => by ring_nf; rfl⟩
    have hx3 := hm.1.ne'
    refine einstein_of contDiffAt_id hx ?_ ?_
    · unfold RWEq1; simp only [hdid, ρ, id]; field_simp; ring
    · unfold RWEq2; simp only [hdid, ρ, id, deriv_const]; field_simp; ring
  refine ⟨hU, ⟨hS, fun s hs => (hsm s hs.2).differentiableAt (by norm_num), hch,
    fun s hs => ⟨Real.sqrt_pos.2 (hw s hs.2), hle s hs⟩, fun s hs => ?_, fun s hs => ?_⟩, fun s hs => ?_, hg0, ?_, ?_, ?_⟩
  · have h0 := hw s hs.2
    have hr := Real.sqrt_pos.2 h0
    have hsq := Real.sq_sqrt h0.le
    rw [speedSq_gRW, e0 s hs.2, e1, e2, e3 s hs.2]
    show _ - (Real.sqrt (t₀ ^ 2 - 2 * e * s)) ^ 2 * _ = _
    generalize Real.sqrt (t₀ ^ 2 - 2 * e * s) = R at hr hsq
    rw [← hsq]
    field_simp
    ring
  · rw [e3 s hs.2]
    exact div_neg_of_neg_of_pos (neg_lt_zero.2 he) (Real.sqrt_pos.2 (hw s hs.2))
  · have h0 := hw s hs.2
    have hr := Real.sqrt_pos.2 h0
    have hsq := Real.sq_sqrt h0.le
    have hc := hch s hs
    have hev : ∀ᶠ u in nhds s, u < S := eventually_lt_nhds hs.2
    have h1 : HasDerivAt (fun s => t₀ ^ 2 - 2 * e * s) (-(2 * e)) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 * e)).const_sub (t₀ ^ 2)
    have d3 : deriv (deriv fun u => γ u 3) s = -e ^ 2 / Real.sqrt (t₀ ^ 2 - 2 * e * s) ^ 3 := by
      rw [Filter.EventuallyEq.deriv_eq (hev.mono e3)]
      refine (((hasDerivAt_const s (-e)).fun_div (hasDerivAt_coasting ht h0).1 hr.ne').congr_deriv ?_).deriv
      field_simp
      ring
    have d0 : deriv (deriv fun u => γ u 0) s = 2 * e ^ 2 / (t₀ ^ 2 - 2 * e * s) ^ 2 := by
      rw [Filter.EventuallyEq.deriv_eq (hev.mono e0)]
      refine (((hasDerivAt_const s e).fun_div h1 h0.ne').congr_deriv ?_).deriv
      field_simp
      ring
    have d1 : deriv (deriv fun u => γ u 1) s = 0 := by rw [show (deriv fun u => γ u 1) = fun _ => 0 from funext e1]; simp
    have d2 : deriv (deriv fun u => γ u 2) s = 0 := by rw [show (deriv fun u => γ u 2) = fun _ => 0 from funext e2]; simp
    have g3 : γ s 3 = Real.sqrt (t₀ ^ 2 - 2 * e * s) := rfl
    refine ⟨hsm s hs.2, fun σ => ?_⟩
    simp only [christoffel2_gRW_eq' 0 id (γ s) differentiableAt_id hc.1 (rwChart_of hc), Fin.sum_univ_four, e1, e2,
      e0 s hs.2, e3 s hs.2, mul_zero, zero_mul, add_zero]
    fin_cases σ
    · simp [rwChr, d0, hdid, g3]
      generalize Real.sqrt (t₀ ^ 2 - 2 * e * s) = R at hr hsq
      rw [← hsq]; field_simp; ring
    · simp [rwChr, d1]
    · simp [rwChr, d2]
    · simp [rwChr, d3, hdid, g3]
      generalize Real.sqrt (t₀ ^ 2 - 2 * e * s) = R at hr hsq
      rw [← hsq]; field_simp; ring
  · rw [e3 0 hS, mul_zero, sub_zero, Real.sqrt_sq ht.le, id]; field_simp
  · simp only [hdid, S, id]; field_simp; ring
  · simp only [hdid, S, id]; field_simp

end EinsteinFormal.FLRWSingularity
