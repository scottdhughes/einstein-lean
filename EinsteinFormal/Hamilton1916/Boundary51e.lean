import EinsteinFormal.Hamilton1916.Proofs51d

/-!
# The boundary lemma for the variational principle with second derivatives (1916 *Hamilton*), leg 51e

`region_pd_zero`: for a bounded open set `Ω` with any boundary and a function `V` that is C¹ near its closure and zero on the
boundary, `∫_Ω ∂V/∂x_c dτ = 0`. `V` is replaced by `cut((n+1) V)/(n+1)`, which vanishes near the boundary, and `n → ∞`; at the
zeros of `V` the limit needs `pd_ae_zero`: `∂V/∂x_c = 0` at almost all of them. `flux_eq`: two vector fields, C¹ near the closure, that
agree on the boundary have the same integral of the divergence over `Ω`, the use of (2) that gives (3).
-/

set_option autoImplicit false

namespace Einstein1916.Hamilton

open Matrix Finset MeasureTheory Filter Topology Set
open Einstein1915.Nov4 (Pt pd pd2 pd_mul pd_eq_of_eventuallyEq)

/-! ## A C¹ function that vanishes on the boundary of a bounded open set -/

section Boundary

/-- `t` cut off near 0: zero for `|t| ≤ 1`, `t` for `t² ≥ 2`. -/
noncomputable def cut (t : ℝ) : ℝ := t * Real.smoothTransition (t ^ 2 - 1)

lemma cut_contDiff : ContDiff ℝ 1 cut :=
  contDiff_id.mul (Real.smoothTransition.contDiff.comp ((contDiff_id.pow 2).sub contDiff_const))

lemma cut_zero {t : ℝ} (ht : |t| ≤ 1) : cut t = 0 := by
  have h : t ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
  rw [cut, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

lemma cut_id {t : ℝ} (ht : 2 ≤ t ^ 2) : cut t = t := by
  rw [cut, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

lemma cut_sub_le (t : ℝ) : |cut t - t| ≤ 2 := by
  by_cases ht : 2 ≤ t ^ 2
  · rw [cut_id ht]; simp
  · have h1 : |t| ≤ 2 := abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have h2 : cut t - t = -(t * (1 - Real.smoothTransition (t ^ 2 - 1))) := by rw [cut]; ring
    rw [h2, abs_neg, abs_mul]
    have h3 := Real.smoothTransition.nonneg (t ^ 2 - 1)
    have h4 := Real.smoothTransition.le_one (t ^ 2 - 1)
    have h5 : |1 - Real.smoothTransition (t ^ 2 - 1)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    calc _ ≤ 2 * 1 := mul_le_mul h1 h5 (abs_nonneg _) (by norm_num)
      _ = 2 := by norm_num

lemma deriv_cut_one {t : ℝ} (ht : 2 < t ^ 2) : deriv cut t = 1 := by
  have h : cut =ᶠ[𝓝 t] fun s => s := by
    filter_upwards [continuousAt_const.eventually_lt (continuous_pow 2).continuousAt ht] with s hs
    exact cut_id (le_of_lt hs)
  rw [h.deriv_eq]; exact deriv_id t

lemma deriv_cut_zero : deriv cut 0 = 0 := by
  have h : cut =ᶠ[𝓝 0] fun _ => (0 : ℝ) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    exact cut_zero hs.le
  rw [h.deriv_eq]; exact deriv_const 0 _

lemma deriv_cut_bdd : ∃ C, ∀ t, |deriv cut t| ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-2 : ℝ)) (b := 2)).exists_bound_of_continuousOn
    (cut_contDiff.continuous_deriv le_rfl).continuousOn
  refine ⟨max C 1, fun t => ?_⟩
  by_cases ht : t ∈ Icc (-2 : ℝ) 2
  · exact (hC t ht).trans (le_max_left _ _)
  · have h : 2 < t ^ 2 := by
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
      rcases ht with h | h <;> nlinarith
    rw [deriv_cut_one h, abs_one]; exact le_max_right _ _

/-- `cut` at the scale `1/(n+1)`. -/
noncomputable def cutn (n : ℕ) (t : ℝ) : ℝ := cut ((n + 1 : ℝ) * t) / (n + 1)

lemma npos (n : ℕ) : (0 : ℝ) < n + 1 := by positivity

lemma cutn_contDiff (n : ℕ) : ContDiff ℝ 1 (cutn n) :=
  (cut_contDiff.comp (contDiff_const.mul contDiff_id)).div_const _

lemma cutn_zero {n : ℕ} {t : ℝ} (ht : |t| ≤ 1 / (n + 1)) : cutn n t = 0 := by
  rw [cutn, cut_zero, zero_div]
  rw [abs_mul, abs_of_pos (npos n)]
  calc _ ≤ (n + 1 : ℝ) * (1 / (n + 1)) := mul_le_mul_of_nonneg_left ht (npos n).le
    _ = 1 := by field_simp

lemma cutn_sub_le (n : ℕ) (t : ℝ) : |cutn n t - t| ≤ 2 / (n + 1) := by
  have h : cutn n t - t = (cut ((n + 1 : ℝ) * t) - (n + 1) * t) / (n + 1) := by
    rw [cutn]; field_simp
  rw [h, abs_div, abs_of_pos (npos n)]
  exact div_le_div_of_nonneg_right (cut_sub_le _) (npos n).le

lemma pd_cutn {V : Pt → ℝ} {x : Pt} (hV : DifferentiableAt ℝ V x) (n : ℕ) (c : Fin 4) :
    pd (fun z => cutn n (V z)) c x = deriv cut ((n + 1) * V x) * pd V c x := by
  have h1 : HasDerivAt (cutn n) (deriv cut ((n + 1) * V x)) (V x) := by
    have h := ((cut_contDiff.differentiable one_ne_zero ((n + 1 : ℝ) * V x)).hasDerivAt.comp (V x)
      ((hasDerivAt_id' (V x)).const_mul (n + 1 : ℝ))).div_const (n + 1 : ℝ)
    have he : deriv cut ((n + 1) * V x) * ((n + 1 : ℝ) * 1) / (n + 1) = deriv cut ((n + 1) * V x) := by
      field_simp [(npos n).ne']
    rw [he] at h
    exact h
  have h2 := h1.comp_hasFDerivAt x hV.hasFDerivAt
  have h3 : fderiv ℝ (fun z => cutn n (V z)) x = deriv cut ((n + 1) * V x) • fderiv ℝ V x := h2.fderiv
  rw [pd, h3]; simp [pd]

lemma deriv_cut_tendsto (t : ℝ) :
    Tendsto (fun n : ℕ => deriv cut ((n + 1) * t)) atTop (𝓝 (if t = 0 then 0 else 1)) := by
  by_cases ht : t = 0
  · simp only [ht, mul_zero, deriv_cut_zero, ite_true]; exact tendsto_const_nhds
  · rw [ite_eq_right ht]
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / t ^ 2)
    filter_upwards [eventually_ge_atTop N] with n hn
    refine (deriv_cut_one ?_).symm
    have h2 : 0 < t ^ 2 := by positivity
    have hNn : (N : ℝ) ≤ n := by exact_mod_cast hn
    have h3 : 2 < (N : ℝ) * t ^ 2 := by rwa [div_lt_iff₀ h2] at hN
    have h4 : (n + 1 : ℝ) ≤ (n + 1) ^ 2 := by nlinarith [npos n]
    calc (2 : ℝ) < N * t ^ 2 := h3
      _ ≤ (n + 1) ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_right (by linarith) h2.le
      _ = _ := by ring

/-- A partial derivative of a C¹ function is zero at almost all zeros of the function. -/
lemma pd_ae_zero {V : Pt → ℝ} (hV : ContDiff ℝ 1 V) (c : Fin 4) :
    ∀ᵐ x, V x = 0 → pd V c x = 0 := by
  have hpc := ja_continuous_pd hV c
  have hZ : MeasurableSet {x | V x = 0} := (isClosed_eq hV.continuous continuous_const).measurableSet
  have hloc : LocallyIntegrable ({x | V x = 0}.indicator (pd V c)) := hpc.locallyIntegrable.indicator hZ
  have h := ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume) hloc ?_
  · filter_upwards [h] with x hx h0
    rwa [indicator_of_mem (show x ∈ {x | V x = 0} from h0)] at hx
  intro φ hφ hφc
  have hφ1 : ContDiff ℝ 1 φ := hφ.of_le (by exact_mod_cast le_top)
  have hdφ := ja_continuous_pd hφ1 c
  have hdφc : HasCompactSupport (pd φ c) := hφc.fderiv_apply ℝ (Pi.single c 1)
  -- partial integration against φ
  have hparts : ∀ W : Pt → ℝ, ContDiff ℝ 1 W → ∫ x, φ x * pd W c x = -∫ x, W x * pd φ c x := by
    intro W hW
    have h0 := ja_integral_pd_eq_zero (hφ1.mul hW) (hφc.mul_right) c
    have h1 : (fun x => pd (fun z => φ z * W z) c x) = fun x => φ x * pd W c x + W x * pd φ c x := funext fun x =>
      pd_mul (hφ1.differentiable one_ne_zero x) (hW.differentiable one_ne_zero x) c
    have h0' : ∫ x, pd (fun z => φ z * W z) c x = 0 := h0
    rw [h1, integral_add (f := fun x => φ x * pd W c x) (g := fun x => W x * pd φ c x) ((hφ1.continuous.mul (ja_continuous_pd hW c)).integrable_of_hasCompactSupport hφc.mul_right)
      ((hW.continuous.mul hdφ).integrable_of_hasCompactSupport hdφc.mul_left)] at h0'
    linarith
  obtain ⟨C, hC⟩ := deriv_cut_bdd
  have hWn : ∀ n, ContDiff ℝ 1 (fun z => cutn n (V z)) := fun n => (cutn_contDiff n).comp hV
  have hL : Tendsto (fun n : ℕ => ∫ x, φ x * pd (fun z => cutn n (V z)) c x) atTop
      (𝓝 (∫ x, φ x * ((if V x = 0 then 0 else 1) * pd V c x))) := by
    refine tendsto_integral_of_dominated_convergence (fun x => C * |φ x * pd V c x|) (fun n =>
      (hφ1.continuous.mul (ja_continuous_pd (hWn n) c)).aestronglyMeasurable) ?_ (fun n => ae_of_all _ fun x => ?_)
      (ae_of_all _ fun x => ?_)
    · exact (((hφ1.continuous.mul hpc).integrable_of_hasCompactSupport hφc.mul_right).abs).const_mul C
    · rw [pd_cutn (hV.differentiable one_ne_zero x), Real.norm_eq_abs,
        show φ x * (deriv cut ((n + 1) * V x) * pd V c x) = deriv cut ((n + 1) * V x) * (φ x * pd V c x) by ring, abs_mul]
      exact mul_le_mul_of_nonneg_right (hC _) (abs_nonneg _)
    · simp only [pd_cutn (hV.differentiable one_ne_zero x)]
      exact ((deriv_cut_tendsto (V x)).mul_const _).const_mul _
  have hR : Tendsto (fun n : ℕ => ∫ x, φ x * pd (fun z => cutn n (V z)) c x) atTop (𝓝 (∫ x, φ x * pd V c x)) := by
    simp only [hparts _ (hWn _), hparts _ hV]
    refine Tendsto.neg ?_
    refine tendsto_integral_of_dominated_convergence (fun x => |V x * pd φ c x| + 2 * |pd φ c x|) (fun n =>
      ((hWn n).continuous.mul hdφ).aestronglyMeasurable) ?_ (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => ?_)
    · exact ((hV.continuous.mul hdφ).integrable_of_hasCompactSupport hdφc.mul_left).abs.add
        ((hdφ.integrable_of_hasCompactSupport hdφc).abs.const_mul 2)
    · have h1 : cutn n (V x) * pd φ c x = V x * pd φ c x + (cutn n (V x) - V x) * pd φ c x := by ring
      have h2 : |cutn n (V x) - V x| ≤ 2 := (cutn_sub_le n _).trans (div_le_self (by norm_num) (by
        have : (0 : ℝ) ≤ n := n.cast_nonneg
        linarith))
      rw [Real.norm_eq_abs, h1]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul]; exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    · refine Tendsto.mul_const _ ?_
      rw [tendsto_iff_norm_sub_tendsto_zero]
      refine squeeze_zero (fun _ => norm_nonneg _) (fun n => cutn_sub_le n (V x)) ?_
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul 2
      simpa [div_eq_mul_inv] using this
  have hlim := tendsto_nhds_unique hL hR
  have hi1 : Integrable (fun x => φ x * pd V c x) :=
    (hφ1.continuous.mul hpc).integrable_of_hasCompactSupport hφc.mul_right
  have hsplit : (fun x => φ x • {x | V x = 0}.indicator (pd V c) x) =
      fun x => φ x * pd V c x - φ x * ((if V x = 0 then 0 else 1) * pd V c x) := funext fun x => by
    by_cases h0 : V x = 0 <;> simp [indicator, h0]
  have hi2 : Integrable (fun x => φ x * ((if V x = 0 then 0 else 1) * pd V c x)) := by
    have h := hi1.indicator hZ.compl
    refine h.congr (ae_of_all _ fun x => ?_)
    by_cases h0 : V x = 0 <;> simp [indicator, h0]
  rw [hsplit, integral_sub hi1 hi2, hlim, sub_self]

/-- The integral of `∂V/∂x_c` over a bounded open set, for `V` C¹ on `ℝ⁴` and zero on the boundary. -/
lemma region_pd_zero' {V : Pt → ℝ} (hV : ContDiff ℝ 1 V) {Ω : Set Pt} (hΩ : IsOpen Ω)
    (hb : Bornology.IsBounded Ω) (h0 : ∀ x ∈ frontier Ω, V x = 0) (c : Fin 4) : ∫ x in Ω, pd V c x = 0 := by
  have hpc := ja_continuous_pd hV c
  have hKc : IsCompact (closure Ω) := hb.isCompact_closure
  obtain ⟨C, hC⟩ := deriv_cut_bdd
  let P : ℕ → Pt → ℝ := fun n => Ω.indicator fun z => cutn n (V z)
  have hoff : ∀ n, ∀ x ∉ Ω, P n =ᶠ[𝓝 x] fun _ => 0 := by
    intro n x hx
    by_cases hxc : x ∈ closure Ω
    · have hf : x ∈ frontier Ω := by rw [hΩ.frontier_eq]; exact ⟨hxc, hx⟩
      have hnear : ∀ᶠ z in 𝓝 x, |V z| < 1 / (n + 1) := by
        have hc : ContinuousAt (fun z => |V z|) x := hV.continuous.abs.continuousAt
        refine hc.eventually_lt continuousAt_const ?_
        simp only [h0 x hf, abs_zero]; exact one_div_pos.mpr (npos n)
      filter_upwards [hnear] with z hz
      by_cases hzΩ : z ∈ Ω
      · simp only [P, indicator_of_mem hzΩ]; exact cutn_zero hz.le
      · simp only [P, indicator_of_notMem hzΩ]
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hxc] with z hz
      exact indicator_of_notMem (fun h => hz (subset_closure h)) _
  have hon : ∀ n, ∀ x ∈ Ω, P n =ᶠ[𝓝 x] fun z => cutn n (V z) := fun n x hx => by
    filter_upwards [hΩ.mem_nhds hx] with z hz
    exact indicator_of_mem hz _
  have hP : ∀ n, ContDiff ℝ 1 (P n) := fun n => contDiff_iff_contDiffAt.mpr fun x => by
    by_cases hx : x ∈ Ω
    · exact (((cutn_contDiff n).comp hV).contDiffAt).congr_of_eventuallyEq (hon n x hx)
    · exact contDiffAt_const.congr_of_eventuallyEq (hoff n x hx)
  have hPc : ∀ n, HasCompactSupport (P n) := fun n =>
    HasCompactSupport.intro hKc fun x hx => indicator_of_notMem (fun h => hx (subset_closure h)) _
  have hpd : ∀ n x, pd (P n) c x = Ω.indicator (fun z => deriv cut ((n + 1) * V z) * pd V c z) x := by
    intro n x
    by_cases hx : x ∈ Ω
    · rw [indicator_of_mem hx, pd_eq_of_eventuallyEq (hon n x hx) c, pd_cutn (hV.differentiable one_ne_zero x)]
    · rw [indicator_of_notMem hx, pd_eq_of_eventuallyEq (hoff n x hx) c]; simp [pd]
  have hzero : ∀ n : ℕ, ∫ x in Ω, deriv cut ((n + 1) * V x) * pd V c x = 0 := fun n => by
    rw [← integral_indicator hΩ.measurableSet, ← ja_integral_pd_eq_zero (hP n) (hPc n) c]
    exact integral_congr_ae (ae_of_all _ fun x => (hpd n x).symm)
  have hi : IntegrableOn (pd V c) Ω := ja_integrableOn_pd hV c hb
  have hdc : Continuous (deriv cut) := cut_contDiff.continuous_deriv le_rfl
  have hL : Tendsto (fun n : ℕ => ∫ x in Ω, deriv cut ((n + 1) * V x) * pd V c x) atTop
      (𝓝 (∫ x in Ω, (if V x = 0 then 0 else 1) * pd V c x)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => C * |pd V c x|) (fun n =>
      ((hdc.comp (continuous_const.mul hV.continuous)).mul hpc).aestronglyMeasurable) (hi.abs.const_mul C)
      (fun n => ae_of_all _ fun x => ?_) (ae_of_all _ fun x => (deriv_cut_tendsto (V x)).mul_const _)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_right (hC _) (abs_nonneg _)
  simp only [hzero] at hL
  rw [tendsto_nhds_unique tendsto_const_nhds hL]
  refine integral_congr_ae (ae_restrict_of_ae ?_)
  filter_upwards [pd_ae_zero hV c] with x hx
  by_cases h : V x = 0
  · simp [h, hx h]
  · simp [h]

/-- The same for `V` C¹ on an open set that contains the closure. -/
lemma region_pd_zero {V : Pt → ℝ} {U Ω : Set Pt} (hU : IsOpen U) (hV : ∀ x ∈ U, ContDiffAt ℝ 1 V x)
    (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hΩU : closure Ω ⊆ U) (h0 : ∀ x ∈ frontier Ω, V x = 0) (c : Fin 4) :
    ∫ x in Ω, pd V c x = 0 := by
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hb.isCompact_closure hU hΩU
  obtain ⟨χ, hχ, -, hχ0, hχ1⟩ := exists_contDiff_zero_iff_one_iff_of_isClosed (n := 1) (isOpen_interior (s := L)).isClosed_compl
    (isClosed_closure (s := Ω)) (disjoint_left.mpr fun x hx hx' => hx (hKL hx'))
  have hW : ContDiff ℝ 1 (fun x => χ x * V x) := contDiff_iff_contDiffAt.mpr fun x => by
    by_cases hx : x ∈ L
    · exact hχ.contDiffAt.mul (hV x (hLU hx))
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hL.isClosed.isOpen_compl.mem_nhds hx] with z hz
      rw [(hχ0 z).mp fun h => hz (interior_subset h), zero_mul]
  rw [← region_pd_zero' hW hΩ hb (fun x hx => by rw [h0 x hx, mul_zero]) c]
  refine setIntegral_congr_fun hΩ.measurableSet fun x hx => ?_
  refine pd_eq_of_eventuallyEq ?_ c
  filter_upwards [hΩ.mem_nhds hx] with z hz
  rw [(hχ1 z).mp (subset_closure hz), one_mul]

lemma intOn {W : Type*} [NormedAddCommGroup W] {f : Pt → W} {Ω : Set Pt} (hb : Bornology.IsBounded Ω)
    (hf : ∀ x ∈ closure Ω, ContinuousAt f x) : IntegrableOn f Ω :=
  (ContinuousOn.integrableOn_compact hb.isCompact_closure fun x hx => (hf x hx).continuousWithinAt).mono_set subset_closure

lemma contAt_pd {V : Pt → ℝ} {x : Pt} (hV : ContDiffAt ℝ 1 V x) (c : Fin 4) : ContinuousAt (pd V c) x :=
  (hV.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const

/-- Two vector fields, C¹ near the closure of a bounded open set, that agree on its boundary have the same integral of the
divergence over it. -/
lemma flux_eq {V V' : Fin 4 → Pt → ℝ} {U Ω : Set Pt} (hU : IsOpen U) (hV : ∀ c, ∀ x ∈ U, ContDiffAt ℝ 1 (V c) x)
    (hV' : ∀ c, ∀ x ∈ U, ContDiffAt ℝ 1 (V' c) x) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω) (hΩU : closure Ω ⊆ U)
    (h0 : ∀ c, ∀ x ∈ frontier Ω, V c x = V' c x) :
    ∫ x in Ω, ∑ c, pd (V c) c x = ∫ x in Ω, ∑ c, pd (V' c) c x := by
  have hi : ∀ c, IntegrableOn (pd (V c) c) Ω := fun c => intOn hb fun x hx => contAt_pd (hV c x (hΩU hx)) c
  have hi' : ∀ c, IntegrableOn (pd (V' c) c) Ω := fun c => intOn hb fun x hx => contAt_pd (hV' c x (hΩU hx)) c
  rw [integral_finsetSum _ fun c _ => hi c, integral_finsetSum _ fun c _ => hi' c]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h := region_pd_zero hU (V := fun x => V c x - V' c x) (fun x hx => (hV c x hx).sub (hV' c x hx)) hΩ hb hΩU
    (fun x hx => by rw [h0 c x hx, sub_self]) c
  have h2 : ∫ x in Ω, pd (fun x => V c x - V' c x) c x = ∫ x in Ω, (pd (V c) c x - pd (V' c) c x) :=
    setIntegral_congr_fun hΩ.measurableSet fun x hx =>
      Einstein1915.Nov4.pd_sub ((hV c x (hΩU (subset_closure hx))).differentiableAt one_ne_zero)
        ((hV' c x (hΩU (subset_closure hx))).differentiableAt one_ne_zero) c
  rw [h2, integral_sub (hi c) (hi' c)] at h
  linarith

end Boundary

end Einstein1916.Hamilton
