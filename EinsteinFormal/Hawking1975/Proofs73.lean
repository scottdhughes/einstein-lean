import EinsteinFormal.Hawking1975.Statements73
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Proofs for Hawking (1975): Particle Creation by Black Holes (Bogoliubov occupation algebra), leg 73

Proves all three statements of `EinsteinFormal.Hawking1975.Statements73`:
* `eqHorizonPeelingAndRedshift`
* `eqBogoliubovThermalRatio`
* `eqHawkingPlanckSpectrumAndEvaporation`
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Einstein1975.HawkingRadiation

open Filter Topology
open Einstein1974.Hawking (bhRPlus bhRMinus bhSurfaceGravity bhArea bhHawkingTemp)
open Einstein1916.Schwarzschild (kruskalMapI kruskalImplicit)

/-! ## 1. Horizon surface gravity, Kruskal null coordinates, and exponential peeling -/

private lemma bhRPlus_schw {M : ℝ} (hM : 0 < M) : bhRPlus M 0 0 = 2 * M := by
  unfold bhRPlus
  have hsq : M ^ 2 - 0 ^ 2 - 0 ^ 2 = M ^ 2 := by ring
  rw [hsq, Real.sqrt_sq hM.le]
  ring

private lemma bhRMinus_schw {M : ℝ} (hM : 0 < M) : bhRMinus M 0 0 = 0 := by
  unfold bhRMinus
  have hsq : M ^ 2 - 0 ^ 2 - 0 ^ 2 = M ^ 2 := by ring
  rw [hsq, Real.sqrt_sq hM.le]
  ring

private lemma bhSurfaceGravity_schw {M : ℝ} (hM : 0 < M) :
    bhSurfaceGravity M 0 0 = 1 / (4 * M) := by
  unfold bhSurfaceGravity
  rw [bhRPlus_schw hM, bhRMinus_schw hM]
  field_simp [hM.ne']
  ring

private lemma sinh_sub_cosh (y : ℝ) : Real.sinh y - Real.cosh y = -Real.exp (-y) := by
  rw [Real.sinh_eq, Real.cosh_eq]; ring

private lemma sinh_add_cosh (y : ℝ) : Real.sinh y + Real.cosh y = Real.exp y := by
  rw [Real.sinh_eq, Real.cosh_eq]; ring

private lemma sqrt_eq_exp_half_log {y : ℝ} (hy : 0 < y) :
    Real.sqrt y = Real.exp (Real.log y / 2) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hy]
  congr 1; ring

theorem eqHorizonPeelingAndRedshift : EqHorizonPeelingAndRedshift := by
  refine ⟨?_, ?_, ?_⟩
  · intro M hM
    exact bhSurfaceGravity_schw hM
  · intro α x hα hr
    have hsub : 0 < x 0 / α - 1 := by
      have : 1 < x 0 / α := (one_lt_div hα).mpr hr
      linarith
    have hU : kruskalMapI α x 3 - kruskalMapI α x 0 = kruskalNullU α (x 0) (x 3) := by
      simp only [kruskalMapI, kruskalNullU, Matrix.cons_val_three, Matrix.cons_val_zero]
      have hsc := sinh_sub_cosh (x 3 / (2 * α))
      have hneg : -(x 3 / (2 * α)) = -x 3 / (2 * α) := by ring
      rw [hneg] at hsc
      calc Real.sqrt (x 0 / α - 1) * Real.exp (x 0 / (2 * α)) * Real.sinh (x 3 / (2 * α))
            - Real.sqrt (x 0 / α - 1) * Real.exp (x 0 / (2 * α)) * Real.cosh (x 3 / (2 * α))
          = Real.sqrt (x 0 / α - 1) * Real.exp (x 0 / (2 * α))
              * (Real.sinh (x 3 / (2 * α)) - Real.cosh (x 3 / (2 * α))) := by ring
        _ = Real.sqrt (x 0 / α - 1) * Real.exp (x 0 / (2 * α)) * (-Real.exp (-x 3 / (2 * α))) := by
              rw [hsc]
        _ = -(Real.sqrt (x 0 / α - 1) * Real.exp (x 0 / (2 * α)) * Real.exp (-x 3 / (2 * α))) := by
              ring
    have hV : kruskalMapI α x 3 + kruskalMapI α x 0 = kruskalNullV α (x 0) (x 3) := by
      simp only [kruskalMapI, kruskalNullV, Matrix.cons_val_three, Matrix.cons_val_zero]
      have hsc := sinh_add_cosh (x 3 / (2 * α))
      calc Real.sqrt (x 0 / α - 1) * Real.exp (x 0 / (2 * α)) * Real.sinh (x 3 / (2 * α))
            + Real.sqrt (x 0 / α - 1) * Real.exp (x 0 / (2 * α)) * Real.cosh (x 3 / (2 * α))
          = Real.sqrt (x 0 / α - 1) * Real.exp (x 0 / (2 * α))
              * (Real.sinh (x 3 / (2 * α)) + Real.cosh (x 3 / (2 * α))) := by ring
        _ = Real.sqrt (x 0 / α - 1) * Real.exp (x 0 / (2 * α)) * Real.exp (x 3 / (2 * α)) := by
              rw [hsc]
    have hUV : kruskalNullU α (x 0) (x 3) * kruskalNullV α (x 0) (x 3) = -kruskalImplicit α (x 0) := by
      unfold kruskalNullU kruskalNullV kruskalImplicit
      have hsq : Real.sqrt (x 0 / α - 1) * Real.sqrt (x 0 / α - 1) = x 0 / α - 1 :=
        Real.mul_self_sqrt hsub.le
      have hexp1 : Real.exp (x 0 / (2 * α)) * Real.exp (x 0 / (2 * α)) = Real.exp (x 0 / α) := by
        rw [← Real.exp_add]; congr 1; ring
      have hexp2 : Real.exp (-x 3 / (2 * α)) * Real.exp (x 3 / (2 * α)) = 1 := by
        rw [← Real.exp_add]
        have : -x 3 / (2 * α) + x 3 / (2 * α) = 0 := by ring
        rw [this, Real.exp_zero]
      calc -(Real.sqrt (x 0 / α - 1) * Real.exp (x 0 / (2 * α)) * Real.exp (-x 3 / (2 * α))) *
            (Real.sqrt (x 0 / α - 1) * Real.exp (x 0 / (2 * α)) * Real.exp (x 3 / (2 * α)))
          = -((Real.sqrt (x 0 / α - 1) * Real.sqrt (x 0 / α - 1)) *
              (Real.exp (x 0 / (2 * α)) * Real.exp (x 0 / (2 * α))) *
              (Real.exp (-x 3 / (2 * α)) * Real.exp (x 3 / (2 * α)))) := by ring
        _ = -((x 0 / α - 1) * Real.exp (x 0 / α) * 1) := by rw [hsq, hexp1, hexp2]
        _ = -((x 0 / α - 1) * Real.exp (x 0 / α)) := by ring
    have hUexp : kruskalNullU α (x 0) (x 3) = -Real.exp (-(x 3 - tortoiseRadius α (x 0)) / (2 * α)) := by
      unfold kruskalNullU tortoiseRadius
      rw [sqrt_eq_exp_half_log hsub, ← Real.exp_add, ← Real.exp_add]
      congr 2
      field_simp [hα.ne']
      ring
    have hVexp : kruskalNullV α (x 0) (x 3) = Real.exp ((x 3 + tortoiseRadius α (x 0)) / (2 * α)) := by
      unfold kruskalNullV tortoiseRadius
      rw [sqrt_eq_exp_half_log hsub, ← Real.exp_add, ← Real.exp_add]
      congr 1
      field_simp [hα.ne']
      ring
    exact ⟨hU, hV, hUV, hUexp, hVexp⟩
  · intro κ v₀ C hκ hC
    have hderiv : ∀ v : ℝ, v < v₀ →
        HasDerivAt (peelingRetarded κ v₀ C) (1 / (κ * (v₀ - v))) v := by
      intro v hv
      have hpos : 0 < v₀ - v := sub_pos.mpr hv
      have hqpos : 0 < (v₀ - v) / C := div_pos hpos hC
      have h1 : HasDerivAt (fun s : ℝ => (v₀ - s) / C) (-1 / C) v := by
        have hs : HasDerivAt (fun s : ℝ => v₀ - s) (-1) v := by
          convert (hasDerivAt_const v v₀).fun_sub (hasDerivAt_id' v) using 1; ring
        exact hs.div_const C
      have hlog : HasDerivAt (fun s : ℝ => Real.log ((v₀ - s) / C))
          ((-1 / C) / ((v₀ - v) / C)) v :=
        h1.log hqpos.ne'
      have hfull : HasDerivAt (peelingRetarded κ v₀ C)
          (0 - (1 / κ) * ((-1 / C) / ((v₀ - v) / C))) v := by
        unfold peelingRetarded
        exact (hasDerivAt_const v v₀).fun_sub (hlog.const_mul (1 / κ))
      convert hfull using 1
      field_simp [hκ.ne', hC.ne', hpos.ne']
      ring
    refine ⟨?_, ?_, hderiv, ?_, ?_⟩
    · intro v hv
      have hpos : 0 < v₀ - v := sub_pos.mpr hv
      have hqpos : 0 < (v₀ - v) / C := div_pos hpos hC
      unfold peelingIngoing peelingRetarded
      have hexp : -κ * (v₀ - 1 / κ * Real.log ((v₀ - v) / C) - v₀) = Real.log ((v₀ - v) / C) := by
        field_simp [hκ.ne']; ring
      rw [hexp, Real.exp_log hqpos]
      field_simp [hC.ne']
      ring
    · intro u
      have hpos : 0 < C * Real.exp (-κ * (u - v₀)) := mul_pos hC (Real.exp_pos _)
      refine ⟨by unfold peelingIngoing; linarith, ?_⟩
      unfold peelingRetarded peelingIngoing
      have hdiv : (v₀ - (v₀ - C * Real.exp (-κ * (u - v₀)))) / C = Real.exp (-κ * (u - v₀)) := by
        field_simp [hC.ne']
        ring
      rw [hdiv, Real.log_exp]
      field_simp [hκ.ne']
      ring
    · intro ω u
      have hlt : peelingIngoing κ v₀ C u < v₀ := by
        have hpos : 0 < C * Real.exp (-κ * (u - v₀)) := mul_pos hC (Real.exp_pos _)
        unfold peelingIngoing; linarith
      rw [(hderiv (peelingIngoing κ v₀ C u) hlt).deriv]
      have hsub : v₀ - peelingIngoing κ v₀ C u = C * Real.exp (-κ * (u - v₀)) := by
        unfold peelingIngoing; ring
      rw [hsub]
      have hexp_inv : (Real.exp (-κ * (u - v₀)))⁻¹ = Real.exp (κ * (u - v₀)) := by
        rw [← Real.exp_neg]; congr 1; ring
      have hexp_ne : Real.exp (-κ * (u - v₀)) ≠ 0 := (Real.exp_pos _).ne'
      calc ω * (1 / (κ * (C * Real.exp (-κ * (u - v₀)))))
          = (ω / (κ * C)) * (Real.exp (-κ * (u - v₀)))⁻¹ := by
              field_simp [hκ.ne', hC.ne', hexp_ne]
        _ = (ω / (κ * C)) * Real.exp (κ * (u - v₀)) := by rw [hexp_inv]
    · have hfn : (fun u => v₀ - peelingIngoing κ v₀ C u) =
          fun u => C * Real.exp (-(κ * (u - v₀))) := by
        funext u; unfold peelingIngoing
        rw [sub_sub_cancel]; congr 2; ring
      rw [hfn]
      have hlin : Tendsto (fun u : ℝ => κ * (u - v₀)) atTop atTop := by
        have h1 : Tendsto (fun u : ℝ => u - v₀) atTop atTop :=
          tendsto_atTop_add_const_right atTop (-v₀) tendsto_id
        exact Tendsto.const_mul_atTop hκ h1
      have hexp0 : Tendsto (fun u : ℝ => Real.exp (-(κ * (u - v₀)))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
      simpa using hexp0.const_mul C

/-! ## 2. Defined continued mode and Bogoliubov occupation algebra -/

private lemma bogoliubov_exp_gt_one {ω κ : ℝ} (hω : 0 < ω) (hκ : 0 < κ) :
    1 < Real.exp (2 * Real.pi * ω / κ) := by
  have harg : 0 < 2 * Real.pi * ω / κ :=
    div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hω) hκ
  exact Real.one_lt_exp_iff.mpr harg

theorem eqBogoliubovThermalRatio : EqBogoliubovThermalRatio := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro ω κ v _hκ _hv
    have hsplit :
        Complex.I * ((ω / κ : ℝ) : ℂ) * ((Real.log v : ℂ) - Complex.I * (Real.pi : ℂ)) =
          ((Real.pi * ω / κ : ℝ) : ℂ) + Complex.I * ((ω / κ : ℝ) : ℂ) * (Real.log v : ℂ) := by
      push_cast
      have hi2 : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination -(ω / κ : ℂ) * (Real.pi : ℂ) * hi2
    have hcont : hawkingModeAnalyticCont ω κ v =
        ((Real.exp (Real.pi * ω / κ) : ℝ) : ℂ) * hawkingModeUpper ω κ v := by
      unfold hawkingModeAnalyticCont hawkingModeUpper
      rw [hsplit, Complex.exp_add, Complex.ofReal_exp]
    have hnorm_up : ‖hawkingModeUpper ω κ v‖ = 1 := by
      unfold hawkingModeUpper
      rw [Complex.norm_exp]
      have hre : (Complex.I * ((ω / κ : ℝ) : ℂ) * (Real.log v : ℂ)).re = 0 := by
        simp [Complex.mul_re, Complex.mul_im]
      rw [hre, Real.exp_zero]
    have hnorm_cont : ‖hawkingModeAnalyticCont ω κ v‖ = Real.exp (Real.pi * ω / κ) := by
      rw [hcont, norm_mul, hnorm_up, mul_one, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hnorm_sq : ‖hawkingModeAnalyticCont ω κ v‖ ^ 2 = Real.exp (2 * Real.pi * ω / κ) := by
      rw [hnorm_cont, sq, ← Real.exp_add]
      congr 1; ring
    exact ⟨hcont, hnorm_up, hnorm_cont, hnorm_sq⟩
  · intro ω κ α β hω hκ hunit hrat
    set E := Real.exp (2 * Real.pi * ω / κ)
    have hE1 : 1 < E := bogoliubov_exp_gt_one hω hκ
    have hEpos : 0 < E := by linarith
    have hEm1 : 0 < E - 1 := sub_pos.mpr hE1
    have hrat' : E * ‖β‖ ^ 2 = ‖α‖ ^ 2 := by
      have h1 : Real.exp (-(2 * Real.pi * ω / κ)) = E⁻¹ := Real.exp_neg _
      rw [h1] at hrat
      calc E * ‖β‖ ^ 2 = E * (E⁻¹ * ‖α‖ ^ 2) := by rw [hrat]
        _ = ‖α‖ ^ 2 := by field_simp [hEpos.ne']
    have hβ : ‖β‖ ^ 2 = bosonOccupation ω κ := by
      unfold bosonOccupation
      change ‖β‖ ^ 2 = (E - 1)⁻¹
      have hlin : (E - 1) * ‖β‖ ^ 2 = 1 := by linarith
      exact eq_inv_of_mul_eq_one_right hlin
    have hα : ‖α‖ ^ 2 = E * bosonOccupation ω κ := by
      rw [← hrat', hβ]
    exact ⟨hβ, hα, inv_pos.mpr hEm1⟩
  · intro ω κ α β hω hκ hcar hrat
    set E := Real.exp (2 * Real.pi * ω / κ)
    have hE1 : 1 < E := bogoliubov_exp_gt_one hω hκ
    have hEpos : 0 < E := by linarith
    have hEp1 : 0 < E + 1 := by linarith
    have hrat' : E * ‖β‖ ^ 2 = ‖α‖ ^ 2 := by
      have h1 : Real.exp (-(2 * Real.pi * ω / κ)) = E⁻¹ := Real.exp_neg _
      rw [h1] at hrat
      calc E * ‖β‖ ^ 2 = E * (E⁻¹ * ‖α‖ ^ 2) := by rw [hrat]
        _ = ‖α‖ ^ 2 := by field_simp [hEpos.ne']
    have hβ : ‖β‖ ^ 2 = fermionOccupation ω κ := by
      unfold fermionOccupation
      change ‖β‖ ^ 2 = (E + 1)⁻¹
      have hlin : (E + 1) * ‖β‖ ^ 2 = 1 := by linarith
      exact eq_inv_of_mul_eq_one_right hlin
    have hpos : 0 < fermionOccupation ω κ := inv_pos.mpr hEp1
    have hhalf : fermionOccupation ω κ < 1 / 2 := by
      unfold fermionOccupation
      rw [one_div]
      exact inv_strictAnti₀ (by norm_num) (by linarith)
    exact ⟨hβ, hpos, hhalf⟩
  · intro ω κ Γ α β hω hκ hΓ0 hΓ1 hunit hrat
    set E := Real.exp (2 * Real.pi * ω / κ)
    have hE1 : 1 < E := bogoliubov_exp_gt_one hω hκ
    have hEpos : 0 < E := by linarith
    have hEm1 : 0 < E - 1 := sub_pos.mpr hE1
    have hrat' : E * ‖β‖ ^ 2 = ‖α‖ ^ 2 := by
      have h1 : Real.exp (-(2 * Real.pi * ω / κ)) = E⁻¹ := Real.exp_neg _
      rw [h1] at hrat
      calc E * ‖β‖ ^ 2 = E * (E⁻¹ * ‖α‖ ^ 2) := by rw [hrat]
        _ = ‖α‖ ^ 2 := by field_simp [hEpos.ne']
    have hβ : ‖β‖ ^ 2 = Γ * bosonOccupation ω κ := by
      unfold bosonOccupation
      change ‖β‖ ^ 2 = Γ * (E - 1)⁻¹
      have hlin : (E - 1) * ‖β‖ ^ 2 = Γ := by linarith
      have : ‖β‖ ^ 2 = Γ / (E - 1) := (eq_div_iff hEm1.ne').mpr (by linarith)
      simpa [div_eq_mul_inv] using this
    have hle : ‖β‖ ^ 2 ≤ bosonOccupation ω κ := by
      rw [hβ]
      have hbpos : 0 < bosonOccupation ω κ := inv_pos.mpr hEm1
      nlinarith
    exact ⟨hβ, hle⟩

/-! ## 3. Planck spectrum, Wien/Rayleigh–Jeans limits, and solution of a supplied `dM/dt = −γ / M²` -/

private lemma bhSurfaceGravity_pos_nonextremal {M a Q : ℝ} (hM : 0 < M)
    (hsub : a ^ 2 + Q ^ 2 < M ^ 2) : 0 < bhSurfaceGravity M a Q := by
  unfold bhSurfaceGravity bhRPlus bhRMinus
  have hdisc : 0 < M ^ 2 - a ^ 2 - Q ^ 2 := by linarith
  have hnum : 0 < (M + Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2)) -
      (M - Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2)) := by
    have hs := Real.sqrt_pos.mpr hdisc
    linarith
  have hden : 0 < 2 * ((M + Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2)) ^ 2 + a ^ 2) := by
    have hr : 0 < M + Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2) := by
      linarith [Real.sqrt_nonneg (M ^ 2 - a ^ 2 - Q ^ 2)]
    positivity
  exact div_pos hnum hden

theorem eqHawkingPlanckSpectrumAndEvaporation : EqHawkingPlanckSpectrumAndEvaporation := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M a Q hbar kB ω hM hsub hhbar hkB _hω
    have hκpos : 0 < bhSurfaceGravity M a Q := bhSurfaceGravity_pos_nonextremal hM hsub
    have harg : 2 * Real.pi * ω / bhSurfaceGravity M a Q =
        (hbar * ω) / (kB * bhHawkingTemp hbar kB M a Q) := by
      unfold bhHawkingTemp
      field_simp [hκpos.ne', hhbar.ne', hkB.ne', Real.pi_ne_zero]
    refine ⟨harg, ?_⟩
    unfold bosonOccupation planckOccupation
    rw [harg]
  · intro hbar kB T hhbar hkB hT
    set c := hbar / (kB * T)
    have hc : 0 < c := div_pos hhbar (mul_pos hkB hT)
    refine ⟨?_, ?_⟩
    · -- Wien high-frequency limit: exp(c ω) / (exp(c ω) - 1) = (1 - exp(-c ω))⁻¹ → 1
      have hlin : Tendsto (fun ω : ℝ => c * ω) atTop atTop :=
        Tendsto.const_mul_atTop hc tendsto_id
      have hexp_neg : Tendsto (fun ω : ℝ => Real.exp (-(c * ω))) atTop (𝓝 0) :=
        Real.tendsto_exp_neg_atTop_nhds_zero.comp hlin
      have hden : Tendsto (fun ω : ℝ => (1 - Real.exp (-(c * ω)))⁻¹) atTop (𝓝 ((1 - 0)⁻¹)) :=
        (tendsto_const_nhds.sub hexp_neg).inv₀ (by norm_num)
      simp only [sub_zero, inv_one] at hden
      refine hden.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with ω hω
      unfold planckOccupation
      have hcw : hbar * ω / (kB * T) = c * ω := by simp only [c]; ring
      rw [hcw]
      have hpos : 0 < c * ω := mul_pos hc hω
      have hexp_gt : 1 < Real.exp (c * ω) := Real.one_lt_exp_iff.mpr hpos
      have hexp_ne : Real.exp (c * ω) ≠ 0 := (Real.exp_pos _).ne'
      have hsub_ne : Real.exp (c * ω) - 1 ≠ 0 := sub_ne_zero.mpr hexp_gt.ne'
      have hinv : Real.exp (-(c * ω)) = (Real.exp (c * ω))⁻¹ := Real.exp_neg _
      rw [hinv]
      field_simp [hexp_ne, hsub_ne]
    · -- Rayleigh–Jeans low-frequency limit: (c ω) / (exp(c ω) - 1) → 1 as ω → 0⁺
      have hslope : Tendsto (fun u : ℝ => (Real.exp u - 1) / u) (𝓝[≠] 0) (𝓝 1) := by
        have hd := (Real.hasDerivAt_exp 0).tendsto_slope_zero
        simpa [Real.exp_zero, slope_def_field, div_eq_inv_mul] using hd
      have hslope_pos : Tendsto (fun u : ℝ => (Real.exp u - 1) / u) (𝓝[>] 0) (𝓝 1) :=
        hslope.mono_left (nhdsWithin_mono 0 fun u hu => ne_of_gt hu)
      have hlin_pos : Tendsto (fun ω : ℝ => c * ω) (𝓝[>] 0) (𝓝[>] 0) := by
        refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
        · have hc0 : ContinuousAt (fun ω : ℝ => c * ω) 0 :=
            (continuous_const.mul continuous_id).continuousAt
          simpa using hc0.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with ω hω
          exact mul_pos hc hω
      have hcomp : Tendsto (fun ω : ℝ => ((Real.exp (c * ω) - 1) / (c * ω))⁻¹) (𝓝[>] 0) (𝓝 (1⁻¹)) :=
        (hslope_pos.comp hlin_pos).inv₀ one_ne_zero
      simp only [inv_one] at hcomp
      refine hcomp.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ω hω
      unfold planckOccupation
      have hcw : hbar * ω / (kB * T) = c * ω := by simp only [c]; ring
      rw [hcw, inv_div]
      ring
  · intro σ hbar kB M _hσ hhbar hkB hM
    unfold schwEvapPower bhArea bhHawkingTemp
    rw [bhRPlus_schw hM, bhSurfaceGravity_schw hM]
    field_simp [hM.ne', hhbar.ne', hkB.ne', Real.pi_ne_zero]
    ring
  · intro M₀ γ hbar kB hM₀ hγ hhbar hkB
    have hlife : 0 < evapLifetime M₀ γ := by
      unfold evapLifetime; positivity
    have hM0 : evapMass M₀ γ 0 = M₀ := by
      unfold evapMass
      have h1 : M₀ ^ 3 - 3 * γ * 0 = M₀ ^ 3 := by ring
      rw [h1, ← Real.rpow_natCast M₀ 3, ← Real.rpow_mul hM₀.le]
      norm_num
    have hinside_pos : ∀ t : ℝ, t < evapLifetime M₀ γ → 0 < M₀ ^ 3 - 3 * γ * t := by
      intro t ht
      unfold evapLifetime at ht
      have hmul : 3 * γ * t < M₀ ^ 3 := by
        have h3γ : 0 < 3 * γ := by positivity
        exact (lt_div_iff₀' h3γ).mp ht
      linarith
    have hode : ∀ t : ℝ, 0 ≤ t → t < evapLifetime M₀ γ →
        0 < evapMass M₀ γ t ∧
        HasDerivAt (evapMass M₀ γ) (-γ / (evapMass M₀ γ t) ^ 2) t := by
      intro t _ht0 ht
      have hpos := hinside_pos t ht
      have hMpos : 0 < evapMass M₀ γ t := Real.rpow_pos_of_pos hpos _
      refine ⟨hMpos, ?_⟩
      have hinner : HasDerivAt (fun s : ℝ => M₀ ^ 3 - 3 * γ * s) (-(3 * γ)) t := by
        have h1 : HasDerivAt (fun s : ℝ => 3 * γ * s) (3 * γ) t := by
          simpa using (hasDerivAt_id' t).const_mul (3 * γ)
        convert (hasDerivAt_const t (M₀ ^ 3)).fun_sub h1 using 1; ring
      have hcomp : HasDerivAt (evapMass M₀ γ)
          ((1 / 3 : ℝ) * (M₀ ^ 3 - 3 * γ * t) ^ ((1 : ℝ) / 3 - 1) * (-(3 * γ))) t := by
        unfold evapMass
        convert hinner.rpow_const (p := (1 : ℝ) / 3) (Or.inl hpos.ne') using 1; ring
      convert hcomp using 1
      have hsq : (evapMass M₀ γ t) ^ 2 = (M₀ ^ 3 - 3 * γ * t) ^ ((2 : ℝ) / 3) := by
        unfold evapMass
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]
        norm_num
      have hneg : (M₀ ^ 3 - 3 * γ * t) ^ ((1 : ℝ) / 3 - 1) =
          ((M₀ ^ 3 - 3 * γ * t) ^ ((2 : ℝ) / 3))⁻¹ := by
        have : (1 : ℝ) / 3 - 1 = -((2 : ℝ) / 3) := by norm_num
        rw [this, Real.rpow_neg hpos.le]
      rw [hsq, hneg]
      have hrne : (M₀ ^ 3 - 3 * γ * t) ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hpos _).ne'
      field_simp [hrne]
    have hdec : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ < t₂ → t₂ < evapLifetime M₀ γ →
        evapMass M₀ γ t₂ < evapMass M₀ γ t₁ := by
      intro t₁ t₂ _ht₁ hlt ht₂
      unfold evapMass
      have hp2 : 0 ≤ M₀ ^ 3 - 3 * γ * t₂ := (hinside_pos t₂ ht₂).le
      have hgt : M₀ ^ 3 - 3 * γ * t₂ < M₀ ^ 3 - 3 * γ * t₁ := by nlinarith
      exact Real.rpow_lt_rpow hp2 hgt (by norm_num)
    have htend0 : Tendsto (evapMass M₀ γ) (𝓝[<] (evapLifetime M₀ γ)) (𝓝 0) := by
      have hcont : Continuous (evapMass M₀ γ) := by
        unfold evapMass
        exact (continuous_const.sub (continuous_const.mul continuous_id)).rpow_const
          (fun _ => Or.inr (by norm_num))
      have hval : evapMass M₀ γ (evapLifetime M₀ γ) = 0 := by
        unfold evapMass evapLifetime
        have hsub : M₀ ^ 3 - 3 * γ * (M₀ ^ 3 / (3 * γ)) = 0 := by
          field_simp [hγ.ne']
          ring
        rw [hsub, Real.zero_rpow (by norm_num)]
      have hca : ContinuousAt (evapMass M₀ γ) (evapLifetime M₀ γ) := hcont.continuousAt
      simpa [hval] using hca.tendsto.mono_left nhdsWithin_le_nhds
    have htendT : Tendsto (fun t => bhHawkingTemp hbar kB (evapMass M₀ γ t) 0 0)
        (𝓝[<] (evapLifetime M₀ γ)) atTop := by
      have hpos_ev : ∀ᶠ t in 𝓝[<] (evapLifetime M₀ γ), 0 < evapMass M₀ γ t := by
        filter_upwards [self_mem_nhdsWithin] with t ht
        exact Real.rpow_pos_of_pos (hinside_pos t ht) _
      have htend0_pos : Tendsto (evapMass M₀ γ) (𝓝[<] (evapLifetime M₀ γ)) (𝓝[>] 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend0 hpos_ev
      have hinv : Tendsto (fun t => (evapMass M₀ γ t)⁻¹) (𝓝[<] (evapLifetime M₀ γ)) atTop :=
        tendsto_inv_nhdsGT_zero.comp htend0_pos
      have hconst : 0 < hbar / (8 * Real.pi * kB) :=
        div_pos hhbar (mul_pos (mul_pos (by norm_num) Real.pi_pos) hkB)
      have hscaled : Tendsto (fun t => (hbar / (8 * Real.pi * kB)) * (evapMass M₀ γ t)⁻¹)
          (𝓝[<] (evapLifetime M₀ γ)) atTop :=
        Tendsto.const_mul_atTop hconst hinv
      refine hscaled.congr' ?_
      filter_upwards [hpos_ev] with t ht
      unfold bhHawkingTemp
      rw [bhSurfaceGravity_schw ht]
      field_simp [ht.ne', hkB.ne', Real.pi_ne_zero]
      ring
    exact ⟨hlife, hM0, hode, hdec, htend0, htendT⟩

end Einstein1975.HawkingRadiation
