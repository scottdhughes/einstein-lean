import EinsteinFormal.OppenheimerSnyder1939.Statements68
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Proofs for Oppenheimer–Snyder (1939) dust collapse through `r = 2 M`, leg 68

Proves all three statements of `EinsteinFormal.OppenheimerSnyder1939.Statements68`:
* `eqOSCycloidInterior`
* `eqOSJunctionMatching`
* `eqOSHorizonFormation`
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Einstein1939.OppenheimerSnyder

open Set Filter Topology
open EinsteinFormal.Core
open Einstein1916.Schwarzschild (gSchw gEF)

/-! ## 1. Parametric closed dust FLRW collapse -/

private lemma one_add_cos_pos {η : ℝ} (hη : η ∈ Ioo 0 Real.pi) : 0 < 1 + Real.cos η := by
  have hlt : -1 < Real.cos η := by
    have hcos_pi : Real.cos Real.pi = -1 := Real.cos_pi
    rw [← hcos_pi]
    exact Real.strictAntiOn_cos ⟨hη.1.le, hη.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hη.2
  linarith

private lemma hasDerivAt_osProperTime (a₀ η : ℝ) :
    HasDerivAt (osProperTime a₀) (osScale a₀ η) η := by
  have h1 : HasDerivAt (fun s : ℝ => s + Real.sin s) (1 + Real.cos η) η :=
    (hasDerivAt_id' η).add (Real.hasDerivAt_sin η)
  exact h1.const_mul (a₀ / 2)

private lemma hasDerivAt_osScale (a₀ η : ℝ) (hη : η ∈ Ioo 0 Real.pi) :
    HasDerivAt (osScale a₀) (osScale a₀ η * osScaleDot η) η := by
  have hcpos : 0 < 1 + Real.cos η := one_add_cos_pos hη
  have h1 : HasDerivAt (fun s : ℝ => 1 + Real.cos s) (-Real.sin η) η := by
    convert (hasDerivAt_const η (1 : ℝ)).add (Real.hasDerivAt_cos η) using 1
    ring
  have h2 : HasDerivAt (osScale a₀) ((a₀ / 2) * (-Real.sin η)) η :=
    h1.const_mul (a₀ / 2)
  convert h2 using 1
  unfold osScale osScaleDot
  field_simp [hcpos.ne']

private lemma hasDerivAt_osScaleDot (a₀ η : ℝ) (ha₀ : 0 < a₀) (hη : η ∈ Ioo 0 Real.pi) :
    HasDerivAt osScaleDot (osScale a₀ η * osScaleDDot a₀ η) η := by
  have hcpos : 0 < 1 + Real.cos η := one_add_cos_pos hη
  have hd : HasDerivAt (fun s : ℝ => 1 + Real.cos s) (-Real.sin η) η := by
    convert (hasDerivAt_const η (1 : ℝ)).add (Real.hasDerivAt_cos η) using 1
    ring
  have hq : HasDerivAt osScaleDot
      (-((Real.cos η * (1 + Real.cos η) - Real.sin η * (-Real.sin η)) / (1 + Real.cos η) ^ 2)) η :=
    ((Real.hasDerivAt_sin η).div hd hcpos.ne').neg
  convert hq using 1
  unfold osScaleDDot osScale
  have hpy : Real.sin η ^ 2 + Real.cos η ^ 2 = 1 := Real.sin_sq_add_cos_sq η
  field_simp [ha₀.ne', hcpos.ne']
  nlinarith [hpy]

theorem eqOSCycloidInterior : EqOSCycloidInterior := by
  intro a₀ κ ha₀ hκ
  have htau_mono : StrictMonoOn (osProperTime a₀) (Icc 0 Real.pi) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 Real.pi) ?_ ?_
    · unfold osProperTime; fun_prop
    · intro η hη
      rw [interior_Icc] at hη
      rw [(hasDerivAt_osProperTime a₀ η).deriv]
      unfold osScale
      exact mul_pos (half_pos ha₀) (one_add_cos_pos hη)
  have ha_anti : StrictAntiOn (osScale a₀) (Icc 0 Real.pi) := by
    intro x hx y hy hxy
    unfold osScale
    have hcos : Real.cos y < Real.cos x := Real.strictAntiOn_cos hx hy hxy
    have hhalf : 0 < a₀ / 2 := half_pos ha₀
    nlinarith
  refine ⟨?_, ?_, ?_, ?_, htau_mono, ha_anti, ?_⟩
  · unfold osScale; simp; ring
  · unfold osProperTime; simp
  · unfold osScale; simp
  · unfold osProperTime; simp; ring
  · intro η hη
    have hcpos : 0 < 1 + Real.cos η := one_add_cos_pos hη
    have hapos : 0 < osScale a₀ η := mul_pos (half_pos ha₀) hcpos
    have hpy : Real.sin η ^ 2 + Real.cos η ^ 2 = 1 := Real.sin_sq_add_cos_sq η
    have hfried1 : osScaleDot η ^ 2 + 1 = a₀ / osScale a₀ η := by
      unfold osScaleDot osScale
      field_simp [ha₀.ne', hcpos.ne']
      nlinarith [hpy]
    refine ⟨hapos, hasDerivAt_osProperTime a₀ η, hasDerivAt_osScale a₀ η hη,
      hasDerivAt_osScaleDot a₀ η ha₀ hη, hfried1, ?_, ?_, ?_⟩
    · rw [hfried1]
      unfold osDensity
      field_simp [hκ.ne', hapos.ne']
    · rw [add_assoc, hfried1]
      unfold osScaleDDot
      field_simp [hapos.ne']
      ring
    · unfold osDensity
      field_simp [hκ.ne', hapos.ne']

/-! ## 2. Scalar boundary identities relating the interior to exterior Schwarzschild -/

theorem eqOSJunctionMatching : EqOSJunctionMatching := by
  intro a₀ χ₀ ha₀ hχ₀
  have hsin_pos : 0 < Real.sin χ₀ := Real.sin_pos_of_pos_of_lt_pi hχ₀.1 (lt_trans hχ₀.2 (by linarith [Real.pi_pos]))
  have hcos_pos : 0 < Real.cos χ₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hχ₀.1], hχ₀.2⟩
  have hpyχ : Real.sin χ₀ ^ 2 + Real.cos χ₀ ^ 2 = 1 := Real.sin_sq_add_cos_sq χ₀
  have hsin_lt1 : Real.sin χ₀ ^ 2 < 1 := by nlinarith [sq_pos_of_pos hcos_pos]
  have hMpos : 0 < osMass a₀ χ₀ := by unfold osMass; positivity
  have hR0 : osSurfaceRadius a₀ χ₀ 0 = a₀ * Real.sin χ₀ := by
    unfold osSurfaceRadius osScale; simp only [Real.cos_zero]; ring
  have h2M_lt : 2 * osMass a₀ χ₀ < osSurfaceRadius a₀ χ₀ 0 := by
    rw [hR0]; unfold osMass
    nlinarith [mul_pos ha₀ hsin_pos]
  have hR0_pos : 0 < osSurfaceRadius a₀ χ₀ 0 := by linarith
  have hE0 : Real.sqrt (1 - 2 * osMass a₀ χ₀ / osSurfaceRadius a₀ χ₀ 0) = Real.cos χ₀ := by
    have hinside : 1 - 2 * osMass a₀ χ₀ / osSurfaceRadius a₀ χ₀ 0 = Real.cos χ₀ ^ 2 := by
      rw [hR0]; unfold osMass
      field_simp [ha₀.ne', hsin_pos.ne']
      nlinarith [hpyχ]
    rw [hinside, Real.sqrt_sq hcos_pos.le]
  refine ⟨hMpos, h2M_lt, hE0, ?_⟩
  intro η hη
  have hcpos : 0 < 1 + Real.cos η := one_add_cos_pos hη
  have hapos : 0 < osScale a₀ η := mul_pos (half_pos ha₀) hcpos
  have hRpos : 0 < osSurfaceRadius a₀ χ₀ η := mul_pos hapos hsin_pos
  have hpyη : Real.sin η ^ 2 + Real.cos η ^ 2 = 1 := Real.sin_sq_add_cos_sq η
  have hvel : osSurfaceRDot χ₀ η ^ 2 =
      2 * osMass a₀ χ₀ / osSurfaceRadius a₀ χ₀ η - 2 * osMass a₀ χ₀ / osSurfaceRadius a₀ χ₀ 0 := by
    rw [hR0]
    unfold osSurfaceRDot osScaleDot osMass osSurfaceRadius osScale
    field_simp [ha₀.ne', hsin_pos.ne', hcpos.ne']
    nlinarith [hpyη]
  have hextr_in : 1 - 2 * osMass a₀ χ₀ / osSurfaceRadius a₀ χ₀ η + osSurfaceRDot χ₀ η ^ 2 =
      Real.cos χ₀ ^ 2 := by
    rw [hvel, hR0]
    unfold osMass
    field_simp [ha₀.ne', hsin_pos.ne']
    nlinarith [hpyχ]
  refine ⟨hRpos, hvel, ?_, ?_⟩
  · rw [hextr_in, Real.sqrt_sq hcos_pos.le]
    unfold osSurfaceRadius
    ring
  · intro hgt
    have hfpos : 0 < 1 - 2 * osMass a₀ χ₀ / osSurfaceRadius a₀ χ₀ η := by
      have : 2 * osMass a₀ χ₀ / osSurfaceRadius a₀ χ₀ η < 1 := (div_lt_one hRpos).mpr hgt
      linarith
    unfold osExtTDot
    have hmul : 1 - 2 * osMass a₀ χ₀ / osSurfaceRadius a₀ χ₀ η =
        Real.cos χ₀ ^ 2 - osSurfaceRDot χ₀ η ^ 2 := by linarith [hextr_in]
    rw [hmul] at hfpos ⊢
    field_simp [hfpos.ne']

/-! ## 3. Crossing of `r = 2 M` in finite proper time & divergence of the exterior `dt/dτ` -/

theorem eqOSHorizonFormation : EqOSHorizonFormation := by
  intro a₀ χ₀ ha₀ hχ₀
  have hsin_pos : 0 < Real.sin χ₀ := Real.sin_pos_of_pos_of_lt_pi hχ₀.1 (lt_trans hχ₀.2 (by linarith [Real.pi_pos]))
  have hcos_pos : 0 < Real.cos χ₀ := Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hχ₀.1], hχ₀.2⟩
  have hηh_mem : osHorizonAngle χ₀ ∈ Ioo 0 Real.pi := by
    unfold osHorizonAngle
    exact ⟨by linarith [hχ₀.2], by linarith [hχ₀.1]⟩
  have hcos_h : 1 + Real.cos (osHorizonAngle χ₀) = 2 * Real.sin χ₀ ^ 2 := by
    unfold osHorizonAngle
    rw [Real.cos_pi_sub, Real.cos_two_mul']
    nlinarith [Real.sin_sq_add_cos_sq χ₀]
  have hR_h : osSurfaceRadius a₀ χ₀ (osHorizonAngle χ₀) = 2 * osMass a₀ χ₀ := by
    unfold osSurfaceRadius osScale osMass
    rw [hcos_h]
    ring
  have htau_mono : StrictMonoOn (osProperTime a₀) (Icc 0 Real.pi) :=
    (eqOSCycloidInterior a₀ 1 ha₀ one_pos).2.2.2.2.1
  have ha_anti : StrictAntiOn (osScale a₀) (Icc 0 Real.pi) :=
    (eqOSCycloidInterior a₀ 1 ha₀ one_pos).2.2.2.2.2.1
  have htau0 : osProperTime a₀ 0 = 0 := (eqOSCycloidInterior a₀ 1 ha₀ one_pos).2.1
  have htau_pos : 0 < osProperTime a₀ (osHorizonAngle χ₀) := by
    rw [← htau0]
    exact htau_mono ⟨le_rfl, Real.pi_pos.le⟩ ⟨hηh_mem.1.le, hηh_mem.2.le⟩ hηh_mem.1
  have htau_lt : osProperTime a₀ (osHorizonAngle χ₀) < osProperTime a₀ Real.pi :=
    htau_mono ⟨hηh_mem.1.le, hηh_mem.2.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hηh_mem.2
  refine ⟨hηh_mem, hR_h, htau_pos, htau_lt, ?_, ?_, ?_, ?_, ?_⟩
  · intro η hη
    rw [← hR_h]
    unfold osSurfaceRadius
    have hlt := ha_anti ⟨hη.1.le, (lt_trans hη.2 hηh_mem.2).le⟩ ⟨hηh_mem.1.le, hηh_mem.2.le⟩ hη.2
    exact mul_lt_mul_of_pos_right hlt hsin_pos
  · intro η hη
    have hcpos : 0 < 1 + Real.cos η := one_add_cos_pos ⟨lt_trans hηh_mem.1 hη.1, hη.2⟩
    have hRpos : 0 < osSurfaceRadius a₀ χ₀ η := mul_pos (mul_pos (half_pos ha₀) hcpos) hsin_pos
    refine ⟨hRpos, ?_⟩
    rw [← hR_h]
    unfold osSurfaceRadius
    have hlt := ha_anti ⟨hηh_mem.1.le, hηh_mem.2.le⟩ ⟨(lt_trans hηh_mem.1 hη.1).le, hη.2.le⟩ hη.1
    exact mul_lt_mul_of_pos_right hlt hsin_pos
  · intro η hη
    have hsinη_pos : 0 < Real.sin η := Real.sin_pos_of_pos_of_lt_pi hη.1 hη.2
    have hcpos : 0 < 1 + Real.cos η := one_add_cos_pos hη
    have hRdot_neg : osSurfaceRDot χ₀ η < 0 := by
      unfold osSurfaceRDot osScaleDot
      have hdiv : 0 < Real.sin η / (1 + Real.cos η) := div_pos hsinη_pos hcpos
      nlinarith
    have hden_pos : 0 < Real.cos χ₀ - osSurfaceRDot χ₀ η := by linarith
    have hvpos : 0 < osEFVDot χ₀ η := by unfold osEFVDot; positivity
    have hjm := (eqOSJunctionMatching a₀ χ₀ ha₀ hχ₀).2.2.2 η hη
    have h1sub : 1 - 2 * osMass a₀ χ₀ / osSurfaceRadius a₀ χ₀ η =
        Real.cos χ₀ ^ 2 - osSurfaceRDot χ₀ η ^ 2 := by
      have hvel := hjm.2.1
      have hpyχ : Real.sin χ₀ ^ 2 + Real.cos χ₀ ^ 2 = 1 := Real.sin_sq_add_cos_sq χ₀
      have hR0 : osSurfaceRadius a₀ χ₀ 0 = a₀ * Real.sin χ₀ := by
        unfold osSurfaceRadius osScale; simp only [Real.cos_zero]; ring
      rw [hR0] at hvel
      have h2mR0 : 2 * osMass a₀ χ₀ / (a₀ * Real.sin χ₀) = Real.sin χ₀ ^ 2 := by
        unfold osMass; field_simp [ha₀.ne', hsin_pos.ne']
      linarith
    refine ⟨hden_pos, hvpos, ?_⟩
    intro θ φ v
    simp only [gEF, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, Matrix.empty_val', zero_mul, mul_zero, add_zero, zero_add]
    rw [h1sub]
    unfold osEFVDot
    field_simp [hden_pos.ne']
    ring
  · unfold osEFVDot osSurfaceRDot osScaleDot
    have hsin_h : Real.sin (osHorizonAngle χ₀) = 2 * Real.sin χ₀ * Real.cos χ₀ := by
      unfold osHorizonAngle
      rw [Real.sin_pi_sub, Real.sin_two_mul]
    rw [hsin_h, hcos_h]
    have hfrac : -(2 * Real.sin χ₀ * Real.cos χ₀ / (2 * Real.sin χ₀ ^ 2)) * Real.sin χ₀ = -Real.cos χ₀ := by
      field_simp [hsin_pos.ne']
    rw [hfrac]
    ring
  · -- Tendsto (osExtTDot a₀ χ₀) (𝓝[<] ηh) atTop
    set ηh := osHorizonAngle χ₀
    have hden_cont : ContinuousAt (fun η => 1 - 2 * osMass a₀ χ₀ / osSurfaceRadius a₀ χ₀ η) ηh := by
      have hRh_pos : 0 < osSurfaceRadius a₀ χ₀ ηh := by rw [hR_h]; unfold osMass; positivity
      have hR_cont : ContinuousAt (osSurfaceRadius a₀ χ₀) ηh := by
        unfold osSurfaceRadius osScale; fun_prop
      exact continuousAt_const.sub (continuousAt_const.div hR_cont hRh_pos.ne')
    have hden_zero : 1 - 2 * osMass a₀ χ₀ / osSurfaceRadius a₀ χ₀ ηh = 0 := by
      have hMpos : 0 < osMass a₀ χ₀ := by unfold osMass; positivity
      rw [hR_h, div_self (mul_ne_zero two_ne_zero hMpos.ne'), sub_self]
    have hden_pos_ev : ∀ᶠ η in 𝓝[<] ηh, 0 < 1 - 2 * osMass a₀ χ₀ / osSurfaceRadius a₀ χ₀ η := by
      have hIoo : Ioo 0 ηh ∈ 𝓝[<] ηh := Ioo_mem_nhdsLT hηh_mem.1
      filter_upwards [hIoo] with η hη
      have hRgt : 2 * osMass a₀ χ₀ < osSurfaceRadius a₀ χ₀ η := by
        rw [← hR_h]
        unfold osSurfaceRadius
        have hlt := ha_anti ⟨hη.1.le, (lt_trans hη.2 hηh_mem.2).le⟩ ⟨hηh_mem.1.le, hηh_mem.2.le⟩ hη.2
        exact mul_lt_mul_of_pos_right hlt hsin_pos
      have hRpos : 0 < osSurfaceRadius a₀ χ₀ η := by
        have hMpos : 0 < osMass a₀ χ₀ := by unfold osMass; positivity
        linarith
      have : 2 * osMass a₀ χ₀ / osSurfaceRadius a₀ χ₀ η < 1 := (div_lt_one hRpos).mpr hRgt
      linarith
    have hden_tendsto : Tendsto (fun η => 1 - 2 * osMass a₀ χ₀ / osSurfaceRadius a₀ χ₀ η) (𝓝[<] ηh) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (hden_zero ▸ hden_cont.tendsto.mono_left nhdsWithin_le_nhds) hden_pos_ev
    have hinv : Tendsto (fun η => (1 - 2 * osMass a₀ χ₀ / osSurfaceRadius a₀ χ₀ η)⁻¹) (𝓝[<] ηh) atTop :=
      tendsto_inv_nhdsGT_zero.comp hden_tendsto
    have hfn : osExtTDot a₀ χ₀ = fun η => Real.cos χ₀ * (1 - 2 * osMass a₀ χ₀ / osSurfaceRadius a₀ χ₀ η)⁻¹ := by
      funext η; unfold osExtTDot; rw [div_eq_mul_inv]
    rw [hfn]
    exact Filter.Tendsto.const_mul_atTop hcos_pos hinv

end Einstein1939.OppenheimerSnyder
