import EinsteinFormal.Core.ArithCongr
import EinsteinFormal.Kosmologie1917.Statements50
import EinsteinFormal.Kosmologie1917.Proofs49
import EinsteinFormal.Grundlage1916.Proofs38

/-!
# Proofs for *Kosmologische Betrachtungen zur allgemeinen Relativitätstheorie* (1917), §§ 4–5, leg 50

The ten Props of `Statements50.lean`; the body below is that file's, verbatim. Lemmas of earlier legs are opened by
name: leg 1's `pd_eq_of_eventuallyEq`, `pd_const`, `pd_add`, `pd_sub`, `pd_mul`, `pd_neg`, `pd_const_mul`, `pd_log`; leg
24's `gup_apply`; leg 28's `eq44`, `eqCoordChoice`; leg 30's `row47_eq_R44`; leg 34's `eq57`, `vanish_ii`; leg 49's
`dE`, `pj`, `sd_comm`, `dmul`, `pd_pj`, `differentiable_pj`, `differentiable_dE`, `pd_dE`, `pd_inv_dE`, `hE_eq`,
`differentiableAt_hE`, `pd_hE`, `pd_gE`, `br_gE`, `isOpen_ball_dE`, `det_gE`, `B44_gE`.

With D = R² − (x₁² + x₂² + x₃²) (`dE`), h_μν the array `hE`, τ the entry 1 at (4, 4):

* (13) (`G13_gE`, `eq13`): the second row of (13) is `B44` by leg 28's `eq44` for the field on the open ball, so
  G_μν = −(2/R²) h_μν by leg 49's `B44_gE`.
* The components of (13a) (`field_comp`, `field13a_iff`): G − λg − rhs = h (−2/R² + λ + ϰρ/2) + τ (−λ + ϰρ/2); since
  h₁₁ > 0 and h₄₄ = 0 (`hE00_pos`, `hE33`) the two brackets vanish, and that is (14) (`rel14_iff`).
* The covariance (`alg_cov`, `lowM_eq`, `scalM_eq`), the scalar form with c = −2λ (`alg_ein`, `sum_gup_g`,
  `sum_gup_low`).
* The conservation law (`eqCons151`): T̃^α_σ = T^α_σ + (λ/ϰ) δ^α_σ turns (13a) into the field equation (53) with that
  T̃, so (57) of the Grundlage holds for T̃, and the λ term falls out by `vanish_ii` (g^μν ∂_σ g_μν = 0 for √−g = 1).
* The row of p. 151 (`br_ev`, `pd_br_gE`, `lg_ev`, `pd_lg_gE`, `pd2_lg_gE`, `G151_zero`): closed forms of [μν, a] and of
  lg √−g, differentiated on the ball through `pd_eq_of_eventuallyEq`, and evaluated at the origin.
* The volume (`radial_integral`, `det_gam_sqrt`, `volInt_eq`, `eqVol152`): the integral over the ball in spherical
  coordinates.
* The flat field with matter (`pd_comp3`, `etaD`, `aD`, `chr23_gDust`, `G13_gDust`, `dust_field`): {μν, τ} =
  (2/x₄) a_μντ with a the array `aD`, so G_μν = (1/x₄²)(−14 a_μν4 + 4 ΣΣ a_μαβ a_νβα − 8 δ_μ4 δ_ν4) = −(6/x₄²) δ_μν.
* Further lemmas: the row of p. 151 off the origin (`row151_diff`, `G151_axis`, `row151_iff`), a constant source for
  every λ (`flat_source_witness`), the hypotheses of (57) (`eqCons_needs_kappa`, `dust_needs_unimodular`,
  `T6_cons_ansatz`), the guards of `Eq13a` (`eq13a_needs_detJ`, `eq13a_needs_det_g`), the reflections as isometries
  (`house_inner`), and the guards of the numbers (`volInt_even`, `volInt_neg_one`, `rel14_zero_radius`, `rhoDust_neg`).

`#print axioms` of each of the ten: `propext`, `Classical.choice`, `Quot.sound` only.
-/

set_option autoImplicit false

open Einstein1915.Nov4 (Pt pd pd2 br pd_eq_of_eventuallyEq pd_const pd_add pd_sub pd_mul pd_neg pd_const_mul pd_log)
open Einstein1916.Grundlage (chr23 gup gup_apply B43 B44 R44 S44 sqrtg Gam45 flatMetric cov2 contra2 divT dgT div41T Tid
  row47 row47_eq_R44 Tlow laue rhs53 eq44 eqCoordChoice eq57 gdg ext39 vanish_ii chr23_flat sqrtg_flat cov2_eq'
  contra2_eq'
  gdu chr23_symm)
open Matrix Finset Filter Topology MeasureTheory Set

namespace Einstein1917.Kosmologie

/-! ## `EqVol152` -/

theorem radial_integral {R : ℝ} (hR : 0 < R) :
    ∫ y in Ioo 0 R, y ^ 2 * (R / Real.sqrt (R ^ 2 - y ^ 2)) = Real.pi * R ^ 3 / 4 := by
  have hpi := Real.pi_pos
  have himg : (fun θ : ℝ => R * Real.sin θ) '' Ioo 0 (Real.pi / 2) = Ioo 0 R := by
    ext y
    constructor
    · rintro ⟨θ, ⟨h0, h1⟩, rfl⟩
      have hs : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi h0 (by linarith)
      have hs1 : Real.sin θ < 1 := by
        have := Real.strictMonoOn_sin (a := θ) (b := Real.pi / 2) ⟨by linarith, by linarith⟩ ⟨by linarith, le_rfl⟩ h1
        rwa [Real.sin_pi_div_two] at this
      exact ⟨mul_pos hR hs, by nlinarith⟩
    · rintro ⟨h0, h1⟩
      have hq : 0 < y / R := div_pos h0 hR
      have hq1 : y / R < 1 := (div_lt_one hR).2 h1
      refine ⟨Real.arcsin (y / R), ⟨Real.arcsin_pos.2 hq, Real.arcsin_lt_pi_div_two.2 hq1⟩, ?_⟩
      show R * Real.sin (Real.arcsin (y / R)) = y
      rw [Real.sin_arcsin (by linarith) hq1.le]
      field_simp
  have hder : ∀ θ ∈ Ioo 0 (Real.pi / 2),
      HasDerivWithinAt (fun θ : ℝ => R * Real.sin θ) (R * Real.cos θ) (Ioo 0 (Real.pi / 2)) θ :=
    fun θ _ => ((Real.hasDerivAt_sin θ).const_mul R).hasDerivWithinAt
  have hinj : InjOn (fun θ : ℝ => R * Real.sin θ) (Ioo 0 (Real.pi / 2)) := by
    intro a ha b hb hab
    have hab' : Real.sin a = Real.sin b := mul_left_cancel₀ hR.ne' hab
    exact Real.injOn_sin ⟨by linarith [ha.1], ha.2.le⟩ ⟨by linarith [hb.1], hb.2.le⟩ hab'
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hder hinj]
  have hcongr : ∫ θ in Ioo 0 (Real.pi / 2), |R * Real.cos θ| •
        ((R * Real.sin θ) ^ 2 * (R / Real.sqrt (R ^ 2 - (R * Real.sin θ) ^ 2)))
      = ∫ θ in Ioo 0 (Real.pi / 2), R ^ 3 * Real.sin θ ^ 2 := by
    refine setIntegral_congr_fun measurableSet_Ioo fun θ hθ => ?_
    have hc : 0 < Real.cos θ := Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], hθ.2⟩
    have hRc : 0 < R * Real.cos θ := mul_pos hR hc
    have hsq : R ^ 2 - (R * Real.sin θ) ^ 2 = (R * Real.cos θ) ^ 2 := by
      nlinarith [Real.sin_sq_add_cos_sq θ]
    show |R * Real.cos θ| • ((R * Real.sin θ) ^ 2 * (R / Real.sqrt (R ^ 2 - (R * Real.sin θ) ^ 2)))
      = R ^ 3 * Real.sin θ ^ 2
    rw [hsq, Real.sqrt_sq hRc.le, abs_of_pos hRc, smul_eq_mul]
    field_simp
  rw [hcongr, integral_const_mul, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le (by linarith : (0 : ℝ) ≤ Real.pi / 2), integral_sin_sq]
  simp
  ring

theorem norm_sq_eq_rho2 (x : EuclideanSpace ℝ (Fin 3)) : ‖x‖ ^ 2 = rho2 x.ofLp := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [rho2, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]

theorem det_gam_sqrt {R : ℝ} {ξ : Fin 3 → ℝ} (hR : 0 < R) (h : rho2 ξ < R ^ 2) :
    Real.sqrt (Matrix.of (gam11 R ξ)).det = R / Real.sqrt (R ^ 2 - rho2 ξ) := by
  have hdet := (eq11.2.2.2.2.2.2.1) R ξ h
  have hD : 0 < R ^ 2 - rho2 ξ := by linarith
  rw [hdet, Real.sqrt_div (by positivity), Real.sqrt_sq hR.le]

theorem volInt_eq {R : ℝ} (hR : 0 < R) : volInt R = vol152 R := by
  have hS : MeasurableSet {ξ : Fin 3 → ℝ | rho2 ξ < R ^ 2} := by
    refine measurableSet_lt ?_ measurable_const
    unfold rho2
    fun_prop
  set h : (Fin 3 → ℝ) → ℝ := fun ξ => R / Real.sqrt (R ^ 2 - rho2 ξ) with hh
  have h1 : ∫ ξ in {ξ : Fin 3 → ℝ | rho2 ξ < R ^ 2}, Real.sqrt (Matrix.of (gam11 R ξ)).det
      = ∫ ξ, {ξ : Fin 3 → ℝ | rho2 ξ < R ^ 2}.indicator h ξ := by
    rw [integral_indicator hS]
    exact setIntegral_congr_fun hS fun ξ hξ => det_gam_sqrt hR hξ
  set f : ℝ → ℝ := (Iio R).indicator fun r => R / Real.sqrt (R ^ 2 - r ^ 2) with hf
  have h2 : ∫ ξ, {ξ : Fin 3 → ℝ | rho2 ξ < R ^ 2}.indicator h ξ
      = ∫ x : EuclideanSpace ℝ (Fin 3), f ‖x‖ := by
    rw [← (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)).integral_comp'
      ({ξ : Fin 3 → ℝ | rho2 ξ < R ^ 2}.indicator h)]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    have hn := norm_sq_eq_rho2 x
    show {ξ : Fin 3 → ℝ | rho2 ξ < R ^ 2}.indicator h x.ofLp = f ‖x‖
    by_cases hx : ‖x‖ < R
    · have h3 : rho2 x.ofLp < R ^ 2 := by rw [← hn]; nlinarith [norm_nonneg x]
      rw [indicator_of_mem (show x.ofLp ∈ {ξ : Fin 3 → ℝ | rho2 ξ < R ^ 2} from h3), hf,
        indicator_of_mem (show ‖x‖ ∈ Iio R from hx), hh]
      simp only [hn]
    · have h3 : ¬ rho2 x.ofLp < R ^ 2 := by
        rw [← hn]; rw [not_lt] at hx ⊢; nlinarith [norm_nonneg x]
      rw [indicator_of_notMem (show x.ofLp ∉ {ξ : Fin 3 → ℝ | rho2 ξ < R ^ 2} from h3), hf,
        indicator_of_notMem (show ‖x‖ ∉ Iio R from hx)]
  have h3 := integral_fun_norm_addHaar (volume : Measure (EuclideanSpace ℝ (Fin 3))) f
  have hfin : Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 3 := finrank_euclideanSpace_fin
  have hball : (volume : Measure (EuclideanSpace ℝ (Fin 3))).real (Metric.ball 0 1) = Real.pi * 4 / 3 := by
    rw [measureReal_def, EuclideanSpace.volume_ball_fin_three]
    simp only [ENNReal.ofReal_one, one_pow, one_mul]
    exact ENNReal.toReal_ofReal (by positivity)
  have h4 : ∫ y in Ioi (0 : ℝ), y ^ (3 - 1) • f y = Real.pi * R ^ 3 / 4 := by
    rw [← radial_integral hR]
    have : ∫ y in Ioi (0 : ℝ), y ^ (3 - 1) • f y
        = ∫ y in Ioi (0 : ℝ), (Iio R).indicator (fun y => y ^ 2 * (R / Real.sqrt (R ^ 2 - y ^ 2))) y := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y _ => ?_
      by_cases hy : y < R
      · simp [hf, indicator_of_mem (show y ∈ Iio R from hy)]
      · simp [hf, indicator_of_notMem (show y ∉ Iio R from hy)]
    rw [this, setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio]
  unfold volInt vol152
  rw [h1, h2, h3, hfin, hball, h4]
  simp only [nsmul_eq_mul, smul_eq_mul]
  push_cast
  ring


theorem eqVol152 : EqVol152 := ⟨fun _ _ hR h => det_gam_sqrt hR h, fun _ hR => volInt_eq hR⟩

/-! ## T_μν and T for the array (6) -/

theorem lowM_T6 (g : Matrix (Fin 4) (Fin 4) ℝ) (ρ : ℝ) (μ ν : Fin 4) : lowM g (T6 ρ) μ ν = g μ 3 * g ν 3 * ρ := by
  simp [lowM, T6, Fin.sum_univ_four]

theorem scalM_T6 (g : Matrix (Fin 4) (Fin 4) ℝ) (ρ : ℝ) : scalM g (T6 ρ) = g 3 3 * ρ := by
  simp [scalM, T6, Fin.sum_univ_four]

theorem gE_col3 (R : ℝ) (x : Pt) (μ : Fin 4) : gE R x μ 3 = if μ = 3 then 1 else 0 := by
  simp [gE, hE_3]

theorem rhsM_gE (R κ ρ : ℝ) (x : Pt) (μ ν : Fin 4) :
    rhsM κ (gE R x) (T6 ρ) μ ν = -(κ * ρ / 2) * ((if μ = 3 ∧ ν = 3 then 1 else 0) + hE R x μ ν) := by
  have e : gE R x μ ν = (if μ = 3 ∧ ν = 3 then 1 else 0) - hE R x μ ν := rfl
  simp only [rhsM, lowM_T6, scalM_T6, gE_col3, e]
  by_cases h1 : μ = 3 <;> by_cases h2 : ν = 3 <;> simp [h1, h2] <;> ring

/-! ## The second row of (13) for (7), (8), (12) -/

theorem gE_symm (R : ℝ) (z : Pt) (μ ν : Fin 4) : gE R z μ ν = gE R z ν μ := by
  simp only [gE, of_apply, hE_comm R z μ ν, and_comm]

theorem contDiff_pj (μ : Fin 4) : ContDiff ℝ 2 (fun z : Pt => pj z μ) := by
  by_cases h : μ = 3
  · simp only [pj, h, ite_true]; exact contDiff_const
  · simp only [pj, h, ite_false]; exact contDiff_pi.1 contDiff_id μ

theorem contDiff_dE (R : ℝ) : ContDiff ℝ 2 (dE R) := by
  have e : dE R = fun z => R ^ 2 - (pj z 0 * pj z 0 + pj z 1 * pj z 1 + pj z 2 * pj z 2) := funext (dE_eq_pj R)
  rw [e]
  have h := contDiff_pj
  exact contDiff_const.sub ((((h 0).mul (h 0)).add ((h 1).mul (h 1))).add ((h 2).mul (h 2)))

theorem contDiffAt_gE (R : ℝ) {x : Pt} (hd : dE R x ≠ 0) (μ ν : Fin 4) :
    ContDiffAt ℝ 2 (fun z => gE R z μ ν) x := by
  have e : (fun z => gE R z μ ν)
      = fun z => (if μ = 3 ∧ ν = 3 then (1 : ℝ) else 0) - (sd μ ν + pj z μ * pj z ν * (dE R z)⁻¹) :=
    funext fun z => by rw [← hE_eq]; rfl
  rw [e]
  have hi : ContDiffAt ℝ 2 (fun z => (dE R z)⁻¹) x := (contDiff_dE R).contDiffAt.inv hd
  exact contDiffAt_const.sub (contDiffAt_const.add
    (((contDiff_pj μ).contDiffAt.mul (contDiff_pj ν).contDiffAt).mul hi))

theorem ball_dE {R : ℝ} {x : Pt} (h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < R ^ 2) : 0 < dE R x := by
  unfold dE; linarith

theorem ball_ne {R : ℝ} {x : Pt} (h : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < R ^ 2) : R ≠ 0 := by
  rintro rfl
  nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

theorem G13_gE {R : ℝ} {x : Pt} (hR : R ≠ 0) (hd : 0 < dE R x) (μ ν : Fin 4) :
    G13 (gE R) x μ ν = -(2 / R ^ 2) * hE R x μ ν := by
  have hdet : (gE R x).det < 0 := by
    rw [det_gE hd.ne']
    have : 0 < R ^ 2 := by positivity
    exact neg_lt_zero.mpr (by positivity)
  have h := eq44 (gE R) {z | 0 < dE R z} x (isOpen_ball_dE R) hd (fun z _ a b => gE_symm R z a b)
    (fun a b => contDiffAt_gE R hd.ne' a b) hdet μ ν
  unfold G13
  rw [← h, B44_gE hR hd]

theorem hE00_pos {R : ℝ} {x : Pt} (hd : 0 < dE R x) : 0 < hE R x 0 0 := by
  rw [hE_eq]
  have : sd 0 0 = 1 := by simp [sd]
  rw [this]
  have : pj x 0 * pj x 0 * (dE R x)⁻¹ ≥ 0 := by
    have := inv_pos.mpr hd
    have h2 := mul_self_nonneg (pj x 0)
    positivity
  linarith

theorem hE33 (R : ℝ) (x : Pt) : hE R x 3 3 = 0 := hE_3 R x 3

/-- The components of (13a) for the array (6) and the field (7), (8), (12). -/
theorem field_comp {R κ ρ lam : ℝ} {x : Pt} (hR : R ≠ 0) (hd : 0 < dE R x) (μ ν : Fin 4) :
    G13 (gE R) x μ ν - lam * gE R x μ ν - rhsM κ (gE R x) (T6 ρ) μ ν
      = hE R x μ ν * (-(2 / R ^ 2) + lam + κ * ρ / 2)
        + (if μ = 3 ∧ ν = 3 then 1 else 0) * (-lam + κ * ρ / 2) := by
  have e : gE R x μ ν = (if μ = 3 ∧ ν = 3 then 1 else 0) - hE R x μ ν := rfl
  rw [G13_gE hR hd, rhsM_gE, e]
  ring

theorem field13a_iff {R κ ρ lam : ℝ} {x : Pt} (hR : R ≠ 0) (hd : 0 < dE R x) :
    Field13a κ lam (gE R) (T6 ρ) x ↔ Rel14a κ ρ lam R ∧ Rel14b κ ρ lam := by
  unfold Field13a Alg13a Rel14a Rel14b
  constructor
  · intro h
    have h00 := field_comp (κ := κ) (ρ := ρ) (lam := lam) hR hd 0 0
    have h33 := field_comp (κ := κ) (ρ := ρ) (lam := lam) hR hd 3 3
    have a00 := h 0 0
    have a33 := h 3 3
    simp only [of_apply] at a00 a33
    rw [sub_eq_iff_eq_add.mp a00] at h00
    rw [sub_eq_iff_eq_add.mp a33] at h33
    simp [hE33] at h00 h33
    have hp := hE00_pos (R := R) hd
    constructor
    · have : -(2 / R ^ 2) + lam + κ * ρ / 2 = 0 := by
        rcases h00 with h | h
        · exact absurd h hp.ne'
        · exact h
      linarith
    · linarith
  · rintro ⟨h1, h2⟩ μ ν
    have h3 := field_comp (κ := κ) (ρ := ρ) (lam := lam) hR hd μ ν
    have a1 : -(2 / R ^ 2) + lam + κ * ρ / 2 = 0 := by linarith
    have a2 : -lam + κ * ρ / 2 = 0 := by linarith
    rw [a1, a2, mul_zero, mul_zero, add_zero] at h3
    simp only [of_apply]
    linarith

theorem rel14_iff (κ ρ lam R : ℝ) : Rel14a κ ρ lam R ∧ Rel14b κ ρ lam ↔ Rel14 κ ρ lam R := by
  unfold Rel14a Rel14b Rel14
  have e : 1 / R ^ 2 = (2 / R ^ 2) / 2 := by ring
  constructor
  · rintro ⟨h1, h2⟩
    have l : lam = κ * ρ / 2 := by linarith
    refine ⟨l, ?_⟩
    rw [e]
    linarith
  · rintro ⟨h1, h2⟩
    rw [e] at h2
    constructor <;> linarith

theorem eq14 : Eq14 := by
  refine ⟨fun R κ ρ lam x h => ⟨field13a_iff (ball_ne h) (ball_dE h), rel14_iff κ ρ lam R⟩, fun R κ ρ lam hR => ?_⟩
  have hd : 0 < dE R 0 := by
    simp only [dE, Pi.zero_apply]
    have : 0 < R ^ 2 := by positivity
    simpa using this
  have h00 := field_comp (κ := κ) (ρ := ρ) (lam := lam) hR hd 0 0
  have h33 := field_comp (κ := κ) (ρ := ρ) (lam := lam) hR hd 3 3
  have e00 : hE R 0 0 0 = 1 := by simp [hE, sd, pj]
  simp only [e00, hE33] at h00 h33
  simp at h00 h33
  unfold Rel14a Rel14b
  constructor
  · constructor
    · intro h
      rw [h] at h00
      have : -(2 / R ^ 2) + lam + κ * ρ / 2 = 0 := by linarith
      linarith
    · intro h
      have : -(2 / R ^ 2) + lam + κ * ρ / 2 = 0 := by linarith
      rw [this] at h00
      linarith
  · constructor
    · intro h
      rw [h] at h33
      linarith
    · intro h
      have : -lam + κ * ρ / 2 = 0 := by linarith
      linarith

/-! ## `Eq13` -/

theorem eq13 : Eq13 := by
  refine ⟨fun g U y hU hy hs hc hd μ ν => (eq44 g U y hU hy hs hc hd μ ν).symm,
    fun R x h μ ν => G13_gE (ball_ne h) (ball_dE h) μ ν, fun R κ ρ x h hF => ?_⟩
  have hR := ball_ne h
  have hd := ball_dE h
  have e : Field13a κ 0 (gE R) (T6 ρ) x := by
    intro μ ν
    simp only [of_apply, zero_mul, sub_zero]
    exact hF μ ν
  obtain ⟨h1, h2⟩ := (field13a_iff hR hd).1 e
  unfold Rel14a at h1
  unfold Rel14b at h2
  have : 2 / R ^ 2 = 0 := by linarith
  have h3 : (2 : ℝ) / R ^ 2 ≠ 0 := by positivity
  exact h3 this

/-! ## `Eq13a` -/

theorem lowM_eq (g T : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) : lowM g T μ ν = (g * T * gᵀ) μ ν := by
  simp only [lowM, Matrix.mul_apply, transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring

theorem scalM_eq (g T : Matrix (Fin 4) (Fin 4) ℝ) : scalM g T = (gᵀ * T).trace := by
  simp only [scalM, Matrix.trace, Matrix.diag, Matrix.mul_apply, transpose_apply]
  rw [Finset.sum_comm]

theorem alg_iff (κ lam : ℝ) (G g T : Matrix (Fin 4) (Fin 4) ℝ) :
    Alg13a κ lam G g T ↔ G - lam • g + κ • (g * T * gᵀ) - (κ / 2 * scalM g T) • g = 0 := by
  unfold Alg13a rhsM
  constructor
  · intro h
    ext μ ν
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, ← lowM_eq]
    linear_combination h μ ν
  · intro h μ ν
    have e := congrFun (congrFun h μ) ν
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, ← lowM_eq] at e
    linear_combination e

theorem alg_cov (κ lam : ℝ) (J G g T : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0) :
    Alg13a κ lam (Matrix.of (cov2 J G)) (Matrix.of (cov2 J g)) (Matrix.of (contra2 J T)) ↔ Alg13a κ lam G g T := by
  have hu : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
  have hPJ : J⁻¹ * J = 1 := Matrix.nonsing_inv_mul J hu
  have hJt : Jᵀ * J⁻¹ᵀ = 1 := by rw [← Matrix.transpose_mul, hPJ, Matrix.transpose_one]
  have eG : (Matrix.of (cov2 J G) : Matrix (Fin 4) (Fin 4) ℝ) = J⁻¹ᵀ * G * J⁻¹ := by rw [cov2_eq']; rfl
  have eg : (Matrix.of (cov2 J g) : Matrix (Fin 4) (Fin 4) ℝ) = J⁻¹ᵀ * g * J⁻¹ := by rw [cov2_eq']; rfl
  have eT : (Matrix.of (contra2 J T) : Matrix (Fin 4) (Fin 4) ℝ) = J * T * Jᵀ := by rw [contra2_eq']; rfl
  have key : (J⁻¹ᵀ * g * J⁻¹) * (J * T * Jᵀ) * (J⁻¹ᵀ * g * J⁻¹)ᵀ = J⁻¹ᵀ * (g * T * gᵀ) * J⁻¹ := by
    calc _ = J⁻¹ᵀ * g * (J⁻¹ * J) * T * (Jᵀ * J⁻¹ᵀ) * gᵀ * J⁻¹ := by
          simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
      _ = _ := by rw [hPJ, hJt]; simp only [Matrix.mul_one, Matrix.mul_assoc]
  have ks : scalM (J⁻¹ᵀ * g * J⁻¹) (J * T * Jᵀ) = scalM g T := by
    rw [scalM_eq, scalM_eq]
    have e1 : (J⁻¹ᵀ * g * J⁻¹)ᵀ * (J * T * Jᵀ) = J⁻¹ᵀ * (gᵀ * T * Jᵀ) := by
      calc _ = J⁻¹ᵀ * gᵀ * (J⁻¹ * J) * T * Jᵀ := by
            simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
        _ = _ := by rw [hPJ]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    rw [e1, Matrix.trace_mul_comm]
    have e2 : gᵀ * T * Jᵀ * J⁻¹ᵀ = gᵀ * T := by rw [Matrix.mul_assoc, hJt, Matrix.mul_one]
    rw [e2]
  rw [alg_iff, alg_iff, eG, eg, eT, key, ks]
  have fac : J⁻¹ᵀ * G * J⁻¹ - lam • (J⁻¹ᵀ * g * J⁻¹) + κ • (J⁻¹ᵀ * (g * T * gᵀ) * J⁻¹)
        - (κ / 2 * scalM g T) • (J⁻¹ᵀ * g * J⁻¹)
      = J⁻¹ᵀ * (G - lam • g + κ • (g * T * gᵀ) - (κ / 2 * scalM g T) • g) * J⁻¹ := by
    simp only [Matrix.mul_sub, Matrix.mul_add, Matrix.sub_mul, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [fac]
  constructor
  · intro h
    have := congrArg (fun M => Jᵀ * M * J) h
    simp only [Matrix.mul_zero, Matrix.zero_mul] at this
    rw [← this]
    calc _ = (Jᵀ * J⁻¹ᵀ) * (G - lam • g + κ • (g * T * gᵀ) - (κ / 2 * scalM g T) • g) * (J⁻¹ * J) := by
          rw [hJt, hPJ]; simp only [Matrix.one_mul, Matrix.mul_one]
      _ = _ := by simp only [Matrix.mul_assoc]
  · intro h
    rw [h, Matrix.mul_zero, Matrix.zero_mul]

theorem sum_gup_g {g : Matrix (Fin 4) (Fin 4) ℝ} (hd : g.det ≠ 0) : ∑ α, ∑ β, gup g α β * g α β = 4 := by
  simp only [gup_apply]
  rw [Finset.sum_comm]
  have e : ∀ β, ∑ α, g⁻¹ β α * g α β = (g⁻¹ * g) β β := fun β => by rw [Matrix.mul_apply]
  simp only [e, Matrix.nonsing_inv_mul g (isUnit_iff_ne_zero.mpr hd), Matrix.one_apply_eq]
  simp

theorem sum_gup_low {g : Matrix (Fin 4) (Fin 4) ℝ} (hd : g.det ≠ 0) (T : Matrix (Fin 4) (Fin 4) ℝ) :
    ∑ α, ∑ β, gup g α β * lowM g T α β = scalM g T := by
  simp only [gup_apply, lowM_eq]
  rw [Finset.sum_comm, scalM_eq]
  have e : ∀ β, ∑ α, g⁻¹ β α * (g * T * gᵀ) α β = (g⁻¹ * (g * T * gᵀ)) β β := fun β => by rw [Matrix.mul_apply]
  simp only [e]
  have h2 : g⁻¹ * (g * T * gᵀ) = T * gᵀ := by
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul g (isUnit_iff_ne_zero.mpr hd), Matrix.one_mul]
  rw [h2]
  exact Matrix.trace_mul_comm T gᵀ

theorem alg_ein {κ lam : ℝ} {G g T : Matrix (Fin 4) (Fin 4) ℝ} (hd : g.det ≠ 0) :
    Alg13a κ lam G g T ↔ AlgEin κ (-2 * lam) G g T := by
  unfold Alg13a AlgEin rhsM
  have hc1 := sum_gup_g hd
  have hc2 := sum_gup_low hd T
  constructor
  · intro h
    have hS : ∑ α, ∑ β, gup g α β * G α β = 4 * lam + κ * scalM g T := by
      have e : ∀ α β, gup g α β * G α β = lam * (gup g α β * g α β) - κ * (gup g α β * lowM g T α β)
          + κ / 2 * scalM g T * (gup g α β * g α β) := fun α β => by
        have e1 : G α β = lam * g α β + -κ * (lowM g T α β - 1 / 2 * g α β * scalM g T) := by
          linear_combination h α β
        rw [e1]; ring
      simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hc1, hc2]
      ring
    intro μ ν
    rw [hS]
    linear_combination h μ ν
  · intro h
    have hS : ∑ α, ∑ β, gup g α β * G α β = 4 * lam + κ * scalM g T := by
      set S := ∑ α, ∑ β, gup g α β * G α β with hSdef
      have e : ∀ α β, gup g α β * G α β = 1 / 2 * (S + -2 * lam) * (gup g α β * g α β)
          - κ * (gup g α β * lowM g T α β) := fun α β => by
        have e1 : G α β = 1 / 2 * g α β * (S + -2 * lam) + -κ * lowM g T α β := by
          linear_combination h α β
        rw [e1]; ring
      have e2 : S = 1 / 2 * (S + -2 * lam) * 4 - κ * scalM g T := by
        conv_lhs => rw [hSdef]
        simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hc1, hc2]
      linarith
    intro μ ν
    have e1 := h μ ν
    rw [hS] at e1
    linear_combination e1

theorem G13_flat (y : Pt) (μ ν : Fin 4) : G13 flatMetric y μ ν = 0 := by
  have hc : ∀ a b c : Fin 4, chr23 flatMetric a b c = fun _ => 0 := fun a b c => funext fun z => chr23_flat a b c z
  have hl : (fun z => Real.log (sqrtg flatMetric z)) = fun _ => 0 := funext fun z => by rw [sqrtg_flat, Real.log_one]
  have hp : ∀ c, pd (fun _ : Pt => (0 : ℝ)) c = fun _ => 0 := fun c => funext fun z => pd_const 0 c
  simp only [G13, R44, S44, hc, hl, pd2, hp, pd_const]
  simp

theorem flat_iff (κ lam ρ : ℝ) (y : Pt) (hκ : κ ≠ 0) :
    Field13a κ lam flatMetric (T6 ρ) y ↔ lam = 0 ∧ ρ = 0 := by
  unfold Field13a Alg13a
  simp only [of_apply, G13_flat, rhsM, lowM_T6, scalM_T6]
  constructor
  · intro h
    have h0 := h 0 0
    have h3 := h 3 3
    simp [flatMetric] at h0 h3
    have hk : κ * ρ = 0 := by linarith
    have hl : lam = 0 := by linarith
    refine ⟨hl, ?_⟩
    rcases mul_eq_zero.1 hk with h | h
    · exact absurd h hκ
    · exact h
  · rintro ⟨rfl, rfl⟩ μ ν
    simp

theorem eq13a : Eq13a := by
  refine ⟨fun κ g T y => ?_, fun κ lam J G g T hJ => alg_cov κ lam J G g T hJ,
    fun κ lam G g T hd => alg_ein hd, fun κ lam ρ y hκ => flat_iff κ lam ρ y hκ⟩
  unfold Field13a Alg13a Field13
  simp

/-! ## `EqCons151` -/

theorem pd_add_const (f : Pt → ℝ) (c : ℝ) (a : Fin 4) (x : Pt) : pd (fun z => f z + c) a x = pd f a x := by
  simp only [pd, fderiv_add_const]

theorem eqCons151 : EqCons151 := by
  refine ⟨?_, fun g x σ => ?_⟩
  · intro U g C hU hC hs h1 hCs κ lam hκ hF
    set Tt : Fin 4 → Fin 4 → Pt → ℝ := fun α σ z => mixF g C α σ z + lam / κ * (if α = σ then 1 else 0) with hTt
    have hlowT : ∀ y μ ν, Tlow g Tt μ ν y = Tlow g (mixF g C) μ ν y + lam / κ * g y μ ν := by
      intro y μ ν
      simp only [Tlow, hTt, mul_add, Finset.sum_add_distrib]
      arith_congr
      simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      ring
    have hlow : ∀ y ∈ U, ∀ μ ν, Tlow g (mixF g C) μ ν y = lowM (g y) (C y) μ ν := by
      intro y hy μ ν
      simp only [Tlow, mixF, lowM, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
      rw [hs y hy β ν, hs y hy α μ, hCs y hy β α]
      ring
    have hlaue : ∀ y ∈ U, laue Tt y = scalM (g y) (C y) + 4 * (lam / κ) := by
      intro y hy
      simp only [laue, hTt, Finset.sum_add_distrib, mixF, scalM]
      arith_congr
      · refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
        rw [hs y hy β α]; ring
      · simp
    have hrow : ∀ y ∈ U, ∀ μ ν, row47 g y μ ν = rhs53 g κ Tt μ ν y := by
      intro y hy μ ν
      have e := hF y hy μ ν
      simp only [of_apply, G13, eqCoordChoice.1 g U y hU hy h1 μ ν, add_zero, rhsM] at e
      rw [row47_eq_R44]
      simp only [rhs53, hlowT, hlow y hy, hlaue y hy]
      have hk : κ * (lam / κ) = lam := by field_simp
      linear_combination e - g y μ ν * hk
    obtain ⟨hcd, hdiv⟩ := eq57 U g hU hC hs h1 κ hκ Tt hrow
    refine ⟨fun α σ => ?_, fun x hx σ => ?_⟩
    · have := (hcd α σ).sub (contDiffOn_const (c := lam / κ * (if α = σ then (1 : ℝ) else 0)))
      refine this.congr fun y _ => ?_
      simp [hTt]
    · have h := (hdiv x hx σ).1
      have e1 : divT Tt σ x = divT (mixF g C) σ x := by
        simp only [divT, hTt]
        exact Finset.sum_congr rfl fun a _ => pd_add_const _ _ _ _
      have hC1 : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U := fun μ ν => (hC μ ν).of_le (by norm_num)
      have hv := vanish_ii hU hC1 h1 hx σ
      have e2 : dgT g Tt σ x = dgT g (mixF g C) σ x := by
        simp only [dgT, hlowT, mul_add, Finset.sum_add_distrib]
        have : ∑ μ, ∑ ν, gdu g σ x μ ν * (lam / κ * g x μ ν) = lam / κ * gdg g σ x := by
          simp only [Einstein1916.Grundlage.gdg, Finset.mul_sum]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        rw [this, hv]
        simp
      rw [e1, e2] at h
      exact h
  · simp only [div41T, ext39, of_apply, Tid]
    refine Finset.sum_eq_zero fun τ _ => ?_
    simp [pd_const]

/-! ## `EqGleich151` -/

theorem house_form (p q ξ : Fin 4 → ℝ) (i : Fin 4) :
    house p q ξ i = ξ i - 2 * (∑ j, ξ j * (p j - q j)) / (∑ j, (p j - q j) ^ 2) * (p i - q i) := rfl

theorem eqGleich151 : EqGleich151 := by
  refine ⟨fun p q ξ => ?_, fun p q ξ η a b => ?_, fun R p q hp hq => ?_, fun p q ξ => ?_, fun R x s => ?_⟩
  · simp only [sumSq, house_form]
    simp only [Fin.sum_univ_four]
    by_cases hv : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 + (p 3 - q 3) ^ 2 = 0
    · simp [hv]
    · field_simp
      ring
  · ext i
    simp only [house_form, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
    ring
  · have hs : ∀ i, 0 ≤ (p i - q i) ^ 2 := fun i => sq_nonneg _
    ext i
    simp only [house_form, Fin.sum_univ_four]
    by_cases hv : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 + (p 3 - q 3) ^ 2 = 0
    · have h0 : ∀ i, p i - q i = 0 := by
        intro j
        have h1 := hs 0
        have h2 := hs 1
        have h3 := hs 2
        have h4 := hs 3
        have a0 : (p 0 - q 0) ^ 2 = 0 := by linarith
        have a1 : (p 1 - q 1) ^ 2 = 0 := by linarith
        have a2 : (p 2 - q 2) ^ 2 = 0 := by linarith
        have a3 : (p 3 - q 3) ^ 2 = 0 := by linarith
        have : (p j - q j) ^ 2 = 0 := by
          fin_cases j
          exacts [a0, a1, a2, a3]
        exact (pow_eq_zero_iff two_ne_zero).1 this
      rw [h0 i, mul_zero, sub_zero]
      linarith [h0 i]
    · unfold sumSq at hp hq
      have e : 2 * (p 0 * (p 0 - q 0) + p 1 * (p 1 - q 1) + p 2 * (p 2 - q 2) + p 3 * (p 3 - q 3))
          = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 + (p 3 - q 3) ^ 2 := by
        nlinarith [hp, hq]
      rw [e, div_self hv]
      ring
  · ext i
    simp only [house_form, Fin.sum_univ_four]
    by_cases hv : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 + (p 2 - q 2) ^ 2 + (p 3 - q 3) ^ 2 = 0
    · simp [hv]
    · field_simp
      ring
  · ext μ ν
    have h1 : ∀ i : Fin 4, i ≠ 3 → Function.update x 3 s i = x i := fun i hi => Function.update_of_ne hi _ _
    have hpj : ∀ μ, pj (Function.update x 3 s) μ = pj x μ := by
      intro μ
      by_cases h : μ = 3
      · simp [pj, h]
      · simp [pj, h]
    simp only [gE, of_apply, hE, hpj, h1 0 (by decide), h1 1 (by decide), h1 2 (by decide)]

/-! ## `Eq151`: the row of p. 151 -/

theorem br_ev {R : ℝ} {x : Pt} (hd : 0 < dE R x) (μ ν a : Fin 4) :
    br (gE R) μ ν a =ᶠ[𝓝 x] fun z => -(pj z a * hE R z μ ν * (dE R z)⁻¹) := by
  filter_upwards [(isOpen_ball_dE R).mem_nhds hd] with z hz
  have hz' : 0 < dE R z := hz
  rw [br_gE R hz'.ne']
  ring

theorem pd_br_gE {R : ℝ} {x : Pt} (hd : 0 < dE R x) (μ ν a : Fin 4) :
    pd (br (gE R) μ ν a) a x
      = -(pj x a * hE R x μ ν * (2 * pj x a / dE R x ^ 2)
          + (dE R x)⁻¹ * (pj x a * ((sd a μ * pj x ν + pj x μ * sd a ν) / dE R x
              + 2 * pj x μ * pj x ν * pj x a / dE R x ^ 2) + hE R x μ ν * sd a a)) := by
  have hd' := hd.ne'
  have hp : DifferentiableAt ℝ (fun z => pj z a) x := differentiable_pj a x
  have hh := differentiableAt_hE R hd' μ ν
  have hi : DifferentiableAt ℝ (fun z => (dE R z)⁻¹) x := (differentiable_dE R x).inv hd'
  rw [pd_eq_of_eventuallyEq (br_ev hd μ ν a), pd_neg, pd_mul (dmul hp hh) hi, pd_mul hp hh, pd_inv_dE R hd',
    pd_hE R hd', pd_pj]

theorem lg_ev {R : ℝ} {x : Pt} (hR : R ≠ 0) (hd : 0 < dE R x) :
    (fun z => Real.log (sqrtg (gE R) z)) =ᶠ[𝓝 x] fun z => 1 / 2 * (Real.log (R ^ 2) - Real.log (dE R z)) := by
  filter_upwards [(isOpen_ball_dE R).mem_nhds hd] with z hz
  have hz' : 0 < dE R z := hz
  have hp : 0 < R ^ 2 := by positivity
  simp only [sqrtg]
  rw [det_gE hz'.ne', neg_neg, Real.log_sqrt (by positivity), Real.log_div hp.ne' hz'.ne']
  ring

theorem pd_lg_gE {R : ℝ} {x : Pt} (hR : R ≠ 0) (hd : 0 < dE R x) (c : Fin 4) :
    pd (fun z => Real.log (sqrtg (gE R) z)) c x = pj x c * (dE R x)⁻¹ := by
  have hd' := hd.ne'
  have hl : DifferentiableAt ℝ (fun z => Real.log (dE R z)) x := (differentiable_dE R x).log hd'
  have hc : DifferentiableAt ℝ (fun _ : Pt => Real.log (R ^ 2)) x := differentiableAt_const _
  have hs : DifferentiableAt ℝ (fun z => Real.log (R ^ 2) - Real.log (dE R z)) x := hc.sub hl
  rw [pd_eq_of_eventuallyEq (lg_ev hR hd), pd_const_mul hs]
  have e : pd (fun z => Real.log (R ^ 2) - Real.log (dE R z)) c x = -((dE R x)⁻¹ * (-2 * pj x c)) := by
    rw [pd_sub hc hl, pd_const, pd_log (differentiable_dE R x) hd', pd_dE]
    ring
  rw [e]
  ring

theorem pd2_lg_gE {R : ℝ} {x : Pt} (hR : R ≠ 0) (hd : 0 < dE R x) (μ ν : Fin 4) :
    pd2 (fun z => Real.log (sqrtg (gE R) z)) μ ν x
      = pj x μ * (2 * pj x ν / dE R x ^ 2) + (dE R x)⁻¹ * sd ν μ := by
  have hd' := hd.ne'
  have hev : pd (fun z => Real.log (sqrtg (gE R) z)) μ =ᶠ[𝓝 x] fun z => pj z μ * (dE R z)⁻¹ := by
    filter_upwards [(isOpen_ball_dE R).mem_nhds hd] with z hz
    exact pd_lg_gE hR hz μ
  have hp : DifferentiableAt ℝ (fun z => pj z μ) x := differentiable_pj μ x
  have hi : DifferentiableAt ℝ (fun z => (dE R z)⁻¹) x := (differentiable_dE R x).inv hd'
  simp only [pd2]
  rw [pd_eq_of_eventuallyEq hev, pd_mul hp hi, pd_inv_dE R hd', pd_pj]

theorem dE_zero (R : ℝ) : dE R 0 = R ^ 2 := by simp [dE]

theorem pj_zero (μ : Fin 4) : pj (0 : Pt) μ = 0 := by simp [pj]

theorem hE_zero (R : ℝ) (μ ν : Fin 4) : hE R 0 μ ν = sd μ ν := by simp [hE, pj_zero]

theorem G151_zero {R : ℝ} (hR : R ≠ 0) (μ ν : Fin 4) : G151 (gE R) 0 μ ν = -(2 / R ^ 2) * sd μ ν := by
  have hp : 0 < R ^ 2 := by positivity
  have hd : 0 < dE R 0 := by rw [dE_zero]; exact hp
  have e : sd ν μ = sd μ ν := sd_comm ν μ
  simp only [G151, pd_br_gE hd, pd2_lg_gE hR hd, pj_zero, hE_zero, dE_zero, e]
  have h0 : sd (0 : Fin 4) 0 = 1 := by simp [sd]
  have h1 : sd (1 : Fin 4) 1 = 1 := by simp [sd]
  have h2 : sd (2 : Fin 4) 2 = 1 := by simp [sd]
  rw [h0, h1, h2]
  field_simp
  ring

theorem eq151 : Eq151 := by
  refine ⟨fun R => ?_, ?_, fun R μ ν c hR => ?_, fun R μ ν hR => ?_, fun R μ ν hR => G151_zero hR μ ν, ?_⟩
  · ext μ ν
    fin_cases μ <;> fin_cases ν <;> simp [gE, hE, sd, pj, arr151]
  · ext μ ν
    fin_cases μ <;> fin_cases ν <;> simp [flatMetric, arr151, Matrix.diagonal]
  · have hp : 0 < R ^ 2 := by positivity
    have hd : 0 < dE R 0 := by rw [dE_zero]; exact hp
    rw [pd_gE R hd.ne']
    simp [pj_zero]
  · have hp : 0 < R ^ 2 := by positivity
    have hd : 0 < dE R 0 := by rw [dE_zero]; exact hp
    rw [G13_gE hR hd, G151_zero hR, hE_zero]
  · have hd : 0 < dE 1 ![1 / 2, 0, 0, 0] := by
      simp [dE]; norm_num
    have hR : (1 : ℝ) ≠ 0 := one_ne_zero
    have eD : dE 1 ![1 / 2, 0, 0, 0] = 3 / 4 := by simp [dE]; norm_num
    have ep : ∀ c : Fin 4, pj ![1 / 2, 0, 0, 0] c = ![1 / 2, 0, 0, 0] c := fun c => by
      fin_cases c <;> simp [pj]
    have eh : hE 1 ![1 / 2, 0, 0, 0] 0 0 = 4 / 3 := by
      simp [hE, sd, pj]; norm_num
    simp only [G151, pd_br_gE hd, pd2_lg_gE hR hd, G13_gE hR hd, eD, eh, ep]
    simp [sd]
    norm_num

/-! ## `Eq14Det`, `Eq15` -/

theorem eq14Det : Eq14Det := by
  have huniq : ∀ κ lam ρ R : ℝ, 0 < κ → 0 < lam → 0 < R → Rel14 κ ρ lam R →
      ρ = 2 * lam / κ ∧ R = Real.sqrt (1 / lam) := by
    rintro κ lam ρ R hκ hl hR ⟨h1, h2⟩
    refine ⟨?_, ?_⟩
    · field_simp
      linarith
    · have e1 : lam = 1 / R ^ 2 := h1.trans h2
      have e2 : 1 / lam = R ^ 2 := by rw [e1]; field_simp
      rw [e2, Real.sqrt_sq hR.le]
  refine ⟨fun κ lam hκ hl => ?_, huniq, ?_⟩
  · have hs : 0 < Real.sqrt (1 / lam) := Real.sqrt_pos.mpr (by positivity)
    refine ⟨(2 * lam / κ, Real.sqrt (1 / lam)), ⟨hs, ?_, ?_⟩, ?_⟩
    · show lam = κ * (2 * lam / κ) / 2
      field_simp
    · show κ * (2 * lam / κ) / 2 = 1 / Real.sqrt (1 / lam) ^ 2
      rw [Real.sq_sqrt (by positivity)]
      field_simp
    · rintro ⟨ρ, R⟩ ⟨hR, hrel⟩
      obtain ⟨a, b⟩ := huniq κ lam ρ R hκ hl hR hrel
      exact Prod.ext a b
  · rintro κ lam ρ R hl hR ⟨h1, h2⟩
    have : 0 < 1 / R ^ 2 := by positivity
    linarith

theorem eq15 : Eq15 := by
  rintro κ ρ lam R hκ hρ hR ⟨h1, h2⟩
  have hrho : ρ = 2 / (κ * R ^ 2) := by
    field_simp at h2 ⊢
    linarith
  have hpi := Real.pi_pos
  have hc : M15c κ ρ = 4 * Real.pi * R / κ := by
    unfold M15c
    rw [← Real.sqrt_div (by positivity)]
    have e : 32 * Real.pi ^ 2 / (κ ^ 3 * ρ) = (4 * Real.pi * R / κ) ^ 2 := by
      rw [hrho]; field_simp; ring
    rw [e, Real.sqrt_sq (by positivity)]
  have hd : M15d κ ρ = 4 * Real.pi ^ 2 * R / κ := by
    unfold M15d
    have e : 32 / (κ ^ 3 * ρ) = (4 * R / κ) ^ 2 := by
      rw [hrho]; field_simp; ring
    rw [e, Real.sqrt_sq (by positivity)]
    ring
  have ha : M15a ρ R = 4 * Real.pi ^ 2 * R / κ := by
    unfold M15a
    rw [hrho]; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold M15a vol152; ring
  · rw [ha]; unfold M15b; ring
  · rw [hd]; unfold M15b; ring
  · rw [hc, ha]
    intro h
    have h1 : Real.pi = 1 := by
      have hne : 4 * Real.pi * R / κ ≠ 0 := by positivity
      have e : 4 * Real.pi ^ 2 * R / κ = Real.pi * (4 * Real.pi * R / κ) := by ring
      rw [e] at h
      have : (Real.pi - 1) * (4 * Real.pi * R / κ) = 0 := by linarith
      rcases mul_eq_zero.1 this with h2 | h2
      · linarith
      · exact absurd h2 hne
    linarith [Real.pi_gt_three]
  · rw [hc, hd]; ring

/-! ## The flat field with matter -/

theorem pd_comp3 {φ : ℝ → ℝ} {φ' : ℝ} {x : Pt} (h : HasDerivAt φ φ' (x 3)) (c : Fin 4) :
    pd (fun y => φ (y 3)) c x = φ' * (if c = 3 then 1 else 0) := by
  have h2 : HasFDerivAt (fun y : Pt => φ (y 3))
      (φ' • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3) x :=
    h.comp_hasFDerivAt x (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) 3 x)
  simp only [pd, h2.fderiv, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  fin_cases c <;> simp

/-- η_μμ. -/
noncomputable def etaD (a : Fin 4) : ℝ := ![-1, -1, -1, 1] a

/-- The coefficient of 2/x₄ in {μν, τ} of `gDust`. -/
noncomputable def aD (μ ν τ : Fin 4) : ℝ :=
  (if μ = τ ∧ ν = 3 then 1 else 0) + (if ν = τ ∧ μ = 3 then 1 else 0) - (if μ = ν ∧ τ = 3 then etaD μ else 0)

theorem gDust_apply (z : Pt) (μ ν : Fin 4) : gDust z μ ν = if μ = ν then etaD μ * z 3 ^ 4 else 0 := by
  fin_cases μ <;> fin_cases ν <;> simp [gDust, etaD, Matrix.diagonal]

theorem pd_gDust (z : Pt) (a b c : Fin 4) :
    pd (fun y => gDust y a b) c z
      = (if a = b then etaD a * (4 * z 3 ^ 3) else 0) * (if c = 3 then 1 else 0) := by
  simp only [gDust_apply]
  by_cases h : a = b
  · simp only [h, ite_true]
    have := pd_comp3 (x := z) ((hasDerivAt_pow 4 (z 3)).const_mul (etaD b)) c
    simpa using this
  · simp only [h, ite_false, pd_const, zero_mul]

theorem br_gDust (z : Pt) (μ ν α : Fin 4) :
    br gDust μ ν α z = 2 * z 3 ^ 3 *
      ((if μ = α then etaD μ else 0) * (if ν = 3 then 1 else 0)
        + (if ν = α then etaD ν else 0) * (if μ = 3 then 1 else 0)
        - (if μ = ν then etaD μ else 0) * (if α = 3 then 1 else 0)) := by
  simp only [br, pd_gDust]
  fin_cases μ <;> fin_cases ν <;> fin_cases α <;> simp <;> ring

theorem gDust_inv {z : Pt} (hz : z 3 ≠ 0) :
    (gDust z)⁻¹ = Matrix.diagonal ![-(z 3 ^ 4)⁻¹, -(z 3 ^ 4)⁻¹, -(z 3 ^ 4)⁻¹, (z 3 ^ 4)⁻¹] := by
  refine Matrix.inv_eq_right_inv ?_
  simp only [gDust]
  rw [diagonal_mul_diagonal, ← diagonal_one]
  arith_congr
  funext i
  have : z 3 ^ 4 ≠ 0 := pow_ne_zero 4 hz
  fin_cases i <;> simp [this]

theorem gup_gDust {z : Pt} (hz : z 3 ≠ 0) (τ α : Fin 4) :
    gup (gDust z) τ α = if τ = α then etaD τ * (z 3 ^ 4)⁻¹ else 0 := by
  rw [gup_apply, gDust_inv hz]
  fin_cases τ <;> fin_cases α <;> simp [Matrix.diagonal, etaD]

theorem etaD_sq (a : Fin 4) : etaD a * etaD a = 1 := by
  fin_cases a <;> simp [etaD]

theorem aD_table (μ ν τ : Fin 4) :
    etaD τ * ((if μ = τ then etaD μ else 0) * (if ν = 3 then 1 else 0)
      + (if ν = τ then etaD ν else 0) * (if μ = 3 then 1 else 0)
      - (if μ = ν then etaD μ else 0) * (if τ = 3 then 1 else 0)) = aD μ ν τ := by
  fin_cases μ <;> fin_cases ν <;> fin_cases τ <;> simp [etaD, aD]

theorem sum_diag (c : ℝ) (τ : Fin 4) (F : Fin 4 → ℝ) : ∑ α, (if τ = α then c else 0) * F α = c * F τ := by
  simp [ite_mul]

theorem chr23_gDust {z : Pt} (hz : z 3 ≠ 0) (μ ν τ : Fin 4) : chr23 gDust μ ν τ z = 2 / z 3 * aD μ ν τ := by
  simp only [chr23, gup_gDust hz, br_gDust, sum_diag]
  rw [← aD_table μ ν τ]
  generalize ((if μ = τ then etaD μ else 0) * (if ν = 3 then (1 : ℝ) else 0)
    + (if ν = τ then etaD ν else 0) * (if μ = 3 then 1 else 0)
    - (if μ = ν then etaD μ else 0) * (if τ = 3 then 1 else 0)) = W
  field_simp

theorem ne3_ev {z : Pt} (hz : z 3 ≠ 0) : ∀ᶠ y in 𝓝 z, y 3 ≠ 0 :=
  (isOpen_ne_fun (continuous_apply 3) continuous_const).mem_nhds hz

theorem pd_chr_gDust {z : Pt} (hz : z 3 ≠ 0) (μ ν α c : Fin 4) :
    pd (chr23 gDust μ ν α) c z = 2 * aD μ ν α * (-(z 3 ^ 2)⁻¹) * (if c = 3 then 1 else 0) := by
  have hev : chr23 gDust μ ν α =ᶠ[𝓝 z] fun y => 2 * aD μ ν α * (y 3)⁻¹ := by
    filter_upwards [ne3_ev hz] with y hy
    rw [chr23_gDust hy]
    ring
  have key := pd_comp3 (x := z) (φ := fun t => 2 * aD μ ν α * t⁻¹) ((hasDerivAt_inv hz).const_mul _) c
  beta_reduce at key
  rw [pd_eq_of_eventuallyEq hev, key]

theorem sqrtg_gDust (y : Pt) : sqrtg gDust y = y 3 ^ 8 := by
  have e : -(gDust y).det = (y 3 ^ 8) ^ 2 := by
    simp only [gDust, Matrix.det_diagonal, Fin.prod_univ_four]
    simp
    ring
  rw [sqrtg, e, Real.sqrt_sq (by positivity)]

theorem lg_gDust (y : Pt) : Real.log (sqrtg gDust y) = 8 * Real.log (y 3) := by
  rw [sqrtg_gDust, Real.log_pow]
  norm_num

theorem pd_lg_gDust {z : Pt} (hz : z 3 ≠ 0) (c : Fin 4) :
    pd (fun y => Real.log (sqrtg gDust y)) c z = 8 * (z 3)⁻¹ * (if c = 3 then 1 else 0) := by
  have e : (fun y => Real.log (sqrtg gDust y)) = fun y => 8 * Real.log (y 3) := funext lg_gDust
  have key := pd_comp3 (x := z) (φ := fun t => 8 * Real.log t) ((Real.hasDerivAt_log hz).const_mul _) c
  beta_reduce at key
  rw [e, key]

theorem pd2_lg_gDust {z : Pt} (hz : z 3 ≠ 0) (μ ν : Fin 4) :
    pd2 (fun y => Real.log (sqrtg gDust y)) μ ν z
      = 8 * (if μ = 3 then (1 : ℝ) else 0) * (-(z 3 ^ 2)⁻¹) * (if ν = 3 then 1 else 0) := by
  have hev : pd (fun y => Real.log (sqrtg gDust y)) μ =ᶠ[𝓝 z]
      fun y => 8 * (if μ = 3 then (1 : ℝ) else 0) * (y 3)⁻¹ := by
    filter_upwards [ne3_ev hz] with y hy
    rw [pd_lg_gDust hy]
    ring
  have key := pd_comp3 (x := z) (φ := fun t => 8 * (if μ = 3 then (1 : ℝ) else 0) * t⁻¹)
    ((hasDerivAt_inv hz).const_mul _) ν
  beta_reduce at key
  simp only [pd2]
  rw [pd_eq_of_eventuallyEq hev, key]

theorem sum_aD (μ ν : Fin 4) :
    ∑ α, ∑ β, aD μ α β * aD ν β α = if μ = ν then (if μ = 3 then 4 else 2) else 0 := by
  fin_cases μ <;> fin_cases ν <;> simp [Fin.sum_univ_four, aD, etaD] <;> norm_num

theorem G13_gDust {z : Pt} (hz : z 3 ≠ 0) (μ ν : Fin 4) :
    G13 gDust z μ ν = if μ = ν then -6 / z 3 ^ 2 else 0 := by
  have h1 : ∑ α, pd (chr23 gDust μ ν α) α z = 2 * aD μ ν 3 * (-(z 3 ^ 2)⁻¹) := by
    simp only [pd_chr_gDust hz]
    simp
  have h2 : ∑ α, ∑ β, chr23 gDust μ α β z * chr23 gDust ν β α z
      = 4 * (z 3 ^ 2)⁻¹ * ∑ α, ∑ β, aD μ α β * aD ν β α := by
    simp only [chr23_gDust hz, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    field_simp
    ring
  have h3 : ∑ α, chr23 gDust μ ν α z * pd (fun y => Real.log (sqrtg gDust y)) α z
      = 16 * aD μ ν 3 * (z 3 ^ 2)⁻¹ := by
    simp only [chr23_gDust hz, pd_lg_gDust hz]
    simp
    field_simp
    ring
  simp only [G13, R44, S44, h1, h2, h3, sum_aD, pd2_lg_gDust hz]
  fin_cases μ <;> fin_cases ν <;> simp [aD, etaD] <;> field_simp <;> ring

theorem dust_field {κ : ℝ} {z : Pt} (hκ : κ ≠ 0) (hz : z 3 ≠ 0) :
    Field13 κ gDust (Matrix.of (T5b (rhoDust κ z) (uDust z))) z := by
  intro μ ν
  have elow : lowM (gDust z) (Matrix.of (T5b (rhoDust κ z) (uDust z))) μ ν
      = gDust z μ 3 * gDust z ν 3 * (rhoDust κ z * (z 3 ^ 2)⁻¹ * (z 3 ^ 2)⁻¹) := by
    simp [lowM, Fin.sum_univ_four, T5b, uDust]
  have escal : scalM (gDust z) (Matrix.of (T5b (rhoDust κ z) (uDust z)))
      = gDust z 3 3 * (rhoDust κ z * (z 3 ^ 2)⁻¹ * (z 3 ^ 2)⁻¹) := by
    simp [scalM, Fin.sum_univ_four, T5b, uDust]
  rw [G13_gDust hz, rhsM, elow, escal]
  simp only [gDust_apply, rhoDust]
  fin_cases μ <;> fin_cases ν <;> simp [etaD] <;> field_simp <;> ring

theorem eqEnd152 : EqEnd152 := by
  refine ⟨fun R κ ρ x hx => ?_, fun κ ρ hκ hρ => ?_, fun κ lam hκ hl => ?_, fun κ z hκ hz => ?_⟩
  · have hd := ball_dE hx
    have hR := ball_ne hx
    have c0 := field_comp (κ := κ) (ρ := ρ) (lam := 0) hR hd 0 0
    have c3 := field_comp (κ := κ) (ρ := ρ) (lam := 0) hR hd 3 3
    have hp := hE00_pos hd
    rw [hE33] at c3
    simp only [zero_mul, sub_zero] at c0 c3
    norm_num at c0 c3
    constructor
    · have e : 1 / R ^ 2 = 2 / R ^ 2 / 2 := by ring
      constructor
      · intro h
        rw [h, sub_self] at c0
        have := (mul_eq_zero.1 c0.symm).resolve_left hp.ne'
        rw [e]
        linarith
      · intro h
        have : -(2 / R ^ 2) + κ * ρ / 2 = 0 := by rw [e] at h; linarith
        rw [this, mul_zero] at c0
        linarith
    · constructor
      · intro h
        rw [h, sub_self] at c3
        linarith
      · intro h
        have : κ * ρ / 2 = 0 := by rw [h]; ring
        rw [this] at c3
        linarith
  · have hp : 0 < κ * ρ := by positivity
    have hs : 0 < Real.sqrt (κ * ρ) := Real.sqrt_pos.mpr hp
    refine ⟨2 / Real.sqrt (κ * ρ), by positivity, ?_⟩
    rw [div_pow, Real.sq_sqrt hp.le]
    field_simp
    norm_num
  · have hs : 0 < Real.sqrt (1 / lam) := Real.sqrt_pos.mpr (by positivity)
    refine ⟨Real.sqrt (1 / lam), 2 * lam / κ, hs, by positivity, fun x hx => ?_⟩
    rw [field13a_iff (ball_ne hx) (ball_dE hx), rel14_iff]
    constructor
    · show lam = κ * (2 * lam / κ) / 2
      field_simp
    · show κ * (2 * lam / κ) / 2 = 1 / Real.sqrt (1 / lam) ^ 2
      rw [Real.sq_sqrt (by positivity)]
      field_simp
  · have hz' := hz.ne'
    refine ⟨dust_field hκ hz', ?_, fun h => ?_, fun i j => ?_⟩
    · simp only [gDust_apply, etaD, uDust]
      simp
      field_simp
    · unfold rhoDust
      positivity
    · rw [gDust_apply]
      fin_cases i <;> fin_cases j <;> simp [etaD]

/-! # Further lemmas -/

/-! ## The row of p. 151 away from the origin -/

/-- G151 − G13 at the component 11, for q = x₁² + x₂² + x₃², A = R², D = A − q. -/
theorem row151_diff {R : ℝ} {x : Pt} (hR : R ≠ 0) (hd : 0 < dE R x) :
    G151 (gE R) x 0 0 - G13 (gE R) x 0 0
      = -(2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) * (2 * R ^ 2 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) / (R ^ 2 * dE R x ^ 2))
        + (-(R ^ 2) ^ 2 - 5 * R ^ 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) + 2 * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 2)
          / (R ^ 2 * dE R x ^ 3) * x 0 ^ 2 := by
  have hA : R ^ 2 = dE R x + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by unfold dE; ring
  have hA0 : dE R x + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≠ 0 := by rw [← hA]; positivity
  have hD := hd.ne'
  have e0 : pj x 0 = x 0 := by simp [pj]
  have e1 : pj x 1 = x 1 := by simp [pj]
  have e2 : pj x 2 = x 2 := by simp [pj]
  have s00 : sd (0 : Fin 4) 0 = 1 := by simp [sd]
  have s11 : sd (1 : Fin 4) 1 = 1 := by simp [sd]
  have s22 : sd (2 : Fin 4) 2 = 1 := by simp [sd]
  have s10 : sd (1 : Fin 4) 0 = 0 := by simp [sd]
  have s20 : sd (2 : Fin 4) 0 = 0 := by simp [sd]
  simp only [G151, pd_br_gE hd, pd2_lg_gE hR hd, G13_gE hR hd, hE_eq, e0, e1, e2, s00, s11, s22, s10, s20]
  rw [hA]
  generalize dE R x = D at hD hA0 ⊢
  field_simp
  ring

/-- On the axis x₁ = x₂ = x₃ = 0, for every x₄, the row of p. 151 is −(2/R²) δ_μν. -/
theorem G151_axis {R : ℝ} {x : Pt} (hR : R ≠ 0) (h0 : x 0 = 0) (h1 : x 1 = 0) (h2 : x 2 = 0) (μ ν : Fin 4) :
    G151 (gE R) x μ ν = -(2 / R ^ 2) * sd μ ν := by
  have hp : 0 < R ^ 2 := by positivity
  have eD : dE R x = R ^ 2 := by simp [dE, h0, h1, h2]
  have hd : 0 < dE R x := by rw [eD]; exact hp
  have ep : ∀ c : Fin 4, pj x c = 0 := fun c => by fin_cases c <;> simp [pj, h0, h1, h2]
  have eh : ∀ a b : Fin 4, hE R x a b = sd a b := fun a b => by rw [hE_eq, ep a]; simp
  have e : sd ν μ = sd μ ν := sd_comm ν μ
  simp only [G151, pd_br_gE hd, pd2_lg_gE hR hd, ep, eh, eD, e]
  have s0 : sd (0 : Fin 4) 0 = 1 := by simp [sd]
  have s1 : sd (1 : Fin 4) 1 = 1 := by simp [sd]
  have s2 : sd (2 : Fin 4) 2 = 1 := by simp [sd]
  rw [s0, s1, s2]
  field_simp
  ring

/-- The row of p. 151 is the second row of (13) exactly on the axis x₁ = x₂ = x₃ = 0, at every point of the ball. -/
theorem row151_iff {R : ℝ} {x : Pt} (hR : R ≠ 0) (hd : 0 < dE R x) :
    (∀ μ ν : Fin 4, G151 (gE R) x μ ν = G13 (gE R) x μ ν) ↔ x 0 = 0 ∧ x 1 = 0 ∧ x 2 = 0 := by
  constructor
  · intro h
    have hdiff := row151_diff hR hd
    rw [h 0 0, sub_self] at hdiff
    have hA : 0 < R ^ 2 := by positivity
    have hq0 : 0 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by positivity
    have hqA : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < R ^ 2 := by
      have : dE R x = R ^ 2 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := rfl
      linarith
    have hq : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 = 0 := by
      by_contra hne
      have hpos : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := lt_of_le_of_ne hq0 (Ne.symm hne)
      set q := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 with hq_def
      have t1 : 0 < 2 * q * (2 * R ^ 2 - q) / (R ^ 2 * dE R x ^ 2) := by
        have : 0 < 2 * R ^ 2 - q := by linarith
        positivity
      have t2 : (-(R ^ 2) ^ 2 - 5 * R ^ 2 * q + 2 * q ^ 2) / (R ^ 2 * dE R x ^ 3) * x 0 ^ 2 ≤ 0 := by
        have n : -(R ^ 2) ^ 2 - 5 * R ^ 2 * q + 2 * q ^ 2 < 0 := by nlinarith [mul_pos hpos hA, sq_pos_of_pos hA]
        have : (-(R ^ 2) ^ 2 - 5 * R ^ 2 * q + 2 * q ^ 2) / (R ^ 2 * dE R x ^ 3) < 0 :=
          div_neg_of_neg_of_pos n (by positivity)
        exact mul_nonpos_of_nonpos_of_nonneg this.le (by positivity)
      linarith
    have a0 : x 0 ^ 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have a1 : x 1 ^ 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    have a2 : x 2 ^ 2 = 0 := by nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
    exact ⟨pow_eq_zero_iff two_ne_zero |>.1 a0, pow_eq_zero_iff two_ne_zero |>.1 a1,
      pow_eq_zero_iff two_ne_zero |>.1 a2⟩
  · rintro ⟨h0, h1, h2⟩ μ ν
    have ep : ∀ c : Fin 4, pj x c = 0 := fun c => by fin_cases c <;> simp [pj, h0, h1, h2]
    have eh : hE R x μ ν = sd μ ν := by rw [hE_eq, ep μ]; simp
    rw [G151_axis hR h0 h1 h2, G13_gE hR hd, eh]

/-! ## (13a) with a constant field -/

/-- For every λ and ϰ ≠ 0 a constant source solves (13a) on the constant field: T^μν = (λ/ϰ) diag(1, 1, 1, −1). -/
theorem flat_source_witness {κ : ℝ} (lam : ℝ) (hκ : κ ≠ 0) (y : Pt) :
    Field13a κ lam flatMetric (Matrix.diagonal ![lam / κ, lam / κ, lam / κ, -(lam / κ)]) y := by
  intro μ ν
  simp only [of_apply, G13_flat, rhsM, lowM, scalM, flatMetric]
  fin_cases μ <;> fin_cases ν <;> simp [Fin.sum_univ_four, Matrix.diagonal] <;> field_simp <;> ring

/-! ## The hypotheses of `EqCons151` (i) -/

/-- The derivative in x₄ of the coordinate x₄. -/
theorem pd_coord3 (z : Pt) (c : Fin 4) : pd (fun y : Pt => y 3) c z = if c = 3 then 1 else 0 := by
  have key := pd_comp3 (x := z) (φ := fun t => t) (hasDerivAt_id (z 3)) c
  simpa using key

/-- Without ϰ ≠ 0, (13a) on the constant field with C^44 = x₄ holds and (57) fails. -/
theorem eqCons_needs_kappa (z : Pt) :
    Field13a 0 0 flatMetric (Matrix.of fun a b => if a = 3 ∧ b = 3 then z 3 else 0) z
    ∧ divT (mixF flatMetric fun y => Matrix.of fun a b => if a = 3 ∧ b = 3 then y 3 else 0) 3 z
        + 1 / 2 * dgT flatMetric (mixF flatMetric fun y => Matrix.of fun a b => if a = 3 ∧ b = 3 then y 3 else 0) 3 z
      = 1 := by
  refine ⟨fun μ ν => ?_, ?_⟩
  · simp [G13_flat, rhsM]
  · have hm : ∀ a : Fin 4, mixF flatMetric (fun y => Matrix.of fun a b => if a = 3 ∧ b = 3 then y 3 else 0) a 3
        = fun y : Pt => if a = 3 then y 3 else 0 := fun a => by
      funext y
      fin_cases a <;> simp [mixF, flatMetric, Matrix.diagonal]
    have hg : ∀ μ ν : Fin 4, gdu flatMetric 3 z μ ν = 0 := fun μ ν => by
      simp only [gdu, flatMetric]
      exact pd_const _ 3
    have hdg :
        dgT flatMetric (mixF flatMetric fun y => Matrix.of fun a b => if a = 3 ∧ b = 3 then y 3 else 0) 3 z = 0 := by
      simp [dgT, hg]
    rw [hdg]
    simp only [divT, Fin.sum_univ_four, hm]
    simp [pd_const, pd_coord3]

/-- The array of the matter of `EqEnd152` (iv). -/
noncomputable def CDust (κ : ℝ) (y : Pt) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of (T5b (rhoDust κ y) (uDust y))

theorem mix_dust {κ : ℝ} {y : Pt} (hy : y 3 ≠ 0) (a c : Fin 4) :
    mixF gDust (CDust κ) a c y = if a = 3 ∧ c = 3 then 12 / (κ * y 3 ^ 6) else 0 := by
  have h4 : y 3 ^ 4 ≠ 0 := pow_ne_zero 4 hy
  simp only [mixF, CDust, gDust_apply, of_apply, T5b, uDust, rhoDust]
  fin_cases a <;> fin_cases c <;> simp [etaD]
  field_simp

theorem low_dust {κ : ℝ} {y : Pt} (hy : y 3 ≠ 0) (μ ν : Fin 4) :
    Tlow gDust (mixF gDust (CDust κ)) μ ν y = if μ = 3 ∧ ν = 3 then 12 / (κ * y 3 ^ 2) else 0 := by
  simp only [Tlow, mix_dust hy, gDust_apply]
  fin_cases μ <;> fin_cases ν <;> simp [etaD]
  field_simp

theorem gdu_dust33 {z : Pt} (hz : z 3 ≠ 0) : gdu gDust 3 z 3 3 = -(4 / z 3 ^ 5) := by
  have hev : (fun y => gup (gDust y) 3 3) =ᶠ[𝓝 z] fun y => (fun t : ℝ => (t ^ 4)⁻¹) (y 3) := by
    filter_upwards [ne3_ev hz] with y hy
    rw [gup_gDust hy]
    simp [etaD]
  have h4 : z 3 ^ 4 ≠ 0 := pow_ne_zero 4 hz
  have key := pd_comp3 (x := z) (φ := fun t : ℝ => (t ^ 4)⁻¹) ((hasDerivAt_pow 4 (z 3)).inv h4) 3
  simp only [gdu]
  rw [pd_eq_of_eventuallyEq hev, key]
  simp
  field_simp

/-- Without √−g = 1, (57) fails for the field `gDust`, which satisfies (13a) with λ = 0 (`EqEnd152` (iv)). -/
theorem dust_needs_unimodular {κ : ℝ} {z : Pt} (hκ : κ ≠ 0) (hz : z 3 ≠ 0) :
    divT (mixF gDust (CDust κ)) 3 z + 1 / 2 * dgT gDust (mixF gDust (CDust κ)) 3 z = -96 / (κ * z 3 ^ 7) := by
  have hev3 : mixF gDust (CDust κ) 3 3 =ᶠ[𝓝 z] fun y => (fun t : ℝ => 12 / κ * (t ^ 6)⁻¹) (y 3) := by
    filter_upwards [ne3_ev hz] with y hy
    rw [mix_dust hy]
    simp
    field_simp
  have h6 : z 3 ^ 6 ≠ 0 := pow_ne_zero 6 hz
  have key := pd_comp3 (x := z) (φ := fun t : ℝ => 12 / κ * (t ^ 6)⁻¹)
    (((hasDerivAt_pow 6 (z 3)).inv h6).const_mul _) 3
  have hevo : ∀ a : Fin 4, a ≠ 3 → mixF gDust (CDust κ) a 3 =ᶠ[𝓝 z] fun _ => 0 := fun a ha => by
    filter_upwards [ne3_ev hz] with y hy
    rw [mix_dust hy]
    simp [ha]
  have hd : divT (mixF gDust (CDust κ)) 3 z = -72 / (κ * z 3 ^ 7) := by
    simp only [divT, Fin.sum_univ_four]
    rw [pd_eq_of_eventuallyEq (hevo 0 (by decide)), pd_eq_of_eventuallyEq (hevo 1 (by decide)),
      pd_eq_of_eventuallyEq (hevo 2 (by decide)), pd_eq_of_eventuallyEq hev3, pd_const, pd_const, pd_const, key]
    simp
    field_simp
    ring
  have hg : dgT gDust (mixF gDust (CDust κ)) 3 z = -48 / (κ * z 3 ^ 7) := by
    simp only [dgT, low_dust hz, Fin.sum_univ_four]
    simp [gdu_dust33 hz]
    field_simp
    ring
  rw [hd, hg]
  field_simp
  ring

/-- In the chart of (12), where √−g ≠ 1, the array (6) is covariantly conserved at every point of the ball. -/
theorem T6_cons_ansatz {R : ℝ} {x : Pt} (ρ : ℝ) (hR : R ≠ 0) (hd : 0 < dE R x) (μ : Fin 4) :
    div41T (gE R) (mixF (gE R) fun _ => T6 ρ) μ x = 0 := by
  have hm : ∀ a c : Fin 4, mixF (gE R) (fun _ => T6 ρ) a c = fun _ => if a = 3 ∧ c = 3 then ρ else 0 := fun a c => by
    funext z
    have h3 : ∀ b : Fin 4, gE R z 3 b = if b = 3 then 1 else 0 := fun b => by
      fin_cases b <;> simp [gE, hE, sd, pj]
    simp only [mixF, T6]
    fin_cases a <;> fin_cases c <;> simp [Fin.sum_univ_four, h3]
  have hp3 : pj x 3 = 0 := by simp [pj]
  have hc3 : ∀ a b : Fin 4, chr23 (gE R) a b 3 x = 0 := fun a b => by
    rw [chr23_gE hR hd.ne', hp3]; simp
  have hc4 : ∀ a c : Fin 4, chr23 (gE R) a 3 c x = 0 := fun a c => by
    rw [chr23_gE hR hd.ne', hE_3]; simp
  simp only [div41T, ext39, of_apply, hm, pd_const, Fin.sum_univ_four, hc3, hc4]
  fin_cases μ <;> simp

/-! ## The guards of `Eq13a` -/

/-- `J.det ≠ 0` is needed in `Eq13a` (ii): for J = 0 the primed relation holds and the unprimed does not. -/
theorem eq13a_needs_detJ :
    Alg13a 0 0 (Matrix.of (cov2 0 1)) (Matrix.of (cov2 0 0)) (Matrix.of (contra2 0 0)) ∧
      ¬ Alg13a 0 0 (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 0 := by
  refine ⟨fun μ ν => ?_, fun h => ?_⟩
  · simp [cov2, rhsM]
  · have := h 0 0
    simp [rhsM] at this

/-- `g.det ≠ 0` is needed in `Eq13a` (iii): for g = diag(1, 1, 1, 0), ϰ = 0, λ = 1, G = g the first form holds, the
second does not. -/
theorem eq13a_needs_det_g (T : Matrix (Fin 4) (Fin 4) ℝ) :
    Alg13a 0 1 (Matrix.diagonal ![1, 1, 1, 0]) (Matrix.diagonal ![1, 1, 1, 0]) T ∧
      ¬ AlgEin 0 (-2 * 1) (Matrix.diagonal ![1, 1, 1, 0]) (Matrix.diagonal ![1, 1, 1, 0]) T := by
  refine ⟨fun μ ν => ?_, fun h => ?_⟩
  · simp [rhsM]
  · have h00 := h 0 0
    have hg : ∀ a b : Fin 4, gup (Matrix.diagonal ![(1 : ℝ), 1, 1, 0]) a b = 0 := fun a b => by
      simp [gup, Matrix.det_diagonal, Fin.prod_univ_four]
    simp [hg] at h00

/-! ## `EqGleich151`: the whole inner product -/

/-- The reflections preserve the inner product of (9), so they restrict to isometries of the metric induced on (10). -/
theorem house_inner (p q ξ η : Fin 4 → ℝ) : ∑ i, house p q ξ i * house p q η i = ∑ i, ξ i * η i := by
  have hb : ∀ u v : Fin 4 → ℝ, 2 * ∑ i, u i * v i = sumSq (u + v) - sumSq u - sumSq v := fun u v => by
    simp [sumSq, Fin.sum_univ_four]
    ring
  have h1 := eqGleich151.1
  have hl := eqGleich151.2.1 p q ξ η 1 1
  simp only [one_smul] at hl
  have e := hb (house p q ξ) (house p q η)
  rw [← hl, h1, h1, h1, ← hb] at e
  linarith

/-! ## The guards of the numbers -/

theorem volInt_even (R : ℝ) : volInt (-R) = volInt R := by
  have h : gam11 (-R) = gam11 R := by
    funext ξ μ ν
    simp only [gam11, neg_sq]
  simp only [volInt, h, neg_sq]

/-- `EqVol152` (ii) needs R > 0: at R = −1 the integral is 2π² and the printed expression −2π². -/
theorem volInt_neg_one : volInt (-1) = 2 * Real.pi ^ 2 ∧ vol152 (-1) = -(2 * Real.pi ^ 2) := by
  constructor
  · rw [volInt_even, volInt_eq (by norm_num : (0 : ℝ) < 1)]
    simp [vol152]
  · simp [vol152]
    norm_num

/-- `Eq14Det` needs R ≠ 0: (14) holds at ϰ = 1, ρ = λ = R = 0, by 1/0 = 0. -/
theorem rel14_zero_radius : Rel14 1 0 0 0 := by
  simp [Rel14]

/-- `EqEnd152` (iv): ϰ ≠ 0 alone does not make the density positive. -/
theorem rhoDust_neg {κ : ℝ} {z : Pt} (hκ : κ < 0) (hz : 0 < z 3) : rhoDust κ z < 0 := by
  unfold rhoDust
  exact div_neg_of_pos_of_neg (by norm_num) (mul_neg_of_neg_of_pos hκ (by positivity))

end Einstein1917.Kosmologie
