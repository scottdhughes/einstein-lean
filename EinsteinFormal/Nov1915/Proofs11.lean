import EinsteinFormal.Nov1915.Statements11
import EinsteinFormal.Nov1915.Proofs9

/-!
# Proofs of the statements for (5) of p. 834 and the light deflection, *Erklärung der Perihelbewegung des Merkur* (18
November 1915)

Proves `EinsteinFormal.Nov1915.Statements11`:
* (5): Σ g w w for w = (γn, 1) is (1 − α/r) − γ²(1 + α(x·n)²/r³) by `g4b_norm` (leg 9), and (1 − α/r) − γ² for the
  earlier field; solve for γ ≥ 0. First order: the derivative of √ at 1;
* the two integrals: antiderivatives y/(Δρ) and y³/(3Δρ³) with their limits ±1/Δ, ±1/(3Δ) at ±∞
  (`MeasureTheory.integral_of_hasDerivAt_of_tendsto`), integrability by domination by 1/(Δ² + y²);
* the Huygens deflections: at (Δ, y, 0, 0), ∂/∂x₁ of the first-order speeds is (α/2)(Δ/ρ³ + 3Δy²/ρ⁵) and (α/2)Δ/ρ³,
  integrated with the two integrals: 2α/Δ and α/Δ;
* the cross-check by (7): the α-derivative at 0 of the x₁ component of (7)'s right side along (0, 1, 0, 1) is
  Γ^1_22′ + Γ^1_44′ from (6a), (6b) (leg 8) for (4b), and Γ^1_44′ for the earlier field, whose Christoffel symbols
  are computed here as leg 8 did for (4b); integrated: −2/Δ and −1/Δ.
-/


namespace Einstein1915.Nov18

open Einstein1915.Nov4

/-! ## (5) and the speed of light to first order -/

/-- Σ gOld w w = (1 − α/r) w₄² − (w₁² + w₂² + w₃²), the analogue of `g4b_norm`. -/
theorem gOld_norm (α : ℝ) (x v : Pt) :
    ∑ μ, ∑ ν, gOld α x μ ν * v μ * v ν = (1 - α / rr x) * v 3 ^ 2 - u2 v := by
  simp [Fin.sum_univ_four, gOld, u2]
  ring

theorem u2_rayVel (γ : ℝ) (n : Pt) : u2 (rayVel γ n) = γ ^ 2 * u2 n := by
  simp [u2, rayVel]; ring

theorem xv_rayVel (x n : Pt) (γ : ℝ) : xv x (rayVel γ n) = γ * xv x n := by
  simp [xv, rayVel]; ring

theorem rr_nonneg (x : Pt) : 0 ≤ rr x := Real.sqrt_nonneg _

theorem eq5 : Eq5 := by
  intro α x n γ hn hα hr hγ
  have h3 : rayVel γ n 3 = 1 := by simp [rayVel]
  have hD : 0 < 1 + α * xv x n ^ 2 / rr x ^ 3 := by
    have : 0 ≤ α * xv x n ^ 2 / rr x ^ 3 := by
      have := rr_nonneg x
      positivity
    linarith
  constructor
  · rw [g4b_norm, u2_rayVel, xv_rayVel, h3, hn]
    constructor
    · intro h
      have hsq : γ ^ 2 = (1 - α / rr x) / (1 + α * xv x n ^ 2 / rr x ^ 3) := by
        rw [eq_div_iff hD.ne']
        linear_combination -h
      rw [c5, ← hsq, Real.sqrt_sq hγ]
    · intro h
      have hsq : γ ^ 2 = (1 - α / rr x) / (1 + α * xv x n ^ 2 / rr x ^ 3) := by
        rw [h, c5, Real.sq_sqrt (div_nonneg hr hD.le)]
      rw [eq_div_iff hD.ne'] at hsq
      linear_combination -hsq
  · rw [gOld_norm, u2_rayVel, h3, hn]
    constructor
    · intro h
      have hsq : γ ^ 2 = 1 - α / rr x := by linear_combination -h
      rw [cOld, ← hsq, Real.sqrt_sq hγ]
    · intro h
      have hsq : γ ^ 2 = 1 - α / rr x := by rw [h, cOld, Real.sq_sqrt hr]
      linear_combination -hsq

theorem eq5First : Eq5First := by
  intro x n
  have hc0 : c5 0 x n = 1 := by simp [c5]
  have ho0 : cOld 0 x = 1 := by simp [cOld]
  refine ⟨hc0, ?_, ho0, ?_, fun α => ⟨?_, ?_⟩⟩
  · have hN : HasDerivAt (fun α : ℝ => 1 - α / rr x) (-(1 / rr x)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).div_const (rr x)).const_sub 1
    have hD : HasDerivAt (fun α : ℝ => 1 + α * xv x n ^ 2 / rr x ^ 3) (xv x n ^ 2 / rr x ^ 3) 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (xv x n ^ 2)).div_const (rr x ^ 3)).const_add 1
    have hQ := hN.div hD (by simp)
    have hS := hQ.sqrt (by simp)
    convert hS using 1
    · funext a; simp only [c5, Pi.div_apply]
    · by_cases hr : rr x = 0
      · simp [hr]
      · simp
        field_simp
        ring
  · have hN : HasDerivAt (fun α : ℝ => 1 - α / rr x) (-(1 / rr x)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).div_const (rr x)).const_sub 1
    have hS := hN.sqrt (by simp)
    convert hS using 1
    · funext a; simp only [cOld]
    · simp
      ring
  · rw [hc0, c5first]; ring
  · rw [ho0, cOldFirst]; ring

theorem eqDouble_of (hN : EqDeflection) (hO : EqDeflectionOld) : EqDouble := by
  intro α Δ hΔ
  rw [(hN α Δ hΔ).2.2, (hO α Δ hΔ).2.2]
  ring

/-- For the direction e₂ of the ray, `c5` is the √(−g₄₄/g₂₂) of the 1916 *Grundlage*, § 22 (CPAE 6 Doc. 30, p. 199),
exactly. -/
theorem c5_e2_grundlage (α : ℝ) (x : Pt) : c5 α x e2 = Real.sqrt (-(g4b α x 3 3) / g4b α x 1 1) := by
  rw [c5]
  congr 1
  simp [g4b, xv, e2]
  rw [← neg_div_neg_eq]
  congr 1 <;> ring

/-- The deflection of `EqDeflection` differs from the earlier one of `EqDeflectionOld` whenever α ≠ 0. -/
theorem deflection_ne_old (hN : EqDeflection) (hO : EqDeflectionOld) (α Δ : ℝ) (hΔ : 0 < Δ) (hα : α ≠ 0) :
    huygens (fun x => c5first α x e2) Δ ≠ huygens (fun x => cOldFirst α x) Δ := by
  rw [(hN α Δ hΔ).2.2, (hO α Δ hΔ).2.2]
  intro h
  field_simp at h
  exact hα (by linarith)

/-! ## The two integrals -/

open Filter

noncomputable def rayRho (Δ y : ℝ) : ℝ := Real.sqrt (Δ ^ 2 + y ^ 2)

lemma rayRho_pos {Δ : ℝ} (hΔ : 0 < Δ) (y : ℝ) : 0 < rayRho Δ y := by
  unfold rayRho
  exact Real.sqrt_pos.2 (by positivity)

lemma rayRho_sq {Δ : ℝ} (hΔ : 0 < Δ) (y : ℝ) :
    rayRho Δ y ^ 2 = Δ ^ 2 + y ^ 2 := by
  unfold rayRho
  exact Real.sq_sqrt (by positivity)

lemma rayRho_ge {Δ : ℝ} (hΔ : 0 < Δ) (y : ℝ) :
    Δ ≤ rayRho Δ y := by
  have hr := rayRho_pos hΔ y
  have hs := rayRho_sq hΔ y
  nlinarith [sq_nonneg y]

lemma rayRho_deriv {Δ : ℝ} (hΔ : 0 < Δ) (y : ℝ) :
    HasDerivAt (rayRho Δ) (y / rayRho Δ y) y := by
  have hq : Δ ^ 2 + y ^ 2 ≠ 0 := by positivity
  have hp : HasDerivAt (fun z : ℝ => Δ ^ 2 + z ^ 2) (2 * y) y := by
    convert ((hasDerivAt_id y).pow 2).const_add (Δ ^ 2) using 1
    · ext z; simp
    · simp [mul_comm]
  have h := (Real.hasDerivAt_sqrt hq).comp y hp
  convert h using 1
  · rfl
  · dsimp [rayRho]
    field_simp

lemma rayRatio_deriv {Δ : ℝ} (hΔ : 0 < Δ) (y : ℝ) :
    HasDerivAt (fun z => z / rayRho Δ z) (Δ ^ 2 / rayRho Δ y ^ 3) y := by
  have hr := rayRho_pos hΔ y
  have hs := rayRho_sq hΔ y
  have h := (hasDerivAt_id y).div (rayRho_deriv hΔ y) hr.ne'
  convert h using 1
  · rfl
  · simp only [id_eq, one_mul]
    field_simp
    nlinarith [hs]

lemma rayRatio_tendsto_top {Δ : ℝ} (hΔ : 0 < Δ) :
    Filter.Tendsto (fun y : ℝ => y / rayRho Δ y) Filter.atTop (nhds 1) := by
  have hsmall : Filter.Tendsto (fun y : ℝ => Δ ^ 2 / y ^ 2) Filter.atTop (nhds 0) := by
    simpa using (tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop (by norm_num : (2 : ℕ) ≠ 0)) :
        Filter.Tendsto (fun y : ℝ => Δ ^ 2 / y ^ 2) Filter.atTop (nhds 0))
  have hsum : Filter.Tendsto (fun y : ℝ => 1 + Δ ^ 2 / y ^ 2)
      Filter.atTop (nhds 1) := by
    simpa using (tendsto_const_nhds.add hsmall :
      Filter.Tendsto (fun y : ℝ => 1 + Δ ^ 2 / y ^ 2) Filter.atTop (nhds (1 + 0)))
  have hroot : Filter.Tendsto (fun y : ℝ => Real.sqrt (1 + Δ ^ 2 / y ^ 2))
      Filter.atTop (nhds 1) := by
    simpa only [Function.comp_def, Real.sqrt_one] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hsum
  have hquot : Filter.Tendsto (fun y : ℝ => 1 / Real.sqrt (1 + Δ ^ 2 / y ^ 2))
      Filter.atTop (nhds 1) := by
    simpa only [one_div, inv_one] using hroot.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  apply hquot.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
  have hy0 : y ≠ 0 := ne_of_gt hy
  have harg : Δ ^ 2 + y ^ 2 = y ^ 2 * (1 + Δ ^ 2 / y ^ 2) := by
    field_simp
    ring
  have hden : Real.sqrt (1 + Δ ^ 2 / y ^ 2) ≠ 0 := by positivity
  simp only [rayRho, harg, Real.sqrt_mul (sq_nonneg y), Real.sqrt_sq_eq_abs,
    abs_of_pos hy]
  field_simp

lemma rayRatio_tendsto_bot {Δ : ℝ} (hΔ : 0 < Δ) :
    Filter.Tendsto (fun y : ℝ => y / rayRho Δ y) Filter.atBot (nhds (-1)) := by
  have h := (rayRatio_tendsto_top hΔ).comp tendsto_neg_atBot_atTop
  have hn : Filter.Tendsto (fun y : ℝ => -((-y) / rayRho Δ (-y)))
      Filter.atBot (nhds (-1)) := h.neg
  convert hn using 1
  ext y
  simp [rayRho, div_eq_mul_inv]

lemma rayBase_integrable {Δ : ℝ} (hΔ : 0 < Δ) :
    MeasureTheory.Integrable (fun y : ℝ => (Δ ^ 2 + y ^ 2)⁻¹) := by
  have hΔ0 : Δ ≠ 0 := hΔ.ne'
  have h := (integrable_inv_one_add_mul_sq (b := Δ⁻¹) (inv_ne_zero hΔ0)).const_mul
    ((Δ⁻¹) ^ 2)
  apply h.congr
  filter_upwards [] with y
  have h₁ : 1 + (Δ⁻¹ * y) ^ 2 ≠ 0 := by positivity
  have h₂ : Δ ^ 2 + y ^ 2 ≠ 0 := by positivity
  field_simp

lemma rayFirst_integrable {Δ : ℝ} (hΔ : 0 < Δ) :
    MeasureTheory.Integrable (fun y : ℝ => Δ / rayRho Δ y ^ 3) := by
  have hc : Continuous (rayRho Δ) := by unfold rayRho; fun_prop
  apply (rayBase_integrable hΔ).mono'
  · exact (continuous_const.div (hc.pow 3)
      (fun y => pow_ne_zero 3 (rayRho_pos hΔ y).ne')).aestronglyMeasurable
  · filter_upwards [] with y
    have hr := rayRho_pos hΔ y
    have hg := rayRho_ge hΔ y
    have hs := rayRho_sq hΔ y
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hΔ.le (pow_nonneg hr.le _))]
    have hb : Δ / rayRho Δ y ^ 3 ≤ 1 / rayRho Δ y ^ 2 := by
      apply (div_le_div_iff₀ (pow_pos hr 3) (pow_pos hr 2)).2
      nlinarith [mul_nonneg (sub_nonneg.mpr hg) (sq_nonneg (rayRho Δ y))]
    simpa only [one_div, hs] using hb

lemma raySecond_integrable {Δ : ℝ} (hΔ : 0 < Δ) :
    MeasureTheory.Integrable (fun y : ℝ => Δ * y ^ 2 / rayRho Δ y ^ 5) := by
  have hc : Continuous (rayRho Δ) := by unfold rayRho; fun_prop
  apply (rayBase_integrable hΔ).mono'
  · exact ((continuous_const.mul (continuous_id.pow 2)).div (hc.pow 5)
      (fun y => pow_ne_zero 5 (rayRho_pos hΔ y).ne')).aestronglyMeasurable
  · filter_upwards [] with y
    have hr := rayRho_pos hΔ y
    have hs := rayRho_sq hΔ y
    have hy : y ^ 2 ≤ rayRho Δ y ^ 2 := by rw [hs]; nlinarith [sq_nonneg Δ]
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (mul_nonneg hΔ.le (sq_nonneg y))
      (pow_nonneg hr.le _))]
    have hb : Δ * y ^ 2 / rayRho Δ y ^ 5 ≤ Δ / rayRho Δ y ^ 3 := by
      calc
        Δ * y ^ 2 / rayRho Δ y ^ 5 ≤ Δ * rayRho Δ y ^ 2 / rayRho Δ y ^ 5 := by
          gcongr
        _ = Δ / rayRho Δ y ^ 3 := by field_simp
    have hb' : Δ / rayRho Δ y ^ 3 ≤ (Δ ^ 2 + y ^ 2)⁻¹ := by
      have hg := rayRho_ge hΔ y
      have h₀ : Δ / rayRho Δ y ^ 3 ≤ 1 / rayRho Δ y ^ 2 := by
        apply (div_le_div_iff₀ (pow_pos hr 3) (pow_pos hr 2)).2
        nlinarith [mul_nonneg (sub_nonneg.mpr hg) (sq_nonneg (rayRho Δ y))]
      simpa only [one_div, hs] using h₀
    exact hb.trans hb'

lemma rayFirst_deriv {Δ : ℝ} (hΔ : 0 < Δ) (y : ℝ) :
    HasDerivAt (fun z => (1 / Δ) * (z / rayRho Δ z))
      (Δ / rayRho Δ y ^ 3) y := by
  have h := (rayRatio_deriv hΔ y).const_mul (1 / Δ)
  convert h using 1
  field_simp

lemma raySecond_deriv {Δ : ℝ} (hΔ : 0 < Δ) (y : ℝ) :
    HasDerivAt (fun z => (1 / (3 * Δ)) * (z / rayRho Δ z) ^ 3)
      (Δ * y ^ 2 / rayRho Δ y ^ 5) y := by
  have h := ((rayRatio_deriv hΔ y).pow 3).const_mul (1 / (3 * Δ))
  convert h using 1
  norm_num
  field_simp

theorem eqRayIntegrals : EqRayIntegrals := by
  intro Δ hΔ
  have htop₁ : Tendsto (fun y : ℝ => (1 / Δ) * (y / rayRho Δ y)) atTop
      (nhds (1 / Δ)) := by
    simpa using (rayRatio_tendsto_top hΔ).const_mul (1 / Δ)
  have hbot₁ : Tendsto (fun y : ℝ => (1 / Δ) * (y / rayRho Δ y)) atBot
      (nhds (-(1 / Δ))) := by
    simpa using (rayRatio_tendsto_bot hΔ).const_mul (1 / Δ)
  have htop₂ : Tendsto (fun y : ℝ => (1 / (3 * Δ)) * (y / rayRho Δ y) ^ 3)
      atTop (nhds (1 / (3 * Δ))) := by
    simpa using ((rayRatio_tendsto_top hΔ).pow 3).const_mul (1 / (3 * Δ))
  have hbot₂ : Tendsto (fun y : ℝ => (1 / (3 * Δ)) * (y / rayRho Δ y) ^ 3)
      atBot (nhds (-(1 / (3 * Δ)))) := by
    convert ((rayRatio_tendsto_bot hΔ).pow 3).const_mul (1 / (3 * Δ)) using 1
    ring_nf
  have hv₁ : (∫ y : ℝ, Δ / rayRho Δ y ^ 3) = 2 / Δ := by
    have h := MeasureTheory.integral_of_hasDerivAt_of_tendsto
      (rayFirst_deriv hΔ) (rayFirst_integrable hΔ) hbot₁ htop₁
    have heq : 1 / Δ - -(1 / Δ) = 2 / Δ := by ring
    simpa only [heq] using h
  have hv₂ : (∫ y : ℝ, Δ * y ^ 2 / rayRho Δ y ^ 5) = 2 / (3 * Δ) := by
    have h := MeasureTheory.integral_of_hasDerivAt_of_tendsto
      (raySecond_deriv hΔ) (raySecond_integrable hΔ) hbot₂ htop₂
    have heq : 1 / (3 * Δ) - -(1 / (3 * Δ)) = 2 / (3 * Δ) := by ring
    simpa only [heq] using h
  exact ⟨by simpa only [rayRho] using rayFirst_integrable hΔ,
    by simpa only [rayRho] using hv₁,
    by simpa only [rayRho] using raySecond_integrable hΔ,
    by simpa only [rayRho] using hv₂⟩

/-! ## The Huygens deflections 2α/Δ and α/Δ -/

open Einstein1915.Nov4 MeasureTheory

theorem rr_pl (Δ y : ℝ) :
    rr (pl Δ y) = Real.sqrt (Δ ^ 2 + y ^ 2) := by
  simp [rr, pl]

theorem rr_pl_ne (Δ y : ℝ) (hΔ : 0 < Δ) : rr (pl Δ y) ≠ 0 := by
  rw [rr_pl]
  exact ne_of_gt (Real.sqrt_pos.2 (by positivity))

theorem c5first_h4 (α : ℝ) :
    (fun x => c5first α x e2) =
      (fun x => 1 + α / 2 * (h4 x 3 3 + h4 x 1 1)) := by
  funext x
  simp [c5first, h4, xv, e2, xs, tt, div_eq_mul_inv]
  ring

theorem cOldFirst_h4 (α : ℝ) :
    (fun x => cOldFirst α x) = (fun x => 1 + α / 2 * h4 x 3 3) := by
  funext x
  simp [cOldFirst, h4, xs, tt, div_eq_mul_inv]
  ring

theorem diff_c5first_pl (α Δ y : ℝ) (hΔ : 0 < Δ) :
    DifferentiableAt ℝ (fun x => c5first α x e2) (pl Δ y) := by
  have hx := rr_pl_ne Δ y hΔ
  have h33 : DifferentiableAt ℝ (fun x => h4 x 3 3) (pl Δ y) :=
    (contDiffAt_h4 hx 3 3).differentiableAt (by norm_num)
  have h11 : DifferentiableAt ℝ (fun x => h4 x 1 1) (pl Δ y) :=
    (contDiffAt_h4 hx 1 1).differentiableAt (by norm_num)
  rw [c5first_h4]
  exact (differentiableAt_const 1).add ((h33.add h11).const_mul (α / 2))

theorem diff_cOldFirst_pl (α Δ y : ℝ) (hΔ : 0 < Δ) :
    DifferentiableAt ℝ (fun x => cOldFirst α x) (pl Δ y) := by
  have hx := rr_pl_ne Δ y hΔ
  have h33 : DifferentiableAt ℝ (fun x => h4 x 3 3) (pl Δ y) :=
    (contDiffAt_h4 hx 3 3).differentiableAt (by norm_num)
  rw [cOldFirst_h4]
  exact (differentiableAt_const 1).add (h33.const_mul (α / 2))

theorem pd_c5first_pl (α Δ y : ℝ) (hΔ : 0 < Δ) :
    pd (fun x => c5first α x e2) 0 (pl Δ y) =
      α / 2 * (Δ / Real.sqrt (Δ ^ 2 + y ^ 2) ^ 3 +
        3 * (Δ * y ^ 2 / Real.sqrt (Δ ^ 2 + y ^ 2) ^ 5)) := by
  have hx := rr_pl_ne Δ y hΔ
  have h33 : DifferentiableAt ℝ (fun x => h4 x 3 3) (pl Δ y) :=
    (contDiffAt_h4 hx 3 3).differentiableAt (by norm_num)
  have h11 : DifferentiableAt ℝ (fun x => h4 x 1 1) (pl Δ y) :=
    (contDiffAt_h4 hx 1 1).differentiableAt (by norm_num)
  have hsum : DifferentiableAt ℝ
      (fun x : Pt => h4 x 3 3 + h4 x 1 1) (pl Δ y) := h33.add h11
  have hmul : DifferentiableAt ℝ
      (fun x : Pt => α / 2 * (h4 x 3 3 + h4 x 1 1)) (pl Δ y) :=
    hsum.const_mul (α / 2)
  rw [c5first_h4]
  rw [pd_add (differentiableAt_const 1) hmul 0,
    pd_const_mul hsum (α / 2) 0, pd_add h33 h11 0,
    pd_h4 hx 0 3 3, pd_h4 hx 0 1 1]
  simp only [pd_const, zero_add, Dh]
  rw [rr_pl]
  simp [tt, ee, xs, pl, div_eq_mul_inv]
  ring_nf
  simp

theorem pd_cOldFirst_pl (α Δ y : ℝ) (hΔ : 0 < Δ) :
    pd (fun x => cOldFirst α x) 0 (pl Δ y) =
      α / 2 * (Δ / Real.sqrt (Δ ^ 2 + y ^ 2) ^ 3) := by
  have hx := rr_pl_ne Δ y hΔ
  have h33 : DifferentiableAt ℝ (fun x => h4 x 3 3) (pl Δ y) :=
    (contDiffAt_h4 hx 3 3).differentiableAt (by norm_num)
  rw [cOldFirst_h4]
  rw [pd_add (differentiableAt_const 1) (h33.const_mul (α / 2)) 0,
    pd_const_mul h33 (α / 2) 0, pd_h4 hx 0 3 3]
  simp only [pd_const, zero_add, Dh]
  rw [rr_pl]
  simp [tt, ee, xs, pl, div_eq_mul_inv]

theorem eqDeflection_of (hR : EqRayIntegrals) : EqDeflection := by
  intro α Δ hΔ
  obtain ⟨hi1, hv1, hi2, hv2⟩ := hR Δ hΔ
  have hfun : (fun y : ℝ => pd (fun x => c5first α x e2) 0 (pl Δ y)) =
      (fun y => α / 2 * (Δ / Real.sqrt (Δ ^ 2 + y ^ 2) ^ 3) +
        (3 * α / 2) * (Δ * y ^ 2 / Real.sqrt (Δ ^ 2 + y ^ 2) ^ 5)) := by
    funext y
    rw [pd_c5first_pl α Δ y hΔ]
    ring
  refine ⟨fun y => diff_c5first_pl α Δ y hΔ, ?_, ?_⟩
  · rw [hfun]
    exact (hi1.const_mul (α / 2)).add (hi2.const_mul (3 * α / 2))
  · unfold huygens
    rw [hfun, integral_add (hi1.const_mul (α / 2)) (hi2.const_mul (3 * α / 2)),
      integral_const_mul, integral_const_mul, hv1, hv2]
    field_simp [ne_of_gt hΔ]
    ring

theorem eqDeflectionOld_of (hR : EqRayIntegrals) : EqDeflectionOld := by
  intro α Δ hΔ
  obtain ⟨hi1, hv1, _, _⟩ := hR Δ hΔ
  have hfun : (fun y : ℝ => pd (fun x => cOldFirst α x) 0 (pl Δ y)) =
      (fun y => α / 2 * (Δ / Real.sqrt (Δ ^ 2 + y ^ 2) ^ 3)) := by
    funext y
    exact pd_cOldFirst_pl α Δ y hΔ
  refine ⟨fun y => diff_cOldFirst_pl α Δ y hΔ, ?_, ?_⟩
  · rw [hfun]
    exact hi1.const_mul (α / 2)
  · unfold huygens
    rw [hfun, integral_const_mul, hv1]
    field_simp [ne_of_gt hΔ]

/-! ## The cross-check by the equation of motion (7) -/

theorem motion_rr_pl (Δ y : ℝ) :
    rr (pl Δ y) = Real.sqrt (Δ ^ 2 + y ^ 2) := by
  simp [rr, pl]

theorem motion_rr_pl_ne {Δ : ℝ} (hΔ : 0 < Δ) (y : ℝ) : rr (pl Δ y) ≠ 0 := by
  rw [motion_rr_pl]
  exact ne_of_gt (Real.sqrt_pos.2 (by positivity : 0 < Δ ^ 2 + y ^ 2))

theorem motion_rhs7_g4b (x : Pt) (hx : rr x ≠ 0) (α : ℝ) :
    rhs7 (g4b α) x u24 0 = Γ (g4b α) 1 1 0 x + Γ (g4b α) 3 3 0 x := by
  have h13 : Γ (g4b α) 1 3 0 x = 0 := Γ_odd α hx 1 3 0 (by decide)
  have h31 : Γ (g4b α) 3 1 0 x = 0 := Γ_odd α hx 3 1 0 (by decide)
  simp [rhs7, Fin.sum_univ_four, u24, h13, h31]

theorem motion_deriv_g4b (x : Pt) (hx : rr x ≠ 0) :
    HasDerivAt (fun α => rhs7 (g4b α) x u24 0)
      (-(3 / 2) * x 0 / rr x ^ 3 + (3 / 2) * x 1 ^ 2 * x 0 / rr x ^ 5) 0 := by
  have hA : HasDerivAt (fun α => Γ (g4b α) 1 1 0 x)
      (-(x 0 / rr x ^ 3 - 3 / 2 * (x 1 * x 1 * x 0) / rr x ^ 5)) 0 := by
    simpa using (eq6a x hx 1 1 0 (by decide) (by decide) (by decide)).2
  have hB : HasDerivAt (fun α => Γ (g4b α) 3 3 0 x)
      (-(1 / 2) * x 0 / rr x ^ 3) 0 := (eq6b x hx).1 0 (by decide) |>.2.2.1
  convert hA.add hB using 1
  · ext α; exact motion_rhs7_g4b x hx α
  · ring

noncomputable def motion_hOld (x : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => -(tt μ ν / rr x)

noncomputable def motion_DOld (x : Pt) (c μ ν : Fin 4) : ℝ :=
  tt μ ν * xs x c / rr x ^ 3

theorem motion_gOld_eq (α : ℝ) (x : Pt) :
    gOld α x = eta4 + α • motion_hOld x := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [gOld, eta4, motion_hOld, tt, Matrix.add_apply]; ring

theorem motion_gOld_zero (x : Pt) : gOld 0 x = eta4 := by
  rw [motion_gOld_eq, zero_smul, add_zero]

theorem motion_gOld_apply (α : ℝ) (x : Pt) (μ ν : Fin 4) :
    gOld α x μ ν = eta4 μ ν + α * motion_hOld x μ ν := by
  rw [motion_gOld_eq]
  simp [Matrix.add_apply, Matrix.smul_apply]

theorem motion_pd_hOld {x : Pt} (hx : rr x ≠ 0) (c μ ν : Fin 4) :
    pd (fun y => motion_hOld y μ ν) c x = motion_DOld x c μ ν := by
  by_cases h : μ = 3 ∧ ν = 3
  · rcases h with ⟨rfl, rfl⟩
    have he : (fun y => motion_hOld y 3 3) = (fun y => h4 y 3 3) := by
      funext y; simp [motion_hOld, h4, tt, xs]
    rw [he, pd_h4 hx]
    simp [motion_DOld, Dh, tt, ee, xs]
  · have ht : tt μ ν = 0 := by simp [tt, h]
    have he : (fun y => motion_hOld y μ ν) = (fun _ => 0) := by
      funext y; simp [motion_hOld, ht]
    rw [he, pd_const]
    simp [motion_DOld, ht]

theorem motion_pd_gOld (α : ℝ) {x : Pt} (hx : rr x ≠ 0) (c μ ν : Fin 4) :
    pd (fun y => gOld α y μ ν) c x = α * motion_DOld x c μ ν := by
  have hr : DifferentiableAt ℝ rr x :=
    (contDiffAt_rr hx).differentiableAt (by norm_num)
  have hd : DifferentiableAt ℝ (fun y => motion_hOld y μ ν) x := by
    change DifferentiableAt ℝ (fun y => -(tt μ ν / rr y)) x
    exact (differentiableAt_div_fun (differentiableAt_const _) hr hx).neg
  simp only [motion_gOld_apply]
  rw [pd_add (differentiableAt_const _) (hd.const_mul α), pd_const,
    pd_const_mul hd, motion_pd_hOld hx]
  ring

theorem motion_jD_gOld (α : ℝ) {x : Pt} (hx : rr x ≠ 0) :
    jD (gOld α) x = α • motion_DOld x := by
  funext c μ ν
  simp only [jD, Pi.smul_apply, smul_eq_mul]
  exact motion_pd_gOld α hx c μ ν

theorem motion_Γ_gOld (α : ℝ) {x : Pt} (hx : rr x ≠ 0) (μ ν σ : Fin 4) :
    Γ (gOld α) μ ν σ x = α * jΓ (gOld α x)⁻¹ (motion_DOld x) μ ν σ := by
  have h : Γ (gOld α) μ ν σ x = jΓ (gOld α x)⁻¹ (jD (gOld α) x) μ ν σ := rfl
  rw [h, motion_jD_gOld α hx, jΓ_smul]

theorem motion_inv_old_cont (x : Pt) (i j : Fin 4) :
    ContinuousAt (fun α : ℝ => (gOld α x)⁻¹ i j) 0 := by
  have hM : Continuous (fun α : ℝ => gOld α x) := by
    simp only [motion_gOld_eq]
    fun_prop
  have hdet : (gOld 0 x).det = -1 := by
    rw [motion_gOld_zero]
    simp [eta4, Matrix.det_diagonal, Fin.prod_univ_four]
  have hR : ContinuousAt Ring.inverse (gOld 0 x).det := by
    rw [hdet]
    exact NormedRing.inverse_continuousAt (Units.mk0 (-1 : ℝ) (by norm_num))
  have h1 : ContinuousAt (fun α : ℝ => (gOld α x)⁻¹) 0 :=
    ContinuousAt.comp (f := fun α : ℝ => gOld α x)
      (continuousAt_matrix_inv (gOld 0 x) hR) hM.continuousAt
  exact (continuous_id.matrix_elem i j).continuousAt.comp
    (f := fun α : ℝ => (gOld α x)⁻¹) h1

theorem motion_G_old_cont (x : Pt) (μ ν σ : Fin 4) :
    ContinuousAt (fun α => jΓ (gOld α x)⁻¹ (motion_DOld x) μ ν σ) 0 := by
  simp only [jΓ]
  exact (tendsto_finsetSum _ (fun a _ =>
    (motion_inv_old_cont x σ a).mul continuousAt_const)).neg

theorem motion_rhs7_four (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt) :
    rhs7 g x u24 0 =
      Γ g 1 1 0 x + Γ g 1 3 0 x + Γ g 3 1 0 x + Γ g 3 3 0 x := by
  simp [rhs7, Fin.sum_univ_four, u24]
  ring

theorem motion_deriv_old (x : Pt) (hx : rr x ≠ 0) :
    HasDerivAt (fun α => rhs7 (gOld α) x u24 0) (-(1 / 2) * x 0 / rr x ^ 3) 0 := by
  let G : ℝ → ℝ := fun α =>
    jΓ (gOld α x)⁻¹ (motion_DOld x) 1 1 0 +
    jΓ (gOld α x)⁻¹ (motion_DOld x) 1 3 0 +
    jΓ (gOld α x)⁻¹ (motion_DOld x) 3 1 0 +
    jΓ (gOld α x)⁻¹ (motion_DOld x) 3 3 0
  have heq (α : ℝ) : rhs7 (gOld α) x u24 0 = α * G α := by
    rw [motion_rhs7_four]
    simp only [motion_Γ_gOld α hx]
    dsimp [G]
    ring
  have hcont : ContinuousAt G 0 := by
    dsimp [G]
    exact (((motion_G_old_cont x 1 1 0).add (motion_G_old_cont x 1 3 0)).add
      (motion_G_old_cont x 3 1 0)).add (motion_G_old_cont x 3 3 0)
  convert ray_deriv heq hcont using 1
  dsimp [G]
  rw [motion_gOld_zero, eta4_inv]
  simp [jΓ, jbr, motion_DOld, tt, xs, eta4, Fin.sum_univ_four]
  ring

theorem motion_deriv_g4b_pl {Δ : ℝ} (hΔ : 0 < Δ) (y : ℝ) :
    deriv (fun α => rhs7 (g4b α) (pl Δ y) u24 0) 0 =
      -(3 / 2) * (Δ / Real.sqrt (Δ ^ 2 + y ^ 2) ^ 3) +
        (3 / 2) * (Δ * y ^ 2 / Real.sqrt (Δ ^ 2 + y ^ 2) ^ 5) := by
  rw [(motion_deriv_g4b (pl Δ y) (motion_rr_pl_ne hΔ y)).deriv]
  simp only [motion_rr_pl]
  simp [pl]
  ring

theorem motion_deriv_old_pl {Δ : ℝ} (hΔ : 0 < Δ) (y : ℝ) :
    deriv (fun α => rhs7 (gOld α) (pl Δ y) u24 0) 0 =
      -(1 / 2) * (Δ / Real.sqrt (Δ ^ 2 + y ^ 2) ^ 3) := by
  rw [(motion_deriv_old (pl Δ y) (motion_rr_pl_ne hΔ y)).deriv]
  simp only [motion_rr_pl]
  simp [pl]
  ring

theorem eqDeflectionMotion_of (hR : EqRayIntegrals) : EqDeflectionMotion := by
  intro Δ hΔ
  rcases hR Δ hΔ with ⟨hI1, hV1, hI2, hV2⟩
  let f1 : ℝ → ℝ := fun y => Δ / Real.sqrt (Δ ^ 2 + y ^ 2) ^ 3
  let f2 : ℝ → ℝ := fun y => Δ * y ^ 2 / Real.sqrt (Δ ^ 2 + y ^ 2) ^ 5
  change MeasureTheory.Integrable f1 at hI1
  change (∫ y, f1 y) = 2 / Δ at hV1
  change MeasureTheory.Integrable f2 at hI2
  change (∫ y, f2 y) = 2 / (3 * Δ) at hV2
  have heq4b : (fun y => deriv (fun α => rhs7 (g4b α) (pl Δ y) u24 0) 0) =
      fun y => -(3 / 2) * f1 y + (3 / 2) * f2 y := by
    funext y
    exact motion_deriv_g4b_pl hΔ y
  have heqOld : (fun y => deriv (fun α => rhs7 (gOld α) (pl Δ y) u24 0) 0) =
      fun y => -(1 / 2) * f1 y := by
    funext y
    exact motion_deriv_old_pl hΔ y
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro y
    exact (motion_deriv_g4b (pl Δ y) (motion_rr_pl_ne hΔ y)).differentiableAt
  · rw [heq4b]
    exact (hI1.const_mul (-(3 / 2))).add (hI2.const_mul (3 / 2))
  · rw [heq4b, MeasureTheory.integral_add (hI1.const_mul (-(3 / 2)))
      (hI2.const_mul (3 / 2)), MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const_mul, hV1, hV2]
    field_simp [ne_of_gt hΔ]
    ring
  · intro y
    exact (motion_deriv_old (pl Δ y) (motion_rr_pl_ne hΔ y)).differentiableAt
  · rw [heqOld]
    exact hI1.const_mul (-(1 / 2))
  · rw [heqOld, MeasureTheory.integral_const_mul, hV1]
    field_simp [ne_of_gt hΔ]

/-! ## The statements -/

theorem eqDeflection : EqDeflection := eqDeflection_of eqRayIntegrals

theorem eqDeflectionOld : EqDeflectionOld := eqDeflectionOld_of eqRayIntegrals

theorem eqDouble : EqDouble := eqDouble_of eqDeflection eqDeflectionOld

theorem eqDeflectionMotion : EqDeflectionMotion := eqDeflectionMotion_of eqRayIntegrals

end Einstein1915.Nov18
