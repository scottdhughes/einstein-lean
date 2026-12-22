import EinsteinFormal.Core.ArithCongr
import EinsteinFormal.Kosmologie1917.Statements59
import EinsteinFormal.Kosmologie1917.Proofs48

/-!
# Proofs for *Kosmologische Betrachtungen zur allgemeinen Relativitätstheorie* (1917), § 1, pp. 142–143, leg 59

The proof of `EqShells143` (`Statements59.lean`).
-/

set_option autoImplicit false

open Einstein1915.Nov4 (Pt)
open Einstein1915.Nov18 (rr)
open Einstein1916.Grundlage (lap3)
open Filter Topology MeasureTheory
open scoped ContDiff

namespace Einstein1917.Kosmologie

/-! ## The step function `shT` and its derivative `shTp` -/

/-- The denominator inside the arctangent is positive for y > 1/2. -/
theorem shD_pos (y t : ℝ) (hy : 1 / 2 < y) : 0 < y - (y - 1) * Real.cos t := by
  have h1 := Real.neg_one_le_cos t
  have h2 := Real.cos_le_one t
  rcases le_total y 1 with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : (0 : ℝ) ≤ 1 + Real.cos t)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h) (by linarith : (0 : ℝ) ≤ 1 - Real.cos t)]

/-- y² − 2y(y − 1) cos t + (y − 1)² is the squared denominator plus the squared numerator of the arctangent. -/
theorem shE_eq (y t : ℝ) :
    y ^ 2 - 2 * y * (y - 1) * Real.cos t + (y - 1) ^ 2
      = (y - (y - 1) * Real.cos t) ^ 2 + ((y - 1) * Real.sin t) ^ 2 := by
  linear_combination (-(y - 1) ^ 2) * Real.sin_sq_add_cos_sq t

theorem shE_pos (y t : ℝ) (hy : 1 / 2 < y) : 0 < y ^ 2 - 2 * y * (y - 1) * Real.cos t + (y - 1) ^ 2 := by
  rw [shE_eq]
  have := shD_pos y t hy
  positivity

/-- The algebra of the derivative, with s and c for the sine and cosine. -/
theorem shT_alg (y s c : ℝ) (hy : y ≠ 0) (hD : y - (y - 1) * c ≠ 0)
    (hE : y ^ 2 - 2 * y * (y - 1) * c + (y - 1) ^ 2 ≠ 0) (hsc : s ^ 2 + c ^ 2 = 1) :
    2 * y⁻¹ + 2 * (1 / (1 + ((y - 1) * s / (y - (y - 1) * c)) ^ 2)
        * (((1 * s + (y - 1) * (c * (2 * y⁻¹))) * (y - (y - 1) * c)
            - (y - 1) * s * (1 - (1 * c + (y - 1) * (-s * (2 * y⁻¹))))) / (y - (y - 1) * c) ^ 2))
      = 2 * (2 * y - 1 + y * s) / (y * (y ^ 2 - 2 * y * (y - 1) * c + (y - 1) ^ 2)) := by
  set u := y⁻¹ with hud
  have hu : y * u = 1 := mul_inv_cancel₀ hy
  set D := y - (y - 1) * c with hDd
  set E := y ^ 2 - 2 * y * (y - 1) * c + (y - 1) ^ 2 with hEd
  have h1 : 1 + ((y - 1) * s / D) ^ 2 = E / D ^ 2 := by
    rw [div_pow, eq_div_iff (pow_ne_zero 2 hD), add_mul, div_mul_cancel₀ _ (pow_ne_zero 2 hD)]
    rw [hDd, hEd]
    linear_combination ((y - 1) ^ 2) * hsc
  have hP : (1 * s + (y - 1) * (c * (2 * u))) * D - (y - 1) * s * (1 - (1 * c + (y - 1) * (-s * (2 * u))))
      = s + 2 * (y - 1) * c - 2 * (y - 1) ^ 2 * u := by
    rw [hDd]
    linear_combination (2 * (y - 1) * c) * hu - (2 * (y - 1) ^ 2 * u) * hsc
  rw [h1, hP, one_div_div]
  have h2 : D ^ 2 / E * ((s + 2 * (y - 1) * c - 2 * (y - 1) ^ 2 * u) / D ^ 2)
      = (s + 2 * (y - 1) * c - 2 * (y - 1) ^ 2 * u) / E := by
    field_simp
  have h3 : 2 * (2 * y - 1 + y * s) / (y * E) = 2 * (2 * y - 1 + y * s) * u / E := by
    rw [hud]
    field_simp
  rw [h2, h3, eq_div_iff hE, add_mul, mul_assoc 2 (_ / E) E, div_mul_cancel₀ _ hE]
  rw [hEd]
  linear_combination (-(4 * (y - 1) * c + 2 * s)) * hu

/-- `shTp` is the derivative of `shT` for y > 1/2. -/
theorem shT_hasDerivAt (y : ℝ) (hy : 1 / 2 < y) : HasDerivAt shT (shTp y) y := by
  have hy0 : y ≠ 0 := by linarith
  have ht : HasDerivAt (fun y : ℝ => 2 * Real.log y) (2 * y⁻¹) y := (Real.hasDerivAt_log hy0).const_mul 2
  have hs := ht.sin
  have hc := ht.cos
  have hnum := ((hasDerivAt_id y).sub_const 1).mul hs
  have hden := (hasDerivAt_id y).sub (((hasDerivAt_id y).sub_const 1).mul hc)
  have hD := shD_pos y (2 * Real.log y) hy
  have hq := (hnum.div hden hD.ne').arctan
  have hT := ht.add (hq.const_mul 2)
  have hE := shE_pos y (2 * Real.log y) hy
  convert hT using 1
  · rfl
  · rw [shTp]
    exact (shT_alg y _ _ hy0 hD.ne' hE.ne' (Real.sin_sq_add_cos_sq _)).symm

theorem shTp_pos (y : ℝ) (hy : 1 ≤ y) : 0 < shTp y := by
  unfold shTp
  apply div_pos
  · rcases eq_or_lt_of_le hy with rfl | h
    · simp
    · have := Real.neg_one_le_sin (2 * Real.log y)
      nlinarith
  · exact mul_pos (by linarith) (shE_pos y _ (by linarith))

/-! ## The radial functions -/

theorem shH_hasDerivAt (r : ℝ) : HasDerivAt shH (r ^ 2 * (3 + r ^ 2) / (1 + r ^ 2) ^ 2) r := by
  have h2 : (1 : ℝ) + r ^ 2 ≠ 0 := by positivity
  have h := (hasDerivAt_pow 3 r).div ((hasDerivAt_pow 2 r).const_add 1) h2
  convert h using 1
  · rfl
  · arith_congr
    ring

theorem shH_eq (r : ℝ) : shH r = r - r / (1 + r ^ 2) := by
  unfold shH
  have h2 : (1 : ℝ) + r ^ 2 ≠ 0 := by positivity
  field_simp
  ring

theorem shH_nonneg (r : ℝ) (hr : 0 ≤ r) : 0 ≤ shH r := by
  unfold shH
  positivity

theorem shH_le (r : ℝ) (hr : 0 ≤ r) : shH r ≤ r := by
  rw [shH_eq]
  have : 0 ≤ r / (1 + r ^ 2) := by positivity
  linarith

theorem shH_gt (r : ℝ) (hr : -(1 / 2) < r) : -(1 / 2) < shH r := by
  rcases le_total 0 r with h | h
  · linarith [shH_nonneg r h]
  · rw [shH_eq]
    have : r / (1 + r ^ 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg h (by positivity)
    linarith

/-- `shellRho r` r² is the derivative of `shellN`, for r > −1/2. -/
theorem shellN_hasDerivAt (r : ℝ) (hr : -(1 / 2) < r) : HasDerivAt shellN (shellRho r * r ^ 2) r := by
  have hy : 1 / 2 < 1 + shH r := by linarith [shH_gt r hr]
  have h := (shT_hasDerivAt (1 + shH r) hy).comp r ((shH_hasDerivAt r).const_add 1)
  have h2 : (1 : ℝ) + r ^ 2 ≠ 0 := by positivity
  convert h using 1
  · rfl
  · unfold shellRho
    field_simp

theorem shellN_zero : shellN 0 = 0 := by
  simp [shellN, shH, shT]

/-! ## Continuity -/

theorem shTp_continuousOn : ContinuousOn shTp (Set.Ici 1) := by
  have hlog : ContinuousOn (fun y : ℝ => 2 * Real.log y) (Set.Ici 1) :=
    continuousOn_const.mul (Real.continuousOn_log.mono fun y hy => by
      have : (1 : ℝ) ≤ y := hy
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith)
  have hsin : ContinuousOn (fun y : ℝ => Real.sin (2 * Real.log y)) (Set.Ici 1) :=
    Real.continuous_sin.comp_continuousOn hlog
  have hcos : ContinuousOn (fun y : ℝ => Real.cos (2 * Real.log y)) (Set.Ici 1) :=
    Real.continuous_cos.comp_continuousOn hlog
  show ContinuousOn (fun y : ℝ => 2 * (2 * y - 1 + y * Real.sin (2 * Real.log y))
    / (y * (y ^ 2 - 2 * y * (y - 1) * Real.cos (2 * Real.log y) + (y - 1) ^ 2))) (Set.Ici 1)
  refine ContinuousOn.div ?_ ?_ ?_
  · exact continuousOn_const.mul
      (((continuousOn_const.mul continuousOn_id).sub continuousOn_const).add (continuousOn_id.mul hsin))
  · exact continuousOn_id.mul ((((continuousOn_id.pow 2).sub
      (((continuousOn_const.mul continuousOn_id).mul (continuousOn_id.sub continuousOn_const)).mul hcos)).add
      ((continuousOn_id.sub continuousOn_const).pow 2)))
  · intro y hy
    have h1 : (1 : ℝ) ≤ y := hy
    exact (mul_pos (by linarith) (shE_pos y _ (by linarith))).ne'

theorem shH_continuous : Continuous shH := by
  show Continuous fun r : ℝ => r ^ 3 / (1 + r ^ 2)
  exact (continuous_pow 3).div (continuous_const.add (continuous_pow 2)) (fun r => by positivity)

theorem shellRho_continuousOn : ContinuousOn shellRho (Set.Ici 0) := by
  have h1 : ContinuousOn (fun r : ℝ => shTp (1 + shH r)) (Set.Ici 0) :=
    shTp_continuousOn.comp (continuous_const.add shH_continuous).continuousOn (fun r hr => by
      have := shH_nonneg r hr
      show (1 : ℝ) ≤ 1 + shH r
      linarith)
  show ContinuousOn (fun r : ℝ => shTp (1 + shH r) * (3 + r ^ 2) / (1 + r ^ 2) ^ 2) (Set.Ici 0)
  exact (h1.mul (continuous_const.add (continuous_pow 2)).continuousOn).div
    ((continuous_const.add (continuous_pow 2)).pow 2).continuousOn (fun r _ => by positivity)

theorem shellRho_pos (r : ℝ) (hr : 0 ≤ r) : 0 < shellRho r := by
  unfold shellRho
  have := shTp_pos (1 + shH r) (by linarith [shH_nonneg r hr])
  positivity

theorem shellN_continuousOn : ContinuousOn shellN (Set.Ioi (-(1 / 2))) :=
  fun r hr => (shellN_hasDerivAt r hr).continuousAt.continuousWithinAt

theorem shellG_continuousOn : ContinuousOn (fun s : ℝ => shellN s / s ^ 2) (Set.Ioi 0) :=
  (shellN_continuousOn.mono (fun s (hs : (0 : ℝ) < s) => (by show -(1 / 2) < s; linarith))).div
    (continuous_pow 2).continuousOn (fun s (hs : (0 : ℝ) < s) => pow_ne_zero 2 hs.ne')

/-! ## The potential and its two derivatives -/

theorem shellPot_hasDerivAt (K r : ℝ) (hr : 0 < r) :
    HasDerivAt (shellPot K) (4 * Real.pi * K * (shellN r / r ^ 2)) r := by
  have hsub : Set.uIcc 1 r ⊆ Set.Ioi 0 := fun s hs => lt_of_lt_of_le (lt_min one_pos hr) hs.1
  have hint : IntervalIntegrable (fun s : ℝ => shellN s / s ^ 2) volume 1 r :=
    (shellG_continuousOn.mono hsub).intervalIntegrable
  have hmeas := ContinuousOn.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioi shellG_continuousOn r hr
  have hcont : ContinuousAt (fun s : ℝ => shellN s / s ^ 2) r :=
    shellG_continuousOn.continuousAt (isOpen_Ioi.mem_nhds hr)
  exact (intervalIntegral.integral_hasDerivAt_right hint hmeas hcont).const_mul (4 * Real.pi * K)

theorem shellG_hasDerivAt (r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun s : ℝ => shellN s / s ^ 2)
      ((shellRho r * r ^ 2 * r ^ 2 - shellN r * (2 * r)) / (r ^ 2) ^ 2) r := by
  have h := (shellN_hasDerivAt r (by linarith)).div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr.ne')
  exact h.congr_deriv (by norm_num)

/-! ## The clauses of `EqShells143` -/

theorem eqShells_poisson (K : ℝ) (x : Pt) (hx : rr x ≠ 0) :
    lap3 (fun z => shellPot K (rr z)) x = 4 * Real.pi * K * shellRho (rr x) := by
  have hr : 0 < rr x := lt_of_le_of_ne (Real.sqrt_nonneg _ : 0 ≤ rr x) (Ne.symm hx)
  have h1 : ∀ᶠ s in 𝓝 (rr x), HasDerivAt (shellPot K) (4 * Real.pi * K * (shellN s / s ^ 2)) s :=
    Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hr) (fun s hs => shellPot_hasDerivAt K s hs)
  have h2 := (shellG_hasDerivAt (rr x) hr).const_mul (4 * Real.pi * K)
  rw [lap3_radial_of (shellPot K) (fun s => 4 * Real.pi * K * (shellN s / s ^ 2)) _ x hx h1 h2]
  field_simp
  ring

theorem eqShells_contDiff (K : ℝ) : ContDiffOn ℝ 2 (shellPot K) (Set.Ioi 0) := by
  have hopen : IsOpen (Set.Ioi (0 : ℝ)) := isOpen_Ioi
  have hd1 : DifferentiableOn ℝ (shellPot K) (Set.Ioi 0) :=
    fun r hr => (shellPot_hasDerivAt K r hr).differentiableAt.differentiableWithinAt
  have hg' : ∀ r, 0 < r → HasDerivAt (fun s : ℝ => 4 * Real.pi * K * (shellN s / s ^ 2))
      (4 * Real.pi * K * ((shellRho r * r ^ 2 * r ^ 2 - shellN r * (2 * r)) / (r ^ 2) ^ 2)) r :=
    fun r hr => (shellG_hasDerivAt r hr).const_mul _
  have hcg' : ContinuousOn (fun r : ℝ =>
      4 * Real.pi * K * ((shellRho r * r ^ 2 * r ^ 2 - shellN r * (2 * r)) / (r ^ 2) ^ 2)) (Set.Ioi 0) := by
    have hρ := shellRho_continuousOn.mono Set.Ioi_subset_Ici_self
    have hN := shellN_continuousOn.mono (fun s (hs : (0 : ℝ) < s) => (by show -(1 / 2) < s; linarith))
    exact continuousOn_const.mul
      ((((hρ.mul (continuous_pow 2).continuousOn).mul (continuous_pow 2).continuousOn).sub
        (hN.mul (continuous_const.mul continuous_id).continuousOn)).div
        ((continuous_pow 2).pow 2).continuousOn
        (fun r (hr : (0 : ℝ) < r) => pow_ne_zero 2 (pow_ne_zero 2 hr.ne')))
  have hg1 : ContDiffOn ℝ (0 + 1) (fun s : ℝ => 4 * Real.pi * K * (shellN s / s ^ 2)) (Set.Ioi 0) := by
    refine (contDiffOn_succ_iff_deriv_of_isOpen hopen).2
      ⟨fun r hr => (hg' r hr).differentiableAt.differentiableWithinAt, ?_, ?_⟩
    · intro h
      simp at h
    · exact contDiffOn_zero.2 (hcg'.congr fun r hr => (hg' r hr).deriv)
  have h11 : ContDiffOn ℝ (1 + 1) (shellPot K) (Set.Ioi 0) := by
    refine (contDiffOn_succ_iff_deriv_of_isOpen hopen).2 ⟨hd1, ?_, ?_⟩
    · intro h
      simp at h
    · have hg1' : ContDiffOn ℝ 1 (fun s : ℝ => 4 * Real.pi * K * (shellN s / s ^ 2)) (Set.Ioi 0) := by
        simpa using hg1
      exact hg1'.congr fun r hr => (shellPot_hasDerivAt K r hr).deriv
  exact h11

theorem eqShells_gauss (K r : ℝ) (hr : 0 < r) :
    r ^ 2 * deriv (shellPot K) r = K * ∫ s in (0 : ℝ)..r, 4 * Real.pi * s ^ 2 * shellRho s := by
  have hI : ∫ s in (0 : ℝ)..r, shellRho s * s ^ 2 = shellN r - shellN 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro s hs
      rw [Set.uIcc_of_le hr.le] at hs
      exact shellN_hasDerivAt s (by linarith [hs.1])
    · apply ContinuousOn.intervalIntegrable
      refine (shellRho_continuousOn.mul (continuous_pow 2).continuousOn).mono ?_
      intro s hs
      rw [Set.uIcc_of_le hr.le] at hs
      exact hs.1
  have h4 : ∫ s in (0 : ℝ)..r, 4 * Real.pi * s ^ 2 * shellRho s
      = 4 * Real.pi * ∫ s in (0 : ℝ)..r, shellRho s * s ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun s _ => by ring)
  rw [(shellPot_hasDerivAt K r hr).deriv, h4, hI, shellN_zero]
  field_simp
  ring

theorem shT_le (y : ℝ) : shT y ≤ 2 * Real.log y + Real.pi := by
  unfold shT
  have := Real.arctan_lt_pi_div_two
    ((y - 1) * Real.sin (2 * Real.log y) / (y - (y - 1) * Real.cos (2 * Real.log y)))
  linarith

theorem shT_ge (y : ℝ) : 2 * Real.log y - Real.pi ≤ shT y := by
  unfold shT
  have := Real.neg_pi_div_two_lt_arctan
    ((y - 1) * Real.sin (2 * Real.log y) / (y - (y - 1) * Real.cos (2 * Real.log y)))
  linarith

/-- For s ≥ 1 the mass function is at most 10 √s in absolute value. -/
theorem shellN_bound (s : ℝ) (hs : 1 ≤ s) : |shellN s| ≤ 10 * Real.sqrt s := by
  have hs0 : 0 < s := by linarith
  have hh0 := shH_nonneg s hs0.le
  have hh1 := shH_le s hs0.le
  have hsq : 1 ≤ Real.sqrt s := by
    rw [show (1 : ℝ) = Real.sqrt 1 from Real.sqrt_one.symm]
    exact Real.sqrt_le_sqrt hs
  have hlog0 : 0 ≤ Real.log (1 + shH s) := Real.log_nonneg (by linarith)
  have hlog1 : Real.log (1 + shH s) ≤ 2 * Real.sqrt s := by
    have h1 : Real.log (1 + shH s) ≤ Real.log (2 * s) := Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log (2 * s) = Real.log 2 + Real.log s := Real.log_mul (by norm_num) hs0.ne'
    have h3 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have h4 : Real.log s ≤ 2 * (Real.sqrt s - 1) := by
      have h5 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hs0)
      rw [Real.log_sqrt hs0.le] at h5
      linarith
    linarith
  have hpi := Real.pi_le_four
  have hpi0 := Real.pi_pos
  have hle := shT_le (1 + shH s)
  have hge := shT_ge (1 + shH s)
  rw [abs_le]
  constructor
  · show -(10 * Real.sqrt s) ≤ shT (1 + shH s)
    linarith
  · show shT (1 + shH s) ≤ 10 * Real.sqrt s
    linarith

theorem shellG_integrableOn : IntegrableOn (fun s : ℝ => shellN s / s ^ 2) (Set.Ioi 1) := by
  have hb : IntegrableOn (fun s : ℝ => 10 * s ^ ((1 / 2 : ℝ) - 2)) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul 10
  refine Integrable.mono' hb ((shellG_continuousOn.mono
    (fun s (hs : (1 : ℝ) < s) => (by show (0 : ℝ) < s; linarith))).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun s hs => ?_)
  have hs1 : (1 : ℝ) < s := hs
  have hs0 : 0 < s := by linarith
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hs0 2), Real.rpow_sub hs0, Real.rpow_two,
    ← Real.sqrt_eq_rpow, ← mul_div_assoc]
  gcongr
  exact shellN_bound s hs1.le

theorem eqShells_limit (K : ℝ) : ∃ L : ℝ, Tendsto (shellPot K) atTop (𝓝 L) := by
  refine ⟨4 * Real.pi * K * ∫ s in Set.Ioi (1 : ℝ), shellN s / s ^ 2, ?_⟩
  exact (intervalIntegral_tendsto_integral_Ioi 1 shellG_integrableOn tendsto_id).const_mul _

theorem eqShells_width (n : ℕ) (hn : 1 ≤ n) (r : ℝ) (h1 : Real.exp (Real.pi * n) - 3 / 4 ≤ r)
    (h2 : r ≤ Real.exp (Real.pi * n) - 1 / 2) : 1 / 2 ≤ shellRho r * r ^ 2 := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hπ := Real.pi_gt_three
  have hYpos : 0 < Real.exp (Real.pi * n) := Real.exp_pos _
  have hlogY : Real.log (Real.exp (Real.pi * n)) = Real.pi * n := Real.log_exp _
  have hY8 : 8 ≤ Real.exp (Real.pi * n) := by
    have h3 : (3 : ℝ) ≤ Real.pi * n := by nlinarith
    have he : Real.exp 3 ≤ Real.exp (Real.pi * n) := Real.exp_le_exp.2 h3
    have e2 : 2 ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have h8 : (8 : ℝ) ≤ Real.exp 3 := by
      have h : Real.exp 3 = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add]
        norm_num
      have h4 : 4 ≤ Real.exp 1 * Real.exp 1 := by nlinarith
      rw [h]
      nlinarith
    linarith
  generalize Real.exp (Real.pi * n) = Y at h1 h2 hYpos hlogY hY8
  have hr7 : 7 ≤ r := by linarith
  have hrr : r / (1 + r ^ 2) ≤ 1 / 4 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hyY : Y ≤ 1 + shH r := by
    rw [shH_eq]
    linarith
  have hyY2 : 1 + shH r ≤ Y + 1 / 2 := by linarith [shH_le r (by linarith)]
  have hrho : shellRho r * r ^ 2 = shTp (1 + shH r) * ((3 + r ^ 2) * r ^ 2 / (1 + r ^ 2) ^ 2) := by
    unfold shellRho
    ring
  generalize 1 + shH r = y at hyY hyY2 hrho
  have hypos : 0 < y := by linarith
  have hθ0 : 0 ≤ 2 * Real.log y - n * (2 * Real.pi) := by
    have := Real.log_le_log hYpos hyY
    linarith
  have hθ1 : 2 * Real.log y - n * (2 * Real.pi) ≤ 1 / Y := by
    have h := Real.log_le_sub_one_of_pos (div_pos hypos hYpos)
    rw [Real.log_div hypos.ne' hYpos.ne', hlogY] at h
    have h' : 2 * (y / Y - 1) ≤ 1 / Y := by
      rw [div_sub_one hYpos.ne', ← mul_div_assoc, div_le_div_iff₀ hYpos hYpos]
      nlinarith
    linarith
  have hsin : Real.sin (2 * Real.log y) = Real.sin (2 * Real.log y - n * (2 * Real.pi)) := by
    have : 2 * Real.log y = (2 * Real.log y - n * (2 * Real.pi)) + n * (2 * Real.pi) := by ring
    rw [this, Real.sin_add_nat_mul_two_pi]
    ring_nf
  have hcos : Real.cos (2 * Real.log y) = Real.cos (2 * Real.log y - n * (2 * Real.pi)) := by
    have : 2 * Real.log y = (2 * Real.log y - n * (2 * Real.pi)) + n * (2 * Real.pi) := by ring
    rw [this, Real.cos_add_nat_mul_two_pi]
    ring_nf
  have hTp : 1 / 2 ≤ shTp y := by
    unfold shTp
    rw [hsin, hcos]
    generalize 2 * Real.log y - n * (2 * Real.pi) = θ at hθ0 hθ1
    have hθ18 : θ ≤ 1 / 8 := le_trans hθ1 (by
      rw [div_le_div_iff₀ hYpos (by norm_num)]
      linarith)
    have hs0 : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ0 (by linarith)
    have hc1 : 1 - θ ^ 2 / 2 ≤ Real.cos θ := Real.one_sub_sq_div_two_le_cos
    have hyθ : y * θ ≤ 3 / 2 := by
      have h3 : y * θ ≤ y * (1 / Y) := mul_le_mul_of_nonneg_left hθ1 hypos.le
      have h4 : y * (1 / Y) ≤ 3 / 2 := by
        rw [mul_one_div, div_le_iff₀ hYpos]
        linarith
      linarith
    have hyθ0 : 0 ≤ y * θ := mul_nonneg hypos.le hθ0
    have hEpos := shE_pos y θ (by linarith)
    have hE : y ^ 2 - 2 * y * (y - 1) * Real.cos θ + (y - 1) ^ 2 ≤ 13 / 4 := by
      have h5 : y ^ 2 - 2 * y * (y - 1) * Real.cos θ + (y - 1) ^ 2
          = 1 + 2 * y * (y - 1) * (1 - Real.cos θ) := by ring
      rw [h5]
      have h6 : 0 ≤ y * (y - 1) := mul_nonneg hypos.le (by linarith)
      have h7 : 2 * y * (y - 1) * (1 - Real.cos θ) ≤ y * (y - 1) * θ ^ 2 := by nlinarith
      have h8 : y * (y - 1) * θ ^ 2 ≤ (y * θ) ^ 2 := by nlinarith [sq_nonneg θ]
      nlinarith
    rw [le_div_iff₀ (mul_pos hypos hEpos)]
    nlinarith [mul_le_mul_of_nonneg_left hE hypos.le, mul_nonneg hypos.le hs0]
  have hh : 1 ≤ (3 + r ^ 2) * r ^ 2 / (1 + r ^ 2) ^ 2 := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  rw [hrho]
  calc (1 / 2 : ℝ) = 1 / 2 * 1 := by ring
    _ ≤ shTp y * ((3 + r ^ 2) * r ^ 2 / (1 + r ^ 2) ^ 2) := mul_le_mul hTp hh (by norm_num) (by linarith)

theorem eqShells_not_tendsto : ¬ Tendsto (fun r => shellRho r * r ^ 2) atTop (𝓝 0) := by
  intro h
  have hev : ∀ᶠ r in atTop, shellRho r * r ^ 2 < 1 / 2 := (tendsto_order.1 h).2 (1 / 2) (by norm_num)
  obtain ⟨R, hR⟩ := eventually_atTop.1 hev
  obtain ⟨n, hn⟩ := exists_nat_gt (max R 1)
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) < n := lt_of_le_of_lt (le_max_right _ _) hn
    exact_mod_cast this.le
  have hnR : R < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hexp : (n : ℝ) + 1 ≤ Real.exp (Real.pi * n) := by
    have h1 := Real.add_one_le_exp (Real.pi * n)
    have h2 : (n : ℝ) ≤ Real.pi * n := by nlinarith [Real.pi_gt_three, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith
  have hw := eqShells_width n hn1 (Real.exp (Real.pi * n) - 1 / 2) (by linarith) le_rfl
  have hlt := hR (Real.exp (Real.pi * n) - 1 / 2) (by linarith)
  linarith

/-! ## The statement -/

theorem eqShells143 : EqShells143 := fun K _ =>
  ⟨eqShells_contDiff K, eqShells_poisson K, ⟨shellRho_continuousOn, shellRho_pos⟩, eqShells_gauss K,
    eqShells_limit K, eqShells_width, eqShells_not_tendsto⟩

end Einstein1917.Kosmologie
