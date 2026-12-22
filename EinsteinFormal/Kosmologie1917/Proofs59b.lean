import EinsteinFormal.Core.ArithCongr
import EinsteinFormal.Kosmologie1917.Statements59b
import EinsteinFormal.Kosmologie1917.Proofs59

/-!
# Proofs for *Kosmologische Betrachtungen zur allgemeinen Relativitätstheorie* (1917), § 1, pp. 142–143, leg 59b

The Prop of `Statements59b.lean`. With u = `shH2` r the identity u⁵ (1 + r²)⁷ = r¹⁵ turns every estimate of the
fifth root into one between polynomials.
-/

set_option autoImplicit false

open Einstein1915.Nov4 (Pt)
open Einstein1915.Nov18 (rr)
open Einstein1916.Grundlage (lap3)
open Filter Topology MeasureTheory
open scoped ContDiff

namespace Einstein1917.Kosmologie

/-! ## The radial map `shH2` -/

theorem rpow_neg_seven_fifths_pow (x : ℝ) (hx : 0 < x) : (x ^ (-(7 : ℝ) / 5)) ^ 5 * x ^ 7 = 1 := by
  rw [← Real.rpow_natCast (x ^ (-(7 : ℝ) / 5)) 5, ← Real.rpow_mul hx.le, ← Real.rpow_natCast x 7, ← Real.rpow_add hx]
  norm_num

/-- u⁵ (1 + r²)⁷ = r¹⁵ for u = `shH2` r. -/
theorem shH2_pow5 (r : ℝ) : shH2 r ^ 5 * (1 + r ^ 2) ^ 7 = r ^ 15 := by
  unfold shH2
  rw [mul_pow, mul_assoc, rpow_neg_seven_fifths_pow _ (by positivity)]
  ring

/-- `shH2` r = r³ q (1 + r²) with q = (1 + r²)^(−12/5). -/
theorem shH2_eq (r : ℝ) : shH2 r = r ^ 3 * ((1 + r ^ 2) ^ (-(12 : ℝ) / 5) * (1 + r ^ 2)) := by
  have hX : (0 : ℝ) < 1 + r ^ 2 := by positivity
  have h := Real.rpow_add hX (-(12 : ℝ) / 5) 1
  rw [Real.rpow_one] at h
  unfold shH2
  rw [← h]
  norm_num

theorem shQ_pos (r : ℝ) : 0 < (1 + r ^ 2) ^ (-(12 : ℝ) / 5) := Real.rpow_pos_of_pos (by positivity) _

theorem shH2_nonneg (r : ℝ) (hr : 0 ≤ r) : 0 ≤ shH2 r := by
  unfold shH2
  exact mul_nonneg (pow_nonneg hr 3) (Real.rpow_nonneg (by positivity) _)

theorem shH2_pow5_le (r : ℝ) (hr : 0 ≤ r) : shH2 r ^ 5 ≤ r := by
  have hX : (0 : ℝ) < (1 + r ^ 2) ^ 7 := by positivity
  have h14 : r ^ 14 ≤ (1 + r ^ 2) ^ 7 := by
    have : (r ^ 2) ^ 7 ≤ (1 + r ^ 2) ^ 7 := pow_le_pow_left₀ (by positivity) (by linarith) 7
    calc r ^ 14 = (r ^ 2) ^ 7 := by ring
      _ ≤ (1 + r ^ 2) ^ 7 := this
  have h := shH2_pow5 r
  have h2 : shH2 r ^ 5 * (1 + r ^ 2) ^ 7 ≤ r * (1 + r ^ 2) ^ 7 := by
    rw [h]
    calc r ^ 15 = r * r ^ 14 := by ring
      _ ≤ r * (1 + r ^ 2) ^ 7 := mul_le_mul_of_nonneg_left h14 hr
  exact le_of_mul_le_mul_right h2 hX

theorem shH2_pow5_ge (r : ℝ) (hr : 0 < r) : r - 7 / r ≤ shH2 r ^ 5 := by
  have hX : (0 : ℝ) < 1 + r ^ 2 := by positivity
  have h5 : shH2 r ^ 5 = r ^ 15 / (1 + r ^ 2) ^ 7 := by
    rw [eq_div_iff (by positivity)]
    exact shH2_pow5 r
  have h6 : r ^ 15 / (1 + r ^ 2) ^ 7 = r * (1 + -(1 / (1 + r ^ 2))) ^ 7 := by
    field_simp
    ring
  have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ -(1 / (1 + r ^ 2)) by
    have : 1 / (1 + r ^ 2) ≤ 1 := by
      rw [div_le_one hX]
      nlinarith [sq_nonneg r]
    linarith) 7
  have h7 : r * (1 + ((7 : ℕ) : ℝ) * -(1 / (1 + r ^ 2))) ≤ r * (1 + -(1 / (1 + r ^ 2))) ^ 7 :=
    mul_le_mul_of_nonneg_left hb hr.le
  have h8 : r * (1 / (1 + r ^ 2)) ≤ 1 / r := by
    rw [mul_one_div, div_le_div_iff₀ hX hr]
    nlinarith
  rw [h5, h6]
  have h9 : r * (1 + ((7 : ℕ) : ℝ) * -(1 / (1 + r ^ 2))) = r - 7 * (r * (1 / (1 + r ^ 2))) := by
    push_cast
    ring
  have h10 : 7 / r = 7 * (1 / r) := by ring
  rw [h9] at h7
  rw [h10]
  linarith

theorem shH2_gt (r : ℝ) (hr : -(1 / 2) < r) : -(1 / 2) < shH2 r := by
  rcases le_total 0 r with h | h
  · linarith [shH2_nonneg r h]
  · have hw : (1 + r ^ 2) ^ (-(7 : ℝ) / 5) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith [sq_nonneg r]) (by norm_num)
    have h3 : r ^ 3 ≤ 0 := by
      have : r ^ 3 = r * r ^ 2 := by ring
      rw [this]
      exact mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg r)
    have h4 : r ^ 3 * 1 ≤ r ^ 3 * (1 + r ^ 2) ^ (-(7 : ℝ) / 5) := mul_le_mul_of_nonpos_left hw h3
    have h5 : -(1 / 8) < r ^ 3 := by
      nlinarith [mul_pos (show (0 : ℝ) < r + 1 / 2 by linarith)
        (show (0 : ℝ) < r ^ 2 - r / 2 + 1 / 4 by nlinarith [sq_nonneg r])]
    unfold shH2
    linarith

theorem shH2_hasDerivAt (r : ℝ) :
    HasDerivAt shH2 (r ^ 2 * ((1 + r ^ 2) ^ (-(12 : ℝ) / 5) * (3 + r ^ 2 / 5))) r := by
  have hX : (0 : ℝ) < 1 + r ^ 2 := by positivity
  have h1 : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * r) r := by
    have := (hasDerivAt_pow 2 r).const_add 1
    simpa using this
  have h2 := h1.rpow_const (p := -(7 : ℝ) / 5) (Or.inl hX.ne')
  have h3 := (hasDerivAt_pow 3 r).mul h2
  have hp : (1 + r ^ 2) ^ (-(7 : ℝ) / 5) = (1 + r ^ 2) ^ (-(12 : ℝ) / 5) * (1 + r ^ 2) := by
    have h := Real.rpow_add hX (-(12 : ℝ) / 5) 1
    rw [Real.rpow_one] at h
    rw [← h]
    norm_num
  have hp1 : (-(7 : ℝ) / 5 - 1) = -(12 : ℝ) / 5 := by norm_num
  have e31 : (3 - 1 : ℕ) = 2 := rfl
  convert h3 using 1
  · rfl
  · rw [hp1, hp, e31]
    push_cast
    ring

theorem shX_continuous : Continuous fun r : ℝ => 1 + r ^ 2 := continuous_const.add (continuous_pow 2)

theorem shH2_continuous : Continuous shH2 := by
  show Continuous fun r : ℝ => r ^ 3 * (1 + r ^ 2) ^ (-(7 : ℝ) / 5)
  exact (continuous_pow 3).mul (shX_continuous.rpow_const
    (fun r => Or.inl (show (1 : ℝ) + r ^ 2 ≠ 0 by positivity)))

/-! ## The step function on y ≥ 1 -/

theorem shT_one : shT 1 = 0 := by simp [shT]

theorem shT_nonneg (y : ℝ) (hy : 1 ≤ y) : 0 ≤ shT y := by
  have hI : ∫ t in (1 : ℝ)..y, shTp t = shT y - shT 1 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro t ht
      rw [Set.uIcc_of_le hy] at ht
      exact shT_hasDerivAt t (by linarith [ht.1])
    · apply ContinuousOn.intervalIntegrable
      refine shTp_continuousOn.mono ?_
      intro t ht
      rw [Set.uIcc_of_le hy] at ht
      exact ht.1
  have hnn : 0 ≤ ∫ t in (1 : ℝ)..y, shTp t :=
    intervalIntegral.integral_nonneg hy (fun t ht => (shTp_pos t ht.1).le)
  rw [hI, shT_one] at hnn
  linarith

theorem shE_ge_one (y t : ℝ) (hy : 1 ≤ y) : 1 ≤ y ^ 2 - 2 * y * (y - 1) * Real.cos t + (y - 1) ^ 2 := by
  have h := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ y) (by linarith : (0 : ℝ) ≤ y - 1))
    (by linarith [Real.cos_le_one t] : (0 : ℝ) ≤ 1 - Real.cos t)
  nlinarith

theorem shTp_le_six (y : ℝ) (hy : 1 ≤ y) : shTp y ≤ 6 := by
  unfold shTp
  have hE := shE_ge_one y (2 * Real.log y) hy
  have hy0 : (0 : ℝ) ≤ y := by linarith
  rw [div_le_iff₀ (mul_pos (by linarith) (by linarith))]
  have h1 := mul_le_mul_of_nonneg_left hE hy0
  have h2 := mul_le_mul_of_nonneg_left (Real.sin_le_one (2 * Real.log y)) hy0
  linarith

theorem exp_pi_nat_ge (n : ℕ) (hn : 1 ≤ n) : 8 ≤ Real.exp (Real.pi * n) := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hπ := Real.pi_gt_three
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

/-- On the step at e^{πn}, n ≥ 1, the slope of `shT` is at least 1. -/
theorem shTp_ge_one (n : ℕ) (hn : 1 ≤ n) (y : ℝ) (h1 : Real.exp (Real.pi * n) ≤ y)
    (h2 : y ≤ Real.exp (Real.pi * n) + 1 / 2) : 1 ≤ shTp y := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hπ := Real.pi_gt_three
  have hYpos : 0 < Real.exp (Real.pi * n) := Real.exp_pos _
  have hlogY : Real.log (Real.exp (Real.pi * n)) = Real.pi * n := Real.log_exp _
  have hY8 := exp_pi_nat_ge n hn
  generalize Real.exp (Real.pi * n) = Y at h1 h2 hYpos hlogY hY8
  have hypos : 0 < y := by linarith
  have hθ0 : 0 ≤ 2 * Real.log y - n * (2 * Real.pi) := by
    have := Real.log_le_log hYpos h1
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

/-! ## The mass function and the density -/

/-- `wideRho r` r² is the derivative of `wideN`, for r > −1/2. -/
theorem wideN_hasDerivAt (r : ℝ) (hr : -(1 / 2) < r) : HasDerivAt wideN (wideRho r * r ^ 2) r := by
  have hy : 1 / 2 < 1 + shH2 r := by linarith [shH2_gt r hr]
  have hY := (shH2_hasDerivAt r).const_add 1
  have hT := (shT_hasDerivAt (1 + shH2 r) hy).comp r hY
  have h := (hY.pow 4).mul hT
  have e41 : (4 - 1 : ℕ) = 3 := rfl
  convert h using 1
  · rfl
  · simp only [Function.comp_apply, Pi.pow_apply]
    unfold wideRho
    rw [e41]
    push_cast
    ring

theorem wideN_zero : wideN 0 = 0 := by
  simp [wideN, shH2, shT]

theorem wideY_ge_one (r : ℝ) (hr : 0 ≤ r) : 1 ≤ 1 + shH2 r := by linarith [shH2_nonneg r hr]

theorem wideRho_pos (r : ℝ) (hr : 0 ≤ r) : 0 < wideRho r := by
  have hy := wideY_ge_one r hr
  have hT := shT_nonneg _ hy
  have hTp := shTp_pos _ hy
  have hq := shQ_pos r
  unfold wideRho
  have hA : 0 < 4 * (1 + shH2 r) ^ 3 * shT (1 + shH2 r) + (1 + shH2 r) ^ 4 * shTp (1 + shH2 r) := by
    have h1 : 0 ≤ 4 * (1 + shH2 r) ^ 3 * shT (1 + shH2 r) := by positivity
    have h2 : 0 < (1 + shH2 r) ^ 4 * shTp (1 + shH2 r) := by positivity
    linarith
  exact mul_pos hA (mul_pos hq (by positivity))

theorem wideRho_continuousOn : ContinuousOn wideRho (Set.Ici 0) := by
  have hY : ContinuousOn (fun r : ℝ => 1 + shH2 r) (Set.Ici 0) := (continuous_const.add shH2_continuous).continuousOn
  have hmaps : Set.MapsTo (fun r : ℝ => 1 + shH2 r) (Set.Ici 0) (Set.Ici 1) := fun r hr => wideY_ge_one r hr
  have hTc : ContinuousOn shT (Set.Ici 1) := fun y hy =>
    (shT_hasDerivAt y (by
      have : (1 : ℝ) ≤ y := hy
      linarith)).continuousAt.continuousWithinAt
  have hT : ContinuousOn (fun r : ℝ => shT (1 + shH2 r)) (Set.Ici 0) := hTc.comp hY hmaps
  have hTp : ContinuousOn (fun r : ℝ => shTp (1 + shH2 r)) (Set.Ici 0) := shTp_continuousOn.comp hY hmaps
  have hq : ContinuousOn (fun r : ℝ => (1 + r ^ 2) ^ (-(12 : ℝ) / 5)) (Set.Ici 0) :=
    (shX_continuous.rpow_const (fun r => Or.inl (show (1 : ℝ) + r ^ 2 ≠ 0 by positivity))).continuousOn
  have hpoly : ContinuousOn (fun r : ℝ => 3 + r ^ 2 / 5) (Set.Ici 0) :=
    (continuous_const.add ((continuous_pow 2).div_const 5)).continuousOn
  show ContinuousOn (fun r : ℝ =>
    (4 * (1 + shH2 r) ^ 3 * shT (1 + shH2 r) + (1 + shH2 r) ^ 4 * shTp (1 + shH2 r))
      * ((1 + r ^ 2) ^ (-(12 : ℝ) / 5) * (3 + r ^ 2 / 5))) (Set.Ici 0)
  exact (((continuousOn_const.mul (hY.pow 3)).mul hT).add ((hY.pow 4).mul hTp)).mul (hq.mul hpoly)

theorem wideN_continuousOn : ContinuousOn wideN (Set.Ioi (-(1 / 2))) :=
  fun r hr => (wideN_hasDerivAt r hr).continuousAt.continuousWithinAt

theorem wideG_continuousOn : ContinuousOn (fun s : ℝ => wideN s / s ^ 2) (Set.Ioi 0) :=
  (wideN_continuousOn.mono (Set.Ioi_subset_Ioi (show (-(1 / 2) : ℝ) ≤ 0 by norm_num))).div
    (continuous_pow 2).continuousOn (fun s (hs : (0 : ℝ) < s) => pow_ne_zero 2 hs.ne')

theorem wideN_nonneg (s : ℝ) (hs : 0 ≤ s) : 0 ≤ wideN s := by
  unfold wideN
  have hT := shT_nonneg _ (wideY_ge_one s hs)
  have hu := shH2_nonneg s hs
  positivity

/-! ## The density times r², for r > 0 -/

/-- r² q (3 + r²/5) = u (15 + r²)/(5 r (1 + r²)), for r > 0. -/
theorem shD_eq (r : ℝ) (hr : 0 < r) :
    r ^ 2 * ((1 + r ^ 2) ^ (-(12 : ℝ) / 5) * (3 + r ^ 2 / 5))
      = shH2 r * (15 + r ^ 2) / (5 * r * (1 + r ^ 2)) := by
  rw [shH2_eq, eq_div_iff (by positivity)]
  ring

theorem wideRho_sq_eq (r : ℝ) (hr : 0 < r) :
    wideRho r * r ^ 2
      = (4 * (1 + shH2 r) ^ 3 * shT (1 + shH2 r) + (1 + shH2 r) ^ 4 * shTp (1 + shH2 r))
        * (shH2 r * (15 + r ^ 2) / (5 * r * (1 + r ^ 2))) := by
  unfold wideRho
  rw [← shD_eq r hr]
  ring

theorem shF_ge (r : ℝ) (hr : 0 < r) :
    shH2 r / (5 * r) ≤ shH2 r * (15 + r ^ 2) / (5 * r * (1 + r ^ 2)) := by
  have hu := shH2_nonneg r hr.le
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg hu hr.le]

theorem shF_le (r : ℝ) (hr : 0 < r) :
    shH2 r * (15 + r ^ 2) / (5 * r * (1 + r ^ 2)) ≤ 3 * shH2 r / r := by
  have hu := shH2_nonneg r hr.le
  rw [div_le_div_iff₀ (by positivity) hr]
  nlinarith [mul_nonneg (mul_nonneg hu hr.le) (sq_nonneg r), mul_nonneg hu hr.le]

/-- Where the slope of `shT` is at least 1, and r ≥ 4, the density is at least (1/10)/r². -/
theorem wideRho_sq_ge (r : ℝ) (hr : 4 ≤ r) (hTp : 1 ≤ shTp (1 + shH2 r)) : 1 / 10 ≤ wideRho r * r ^ 2 := by
  have hr0 : 0 < r := by linarith
  have hu := shH2_nonneg r hr0.le
  have hT := shT_nonneg (1 + shH2 r) (by linarith)
  have h5 := shH2_pow5_ge r hr0
  have hA : shH2 r ^ 4
      ≤ 4 * (1 + shH2 r) ^ 3 * shT (1 + shH2 r) + (1 + shH2 r) ^ 4 * shTp (1 + shH2 r) := by
    have h1 : 0 ≤ 4 * (1 + shH2 r) ^ 3 * shT (1 + shH2 r) := by positivity
    have h2 : shH2 r ^ 4 ≤ (1 + shH2 r) ^ 4 := pow_le_pow_left₀ hu (by linarith) 4
    have h3 : (1 + shH2 r) ^ 4 * 1 ≤ (1 + shH2 r) ^ 4 * shTp (1 + shH2 r) :=
      mul_le_mul_of_nonneg_left hTp (by positivity)
    linarith
  have hF := shF_ge r hr0
  have hF0 : 0 ≤ shH2 r / (5 * r) := by positivity
  rw [wideRho_sq_eq r hr0]
  have h6 := mul_le_mul hA hF hF0 (le_trans (by positivity) hA)
  have h7 : 1 / 10 ≤ shH2 r ^ 4 * (shH2 r / (5 * r)) := by
    have e : shH2 r ^ 4 * (shH2 r / (5 * r)) = shH2 r ^ 5 / (5 * r) := by ring
    rw [e, div_le_div_iff₀ (by norm_num) (by positivity)]
    have h8 : 7 / r ≤ r / 2 := by
      rw [div_le_div_iff₀ hr0 (by norm_num)]
      nlinarith
    linarith
  linarith

theorem shT_le_four_mul (y : ℝ) (hy : 1 ≤ y) : shT y ≤ 4 * y := by
  have h1 := shT_le y
  have h2 := Real.log_le_sub_one_of_pos (show 0 < y by linarith)
  have h3 := Real.pi_le_four
  linarith

theorem wideY_pow5_le (r : ℝ) (hr : 1 ≤ r) : (1 + shH2 r) ^ 5 ≤ 32 * r := by
  have hu := shH2_nonneg r (by linarith)
  have h5 := shH2_pow5_le r (by linarith)
  rcases le_total (shH2 r) 1 with h | h
  · have h2 : (1 + shH2 r) ^ 5 ≤ 2 ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
    norm_num at h2
    linarith
  · have h2 : (1 + shH2 r) ^ 5 ≤ (2 * shH2 r) ^ 5 := pow_le_pow_left₀ (by linarith) (by linarith) 5
    have e : (2 * shH2 r) ^ 5 = 32 * shH2 r ^ 5 := by ring
    linarith

theorem wideA_le (r : ℝ) (hr : 0 ≤ r) :
    4 * (1 + shH2 r) ^ 3 * shT (1 + shH2 r) + (1 + shH2 r) ^ 4 * shTp (1 + shH2 r)
      ≤ 22 * (1 + shH2 r) ^ 4 := by
  have hu := shH2_nonneg r hr
  have hy := wideY_ge_one r hr
  have h1 := shT_le_four_mul _ hy
  have h2 := shTp_le_six _ hy
  have h3 : 4 * (1 + shH2 r) ^ 3 * shT (1 + shH2 r) ≤ 4 * (1 + shH2 r) ^ 3 * (4 * (1 + shH2 r)) :=
    mul_le_mul_of_nonneg_left h1 (by positivity)
  have h4 : (1 + shH2 r) ^ 4 * shTp (1 + shH2 r) ≤ (1 + shH2 r) ^ 4 * 6 :=
    mul_le_mul_of_nonneg_left h2 (by positivity)
  have e : 4 * (1 + shH2 r) ^ 3 * (4 * (1 + shH2 r)) = 16 * (1 + shH2 r) ^ 4 := by ring
  linarith

/-- ρ r² is bounded for r ≥ 1. -/
theorem wideRho_sq_le (r : ℝ) (hr : 1 ≤ r) : wideRho r * r ^ 2 ≤ 2112 := by
  have hr0 : 0 < r := by linarith
  have hu := shH2_nonneg r hr0.le
  have hA := wideA_le r hr0.le
  have hF := shF_le r hr0
  have hy5 := wideY_pow5_le r hr
  have hF0 : 0 ≤ shH2 r * (15 + r ^ 2) / (5 * r * (1 + r ^ 2)) := by positivity
  rw [wideRho_sq_eq r hr0]
  have h1 := mul_le_mul hA hF hF0 (by positivity : (0 : ℝ) ≤ 22 * (1 + shH2 r) ^ 4)
  have h2 : 22 * (1 + shH2 r) ^ 4 * (3 * shH2 r / r) ≤ 2112 := by
    have e : 22 * (1 + shH2 r) ^ 4 * (3 * shH2 r / r) = 66 * ((1 + shH2 r) ^ 4 * shH2 r) / r := by ring
    rw [e, div_le_iff₀ hr0]
    have h3 : (1 + shH2 r) ^ 4 * shH2 r ≤ (1 + shH2 r) ^ 5 := by
      have e5 : (1 + shH2 r) ^ 5 = (1 + shH2 r) ^ 4 * (1 + shH2 r) := by ring
      rw [e5]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  linarith

theorem shT_ge_one (y : ℝ) (hy : 16 ≤ y) : 1 ≤ shT y := by
  have h1 := shT_ge y
  have h2 : Real.log 16 ≤ Real.log y := Real.log_le_log (by norm_num) hy
  have h3 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]
    norm_num
  have h4 := Real.log_two_gt_d9
  have h5 := Real.pi_le_four
  linarith

/-- Everywhere beyond the first steps the density is at least (4/5) u⁴/r³. -/
theorem wideRho_sq_ge_all (r : ℝ) (hr : 0 < r) (hu15 : 15 ≤ shH2 r) :
    4 * shH2 r ^ 4 / (5 * r) ≤ wideRho r * r ^ 2 := by
  have hu := shH2_nonneg r hr.le
  have hy := wideY_ge_one r hr.le
  have hT := shT_ge_one (1 + shH2 r) (by linarith)
  have hTp := shTp_pos (1 + shH2 r) hy
  have hA : 4 * shH2 r ^ 3
      ≤ 4 * (1 + shH2 r) ^ 3 * shT (1 + shH2 r) + (1 + shH2 r) ^ 4 * shTp (1 + shH2 r) := by
    have h1 : shH2 r ^ 3 ≤ (1 + shH2 r) ^ 3 := pow_le_pow_left₀ hu (by linarith) 3
    have h2 : 4 * (1 + shH2 r) ^ 3 * 1 ≤ 4 * (1 + shH2 r) ^ 3 * shT (1 + shH2 r) :=
      mul_le_mul_of_nonneg_left hT (by positivity)
    have h3 : 0 ≤ (1 + shH2 r) ^ 4 * shTp (1 + shH2 r) := by positivity
    linarith
  have hF := shF_ge r hr
  have hF0 : 0 ≤ shH2 r / (5 * r) := by positivity
  rw [wideRho_sq_eq r hr]
  have h6 := mul_le_mul hA hF hF0 (le_trans (by positivity) hA)
  have e : 4 * shH2 r ^ 4 / (5 * r) = 4 * shH2 r ^ 3 * (shH2 r / (5 * r)) := by ring
  rw [e]
  exact h6

/-! ## The mass function grows more slowly than r -/

theorem shT_sq_le (y : ℝ) (hy : 1 ≤ y) : shT y ^ 2 ≤ 16 * y := by
  have hT0 := shT_nonneg y hy
  have h1 := shT_le y
  have hy0 : 0 < y := by linarith
  have h2 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hy0)
  rw [Real.log_sqrt hy0.le] at h2
  have h3 := Real.pi_le_four
  have hw : shT y ≤ 4 * Real.sqrt y := by linarith
  have hsq : Real.sqrt y ^ 2 = y := Real.sq_sqrt hy0.le
  calc shT y ^ 2 ≤ (4 * Real.sqrt y) ^ 2 := pow_le_pow_left₀ hT0 hw 2
    _ = 16 * Real.sqrt y ^ 2 := by ring
    _ = 16 * y := by rw [hsq]

theorem wideN_pow10 (s : ℝ) (hs : 1 ≤ s) : wideN s ^ 10 ≤ 2 ^ 65 * s ^ 9 := by
  have hs0 : 0 ≤ s := by linarith
  have hu := shH2_nonneg s hs0
  have hy := wideY_ge_one s hs0
  have hT2 := shT_sq_le _ hy
  have hy5 := wideY_pow5_le s hs
  have hN2 : wideN s ^ 2 ≤ 16 * (1 + shH2 s) ^ 9 := by
    have e : wideN s ^ 2 = (1 + shH2 s) ^ 8 * shT (1 + shH2 s) ^ 2 := by
      unfold wideN
      ring
    rw [e]
    calc (1 + shH2 s) ^ 8 * shT (1 + shH2 s) ^ 2 ≤ (1 + shH2 s) ^ 8 * (16 * (1 + shH2 s)) :=
          mul_le_mul_of_nonneg_left hT2 (by positivity)
      _ = 16 * (1 + shH2 s) ^ 9 := by ring
  have h10 : (wideN s ^ 2) ^ 5 ≤ (16 * (1 + shH2 s) ^ 9) ^ 5 := pow_le_pow_left₀ (by positivity) hN2 5
  have h45 : ((1 + shH2 s) ^ 5) ^ 9 ≤ (32 * s) ^ 9 := pow_le_pow_left₀ (by positivity) hy5 9
  calc wideN s ^ 10 = (wideN s ^ 2) ^ 5 := by ring
    _ ≤ (16 * (1 + shH2 s) ^ 9) ^ 5 := h10
    _ = 16 ^ 5 * ((1 + shH2 s) ^ 5) ^ 9 := by ring
    _ ≤ 16 ^ 5 * (32 * s) ^ 9 := mul_le_mul_of_nonneg_left h45 (by norm_num)
    _ = 2 ^ 65 * s ^ 9 := by ring

theorem wideN_le_rpow (s : ℝ) (hs : 1 ≤ s) : wideN s ≤ 256 * s ^ ((9 : ℝ) / 10) := by
  have hs0 : 0 < s := by linarith
  have hN := wideN_nonneg s hs0.le
  have hp : (s ^ ((9 : ℝ) / 10)) ^ 10 = s ^ 9 := by
    rw [← Real.rpow_natCast (s ^ ((9 : ℝ) / 10)) 10, ← Real.rpow_mul hs0.le,
      show ((9 : ℝ) / 10) * ((10 : ℕ) : ℝ) = ((9 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hp0 : 0 ≤ s ^ ((9 : ℝ) / 10) := Real.rpow_nonneg hs0.le _
  refine (pow_le_pow_iff_left₀ hN (by positivity) (by norm_num : (10 : ℕ) ≠ 0)).1 ?_
  rw [mul_pow, hp]
  have h := wideN_pow10 s hs
  have h2 : (2 : ℝ) ^ 65 * s ^ 9 ≤ 256 ^ 10 * s ^ 9 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  linarith

theorem wideG_integrableOn : IntegrableOn (fun s : ℝ => wideN s / s ^ 2) (Set.Ioi 1) := by
  have hb : IntegrableOn (fun s : ℝ => 256 * s ^ ((9 / 10 : ℝ) - 2)) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul 256
  refine Integrable.mono' hb ((wideG_continuousOn.mono
    (Set.Ioi_subset_Ioi (show (0 : ℝ) ≤ 1 by norm_num))).aestronglyMeasurable measurableSet_Ioi) ?_
  refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun s hs => ?_)
  have hs1 : (1 : ℝ) < s := hs
  have hs0 : 0 < s := by linarith
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hs0 2), abs_of_nonneg (wideN_nonneg s hs0.le),
    Real.rpow_sub hs0, Real.rpow_two, ← mul_div_assoc]
  gcongr
  exact wideN_le_rpow s hs1.le

/-! ## The potential and its two derivatives -/

theorem widePot_hasDerivAt (K r : ℝ) (hr : 0 < r) :
    HasDerivAt (widePot K) (4 * Real.pi * K * (wideN r / r ^ 2)) r := by
  have hsub : Set.uIcc 1 r ⊆ Set.Ioi 0 := fun s hs => lt_of_lt_of_le (lt_min one_pos hr) hs.1
  have hint : IntervalIntegrable (fun s : ℝ => wideN s / s ^ 2) volume 1 r :=
    (wideG_continuousOn.mono hsub).intervalIntegrable
  have hmeas := ContinuousOn.stronglyMeasurableAtFilter (μ := volume) isOpen_Ioi wideG_continuousOn r hr
  have hcont : ContinuousAt (fun s : ℝ => wideN s / s ^ 2) r :=
    wideG_continuousOn.continuousAt (Ioi_mem_nhds hr)
  exact (intervalIntegral.integral_hasDerivAt_right hint hmeas hcont).const_mul (4 * Real.pi * K)

theorem wideG_hasDerivAt (r : ℝ) (hr : 0 < r) :
    HasDerivAt (fun s : ℝ => wideN s / s ^ 2)
      ((wideRho r * r ^ 2 * r ^ 2 - wideN r * (2 * r)) / (r ^ 2) ^ 2) r := by
  have h := (wideN_hasDerivAt r (by linarith)).div (hasDerivAt_pow 2 r) (pow_ne_zero 2 hr.ne')
  exact h.congr_deriv (by norm_num)

/-! ## The clauses of `EqShells143Mean` -/

theorem eqMean_poisson (K : ℝ) (x : Pt) (hx : rr x ≠ 0) :
    lap3 (fun z => widePot K (rr z)) x = 4 * Real.pi * K * wideRho (rr x) := by
  have hr : 0 < rr x := lt_of_le_of_ne (Real.sqrt_nonneg _ : 0 ≤ rr x) (Ne.symm hx)
  have h1 : ∀ᶠ s in 𝓝 (rr x), HasDerivAt (widePot K) (4 * Real.pi * K * (wideN s / s ^ 2)) s :=
    Filter.eventually_of_mem (Ioi_mem_nhds hr) (fun s hs => widePot_hasDerivAt K s hs)
  have h2 := (wideG_hasDerivAt (rr x) hr).const_mul (4 * Real.pi * K)
  rw [lap3_radial_of (widePot K) (fun s => 4 * Real.pi * K * (wideN s / s ^ 2)) _ x hx h1 h2]
  field_simp
  ring

theorem eqMean_contDiff (K : ℝ) : ContDiffOn ℝ 2 (widePot K) (Set.Ioi 0) := by
  have hopen : IsOpen (Set.Ioi (0 : ℝ)) := isOpen_Ioi
  have hd1 : DifferentiableOn ℝ (widePot K) (Set.Ioi 0) :=
    fun r hr => (widePot_hasDerivAt K r hr).differentiableAt.differentiableWithinAt
  have hg' : ∀ r, 0 < r → HasDerivAt (fun s : ℝ => 4 * Real.pi * K * (wideN s / s ^ 2))
      (4 * Real.pi * K * ((wideRho r * r ^ 2 * r ^ 2 - wideN r * (2 * r)) / (r ^ 2) ^ 2)) r :=
    fun r hr => (wideG_hasDerivAt r hr).const_mul _
  have hcg' : ContinuousOn (fun r : ℝ =>
      4 * Real.pi * K * ((wideRho r * r ^ 2 * r ^ 2 - wideN r * (2 * r)) / (r ^ 2) ^ 2)) (Set.Ioi 0) := by
    have hρ := wideRho_continuousOn.mono Set.Ioi_subset_Ici_self
    have hN := wideN_continuousOn.mono (Set.Ioi_subset_Ioi (show (-(1 / 2) : ℝ) ≤ 0 by norm_num))
    exact continuousOn_const.mul
      ((((hρ.mul (continuous_pow 2).continuousOn).mul (continuous_pow 2).continuousOn).sub
        (hN.mul (continuous_const.mul continuous_id).continuousOn)).div
        ((continuous_pow 2).pow 2).continuousOn
        (fun r (hr : (0 : ℝ) < r) => pow_ne_zero 2 (pow_ne_zero 2 hr.ne')))
  have hg1 : ContDiffOn ℝ (0 + 1) (fun s : ℝ => 4 * Real.pi * K * (wideN s / s ^ 2)) (Set.Ioi 0) := by
    refine (contDiffOn_succ_iff_deriv_of_isOpen hopen).2
      ⟨fun r hr => (hg' r hr).differentiableAt.differentiableWithinAt, ?_, ?_⟩
    · intro h
      simp at h
    · exact contDiffOn_zero.2 (hcg'.congr fun r hr => (hg' r hr).deriv)
  have h11 : ContDiffOn ℝ (1 + 1) (widePot K) (Set.Ioi 0) := by
    refine (contDiffOn_succ_iff_deriv_of_isOpen hopen).2 ⟨hd1, ?_, ?_⟩
    · intro h
      simp at h
    · have hg1' : ContDiffOn ℝ 1 (fun s : ℝ => 4 * Real.pi * K * (wideN s / s ^ 2)) (Set.Ioi 0) := by
        simpa using hg1
      exact hg1'.congr fun r hr => (widePot_hasDerivAt K r hr).deriv
  exact h11

theorem eqMean_gauss (K r : ℝ) (hr : 0 < r) :
    r ^ 2 * deriv (widePot K) r = K * ∫ s in (0 : ℝ)..r, 4 * Real.pi * s ^ 2 * wideRho s := by
  have hI : ∫ s in (0 : ℝ)..r, wideRho s * s ^ 2 = wideN r - wideN 0 := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro s hs
      rw [Set.uIcc_of_le hr.le] at hs
      exact wideN_hasDerivAt s (by linarith [hs.1])
    · apply ContinuousOn.intervalIntegrable
      refine (wideRho_continuousOn.mul (continuous_pow 2).continuousOn).mono ?_
      intro s hs
      rw [Set.uIcc_of_le hr.le] at hs
      exact hs.1
  have h4 : ∫ s in (0 : ℝ)..r, 4 * Real.pi * s ^ 2 * wideRho s
      = 4 * Real.pi * ∫ s in (0 : ℝ)..r, wideRho s * s ^ 2 := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr (fun s _ => by ring)
  rw [(widePot_hasDerivAt K r hr).deriv, h4, hI, wideN_zero]
  field_simp
  ring

theorem eqMean_limit (K : ℝ) : ∃ L : ℝ, Tendsto (widePot K) atTop (𝓝 L) := by
  refine ⟨4 * Real.pi * K * ∫ s in Set.Ioi (1 : ℝ), wideN s / s ^ 2, ?_⟩
  exact (intervalIntegral_tendsto_integral_Ioi 1 wideG_integrableOn tendsto_id).const_mul _

theorem eqMean_rho_tendsto : Tendsto wideRho atTop (𝓝 0) := by
  have hb : Tendsto (fun r : ℝ => 2112 / r ^ 2) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_pow_atTop (by norm_num))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hb ?_ ?_
  · exact (eventually_ge_atTop 0).mono (fun r hr => (wideRho_pos r hr).le)
  · refine (eventually_ge_atTop 1).mono (fun r hr => ?_)
    have hr1 : (1 : ℝ) ≤ r := hr
    show wideRho r ≤ 2112 / r ^ 2
    rw [le_div_iff₀ (pow_pos (by linarith) 2)]
    exact wideRho_sq_le r hr1

/-- The steps of `shT` at e^{πn} are the shells [Z⁵ + 1, Z⁵ + Z⁴], Z = e^{πn} − 1. -/
theorem wideY_shell (n : ℕ) (hn : 1 ≤ n) (r : ℝ) (h1 : (Real.exp (Real.pi * n) - 1) ^ 5 + 1 ≤ r)
    (h2 : r ≤ (Real.exp (Real.pi * n) - 1) ^ 5 + (Real.exp (Real.pi * n) - 1) ^ 4) :
    4 ≤ r ∧ Real.exp (Real.pi * n) ≤ 1 + shH2 r ∧ 1 + shH2 r ≤ Real.exp (Real.pi * n) + 1 / 2 := by
  have hY8 := exp_pi_nat_ge n hn
  generalize Real.exp (Real.pi * n) = Y at h1 h2 hY8 ⊢
  obtain ⟨Z, hZdef⟩ : ∃ Z : ℝ, Z = Y - 1 := ⟨_, rfl⟩
  rw [← hZdef] at h1 h2
  have hZ : 7 ≤ Z := by linarith
  have hZ0 : 0 ≤ Z := by linarith
  have hZ5 : 7 ≤ Z ^ 5 := by
    calc (7 : ℝ) ≤ Z := hZ
      _ = Z ^ 1 := (pow_one Z).symm
      _ ≤ Z ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
  have hr7 : 7 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hu := shH2_nonneg r hr0.le
  have h5a := shH2_pow5_ge r hr0
  have h5b := shH2_pow5_le r hr0.le
  have h7r : 7 / r ≤ 1 := by
    rw [div_le_one hr0]
    exact hr7
  have hlow : Z ^ 5 ≤ shH2 r ^ 5 := by linarith
  have hZu : Z ≤ shH2 r := (pow_le_pow_iff_left₀ hZ0 hu (by norm_num)).1 hlow
  have hup : shH2 r ^ 5 ≤ (Z + 1 / 2) ^ 5 := by
    have h3 : Z ^ 5 + Z ^ 4 ≤ (Z + 1 / 2) ^ 5 := by
      nlinarith [pow_nonneg hZ0 4, pow_nonneg hZ0 3, pow_nonneg hZ0 2]
    linarith
  have huZ : shH2 r ≤ Z + 1 / 2 := (pow_le_pow_iff_left₀ hu (by linarith) (by norm_num)).1 hup
  exact ⟨by linarith, by linarith, by linarith⟩

theorem eqMean_shell (n : ℕ) (hn : 1 ≤ n) (r : ℝ) (h1 : (Real.exp (Real.pi * n) - 1) ^ 5 + 1 ≤ r)
    (h2 : r ≤ (Real.exp (Real.pi * n) - 1) ^ 5 + (Real.exp (Real.pi * n) - 1) ^ 4) :
    1 / 10 ≤ wideRho r * r ^ 2 := by
  obtain ⟨hr, hy1, hy2⟩ := wideY_shell n hn r h1 h2
  exact wideRho_sq_ge r hr (shTp_ge_one n hn _ hy1 hy2)

theorem eqMean_not_tendsto : ¬ Tendsto (fun r => wideRho r * r ^ 2) atTop (𝓝 0) := by
  intro h
  have hev : ∀ᶠ r in atTop, wideRho r * r ^ 2 < 1 / 10 := (tendsto_order.1 h).2 (1 / 10) (by norm_num)
  obtain ⟨R, hR⟩ := eventually_atTop.1 hev
  obtain ⟨n, hn⟩ := exists_nat_gt (max R 1)
  have hn1' : (1 : ℝ) < n := lt_of_le_of_lt (le_max_right _ _) hn
  have hn1 : 1 ≤ n := by exact_mod_cast hn1'.le
  have hnR : R < n := lt_of_le_of_lt (le_max_left _ _) hn
  have hexp : (n : ℝ) + 1 ≤ Real.exp (Real.pi * n) := by
    have h1 := Real.add_one_le_exp (Real.pi * n)
    have h2 : (n : ℝ) ≤ Real.pi * n := by nlinarith [Real.pi_gt_three, (Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    linarith
  have hZ1 : (1 : ℝ) ≤ Real.exp (Real.pi * n) - 1 := by linarith
  have hZ5 : Real.exp (Real.pi * n) - 1 ≤ (Real.exp (Real.pi * n) - 1) ^ 5 := by
    calc Real.exp (Real.pi * n) - 1 = (Real.exp (Real.pi * n) - 1) ^ 1 := (pow_one _).symm
      _ ≤ (Real.exp (Real.pi * n) - 1) ^ 5 := pow_le_pow_right₀ hZ1 (by norm_num)
  have hZ4 : 1 ≤ (Real.exp (Real.pi * n) - 1) ^ 4 := one_le_pow₀ hZ1
  have hw := eqMean_shell n hn1 ((Real.exp (Real.pi * n) - 1) ^ 5 + 1) le_rfl (by linarith)
  have hlt := hR ((Real.exp (Real.pi * n) - 1) ^ 5 + 1) (by linarith)
  linarith

theorem wideGap_hasDerivAt (c s : ℝ) (hs : -(1 / 2) < s) :
    HasDerivAt (fun x => wideN x - c * x) (wideRho s * s ^ 2 - c) s :=
  ((wideN_hasDerivAt s hs).sub ((hasDerivAt_id' s).const_mul c)).congr_deriv (by ring)

set_option maxRecDepth 10000 in
/-- ρ r² has no positive lower bound for all large r: otherwise the mass would grow at least like r. -/
theorem eqMean_thin (c : ℝ) (hc : 0 < c) (R : ℝ) : ∃ r : ℝ, R ≤ r ∧ wideRho r * r ^ 2 < c := by
  by_contra hcon
  push Not at hcon
  obtain ⟨R', hR'⟩ : ∃ R' : ℝ, R' = max R 1 := ⟨_, rfl⟩
  have hR1 : 1 ≤ R' := by
    rw [hR']
    exact le_max_right _ _
  have hRR : R ≤ R' := by
    rw [hR']
    exact le_max_left _ _
  have hmono : MonotoneOn (fun s => wideN s - c * s) (Set.Ici R') := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici R') ?_ ?_ ?_
    · intro s hs
      have hs' : R' ≤ s := hs
      exact (wideGap_hasDerivAt c s (by linarith)).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hs' : R' < s := hs
      exact (wideGap_hasDerivAt c s (by linarith)).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      have hs' : R' < s := hs
      rw [(wideGap_hasDerivAt c s (by linarith)).deriv]
      have h := hcon s (by linarith)
      linarith
  have hc10 : 0 < c ^ 10 := by positivity
  have hq : 0 < (2 : ℝ) ^ 75 / c ^ 10 := by positivity
  obtain ⟨r, hr⟩ : ∃ r : ℝ, r = 2 * R' + 2 ^ 75 / c ^ 10 + 1 := ⟨_, rfl⟩
  have hrR : 2 * R' ≤ r := by linarith
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hg : wideN R' - c * R' ≤ wideN r - c * r :=
    hmono (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (by linarith : R' ≤ r)) (by linarith : R' ≤ r)
  have hN0 := wideN_nonneg R' (by linarith)
  have hNr : c * r / 2 ≤ wideN r := by
    nlinarith [mul_nonneg hc.le (sub_nonneg.2 hrR)]
  have h10 : (c * r / 2) ^ 10 ≤ wideN r ^ 10 := pow_le_pow_left₀ (by positivity) hNr 10
  have hb := wideN_pow10 r hr1
  have hcr : 2 ^ 75 < c ^ 10 * r := by
    have h1 : c ^ 10 * ((2 : ℝ) ^ 75 / c ^ 10) = 2 ^ 75 := by field_simp
    have h2 : c ^ 10 * r = c ^ 10 * (2 * R' + 1) + c ^ 10 * ((2 : ℝ) ^ 75 / c ^ 10) := by
      rw [hr]
      ring
    have h3 : 0 < c ^ 10 * (2 * R' + 1) := by positivity
    linarith
  have e : (c * r / 2) ^ 10 = (c ^ 10 * r) * r ^ 9 / 2 ^ 10 := by ring
  have hr9 : 0 < r ^ 9 := by positivity
  have h := le_trans h10 hb
  rw [e, div_le_iff₀ (by norm_num)] at h
  have e2 : (2 : ℝ) ^ 65 * r ^ 9 * 2 ^ 10 = 2 ^ 75 * r ^ 9 := by ring
  rw [e2] at h
  have h4 := le_of_mul_le_mul_right h hr9
  linarith

theorem exp_pi_nat_ge4 (n : ℕ) (hn : 4 ≤ n) : 32769 ≤ Real.exp (Real.pi * n) := by
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have h12 : (12 : ℝ) ≤ Real.pi * n := by nlinarith [Real.pi_gt_three]
  have he : Real.exp 12 ≤ Real.exp (Real.pi * n) := Real.exp_le_exp.2 h12
  have h1 : Real.exp 12 = Real.exp 1 ^ 12 := by
    rw [← Real.exp_nat_mul]
    norm_num
  have e27 : (2.7 : ℝ) ≤ Real.exp 1 := by
    have := Real.exp_one_gt_d9
    linarith
  have h2 : (2.7 : ℝ) ^ 12 ≤ Real.exp 1 ^ 12 := pow_le_pow_left₀ (by norm_num) e27 12
  have h3 : (32769 : ℝ) ≤ (2.7 : ℝ) ^ 12 := by norm_num
  linarith

theorem rpow_three_quarters_pow (r : ℝ) (hr : 0 < r) : (r ^ ((3 : ℝ) / 4)) ^ 4 = r ^ 3 := by
  rw [← Real.rpow_natCast (r ^ ((3 : ℝ) / 4)) 4, ← Real.rpow_mul hr.le,
    show ((3 : ℝ) / 4) * ((4 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

theorem eqMean_ball (n : ℕ) (hn : 4 ≤ n) (r : ℝ)
    (h1 : (Real.exp (Real.pi * n) - 1) ^ 5 + (Real.exp (Real.pi * n) - 1) ^ 4 / 4 ≤ r)
    (h2 : r ≤ (Real.exp (Real.pi * n) - 1) ^ 5 + 3 * (Real.exp (Real.pi * n) - 1) ^ 4 / 4)
    (s : ℝ) (hs : |s - r| ≤ r ^ ((3 : ℝ) / 4)) : 1 / 10 ≤ wideRho s * s ^ 2 := by
  have hY := exp_pi_nat_ge4 n hn
  have hn1 : 1 ≤ n := by omega
  have key : r ^ ((3 : ℝ) / 4) ≤ (Real.exp (Real.pi * n) - 1) ^ 4 / 4 - 1 := by
    generalize Real.exp (Real.pi * n) = Y at h1 h2 hY ⊢
    have hZ : (32768 : ℝ) ≤ Y - 1 := by linarith
    generalize Y - 1 = Z at h1 h2 hZ ⊢
    have hZ0 : (0 : ℝ) < Z := by linarith
    have hZ4p := pow_pos hZ0 4
    have hZ5p := pow_pos hZ0 5
    have hr0 : 0 < r := by linarith
    have ha0 : 0 ≤ r ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hr0.le _
    have ha4 := rpow_three_quarters_pow r hr0
    have hr2 : r ≤ 2 * Z ^ 5 := by
      have h45 : Z ^ 4 ≤ Z ^ 5 := pow_le_pow_right₀ (by linarith) (by norm_num)
      linarith
    have hr3 : r ^ 3 ≤ (2 * Z ^ 5) ^ 3 := pow_le_pow_left₀ hr0.le hr2 3
    have hZ16 : (2 * Z ^ 5) ^ 3 ≤ (Z ^ 4 / 8) ^ 4 := by
      have e1 : (2 * Z ^ 5) ^ 3 = 8 * Z ^ 15 := by ring
      have e2 : (Z ^ 4 / 8) ^ 4 = Z ^ 15 * Z / 4096 := by ring
      rw [e1, e2]
      nlinarith [mul_nonneg (pow_pos hZ0 15).le (sub_nonneg.2 hZ)]
    have hle : r ^ ((3 : ℝ) / 4) ≤ Z ^ 4 / 8 :=
      (pow_le_pow_iff_left₀ ha0 (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).1 (by
        rw [ha4]
        linarith)
    have hZ4 : (64 : ℝ) ≤ Z ^ 4 := by
      calc (64 : ℝ) ≤ Z := by linarith
        _ = Z ^ 1 := (pow_one Z).symm
        _ ≤ Z ^ 4 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  have hab := abs_le.1 hs
  refine eqMean_shell n hn1 s ?_ ?_
  · linarith [hab.1]
  · linarith [hab.2]

theorem eqMean_count (m : ℝ) (hm : 0 < m) :
    Tendsto (fun r => wideRho r * (r ^ ((3 : ℝ) / 4)) ^ 3 / m) atTop atTop := by
  refine tendsto_atTop.2 (fun B => ?_)
  obtain ⟨c, hc0, hcB⟩ : ∃ c : ℝ, 0 ≤ c ∧ m * B ≤ c := ⟨|m * B|, abs_nonneg _, le_abs_self _⟩
  have hc4 : 0 ≤ c ^ 4 := by positivity
  refine (eventually_ge_atTop (2 * (625 / 32 * c ^ 4 + 15) ^ 5 + 4)).mono (fun r hr => ?_)
  have hr' : 2 * (625 / 32 * c ^ 4 + 15) ^ 5 + 4 ≤ r := hr
  have hU5 : 0 ≤ (625 / 32 * c ^ 4 + 15) ^ 5 := by positivity
  have hr4 : 4 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hrne : r ≠ 0 := hr0.ne'
  have hu0 := shH2_nonneg r hr0.le
  have h5 := shH2_pow5_ge r hr0
  have h5b := shH2_pow5_le r hr0.le
  have h7 : 7 / r ≤ r / 2 := by
    rw [div_le_div_iff₀ hr0 (by norm_num)]
    nlinarith
  have hur : r ≤ 2 * shH2 r ^ 5 := by linarith
  have huU : 625 / 32 * c ^ 4 + 15 ≤ shH2 r :=
    (pow_le_pow_iff_left₀ (by positivity) hu0 (by norm_num : (5 : ℕ) ≠ 0)).1 (by linarith)
  have hρ := wideRho_sq_ge_all r hr0 (by linarith)
  have ha0 : 0 < r ^ ((3 : ℝ) / 4) := Real.rpow_pos_of_pos hr0 _
  have ha4 := rpow_three_quarters_pow r hr0
  show B ≤ wideRho r * (r ^ ((3 : ℝ) / 4)) ^ 3 / m
  generalize r ^ ((3 : ℝ) / 4) = a at ha0 ha4 ⊢
  generalize shH2 r = u at hu0 hur huU hρ
  rw [le_div_iff₀ hm]
  have hW : 4 * u ^ 4 / (5 * a) ≤ wideRho r * a ^ 3 := by
    have ha3 : a ^ 3 * a = r ^ 3 := by
      rw [← ha4]
      ring
    have e : 4 * u ^ 4 / (5 * a) = 4 * u ^ 4 / (5 * r) * (a ^ 3 / r ^ 2) := by
      rw [div_mul_div_comm, div_eq_div_iff (by positivity) (by positivity)]
      linear_combination (-(20 * u ^ 4)) * ha3
    have e2 : wideRho r * a ^ 3 = wideRho r * r ^ 2 * (a ^ 3 / r ^ 2) := by field_simp
    rw [e, e2]
    exact mul_le_mul_of_nonneg_right hρ (by positivity)
  have hL : c ≤ 4 * u ^ 4 / (5 * a) := by
    refine (pow_le_pow_iff_left₀ hc0 (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
    have e : (4 * u ^ 4 / (5 * a)) ^ 4 = 256 * u ^ 16 / (625 * r ^ 3) := by
      rw [div_pow, mul_pow, mul_pow, ha4]
      ring
    rw [e, le_div_iff₀ (by positivity)]
    have hr3 : r ^ 3 ≤ (2 * u ^ 5) ^ 3 := pow_le_pow_left₀ hr0.le hur 3
    have hc4' : 625 * c ^ 4 ≤ 32 * u := by linarith
    calc c ^ 4 * (625 * r ^ 3) = (625 * c ^ 4) * r ^ 3 := by ring
      _ ≤ (32 * u) * (2 * u ^ 5) ^ 3 := mul_le_mul hc4' hr3 (by positivity) (by positivity)
      _ = 256 * u ^ 16 := by ring
  linarith

theorem eqMean_side : Tendsto (fun r : ℝ => r ^ ((3 : ℝ) / 4) / r) atTop (𝓝 0) := by
  have h := tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 4 by norm_num)
  refine h.congr' ?_
  refine (eventually_gt_atTop 0).mono (fun r hr => ?_)
  have hr0 : (0 : ℝ) < r := hr
  show r ^ (-(1 / 4 : ℝ)) = r ^ ((3 : ℝ) / 4) / r
  rw [← Real.rpow_sub_one hr0.ne']
  arith_congr
  norm_num

/-! ## The statement -/

theorem eqShells143Mean : EqShells143Mean := fun K _ =>
  ⟨eqMean_contDiff K, eqMean_poisson K, ⟨wideRho_continuousOn, wideRho_pos⟩, eqMean_gauss K,
    eqMean_limit K, eqMean_rho_tendsto, eqMean_shell, eqMean_not_tendsto, eqMean_thin, eqMean_ball,
    eqMean_count, eqMean_side⟩

/-! ## Beyond the statement -/

/-- Beyond the statement: the continuum estimate of clause (xi) at every point of the region of the mean. For every mass
m > 0 and every bound B there is a radius beyond which ρ(s) (r^(3/4))³/m ≥ B for every s within r^(3/4) of r. So the
mass that the density puts into a cube of side r^(3/4) about a point at the radius r, divided by m, tends to infinity as
well. -/
theorem eqMean_count_region (m : ℝ) (hm : 0 < m) (B : ℝ) :
    ∃ R : ℝ, ∀ r : ℝ, R ≤ r → ∀ s : ℝ, |s - r| ≤ r ^ ((3 : ℝ) / 4) →
      B ≤ wideRho s * (r ^ ((3 : ℝ) / 4)) ^ 3 / m := by
  have h8 : (0 : ℝ) < 8 * m := by linarith
  obtain ⟨S, hS⟩ := eventually_atTop.1 ((tendsto_atTop.1 (eqMean_count (8 * m) h8)) B)
  refine ⟨max 16 (2 * max S 1), fun r hr s hs => ?_⟩
  have hr16 : 16 ≤ r := le_trans (le_max_left _ _) hr
  have hrS : 2 * max S 1 ≤ r := le_trans (le_max_right _ _) hr
  have hS1 : S ≤ max S 1 := le_max_left _ _
  have h11 : (1 : ℝ) ≤ max S 1 := le_max_right _ _
  have hr0 : 0 < r := by linarith
  have ha0 : 0 ≤ r ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hr0.le _
  have ha4 := rpow_three_quarters_pow r hr0
  have ha : r ^ ((3 : ℝ) / 4) ≤ r / 2 := by
    refine (pow_le_pow_iff_left₀ ha0 (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
    rw [ha4]
    have e : (r / 2) ^ 4 = r ^ 3 * r / 16 := by ring
    rw [e, le_div_iff₀ (by norm_num)]
    nlinarith [mul_nonneg (pow_pos hr0 3).le (sub_nonneg.2 hr16)]
  have hab := abs_le.1 hs
  have hs1 : r / 2 ≤ s := by linarith [hab.1]
  have hs2 : s ≤ 2 * r := by linarith [hab.2]
  have hs0 : 0 < s := by linarith
  have hsS : S ≤ s := by linarith
  have hb0 : 0 ≤ s ^ ((3 : ℝ) / 4) := Real.rpow_nonneg hs0.le _
  have hb4 := rpow_three_quarters_pow s hs0
  have hba : s ^ ((3 : ℝ) / 4) ≤ 2 * r ^ ((3 : ℝ) / 4) := by
    refine (pow_le_pow_iff_left₀ hb0 (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).1 ?_
    rw [hb4, mul_pow, ha4]
    have h3 : s ^ 3 ≤ (2 * r) ^ 3 := pow_le_pow_left₀ hs0.le hs2 3
    have h4 := pow_pos hr0 3
    nlinarith
  have hcube : (s ^ ((3 : ℝ) / 4)) ^ 3 ≤ 8 * (r ^ ((3 : ℝ) / 4)) ^ 3 := by
    have h := pow_le_pow_left₀ hb0 hba 3
    have e : (2 * r ^ ((3 : ℝ) / 4)) ^ 3 = 8 * (r ^ ((3 : ℝ) / 4)) ^ 3 := by ring
    linarith
  have hρ := (wideRho_pos s hs0.le).le
  have hB : B ≤ wideRho s * (s ^ ((3 : ℝ) / 4)) ^ 3 / (8 * m) := hS s hsS
  calc B ≤ wideRho s * (s ^ ((3 : ℝ) / 4)) ^ 3 / (8 * m) := hB
    _ ≤ wideRho s * (8 * (r ^ ((3 : ℝ) / 4)) ^ 3) / (8 * m) := by gcongr
    _ = wideRho s * (r ^ ((3 : ℝ) / 4)) ^ 3 / m := by
        rw [mul_left_comm, mul_div_mul_left _ _ (by norm_num : (8 : ℝ) ≠ 0)]

/-- Beyond the statement: the mass inside r tends to infinity, the case that p. 143 allows ("wenn sie auch unendlich
große Gesamtmasse besitzen kann"). The density is positive at every radius, so the distribution has no finite radius.
The statement reads "klein gegenüber den Abmessungen des ganzen Sternsystems" against the radius r; that is one reading,
and the print does not fix another. -/
theorem wideN_tendsto : Tendsto wideN atTop atTop := by
  refine tendsto_atTop.2 (fun B => ?_)
  refine (eventually_ge_atTop (2 * (|B| + 16) ^ 5 + 4)).mono (fun r hr => ?_)
  have hr' : 2 * (|B| + 16) ^ 5 + 4 ≤ r := hr
  have hB0 := abs_nonneg B
  have hU5 : 0 ≤ (|B| + 16) ^ 5 := by positivity
  have hr0 : 0 < r := by linarith
  have hu0 := shH2_nonneg r hr0.le
  have h5 := shH2_pow5_ge r hr0
  have h7 : 7 / r ≤ r / 2 := by
    rw [div_le_div_iff₀ hr0 (by norm_num)]
    nlinarith
  have huU : |B| + 16 ≤ shH2 r :=
    (pow_le_pow_iff_left₀ (by positivity) hu0 (by norm_num : (5 : ℕ) ≠ 0)).1 (by linarith)
  have hT := shT_ge_one (1 + shH2 r) (by linarith)
  have hy1 : (1 : ℝ) ≤ 1 + shH2 r := by linarith
  have hy4 : 1 + shH2 r ≤ (1 + shH2 r) ^ 4 := by
    calc 1 + shH2 r = (1 + shH2 r) ^ 1 := (pow_one _).symm
      _ ≤ (1 + shH2 r) ^ 4 := pow_le_pow_right₀ hy1 (by norm_num)
  have hN : (1 + shH2 r) ^ 4 * 1 ≤ (1 + shH2 r) ^ 4 * shT (1 + shH2 r) :=
    mul_le_mul_of_nonneg_left hT (by positivity)
  show B ≤ (1 + shH2 r) ^ 4 * shT (1 + shH2 r)
  linarith [le_abs_self B]

theorem wide_layer_bounds (r : ℝ) (hr : 2 ^ 20 ≤ r) :
    0 ≤ ∫ s in (r - r ^ ((19 : ℝ) / 20))..(r + r ^ ((19 : ℝ) / 20)), wideRho s * s ^ 2 ∧
    (∫ s in (r - r ^ ((19 : ℝ) / 20))..(r + r ^ ((19 : ℝ) / 20)), wideRho s * s ^ 2)
      ≤ 512 * r ^ ((9 : ℝ) / 10) := by
  have h20 : (2 : ℝ) ≤ 2 ^ 20 := by norm_num
  have hr0 : 0 < r := by linarith
  have h6 : 0 ≤ r ^ ((9 : ℝ) / 10) := Real.rpow_nonneg hr0.le _
  have hb0 : 0 ≤ r ^ ((19 : ℝ) / 20) := Real.rpow_nonneg hr0.le _
  have hb20 : (r ^ ((19 : ℝ) / 20)) ^ 20 = r ^ 19 := by
    rw [← Real.rpow_natCast (r ^ ((19 : ℝ) / 20)) 20, ← Real.rpow_mul hr0.le,
      show ((19 : ℝ) / 20) * ((20 : ℕ) : ℝ) = ((19 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hb : r ^ ((19 : ℝ) / 20) ≤ r / 2 := by
    refine (pow_le_pow_iff_left₀ hb0 (by positivity) (by norm_num : (20 : ℕ) ≠ 0)).1 ?_
    rw [hb20]
    have e : (r / 2) ^ 20 = r ^ 19 * r / 2 ^ 20 := by ring
    rw [e, le_div_iff₀ (by norm_num)]
    exact mul_le_mul_of_nonneg_left hr (by positivity)
  generalize r ^ ((19 : ℝ) / 20) = b at hb0 hb ⊢
  have hlo : (1 : ℝ) ≤ r - b := by linarith
  have hle : r - b ≤ r + b := by linarith
  have hI : ∫ s in (r - b)..(r + b), wideRho s * s ^ 2 = wideN (r + b) - wideN (r - b) := by
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro s hs
      rw [Set.uIcc_of_le hle] at hs
      exact wideN_hasDerivAt s (by linarith [hs.1])
    · apply ContinuousOn.intervalIntegrable
      refine (wideRho_continuousOn.mul (continuous_pow 2).continuousOn).mono ?_
      intro s hs
      rw [Set.uIcc_of_le hle] at hs
      exact Set.mem_Ici.2 (by linarith [hs.1])
  constructor
  · exact intervalIntegral.integral_nonneg hle
      (fun s hs => mul_nonneg (wideRho_pos s (by linarith [hs.1])).le (sq_nonneg s))
  · rw [hI]
    have h1 := wideN_nonneg (r - b) (by linarith)
    have h2 := wideN_le_rpow (r + b) (by linarith)
    have h3 : (r + b) ^ ((9 : ℝ) / 10) ≤ (2 * r) ^ ((9 : ℝ) / 10) :=
      Real.rpow_le_rpow (by linarith) (by linarith) (by norm_num)
    have h4 : (2 * r) ^ ((9 : ℝ) / 10) = (2 : ℝ) ^ ((9 : ℝ) / 10) * r ^ ((9 : ℝ) / 10) :=
      Real.mul_rpow (by norm_num) hr0.le
    have h5 : (2 : ℝ) ^ ((9 : ℝ) / 10) ≤ 2 := by
      have h := Real.rpow_le_rpow_of_exponent_le (show (1 : ℝ) ≤ 2 by norm_num)
        (show ((9 : ℝ) / 10) ≤ 1 by norm_num)
      rwa [Real.rpow_one] at h
    have h7 := mul_le_mul_of_nonneg_right h5 h6
    linarith

/-- Beyond the statement: the mean of ρ(s) s² over the whole layer r − b ≤ s ≤ r + b with the half-width b = r^(19/20)
(the mass of the layer, divided by 4π and by its thickness) tends to 0. The layer is wide against the shells, whose
width is of order r^(4/5). The whole layer is not small against r: its diameter is of order r. The ball of
`eqMean_wide_ball` is. -/
theorem eqMean_wide_layer :
    Tendsto (fun r : ℝ => (∫ s in (r - r ^ ((19 : ℝ) / 20))..(r + r ^ ((19 : ℝ) / 20)), wideRho s * s ^ 2)
      / (2 * r ^ ((19 : ℝ) / 20))) atTop (𝓝 0) := by
  have hup : Tendsto (fun r : ℝ => 256 * r ^ (-(1 / 20 : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 20 by norm_num)).const_mul 256
    simpa using h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · refine (eventually_ge_atTop (2 ^ 20)).mono (fun r hr => ?_)
    have hr0 : 0 < r := by linarith [show (0 : ℝ) < 2 ^ 20 by norm_num, (show (2 : ℝ) ^ 20 ≤ r from hr)]
    have hbpos : 0 < r ^ ((19 : ℝ) / 20) := Real.rpow_pos_of_pos hr0 _
    exact div_nonneg (wide_layer_bounds r hr).1 (by positivity)
  · refine (eventually_ge_atTop (2 ^ 20)).mono (fun r hr => ?_)
    have hr0 : 0 < r := by linarith [show (0 : ℝ) < 2 ^ 20 by norm_num, (show (2 : ℝ) ^ 20 ≤ r from hr)]
    have hbpos : 0 < r ^ ((19 : ℝ) / 20) := Real.rpow_pos_of_pos hr0 _
    have e : r ^ (-(1 / 20 : ℝ)) = r ^ ((9 : ℝ) / 10) / r ^ ((19 : ℝ) / 20) := by
      rw [← Real.rpow_sub hr0]
      arith_congr
      norm_num
    show _ / (2 * r ^ ((19 : ℝ) / 20)) ≤ 256 * r ^ (-(1 / 20 : ℝ))
    rw [e, div_le_iff₀ (by positivity)]
    have e2 : 256 * (r ^ ((9 : ℝ) / 10) / r ^ ((19 : ℝ) / 20)) * (2 * r ^ ((19 : ℝ) / 20))
        = 512 * r ^ ((9 : ℝ) / 10) := by
      field_simp
      ring
    rw [e2]
    exact (wide_layer_bounds r hr).2

/-- Beyond the statement: a wider region of the mean does not show the shells. Take the ball of radius b = r^(19/20)
about a point at the radius r. For r > 1 (so that b < r) and r − b ≤ s ≤ r + b, the sphere of radius s about the origin
meets the ball in the area π s (b² − (r − s)²)/r, so the mass in the ball is the integral below and its volume is (4/3)π
b³ (this geometric identification is not formalized). The mean of the continuous density over the ball, times r², tends
to 0, although b/r → 0 and the mass in the ball, divided by a fixed mass m of one star, tends to infinity
(`eqMean_count_region`; the ball contains a cube of the side r^(3/4)). With `EqShells143Mean` (x): the mean of this
density, times r², stays at least (1/10)(r/(r + a))² in the shells when it is formed for a ball of the radius a =
r^(3/4) (an averaging step that is not formalized), and tends to 0 when it is formed for a ball of the radius r^(19/20).
Both regions are small against r, and for both the continuum estimate of the number of stars tends to infinity; the
footnote does not fix the size. No system of stars is formalized. -/
theorem eqMean_wide_ball :
    Tendsto (fun r : ℝ => r ^ 2 * ((∫ s in (r - r ^ ((19 : ℝ) / 20))..(r + r ^ ((19 : ℝ) / 20)),
        wideRho s * (Real.pi * s * ((r ^ ((19 : ℝ) / 20)) ^ 2 - (r - s) ^ 2) / r))
      / (4 / 3 * Real.pi * (r ^ ((19 : ℝ) / 20)) ^ 3))) atTop (𝓝 0) := by
  have hup : Tendsto (fun r : ℝ => 768 * r ^ (-(1 / 20 : ℝ))) atTop (𝓝 0) := by
    have h := (tendsto_rpow_neg_atTop (show (0 : ℝ) < 1 / 20 by norm_num)).const_mul 768
    simpa using h
  have key : ∀ r : ℝ, 2 ^ 20 ≤ r →
      0 ≤ r ^ 2 * ((∫ s in (r - r ^ ((19 : ℝ) / 20))..(r + r ^ ((19 : ℝ) / 20)),
          wideRho s * (Real.pi * s * ((r ^ ((19 : ℝ) / 20)) ^ 2 - (r - s) ^ 2) / r))
        / (4 / 3 * Real.pi * (r ^ ((19 : ℝ) / 20)) ^ 3))
      ∧ r ^ 2 * ((∫ s in (r - r ^ ((19 : ℝ) / 20))..(r + r ^ ((19 : ℝ) / 20)),
          wideRho s * (Real.pi * s * ((r ^ ((19 : ℝ) / 20)) ^ 2 - (r - s) ^ 2) / r))
        / (4 / 3 * Real.pi * (r ^ ((19 : ℝ) / 20)) ^ 3)) ≤ 768 * r ^ (-(1 / 20 : ℝ)) := by
    intro r hr
    have h20 : (2 : ℝ) ≤ 2 ^ 20 := by norm_num
    have hr0 : 0 < r := by linarith
    have hπ := Real.pi_pos
    have hL := wide_layer_bounds r hr
    have e : r ^ (-(1 / 20 : ℝ)) = r ^ ((9 : ℝ) / 10) / r ^ ((19 : ℝ) / 20) := by
      rw [← Real.rpow_sub hr0]
      arith_congr
      norm_num
    have hb0 : 0 < r ^ ((19 : ℝ) / 20) := Real.rpow_pos_of_pos hr0 _
    have hb20 : (r ^ ((19 : ℝ) / 20)) ^ 20 = r ^ 19 := by
      rw [← Real.rpow_natCast (r ^ ((19 : ℝ) / 20)) 20, ← Real.rpow_mul hr0.le,
        show ((19 : ℝ) / 20) * ((20 : ℕ) : ℝ) = ((19 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hb : r ^ ((19 : ℝ) / 20) ≤ r / 2 := by
      refine (pow_le_pow_iff_left₀ hb0.le (by positivity) (by norm_num : (20 : ℕ) ≠ 0)).1 ?_
      rw [hb20]
      have e20 : (r / 2) ^ 20 = r ^ 19 * r / 2 ^ 20 := by ring
      rw [e20, le_div_iff₀ (by norm_num)]
      exact mul_le_mul_of_nonneg_left hr (by positivity)
    rw [e]
    generalize r ^ ((9 : ℝ) / 10) = d at hL ⊢
    generalize r ^ ((19 : ℝ) / 20) = b at hL hb0 hb ⊢
    have hle : r - b ≤ r + b := by linarith
    have hcf : ContinuousOn (fun s : ℝ => wideRho s * (Real.pi * s * (b ^ 2 - (r - s) ^ 2) / r))
        (Set.uIcc (r - b) (r + b)) := by
      refine (wideRho_continuousOn.mono ?_).mul (Continuous.continuousOn (by fun_prop))
      intro s hs
      rw [Set.uIcc_of_le hle] at hs
      exact Set.mem_Ici.2 (by linarith [hs.1])
    have hcg : ContinuousOn (fun s : ℝ => 2 * Real.pi * b ^ 2 / r ^ 2 * (wideRho s * s ^ 2))
        (Set.uIcc (r - b) (r + b)) := by
      refine continuousOn_const.mul ((wideRho_continuousOn.mono ?_).mul (continuous_pow 2).continuousOn)
      intro s hs
      rw [Set.uIcc_of_le hle] at hs
      exact Set.mem_Ici.2 (by linarith [hs.1])
    have hJ0 : 0 ≤ ∫ s in (r - b)..(r + b), wideRho s * (Real.pi * s * (b ^ 2 - (r - s) ^ 2) / r) := by
      refine intervalIntegral.integral_nonneg hle (fun s hs => ?_)
      have hs0 : 0 < s := by linarith [hs.1]
      have hcap : 0 ≤ b ^ 2 - (r - s) ^ 2 := by nlinarith [hs.1, hs.2]
      have hρ := (wideRho_pos s hs0.le).le
      positivity
    have hJ : ∫ s in (r - b)..(r + b), wideRho s * (Real.pi * s * (b ^ 2 - (r - s) ^ 2) / r)
        ≤ 2 * Real.pi * b ^ 2 / r ^ 2 * ∫ s in (r - b)..(r + b), wideRho s * s ^ 2 := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on hle hcf.intervalIntegrable hcg.intervalIntegrable (fun s hs => ?_)
      have hs0 : 0 < s := by linarith [hs.1]
      have hρ := (wideRho_pos s hs0.le).le
      have hcap0 : 0 ≤ b ^ 2 - (r - s) ^ 2 := by nlinarith [hs.1, hs.2]
      have hcap : b ^ 2 - (r - s) ^ 2 ≤ b ^ 2 := by nlinarith [sq_nonneg (r - s)]
      have hs2 : s * r ≤ 2 * s ^ 2 := by nlinarith [hs.1]
      have h1 : Real.pi * s * (b ^ 2 - (r - s) ^ 2) / r ≤ 2 * Real.pi * b ^ 2 / r ^ 2 * s ^ 2 := by
        rw [div_le_iff₀ hr0]
        have e3 : 2 * Real.pi * b ^ 2 / r ^ 2 * s ^ 2 * r = Real.pi * b ^ 2 * (2 * s ^ 2) / r := by
          field_simp
        rw [e3, le_div_iff₀ hr0]
        have h2 : Real.pi * s * (b ^ 2 - (r - s) ^ 2) ≤ Real.pi * s * b ^ 2 :=
          mul_le_mul_of_nonneg_left hcap (by positivity)
        have h3 : Real.pi * b ^ 2 * (s * r) ≤ Real.pi * b ^ 2 * (2 * s ^ 2) :=
          mul_le_mul_of_nonneg_left hs2 (by positivity)
        nlinarith [mul_le_mul_of_nonneg_right h2 hr0.le]
      calc wideRho s * (Real.pi * s * (b ^ 2 - (r - s) ^ 2) / r)
          ≤ wideRho s * (2 * Real.pi * b ^ 2 / r ^ 2 * s ^ 2) := mul_le_mul_of_nonneg_left h1 hρ
        _ = 2 * Real.pi * b ^ 2 / r ^ 2 * (wideRho s * s ^ 2) := by ring
    have hV : 0 < 4 / 3 * Real.pi * b ^ 3 := by positivity
    constructor
    · exact mul_nonneg (sq_nonneg r) (div_nonneg hJ0 hV.le)
    · have h4 : ∫ s in (r - b)..(r + b), wideRho s * (Real.pi * s * (b ^ 2 - (r - s) ^ 2) / r)
          ≤ 2 * Real.pi * b ^ 2 / r ^ 2 * (512 * d) :=
        le_trans hJ (mul_le_mul_of_nonneg_left hL.2 (by positivity))
      have e5 : 768 * (d / b) = r ^ 2 * (2 * Real.pi * b ^ 2 / r ^ 2 * (512 * d) / (4 / 3 * Real.pi * b ^ 3)) := by
        field_simp
        ring
      rw [e5]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h4 hV.le) (sq_nonneg r)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · exact (eventually_ge_atTop (2 ^ 20)).mono (fun r hr => (key r hr).1)
  · exact (eventually_ge_atTop (2 ^ 20)).mono (fun r hr => (key r hr).2)

end Einstein1917.Kosmologie
