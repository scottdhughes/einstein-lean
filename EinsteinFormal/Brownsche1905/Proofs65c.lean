import EinsteinFormal.Brownsche1905.Statements65c
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Proof of leg 65c: N from a measured displacement, and the numbers of p. 559 (1905)

`2Dt = (t/N) · RT/(3πkP)` is solved for `N`; the numbers follow from `3.1415 < π < 3.1416` on squaring.
-/

namespace Einstein1905.Brownsche

private lemma two_D (R T N k P t : ℝ) :
    2 * stokesEinsteinD R T N k P * t = t * (R * T) / (N * (3 * Real.pi * k * P)) := by
  unfold stokesEinsteinD
  rw [show 6 * Real.pi * k * P = 2 * (3 * Real.pi * k * P) by ring, div_div, ← mul_div_assoc, div_mul_eq_mul_div,
    show N * (2 * (3 * Real.pi * k * P)) = 2 * (N * (3 * Real.pi * k * P)) by ring,
    show 2 * (R * T) * t = 2 * (t * (R * T)) by ring, mul_div_mul_left _ _ two_ne_zero]

theorem eqAvogadroBrownian1905 : EqAvogadroBrownian1905 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  refine ⟨?_, ?_, ?_⟩
  · intro R T N k P t l hR hT hN hk hP ht hl
    have hq : 0 < 3 * Real.pi * k * P := by positivity
    rw [two_D, eq_comm, Real.sqrt_eq_iff_eq_sq (by positivity) hl.le]
    constructor
    · intro h
      rw [← h]; field_simp
    · intro h
      rw [h]; field_simp
  · rw [two_D, abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt]
      refine Real.lt_sqrt_of_sq_lt ?_
      rw [lt_div_iff₀ (by positivity)]; nlinarith
    · rw [sub_lt_iff_lt_add, Real.sqrt_lt' (by norm_num), div_lt_iff₀ (by positivity)]; nlinarith
  · rw [two_D, abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt]
      refine Real.lt_sqrt_of_sq_lt ?_
      rw [lt_div_iff₀ (by positivity)]; nlinarith
    · rw [sub_lt_iff_lt_add, Real.sqrt_lt' (by norm_num), div_lt_iff₀ (by positivity)]; nlinarith

end Einstein1905.Brownsche
