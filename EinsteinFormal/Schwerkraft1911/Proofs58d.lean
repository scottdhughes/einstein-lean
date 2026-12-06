import EinsteinFormal.Schwerkraft1911.Statements58

/-!
# Controls for leg 58

* `eq902Bridge_satisfiable`: the hypotheses of `Eq902Bridge` on the amplitudes can be met (a wave travelling along the
  negative first axis, electric amplitude along the second axis).
* `eq907_needs_bound`: the hypothesis |(c₁ − c₂)t| ≤ 1 of `Eq907` (i) is needed (for c₁ = 2, c₂ = 0, t = 1 the
  conjunct's equation fails; geometrically, the two circles have no common tangent of the kind described).
-/

namespace Einstein1911.Schwerkraft

open Einstein1905.Elektrodynamik (amp2E Transverse)

theorem eq902Bridge_satisfiable :
    ∃ A : Fin 6 → ℝ, Transverse A (-1) 0 0 ∧ amp2E A ≠ 0 := by
  refine ⟨![0, 1, 0, 0, 0, -1], ?_, ?_⟩
  · simp [Transverse]
  · simp [amp2E]

theorem eq907_needs_bound :
    ¬ ((2 : ℝ) * 1 - 1 * Real.sin (Real.arcsin ((2 - 0) * 1 / 1)) = 0 * 1) := by
  have h : Real.arcsin ((2 - 0) * 1 / 1 : ℝ) = Real.pi / 2 := by
    apply Real.arcsin_of_one_le; norm_num
  rw [h, Real.sin_pi_div_two]; norm_num

end Einstein1911.Schwerkraft
