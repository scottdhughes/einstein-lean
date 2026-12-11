import EinsteinFormal.FLRW1935.Statements74b

/-!
# Proofs for FLRW (1935–1937) Physical Lorentzian Domain, leg 74b

Proves `eqFLRWLorentzianDomain` of `Einstein1935.FLRW.Statements74b`.
-/

set_option autoImplicit false

namespace Einstein1935.FLRW

open Matrix Finset
open EinsteinFormal.Core

theorem eqFLRWLorentzianDomain : EqFLRWLorentzianDomain := by
  refine ⟨?_, ?_, ?_⟩
  · -- 1. rwLorentzianChart k a x → rwChart k x
    intro k a x h
    exact ⟨h.2.1, h.2.2.1.ne', h.2.2.2⟩
  · -- 2. Signature characterization and negative determinant on Lorentzian domain
    intro k a x ha hr hs
    have ha2 : 0 < a (x 3) ^ 2 := sq_pos_of_ne_zero ha
    have hr2 : 0 < x 0 ^ 2 := sq_pos_of_ne_zero hr
    have hs2 : 0 < Real.sin (x 1) ^ 2 := sq_pos_of_ne_zero hs
    refine ⟨?_, ?_⟩
    · constructor
      · intro hl
        have h0 : -(a (x 3) ^ 2 / (1 - k * x 0 ^ 2)) < 0 := hl.1
        have hdiv : 0 < a (x 3) ^ 2 / (1 - k * x 0 ^ 2) := by linarith
        exact (div_pos_iff_of_pos_left ha2).mp hdiv
      · intro hpos
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp [gRW]
          exact div_pos ha2 hpos
        · simp [gRW]
          exact mul_pos ha2 hr2
        · simp [gRW]
          exact mul_pos (mul_pos ha2 hr2) hs2
        · simp [gRW]
    · intro hpos
      have hdet : (gRW k a x).det =
          -(a (x 3) ^ 6 * x 0 ^ 4 * Real.sin (x 1) ^ 2 / (1 - k * x 0 ^ 2)) := by
        simp [gRW, Matrix.det_diagonal, Fin.prod_univ_four]
        ring
      rw [hdet]
      have hnum : 0 < a (x 3) ^ 6 * x 0 ^ 4 * Real.sin (x 1) ^ 2 := by positivity
      linarith [div_pos hnum hpos]
  · -- 3. Explicit split-signature witness (k = 1, r = 2, θ = π/2, a = 1)
    dsimp only
    have hch : rwChart 1 ![2, Real.pi / 2, 0, 0] := by
      refine ⟨by norm_num, by norm_num, ?_⟩
      simp [Real.sin_pi_div_two]
    have hg : gRW 1 (fun _ => 1) ![2, Real.pi / 2, 0, 0] =
        Matrix.diagonal ![(1 : ℝ) / 3, -4, -4, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [gRW, Real.sin_pi_div_two] <;> norm_num
    have h00 : 0 < gRW 1 (fun _ => 1) ![2, Real.pi / 2, 0, 0] 0 0 := by
      rw [hg]; norm_num [Matrix.diagonal_apply]
    have hdet : 0 < (gRW 1 (fun _ => 1) ![2, Real.pi / 2, 0, 0]).det := by
      rw [hg, Matrix.det_diagonal, Fin.prod_univ_four]
      norm_num
    have hnot : ¬ isLorentzianDiag (gRW 1 (fun _ => 1) ![2, Real.pi / 2, 0, 0]) := by
      intro hl
      linarith [hl.1, h00]
    exact ⟨hch, hg, h00, hdet, hnot⟩

end Einstein1935.FLRW
