import EinsteinFormal.Nov1915.Proofs80
import EinsteinFormal.Nov1915.Statements80c

/-!
# Proofs of the statements of leg 80c (25 November 1915)

Proves `EinsteinFormal.Nov1915.Statements80c` with the transformation laws of leg 80. The invariance of the scalar T is
that of a trace: T = tr(g⁻¹ ᵗT), and the substitution conjugates g⁻¹ ᵗT.
-/

namespace Einstein1915.Nov25

open Einstein1915.Nov4 Einstein1915.Nov11

theorem scal_eq_trace (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (x : Pt) :
    scal g T x = ((g x)⁻¹ * (Matrix.of fun a b => T a b x).transpose).trace := by
  simp only [scal, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]

theorem scal_gpull {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {φ : Pt → Pt} {T T' : Fin 4 → Fin 4 → Pt → ℝ} {y : Pt}
    (hJ : (jac φ y).det ≠ 0) (hT : ∀ i m, T' i m y = tlaw φ y (fun a b => T a b (φ y)) i m) :
    scal (gpull g φ) T' y = scal g T (φ y) := by
  have hu : IsUnit (jac φ y).det := isUnit_iff_ne_zero.2 hJ
  have hut : IsUnit (jac φ y).transpose.det := by rwa [Matrix.det_transpose]
  have h : (Matrix.of fun a b => T' a b y) =
      (jac φ y).transpose * (Matrix.of fun a b => T a b (φ y)) * jac φ y := by
    ext i m; rw [← tlaw_eq_mul]; exact hT i m
  rw [scal_eq_trace, scal_eq_trace, h, gpull, Matrix.mul_inv_rev, Matrix.mul_inv_rev, Matrix.transpose_mul,
    Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc, Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]
  rw [Matrix.nonsing_inv_mul_cancel_left _ _ hut, Matrix.mul_nonsing_inv _ hu, Matrix.mul_one]

theorem cov845 : Cov845 := by
  intro U V g φ hU hV hm hφ hJ hg hs hd κ T T' y hy hT
  have h1 := scal_gpull (g := g) (hJ y hy) hT
  have h2 : ∀ i m, T' i m y - 1 / 2 * gpull g φ y i m * scal (gpull g φ) T' y
      = tlaw φ y (fun a b => T a b (φ y) - 1 / 2 * g (φ y) a b * scal g T (φ y)) i m := by
    intro i m
    have hg' : gpull g φ y i m = tlaw φ y (g (φ y)) i m := (tlaw_eq_mul φ y (g (φ y)) i m).symm
    rw [h1, hT, hg']
    simp only [tlaw, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  exact ⟨h1, h2, fieldEq_iff (hJ y hy) κ (ricci_tlaw hU hV hm hφ hJ hg hs hd hy) h2⟩

theorem vac844 : Vac844 := by
  intro g κ T x hT
  have h : scal g T x = 0 := by simp [scal, hT]
  exact ⟨by simp [h, hT], by simp [hT]⟩

theorem eq2a_6 : Eq2a_6 := by
  intro U g hU hg hs h1 κ T x hx
  have h : ∀ i m, L16a g i m x = ricci g i m x := fun i m => by
    have hpd : ∀ α, pd (Γ g i m α) α x = -pd (chr g i m α) α x := fun α => pd_neg (chr g i m α) α
    rw [(eq16b_16 U g hU hg hs h1 x hx).2.1 i m]
    simp only [L16a, R13a, hpd, Γ, Finset.sum_neg_distrib]
    refine congrArg₂ (· + ·) rfl ?_
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun ρ _ => by
      rw [chr_symm hU hs hx m ρ l]; ring
  simp only [h]

end Einstein1915.Nov25
