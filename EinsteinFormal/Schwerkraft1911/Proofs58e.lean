import EinsteinFormal.Schwerkraft1911.Statements58
import EinsteinFormal.Nov1915.Proofs11

/-!
# Two further theorems for leg 58

Two sentences of the print that the statements leave unstated, proved for the cases the statements use.

* `eq1_groesser`: p. 902, "Die in S₁ ankommende Energie E₁ ist größer als die mit gleichen Mitteln gemessene Energie
  E₂", for E₂ > 0, γh > 0 and c ≠ 0.
* `papierebene_phiN`: p. 907, "P₁ und P₂ liegen in der Papierebene, die so gewählt ist, daß der in der Richtung ihrer
  Normale genommene Differentialquotient von Φ also auch von c verschwindet": for the potential −kM/r and the ray of
  `Eq4Sun` the plane x₃ = 0 is such a plane, for Φ and for the velocity field of (3) with every constant c₀;
  `dn_radial_e3` gives the same for every function of r that is differentiable at the point.
-/

namespace Einstein1911.Schwerkraft

open Einstein1915.Nov4 (Pt pd)
open Einstein1915.Nov18

theorem eq1_groesser (E₂ γ h c : ℝ) (hE : 0 < E₂) (hgh : 0 < γ * h) (hc : c ≠ 0) :
    E₂ < E₂ * entgegenFirst c (γ * h / c) := by
  have h1 : 0 < γ * h / c / c := by
    rw [div_div]; exact div_pos hgh (mul_self_pos.mpr hc)
  unfold entgegenFirst
  nlinarith [mul_pos hE h1]

/-- The derivative of a function of r along the third axis vanishes on the plane x₃ = 0. -/
theorem dn_radial_e3 (g : ℝ → ℝ) (Δ y : ℝ) (hΔ : 0 < Δ) (hg : DifferentiableAt ℝ g (rr (pl Δ y))) :
    dn (fun x => g (rr x)) ![0, 0, 1, 0] (pl Δ y) = 0 := by
  have hx := rr_pl_ne Δ y hΔ
  have hr : DifferentiableAt ℝ rr (pl Δ y) := (contDiffAt_rr hx).differentiableAt (by norm_num)
  have he : (![0, 0, 1, 0] : Pt) = Pi.single (2 : Fin 4) (1 : ℝ) := by
    funext i; fin_cases i <;> simp
  have h0 : fderiv ℝ rr (pl Δ y) (Pi.single (2 : Fin 4) (1 : ℝ)) = 0 := by
    have h := pd_rr hx (2 : Fin 4)
    unfold pd at h
    rw [h]; simp [xs, pl]
  have hc : (fun x => g (rr x)) = g ∘ rr := rfl
  unfold dn
  rw [hc, fderiv_comp _ hg hr, he]
  simp [h0]

theorem papierebene_phiN (kM Δ y : ℝ) (hΔ : 0 < Δ) :
    dn (phiN kM) ![0, 0, 1, 0] (pl Δ y) = 0 ∧
      ∀ c₀ : ℝ, dn (cFeld c₀ (phiN kM)) ![0, 0, 1, 0] (pl Δ y) = 0 := by
  have hx := rr_pl_ne Δ y hΔ
  have hg1 : DifferentiableAt ℝ (fun t : ℝ => -(kM / t)) (rr (pl Δ y)) :=
    ((differentiableAt_const kM).div differentiableAt_id hx).neg
  constructor
  · exact dn_radial_e3 (fun t : ℝ => -(kM / t)) Δ y hΔ hg1
  · intro c₀
    have hg2 : DifferentiableAt ℝ (fun t : ℝ => c₀ * (1 + -(kM / t) / c₀ ^ 2)) (rr (pl Δ y)) :=
      (differentiableAt_const c₀).mul ((differentiableAt_const (1 : ℝ)).add (hg1.div_const _))
    exact dn_radial_e3 (fun t : ℝ => c₀ * (1 + -(kM / t) / c₀ ^ 2)) Δ y hΔ hg2

end Einstein1911.Schwerkraft
