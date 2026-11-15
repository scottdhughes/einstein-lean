import EinsteinFormal.Nov1915.Defs8

/-!
# Definitions for § 2 of *Erklärung der Perihelbewegung des Merkur* (18 November 1915), pp. 835–837

Same layer as `Defs8.lean`: x₄ is the real time, (4b) is `g4b α`, Γ^σ_μν is `Γ g μ ν σ`, and `Γ6c`, `Phi7c` are the
(6c) and corrected (7c) of leg 8. A motion is a pair of curves `x v : ℝ → Pt` in the proper time s, the position
x(s) and the velocity v(s) = dx/ds, given componentwise.
-/

namespace Einstein1915.Nov18

open Einstein1915.Nov4

/-- u² = Σ_{σ=1}^{3} (dx_σ/ds)² for the velocity `v` (its fourth component is not used). -/
def u2 (v : Pt) : ℝ := v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2

/-- Σ_{σ=1}^{3} x_σ dx_σ/ds; along a motion, where r ≠ 0, dr/ds = `xv x v / rr x` (`hasDerivAt_rr`). -/
def xv (x v : Pt) : ℝ := x 0 * v 0 + x 1 * v 1 + x 2 * v 2

/-- The right side of (7), Σ_στ Γ^ν_στ (dx_σ/ds)(dx_τ/ds), for the field `g` at `x` and the velocity `w`. -/
noncomputable def rhs7 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x w : Pt) (ν : Fin 4) : ℝ :=
  ∑ σ, ∑ τ, Γ g σ τ ν x * w σ * w τ

/-- The first approximation (6a) of Γ^ν_στ for σ, τ, ν = 1, 2, 3, with x_ν/r³ (printed x_ν/r²):
−α(δ_στ x_ν/r³ − (3/2) x_σ x_τ x_ν/r⁵). -/
noncomputable def Γ6a (α : ℝ) (σ τ ν : Fin 4) (x : Pt) : ℝ :=
  -α * ((if σ = τ then 1 else 0) * x ν / rr x ^ 3 - 3 / 2 * (x σ * x τ * x ν) / rr x ^ 5)

/-- The bracket of (7b), 1 + α/r + 2u² − 3(dr/ds)², at radius `r`, squared speed `uu` and radial speed `dr`. -/
noncomputable def br7b (α r uu dr : ℝ) : ℝ := 1 + α / r + 2 * uu - 3 * dr ^ 2

/-- `x` moves with velocity `v`: every coordinate x_ν(s) has the derivative v_ν(s), at every s. -/
def Moves (x v : ℝ → Pt) : Prop := ∀ (s : ℝ) (ν : Fin 4), HasDerivAt (fun s => x s ν) (v s ν) s

/-- `x` moves in the plane x₃ = 0 with polar coordinates ρ > 0, φ ("in der Bahnebene Polarkoordinaten r, φ"):
x₁ = ρ cos φ, x₂ = ρ sin φ, with dρ/ds = `dρ` and dφ/ds = `dφ`, at every s. -/
def Polar (x : ℝ → Pt) (ρ φ dρ dφ : ℝ → ℝ) : Prop :=
  ∀ s, x s 0 = ρ s * Real.cos (φ s) ∧ x s 1 = ρ s * Real.sin (φ s) ∧ x s 2 = 0 ∧ 0 < ρ s
    ∧ HasDerivAt ρ (dρ s) s ∧ HasDerivAt φ (dφ s) s

end Einstein1915.Nov18
