import EinsteinFormal.Nov1915.Defs7

/-!
# Definitions for *Erklärung der Perihelbewegung des Merkur* (18 November 1915), §§ 1–2

A. Einstein, Sitzungsberichte der Preußischen Akademie der Wissenschaften 1915, 831–839; displays as printed.

Same coordinate layer as the 4 November paper: a point is `x : Pt = Fin 4 → ℝ`, Lean's index 0, 1, 2, 3 is
Einstein's 1, 2, 3, 4, `g x μ ν` is g_μν. The field equations (1) are `L16a g μ ν x = 0` (leg 3: the left side of (16a)
with T = 0); Γ^σ_μν of (2) is `Γ g μ ν σ` (leg 2), built from the brackets `br`, which have ∂x_β where (2) prints ∂x_α.

Here x₄ is the real time: (4) is diag(−1, −1, −1, +1), not leg 7's imaginary-time −1. The paper's small quantities
"erster Ordnung" are the multiples of α, the constant of (4b): the field (4b) is `g4b α`, and a statement "in Größen
erster Ordnung" is read as a statement about the derivative in α at α = 0.
-/

namespace Einstein1915.Nov18

open Einstein1915.Nov4

/-- r = +√(x₁² + x₂² + x₃²), p. 833. -/
noncomputable def rr (x : Pt) : ℝ := Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)

/-- The spatial coordinates: x_σ for σ = 1, 2, 3, and 0 for σ = 4. -/
def xs (x : Pt) (σ : Fin 4) : ℝ := if σ = 3 then 0 else x σ

/-- (4), the g_μν of the "nullte Näherung": diag(−1, −1, −1, +1). (4a) prints g_ρσ = δ_ρσ for −δ_ρσ. -/
def eta4 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-1, -1, -1, 1]

/-- (4b), in its second form: g_ρσ = −δ_ρσ − α x_ρ x_σ / r³ (ρ, σ = 1, 2, 3), g_ρ4 = g_4ρ = 0, g_44 = 1 − α/r. -/
noncomputable def g4b (α : ℝ) (x : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν =>
    if μ = 3 ∧ ν = 3 then 1 - α / rr x
    else if μ = 3 ∨ ν = 3 then 0
    else -(if μ = ν then 1 else 0) - α * x μ * x ν / rr x ^ 3

/-- (6c): Γ^σ_44 = −(α/2) (x_σ / r³) (1 − α/r) for σ = 1, 2, 3 (0 for σ = 4). -/
noncomputable def Γ6c (α : ℝ) (σ : Fin 4) (x : Pt) : ℝ := -(α / 2) * xs x σ / rr x ^ 3 * (1 - α / rr x)

/-- The Φ of (7c) as a function of r, with the 1/r that the printed Φ = −(α/2)[1 + B²/r²] lacks:
Φ = −(α/(2r)) [1 + B²/r²]. -/
noncomputable def Phi7c (α B r : ℝ) : ℝ := -(α / (2 * r)) * (1 + B ^ 2 / r ^ 2)

end Einstein1915.Nov18
