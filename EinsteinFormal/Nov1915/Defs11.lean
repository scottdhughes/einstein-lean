import EinsteinFormal.Nov1915.Defs10

/-!
# Definitions for (5) of p. 834 and the light deflection of *Erklärung der Perihelbewegung des Merkur*
(18 November 1915)

Same layer as `Defs9.lean`: x₄ is the real time, the field (4b) is `g4b α`, ∂/∂x_c is `pd` (leg 1), Γ^ν_στ is
`Γ g σ τ ν`, the right side of (7) is `rhs7`, and `u2`, `xv` are leg 9's Σ v_σ², Σ x_σ v_σ over σ = 1, 2, 3. Lean's
index 0 is Einstein's x₁ and index 1 his x₂.
-/

namespace Einstein1915.Nov18

open Einstein1915.Nov4

/-- The field of "die früheren Rechnungen, bei welchen die Hypothese Σ T^μ_μ = 0 nicht zugrunde gelegt war" (p. 834), as
reconstructed here: the print displays no such field. It is (4b) with its first-order spatial part removed: g₄₄ = 1 −
α/r as in (4b) (the text: the redshift is unchanged, "da dieses nur von g₄₄ abhängt"), and g_ρσ = −δ_ρσ, g_ρ4 = g_4ρ = 0
as in (4) for ρ, σ = 1, 2, 3. -/
noncomputable def gOld (α : ℝ) (x : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν =>
    if μ = 3 ∧ ν = 3 then 1 - α / rr x
    else if μ = 3 ∨ ν = 3 then 0
    else -(if μ = ν then 1 else 0)

/-- The velocity dx/dx₄ = (γn₁, γn₂, γn₃, 1) of a light ray with speed γ in the direction n (n₄ is not used). -/
def rayVel (γ : ℝ) (n : Pt) : Pt := ![γ * n 0, γ * n 1, γ * n 2, 1]

/-- The speed of light that (5) gives for (4b) at x in the unit direction n, √((1 − α/r)/(1 + α(x·n)²/r³)). For
n = e₂ it is the √(−g₄₄/g₂₂) of the 1916 *Grundlage*, § 22 (CPAE 6 Doc. 30, p. 199). -/
noncomputable def c5 (α : ℝ) (x n : Pt) : ℝ := Real.sqrt ((1 - α / rr x) / (1 + α * xv x n ^ 2 / rr x ^ 3))

/-- The speed of light that (5) gives for the earlier field `gOld`, √(1 − α/r), the same in every direction. -/
noncomputable def cOld (α : ℝ) (x : Pt) : ℝ := Real.sqrt (1 - α / rr x)

/-- The first-order form of `c5`, 1 − (α/2r)(1 + (x·n)²/r²): its value 1 at α = 0 plus α times its α-derivative there
(`Eq5First`). For n = e₂ it is the 1 − (α/2r)(1 + x₂²/r²) of the *Grundlage*, p. 199. -/
noncomputable def c5first (α : ℝ) (x n : Pt) : ℝ := 1 - α / (2 * rr x) * (1 + (xv x n / rr x) ^ 2)

/-- The first-order form of `cOld`, 1 − α/(2r) (`Eq5First`). -/
noncomputable def cOldFirst (α : ℝ) (x : Pt) : ℝ := 1 - α / (2 * rr x)

/-- The point (a, b, 0, 0): x₁ = a, x₂ = b in the plane x₃ = 0, at x₄ = 0 (no field here depends on x₄). -/
def pl (a b : ℝ) : Pt := ![a, b, 0, 0]

/-- The unit vector of the x₂ axis. -/
def e2 : Pt := ![0, 1, 0, 0]

/-- The velocity (0, 1, 0, 1) of the undeflected ray along the x₂ axis, dx₂/dx₄ = 1. -/
def u24 : Pt := ![0, 1, 0, 1]

/-- Huygens' principle for a ray that passes the origin along the line x₁ = Δ, x₃ = 0 in the direction of the x₂ axis,
through a static medium whose light speed along that direction is `c x`: the total angle through which the ray turns, B
= ∫_{−∞}^{+∞} ∂c/∂x₁ dx₂ along the line, counted positive toward −x₁ (toward the origin). The print of p. 834 does not
show this calculation. The rule is a convention taken from Einstein's own later version of it, the 1916 *Grundlage*, §
22 (Annalen der Physik 49, p. 821; CPAE 6 Doc. 30): the ray has the curvature −∂γ/∂n for n perpendicular to it, and the
bending, "positiv gerechnet, wenn sie nach dem Ursprung hin konkav ist", is B = ∫ ∂γ/∂x₁ dx₂. The integral is Lean's
Bochner integral over ℝ (0 when the integrand is not integrable). -/
noncomputable def huygens (c : Pt → ℝ) (Δ : ℝ) : ℝ := ∫ y, pd c 0 (pl Δ y)

end Einstein1915.Nov18
