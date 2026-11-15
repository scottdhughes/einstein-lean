import EinsteinFormal.Kosmologie1917.Defs48

/-!
# Definitions for *Kosmologische Betrachtungen zur allgemeinen Relativitätstheorie* (1917), § 3

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1917, 142–152 (session of 8 February
1917); § 3 "Die räumlich geschlossene Welt mit gleichmäßig verteilter Materie", pp. 148–150, the displays as printed.

The layer is that of the Grundlage legs 21–38 and of leg 48. A point is `Pt` (Lean's index 0, 1, 2, 3 for Einstein's 1,
2, 3, 4); {αβ, ν} is leg 25's `chr23 g α β ν y`; leg 48's `T5b` and `uIso` give the second (5) of p. 146 at rest.

* `T6 ρ` is the array (6).
* `geo149 g y a u ν` is the left side of the equation of motion of p. 149 at y, for the acceleration a = d²x/ds² and the
  velocity u = dx/ds, summed over α and β.
* `rho2 ξ` is ρ² = ξ₁² + ξ₂² + ξ₃² of p. 150, for ξ : Fin 3 → ℝ. `sumSq ξ` is ξ₁² + ξ₂² + ξ₃² + ξ₄², the right side of
  (9) for dξ and of (10) for ξ.
* `proj p` is (ξ₁, ξ₂, ξ₃) of a point p of the Euclidean space of (9), the "Projektion auf die Hyperebene ξ₄ = 0".
* `chart10 ε R ξ` is the point (ξ₁, ξ₂, ξ₃, ε √(R² − ρ²)), with ε = ±1 the sign of ξ₄.
* `gam11 R ξ μ ν` is γ_μν of (11), μ, ν : Fin 3; `dsig11 R ξ dξ` is the right side of the first row of (11), summed over
  μ and ν. Where R² = ρ², Lean's division by 0 gives γ_μν = δ_μν.
* `pj x μ` is x_μ for μ = 1, 2, 3 and 0 for μ = 4; `sd μ ν` is δ_μν for μ, ν ≠ 4 and 0 where an index is 4; `hE R x μ ν`
  is γ_μν at x for μ, ν ≠ 4 and 0 where an index is 4; `hq R x u v` is Σ_μν h_μν u_μ v_ν.
* `gE R x` is the array of (7), (8) and (12) at x: g₄₄ = 1, g_i4 = g_4i = 0, and (12) where both indices differ from 4.
* `restLine a s` is the point (a₁, a₂, a₃, s): the world line of a point at rest with x₄ = s.
-/

namespace Einstein1917.Kosmologie

open Matrix Finset
open Einstein1915.Nov4 (Pt)
open Einstein1916.Grundlage (chr23)

/-- (6), p. 148, the array of the contravariant energy tensor of matter at rest. -/
def T6 (ρ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := !![0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, ρ]

/-- The left side of the equation of motion of p. 149, "d²x_ν/ds² + {αβ, ν} dx_α/ds dx_β/ds", at y, for a = d²x/ds² and
u = dx/ds, summed over α and β. -/
noncomputable def geo149 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (a u : Fin 4 → ℝ) (ν : Fin 4) : ℝ :=
  a ν + ∑ α, ∑ β, chr23 g α β ν y * u α * u β

/-- ρ² = ξ₁² + ξ₂² + ξ₃², p. 150. -/
def rho2 (ξ : Fin 3 → ℝ) : ℝ := ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2

/-- ξ₁² + ξ₂² + ξ₃² + ξ₄²: the right side of (9) for dξ and of (10) for ξ. -/
def sumSq (ξ : Fin 4 → ℝ) : ℝ := ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 + ξ 3 ^ 2

/-- The first three coordinates, p. 150, "Projektion auf die Hyperebene ξ₄ = 0". -/
def proj (p : Fin 4 → ℝ) : Fin 3 → ℝ := fun i => p i.castSucc

/-- For ρ² ≤ R², the point of the hypersurface (10) over (ξ₁, ξ₂, ξ₃) (for ρ² > R² the value is no point of (10),
`chart10_exterior`), with ξ₄ = ε √(R² − ρ²) (ε = ±1): p. 150, "da sich vermöge (10) ξ₄ durch ξ₁, ξ₂, ξ₃ ausdrücken
läßt". -/
noncomputable def chart10 (ε R : ℝ) (ξ : Fin 3 → ℝ) : Fin 4 → ℝ :=
  ![ξ 0, ξ 1, ξ 2, ε * Real.sqrt (R ^ 2 - rho2 ξ)]

/-- (11), p. 150, "γ_μν = δ_μν + ξ_μ ξ_ν/(R² − ρ²)". -/
noncomputable def gam11 (R : ℝ) (ξ : Fin 3 → ℝ) (μ ν : Fin 3) : ℝ :=
  (if μ = ν then 1 else 0) + ξ μ * ξ ν / (R ^ 2 - rho2 ξ)

/-- (11), p. 150, "dσ² = γ_μν dξ_μ dξ_ν", summed over μ and ν. -/
noncomputable def dsig11 (R : ℝ) (ξ dξ : Fin 3 → ℝ) : ℝ := ∑ μ, ∑ ν, gam11 R ξ μ ν * dξ μ * dξ ν

/-- x_μ for μ = 1, 2, 3 and 0 for μ = 4. -/
def pj (x : Pt) (μ : Fin 4) : ℝ := if μ = 3 then 0 else x μ

/-- δ_μν for μ, ν ≠ 4 and 0 where an index is 4. -/
def sd (μ ν : Fin 4) : ℝ := if μ = ν ∧ μ ≠ 3 then 1 else 0

/-- γ_μν of (11) at x for μ, ν ≠ 4, in the form of (12), and 0 where an index is 4. -/
noncomputable def hE (R : ℝ) (x : Pt) (μ ν : Fin 4) : ℝ :=
  sd μ ν + pj x μ * pj x ν / (R ^ 2 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2))

/-- Σ_μν h_μν u_μ v_ν for `hE`. -/
noncomputable def hq (R : ℝ) (x : Pt) (u v : Fin 4 → ℝ) : ℝ := ∑ μ, ∑ ν, hE R x μ ν * u μ * v ν

/-- (7), (8), (12), pp. 149–150: g₄₄ = 1, g_i4 = g_4i = 0, and g_μν = −(δ_μν + x_μ x_ν/(R² − (x₁² + x₂² + x₃²))) where
both indices differ from 4. -/
noncomputable def gE (R : ℝ) (x : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => (if μ = 3 ∧ ν = 3 then 1 else 0) - hE R x μ ν

/-- The world line of a point at rest at (a₁, a₂, a₃), x₄ = s. -/
def restLine (a : Fin 3 → ℝ) (s : ℝ) : Pt := ![a 0, a 1, a 2, s]

end Einstein1917.Kosmologie
