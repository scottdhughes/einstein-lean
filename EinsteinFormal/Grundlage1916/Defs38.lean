import EinsteinFormal.Grundlage1916.Defs37
import EinsteinFormal.Nov1915.Defs11

/-!
# Definitions for *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 22

A. Einstein, Annalen der Physik 49 (1916), 769–822; § 22 "Verhalten von Masstäben und Uhren im statischen
Gravitationsfelde. Krümmung der Lichtstrahlen. Perihelbewegung der Planetenbahnen", pp. 818–822, the displays as
printed; the first paragraph of § 22 is on p. 818.

The layer is that of legs 21–37. A point is `Pt` (Lean's index 0, 1, 2, 3 for Einstein's 1, 2, 3, 4); ds² =
g_{μν} dx_μ dx_ν is leg 21's `quad`; the field (70) is leg 8's `Einstein1915.Nov18.g4b α`, r its `rr`; the ray's
direction e₂, the line x₁ = a, x₂ = b, x₃ = x₄ = 0 (`pl a b`), the ray vector `rayVel` and the bending integral
`huygens` are leg 11's; the homogeneous sphere's closed form `ballPot` is leg 37's.

* `e1`, `e4` are the coordinate vectors along x₁ and x₄ (leg 11 has `e2`).
* `ballMass ρ₀ R` is (4π/3)ρ₀R³, the mass of the sphere of `ballPot C ρ₀ R`.
* `gamPrinted α x` is the γ row of p. 822 as printed, 1 + α/2r (1 + x₂²/r²).
-/

namespace Einstein1916.Grundlage

open Einstein1915.Nov4 (Pt)
open Einstein1915.Nov18 (rr)

/-- The coordinate vector along x₁: dx₁ = 1, dx₂ = dx₃ = dx₄ = 0. -/
def e1 : Pt := ![1, 0, 0, 0]

/-- The coordinate vector along x₄: dx₁ = dx₂ = dx₃ = 0, dx₄ = 1. -/
def e4 : Pt := ![0, 0, 0, 1]

/-- (4π/3)ρ₀R³: the mass of the homogeneous sphere of density ρ₀ and radius R of `ballPot C ρ₀ R`. -/
noncomputable def ballMass (ρ₀ R : ℝ) : ℝ := 4 * Real.pi / 3 * ρ₀ * R ^ 3

/-- The γ row of p. 822 as printed, "γ = √(−g₄₄/g₂₂) = 1 + α/2r (1 + x₂²/r²)", its last member at x (Lean's x 1 for
x₂). -/
noncomputable def gamPrinted (α : ℝ) (x : Pt) : ℝ := 1 + α / (2 * rr x) * (1 + x 1 ^ 2 / rr x ^ 2)

end Einstein1916.Grundlage
