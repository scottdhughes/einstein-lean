import EinsteinFormal.Core.Interop

/-!
# Definitions for the rotating system of § 3 (pp. 774–775), leg 81

Coordinates (r, φ, z, t) in Lean's order 0, 1, 2, 3; c = 1.
-/

namespace Einstein1916.Grundlage

open Matrix Finset EinsteinFormal.Core

/-- The field (4) in the coordinates (r, φ, z, t) of K, x₁ = r cos φ, x₂ = r sin φ, with c = 1. -/
noncomputable def cylG : MetricField 4 := fun x => Matrix.diagonal ![-1, -(x 0 ^ 2), -1, 1]

/-- The rotating system K′ of p. 774: φ = φ′ + ω t, the other coordinates unchanged. -/
def rotMap (ω : ℝ) : Point 4 → Point 4 := fun y => ![y 0, y 1 + ω * y 3, y 2, y 3]

/-- The square of the length that rods at rest in a system with the field g measure for the spatial displacement v at y:
−g_ab v_a v_b + (g_a4 v_a)²/g_44, the part of −ds² orthogonal to the world line of a point at rest. -/
noncomputable def rodSq (g : MetricField 4) (y : Point 4) (v : Fin 3 → ℝ) : ℝ :=
  -(∑ a : Fin 3, ∑ b : Fin 3, g y a.castSucc b.castSucc * v a * v b)
    + (∑ a : Fin 3, g y a.castSucc 3 * v a) ^ 2 / g y 3 3

end Einstein1916.Grundlage
