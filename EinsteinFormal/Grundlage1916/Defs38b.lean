import EinsteinFormal.Grundlage1916.Defs37

/-!
# Definitions: Newtonian and retarded potential integrals of a homogeneous sphere, leg 38b

Same layer as `Defs37.lean` (no `Proofs*` imports). Defines the Lebesgue integral over the closed
Euclidean ball `ball3 R ⊂ ℝ³` for the static Newtonian potential (`newtonBallPot`; its closed form is `Defs37.ballPot`)
and for the retarded potential of a density that is the same in the whole ball and depends on the time (`retardedBallPot`),
together with the wave operator `dalembert`.
-/

namespace Einstein1916.Grundlage

open MeasureTheory
open Einstein1915.Nov4 (Pt pd2)

/-- For `R > 0`, the closed Euclidean ball of radius `R` centered at the origin in `ℝ³`. -/
def ball3 (R : ℝ) : Set (Fin 3 → ℝ) :=
  {y | y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 ≤ R ^ 2}

/-- The 3D Euclidean distance `‖x_space - y‖` between the spatial part of `x : Pt` and `y : Fin 3 → ℝ`. -/
noncomputable def dist3Pt (x : Pt) (y : Fin 3 → ℝ) : ℝ :=
  Real.sqrt ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2)

/-- The Newtonian potential `-C ∫_{|y| ≤ R} (ρ₀ / |x - y|) d³y` of a homogeneous sphere of
density `ρ₀` and radius `R` centered at the origin. -/
noncomputable def newtonBallPot (C ρ₀ R : ℝ) (x : Pt) : ℝ :=
  -C * ∫ y in ball3 R, ρ₀ / dist3Pt x y

/-- The retarded potential `-C ∫_{|y| ≤ R} (g(x₄ - |x - y|) / |x - y|) d³y` of a spatially
uniform time-varying spherical source `g(t)` of radius `R` centered at the origin (light speed `c = 1`). -/
noncomputable def retardedBallPot (C R : ℝ) (g : ℝ → ℝ) (x : Pt) : ℝ :=
  -C * ∫ y in ball3 R, g (x 3 - dist3Pt x y) / dist3Pt x y

/-- The 3+1D wave operator `Δu − ∂²u/∂x₄²` at `x`. -/
noncomputable def dalembert (u : Pt → ℝ) (x : Pt) : ℝ :=
  lap3 u x - pd2 u 3 3 x

end Einstein1916.Grundlage
