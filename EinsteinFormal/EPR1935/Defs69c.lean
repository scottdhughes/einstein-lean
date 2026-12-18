import EinsteinFormal.EPR1935.Defs69
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions for Planar Half-Perimeter Width, Hand-Entered Matrices & Inner-Product Identities, leg 69c

Extends `Einstein1935.EPR` (`Defs69`) with planar projection widths, Cauchy's half-perimeter angular average,
two hand-entered matrices representing `1 | 23` flattenings, and the planar `ℓ¹` (taxicab) distance:

* `Site2`, `dot2`, `euclidDist2`, `unitDir`: planar site coordinates `Fin 2 → ℝ`, dot product, Euclidean
  distance, and unit direction `(cos θ, sin θ)`.
* `projSpan2`, `projSpan3`, `projSpan4`: directional projection widths of 2, 3, and 4 planar sites along `unitDir θ`.
* `planarMeanWidth2`, `planarMeanWidth3`, `planarMeanWidth4`: Cauchy's planar half-perimeter functional
  `(1 / 4) ∫_0^{2π} projSpan(θ) dθ` (`π / 2` times the `(1 / (2 π)) ∫_0^{2π} projSpan(θ) dθ` directional mean width,
  matching `√(2 π) E[max_{s ∈ S} ⟨g, s⟩]` for `g ~ N(0, I₂)` in `ℝ²`).
* `ghzFlatten3`, `triWireFlatten3`: hand-entered matrices (`2 × 4` and the `4 × 4` identity matrix, standing for the
  `1 | 23` flattening of `e₀⊗e₀⊗e₀ + e₁⊗e₁⊗e₁` and the two binary wires incident at vertex `1` in a 3-wire triangle).
* `hammingSquareDist`: planar `ℓ¹` (taxicab) distance `|x₀ − y₀| + |x₁ − y₁|`, agreeing with Hamming distance on `{0, 1}²`.
-/

namespace Einstein1935.EPR

open Matrix Finset MeasureTheory

/-- Planar site placement `(x₀, x₁) ∈ ℝ²`. -/
abbrev Site2 := Fin 2 → ℝ

/-- Planar Euclidean dot product `u₀ v₀ + u₁ v₁`. -/
def dot2 (u v : Site2) : ℝ :=
  u 0 * v 0 + u 1 * v 1

/-- Planar Euclidean distance `√((u₀ − v₀)² + (u₁ − v₁)²)`. -/
noncomputable def euclidDist2 (u v : Site2) : ℝ :=
  Real.sqrt ((u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2)

/-- Unit direction `(cos θ, sin θ)` on the unit circle. -/
noncomputable def unitDir (θ : ℝ) : Site2 :=
  ![Real.cos θ, Real.sin θ]

/-- Directional projection span of 2 planar sites along `unitDir θ`. -/
noncomputable def projSpan2 (a b : Site2) (θ : ℝ) : ℝ :=
  max (dot2 a (unitDir θ)) (dot2 b (unitDir θ)) -
  min (dot2 a (unitDir θ)) (dot2 b (unitDir θ))

/-- Directional projection span of 3 planar sites along `unitDir θ`. -/
noncomputable def projSpan3 (a b c : Site2) (θ : ℝ) : ℝ :=
  max (max (dot2 a (unitDir θ)) (dot2 b (unitDir θ))) (dot2 c (unitDir θ)) -
  min (min (dot2 a (unitDir θ)) (dot2 b (unitDir θ))) (dot2 c (unitDir θ))

/-- Directional projection span of 4 planar sites along `unitDir θ`. -/
noncomputable def projSpan4 (a b c d : Site2) (θ : ℝ) : ℝ :=
  max (max (max (dot2 a (unitDir θ)) (dot2 b (unitDir θ))) (dot2 c (unitDir θ))) (dot2 d (unitDir θ)) -
  min (min (min (dot2 a (unitDir θ)) (dot2 b (unitDir θ))) (dot2 c (unitDir θ))) (dot2 d (unitDir θ))

/-- Cauchy half-perimeter angular average of a 2-site wire `{a, b}`: `(1 / 4) ∫_0^{2π} projSpan2 a b θ dθ`
(`π / 2` times the `(1 / (2 π)) ∫_0^{2π}` directional mean width). -/
noncomputable def planarMeanWidth2 (a b : Site2) : ℝ :=
  (1 / 4 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), projSpan2 a b θ

/-- Cauchy half-perimeter angular average of `{a, b, c}`: `(1 / 4) ∫_0^{2π} projSpan3 a b c θ dθ`. -/
noncomputable def planarMeanWidth3 (a b c : Site2) : ℝ :=
  (1 / 4 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), projSpan3 a b c θ

/-- Cauchy half-perimeter angular average of `{a, b, c, d}`: `(1 / 4) ∫_0^{2π} projSpan4 a b c d θ dθ`. -/
noncomputable def planarMeanWidth4 (a b c d : Site2) : ℝ :=
  (1 / 4 : ℝ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), projSpan4 a b c d θ

/-- Hand-entered `2 × 4` matrix representing the `1 | 23` flattening of `e₀⊗e₀⊗e₀ + e₁⊗e₁⊗e₁` in the basis
`(|00⟩, |01⟩, |10⟩, |11⟩)`. -/
def ghzFlatten3 : Matrix (Fin 2) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, 0, 0, 1]

/-- Hand-entered `4 × 4` identity matrix representing the two binary wires incident at vertex `1` across `1 | 23`. -/
def triWireFlatten3 : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 : Matrix (Fin 4) (Fin 4) ℝ)

/-- Planar `ℓ¹` (taxicab) distance `|p₀ − q₀| + |p₁ − q₁|`, agreeing with Hamming distance on `{0, 1}²`. -/
def hammingSquareDist (p q : Site2) : ℝ :=
  |p 0 - q 0| + |p 1 - q 1|

end Einstein1935.EPR
