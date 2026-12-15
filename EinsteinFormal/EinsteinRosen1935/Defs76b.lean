import EinsteinFormal.EinsteinRosen1935.Defs76

/-!
# Definitions for Einstein–Rosen (1935) Throat Degeneracy & Injectivity on Fixed-Time Slices, leg 76b

Complements leg 76 by isolating the exact rank-3 degeneracy of the 4D Kruskal pullback map `erKruskalMap` at the
bridge throat `u = 0` (`g_{tt} = 0`, `det J₄ = 0`, vanishing `t`-column, non-injectivity along `t`) from the
injective 3D map with positive Jacobian determinant on every fixed-time slice `t = t₀`:

* `erFixedTimeSlice t₀`: fixed coordinate-time hypersurface `{x : Point 4 | x 3 = t₀}`.
* `erSpatialMap α t₀ y`: induced 3D spatial map `(u, θ, φ) ↦ (S(u) cosh(t₀ / (2α)), θ, φ)` on `(X, θ, φ)`.
* `erSpatialJac α t₀ y`: diagonal `3 × 3` Jacobian `diag(S'(u) cosh(t₀ / (2α)), 1, 1)` (strictly positive
  determinant everywhere, including `u = 0`).
-/

namespace Einstein1935.EinsteinRosen

open Matrix Set
open EinsteinFormal.Core

/-- Constant coordinate-time hypersurface `{x : Point 4 | x 3 = t₀}` across both bridge sheets. -/
def erFixedTimeSlice (t₀ : ℝ) : Set (Point 4) :=
  {x | x 3 = t₀}

/-- Induced 3D spatial map `(u, θ, φ) ↦ (S(u) cosh(t₀ / (2α)), θ, φ)` of `erKruskalMap` on the slice `t = t₀`. -/
noncomputable def erSpatialMap (α t₀ : ℝ) (y : Point 3) : Point 3 :=
  let u := y 0
  let r := u ^ 2 + α
  let S := (u / Real.sqrt α) * Real.exp (r / (2 * α))
  ![S * Real.cosh (t₀ / (2 * α)), y 1, y 2]

/-- `3 × 3` diagonal Jacobian matrix `∂(erSpatialMap α t₀) / ∂(u, θ, φ)` (regular at all `u ∈ ℝ`, incl. `u = 0`). -/
noncomputable def erSpatialJac (α t₀ : ℝ) (y : Point 3) : Matrix (Fin 3) (Fin 3) ℝ :=
  let u := y 0
  let r := u ^ 2 + α
  let S' := (r / (α * Real.sqrt α)) * Real.exp (r / (2 * α))
  Matrix.diagonal ![S' * Real.cosh (t₀ / (2 * α)), 1, 1]

end Einstein1935.EinsteinRosen
