import EinsteinFormal.Schwarzschild1916.Defs61
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Definitions for Eddington–Finkelstein (1924, 1958) and Kruskal–Szekeres (1960) black-hole horizons, leg 61b

Primary historical sources:
* A. S. Eddington, *A comparison of Whitehead's and Einstein's formulae*, Nature **113** (1924), 192.
* D. Finkelstein, *Past-future asymmetry of the gravitational field of a point particle*,
  Phys. Rev. **110** (1958), 965–967.
* M. D. Kruskal, *Maximal extension of Schwarzschild metric*, Phys. Rev. **119** (1960), 1743–1745.
* G. Szekeres, *On the singularities of a Riemannian manifold*, Publ. Math. Debrecen **7** (1960), 285–301.
* R. Penrose, *Gravitational collapse and space-time singularities*, Phys. Rev. Lett. **14** (1965), 57–59.

Conventions match `Einstein1916.Schwarzschild` (`c = 1`, signature `(−, −, −, +)`, Schwarzschild radius `α = 2 G M`):

* `gEF α y`: ingoing Eddington–Finkelstein metric in coordinates `y = (r, θ, φ, v)`:
  `ds² = −2 dr dv − r² dθ² − r² sin² θ dφ² + (1 − α/r) dv²`. Its components are smooth for `r > 0`, including
  `r = α`; it is invertible where also `sin θ ≠ 0`. This form, with the advanced time `v` and `α = 2 m`, is displayed
  by Penrose (1965), p. 58. Eddington's (3), p. 192, and Finkelstein's (2.1), p. 966 (where `α = 1`), display its time
  reverse, in the time `v − r`: there light moves outward at unit speed (Eddington, p. 192), and Finkelstein, p. 967,
  describes the other orientation in words, with a negative coefficient of `dx⁰ dr`.
* `gEFInv α y`: explicit inverse of `gEF α y`.
* `efChart y`: horizon-crossing regularity domain `r > 0 ∧ sin θ ≠ 0` (explicitly allows `r = α`).
* `efCoordMapExt α x`, `efJac α x`: ingoing Eddington–Finkelstein coordinate map
  `(r, θ, φ, t) ↦ (r, θ, φ, t + r + α log (r / α − 1))` and its Jacobian on the exterior `r > α` (Finkelstein's
  (2.3), p. 966, changes the time by a logarithm alone, in the other orientation).
* `efLineElem α y u`: quadratic line-element form `∑_{μ,ν} gEF α y μ ν · u μ · u ν`.
* `infallRadius α τ₀ τ`: closed-form curve of radial free fall from rest at infinity (supplied; the geodesic
  equation is not stated) `r(τ) = (9 α / 4)^{1/3} (τ₀ − τ)^{2/3}`: Szekeres, (21), (22),
  p. 296, inside `r = 2 m`, with `s = τ₀ − τ`.
* `kruskalImplicit α r`: implicit radial map `(r / α − 1) exp(r / α)` equating to `X² − T²`.
* `kruskalFactor α r`: Kruskal–Szekeres conformal factor `(4 α³ / r) exp(−r / α)`.
* `gKruskal α r θ`: Kruskal–Szekeres metric `diag(−F, −r², −r² sin² θ, F)` in coordinates `(X, θ, φ, T)`.
* `kruskalMapI`, `kruskalJacI`, `kruskalMapII`, `kruskalJacII`: coordinate transformations and Jacobians from
  Schwarzschild `(r, θ, φ, t)` into Regions I (`r > α`) and II (`0 < r < α`) of the maximal extension.
-/

namespace Einstein1916.Schwarzschild

open Matrix Finset
open EinsteinFormal.Core

/-- Ingoing Eddington–Finkelstein metric in coordinates `y = (r, θ, φ, v)` (`y 0 = r`, `y 3 = v`,
signature `(−, −, −, +)`): `ds² = −2 dr dv − r² dθ² − r² sin² θ dφ² + (1 − α/r) dv²`. -/
noncomputable def gEF (α : ℝ) : MetricField 4 :=
  fun y =>
    !![0, 0, 0, -1;
       0, -(y 0 ^ 2), 0, 0;
       0, 0, -(y 0 ^ 2 * Real.sin (y 1) ^ 2), 0;
       -1, 0, 0, 1 - α / y 0]

/-- Explicit inverse of `gEF α y`. Regular for all `r ≠ 0`, `sin θ ≠ 0`, including `r = α`. -/
noncomputable def gEFInv (α : ℝ) : MetricField 4 :=
  fun y =>
    !![-(1 - α / y 0), 0, 0, -1;
       0, -((y 0 ^ 2)⁻¹), 0, 0;
       0, 0, -((y 0 ^ 2 * Real.sin (y 1) ^ 2)⁻¹), 0;
       -1, 0, 0, 0]

/-- Horizon-crossing chart domain for `gEF α`: `r > 0` and `sin θ ≠ 0` (explicitly includes `r = α`). -/
def efChart (y : Point 4) : Prop :=
  0 < y 0 ∧ Real.sin (y 1) ≠ 0

/-- Exterior (`r > α`) ingoing Eddington–Finkelstein coordinate transformation
`(r, θ, φ, t) ↦ (r, θ, φ, t + r + α log (r / α − 1))`. -/
noncomputable def efCoordMapExt (α : ℝ) (x : Point 4) : Point 4 :=
  ![x 0, x 1, x 2, x 3 + x 0 + α * Real.log (x 0 / α - 1)]

/-- Jacobian matrix `∂y^a / ∂x^μ` of `efCoordMapExt α` (also valid on the interior `0 < r < α` with
`log (1 − r / α)`): `∂v/∂r = (1 − α/r)⁻¹`, `∂v/∂t = 1`. -/
noncomputable def efJac (α : ℝ) (x : Point 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, 1, 0, 0;
     0, 0, 1, 0;
     (1 - α / x 0)⁻¹, 0, 0, 1]

/-- Quadratic line-element form `ds²/dλ² = ∑_{μ,ν} gEF α y μ ν · u μ · u ν` in Eddington–Finkelstein coordinates. -/
noncomputable def efLineElem (α : ℝ) (y : Point 4) (u : Fin 4 → ℝ) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, gEF α y μ ν * u μ * u ν

/-- Closed-form curve of radial free fall from rest at infinity (Szekeres, (21), (22), p. 296, with `s = τ₀ − τ`; the
geodesic equation is not stated), reaching `r = 0` at proper time `τ₀`:
`r(τ) = (9 α / 4)^{1/3} (τ₀ − τ)^{2/3}`. -/
noncomputable def infallRadius (α τ₀ τ : ℝ) : ℝ :=
  (9 * α / 4) ^ ((1 : ℝ) / 3) * (τ₀ - τ) ^ ((2 : ℝ) / 3)

/-- Kruskal–Szekeres implicit radial function `h(r) = (r / α − 1) exp(r / α) = X² − T²`. -/
noncomputable def kruskalImplicit (α r : ℝ) : ℝ :=
  (r / α - 1) * Real.exp (r / α)

/-- Kruskal–Szekeres conformal factor `F(r) = (4 α³ / r) exp(−r / α)` (strictly positive for all `r > 0`,
including at the horizon `r = α` where `F(α) = 4 α² e⁻¹`). -/
noncomputable def kruskalFactor (α r : ℝ) : ℝ :=
  (4 * α ^ 3 / r) * Real.exp (-(r / α))

/-- Kruskal–Szekeres metric `diag(−F(r), −r², −r² sin² θ, F(r))` in coordinates `(X, θ, φ, T)`
(`signature (−, −, −, +)`, `c = 1`). -/
noncomputable def gKruskal (α r θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal
    ![-(kruskalFactor α r),
      -(r ^ 2),
      -(r ^ 2 * Real.sin θ ^ 2),
      kruskalFactor α r]

/-- Region I (`r > α`) Kruskal–Szekeres coordinate map `(r, θ, φ, t) ↦ (X, θ, φ, T)`. -/
noncomputable def kruskalMapI (α : ℝ) (x : Point 4) : Point 4 :=
  let A := Real.sqrt (x 0 / α - 1) * Real.exp (x 0 / (2 * α))
  ![A * Real.cosh (x 3 / (2 * α)), x 1, x 2, A * Real.sinh (x 3 / (2 * α))]

/-- Jacobian matrix `∂(X, θ, φ, T) / ∂(r, θ, φ, t)` of `kruskalMapI α` on Region I (`r > α`). -/
noncomputable def kruskalJacI (α : ℝ) (x : Point 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let A := Real.sqrt (x 0 / α - 1) * Real.exp (x 0 / (2 * α))
  let A' := x 0 * Real.exp (x 0 / (2 * α)) / (2 * α ^ 2 * Real.sqrt (x 0 / α - 1))
  !![A' * Real.cosh (x 3 / (2 * α)), 0, 0, (A / (2 * α)) * Real.sinh (x 3 / (2 * α));
     0, 1, 0, 0;
     0, 0, 1, 0;
     A' * Real.sinh (x 3 / (2 * α)), 0, 0, (A / (2 * α)) * Real.cosh (x 3 / (2 * α))]

/-- Region II (`0 < r < α`) Kruskal–Szekeres coordinate map `(r, θ, φ, t) ↦ (X, θ, φ, T)`. -/
noncomputable def kruskalMapII (α : ℝ) (x : Point 4) : Point 4 :=
  let B := Real.sqrt (1 - x 0 / α) * Real.exp (x 0 / (2 * α))
  ![B * Real.sinh (x 3 / (2 * α)), x 1, x 2, B * Real.cosh (x 3 / (2 * α))]

/-- Jacobian matrix `∂(X, θ, φ, T) / ∂(r, θ, φ, t)` of `kruskalMapII α` on Region II (`0 < r < α`). -/
noncomputable def kruskalJacII (α : ℝ) (x : Point 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let B := Real.sqrt (1 - x 0 / α) * Real.exp (x 0 / (2 * α))
  let B' := -(x 0 * Real.exp (x 0 / (2 * α)) / (2 * α ^ 2 * Real.sqrt (1 - x 0 / α)))
  !![B' * Real.sinh (x 3 / (2 * α)), 0, 0, (B / (2 * α)) * Real.cosh (x 3 / (2 * α));
     0, 1, 0, 0;
     0, 0, 1, 0;
     B' * Real.cosh (x 3 / (2 * α)), 0, 0, (B / (2 * α)) * Real.sinh (x 3 / (2 * α))]

end Einstein1916.Schwarzschild
