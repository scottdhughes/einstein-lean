import EinsteinFormal.Core.CoordinateGR
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Definitions for Schwarzschild (1916) exterior solution, leg 61

Primary historical source:
* K. Schwarzschild, *Über das Gravitationsfeld eines Massenpunktes nach der Einsteinschen Theorie*,
  Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften **1916**, 189–196
  (session of 13 January 1916; presented by A. Einstein, p. 42).

Conventions match `EinsteinFormal.Core.CoordinateGR` and `Einstein1922.Friedmann` (`c = 1`, signature `(−, −, −, +)`,
coordinates `x = (x₀, x₁, x₂, x₃) = (r, θ, φ, t)` indexed by `Fin 4` with time in index `3`):

* `gSchw α x`: the exterior Schwarzschild metric (eq. (14), p. 194, in areal radial coordinate `r = x 0`, which is
  the print's `R`, and Schwarzschild radius parameter `α = 2 G M / c²`; this paper says only that `α` depends on
  the mass at the origin, p. 194, and the interior paper has `α/2k²` as the attracting mass, p. 433):
  `diag(−(1 − α/r)⁻¹, −r², −r² sin² θ, 1 − α/r)`.
* `gSchwInv α x`: explicit diagonal inverse of `gSchw α x`.
* `schwChart α x`: chart regularity domain `r ≠ 0 ∧ r ≠ α ∧ sin θ ≠ 0` (larger than the print's range `r > α`).
* `schwAuxR α r`: Schwarzschild's auxiliary radial function `R(r) = (r³ + α³)^{1/3}` (eq. (14), p. 194), which maps
  Schwarzschild's origin `r = 0` to `R = α` (by (13), `ρ = α³`, the print puts the discontinuity of `f₁` at the
  origin; "event horizon" is a later term).
* `gSchwUnimod α u`: Schwarzschild's original unimodular metric (`det g = −1`, (5), p. 190; eqs. (6)–(14),
  pp. 191–194) in polar determinant-1 coordinates `u = (x₁, x₂, x₃, t)` with `x₁ = r³/3`, `x₂ = −cos θ`, `x₃ = φ`,
  `x₄ = t`.
* `schwCoordMap α x` and `schwJac x`: the coordinate transformation `(R, θ, φ, t) ↦ ((R³ − α³)/3, −cos θ, φ, t)`
  and its diagonal Jacobian matrix `diag(R², sin θ, 1, 1)` pulling `gSchwUnimod` back to `gSchw`.
* `kretschmann g x`: the full Kretschmann curvature scalar `K = R_{abcd} R^{abcd}` computed directly from
  `Core.riemann`, evaluating to `12 α² / r⁶` for `gSchw α`.
-/

namespace Einstein1916.Schwarzschild

open Matrix Finset
open EinsteinFormal.Core

/-- Exterior Schwarzschild metric `diag(−(1 − α/r)⁻¹, −r², −r² sin² θ, 1 − α/r)` in coordinates
`x = (r, θ, φ, t)` (signature `(−, −, −, +)`, `c = 1`). -/
noncomputable def gSchw (α : ℝ) : MetricField 4 :=
  fun x => Matrix.diagonal
    ![-((1 - α / x 0)⁻¹),
      -(x 0 ^ 2),
      -(x 0 ^ 2 * Real.sin (x 1) ^ 2),
      1 - α / x 0]

/-- Explicit diagonal inverse of `gSchw α x`. -/
noncomputable def gSchwInv (α : ℝ) : MetricField 4 :=
  fun x => Matrix.diagonal
    ![-(1 - α / x 0),
      -((x 0 ^ 2)⁻¹),
      -((x 0 ^ 2 * Real.sin (x 1) ^ 2)⁻¹),
      (1 - α / x 0)⁻¹]

/-- Chart regularity domain for `gSchw α`: `r ≠ 0`, `r ≠ α`, and `sin θ ≠ 0`. -/
def schwChart (α : ℝ) (x : Point 4) : Prop :=
  x 0 ≠ 0 ∧ x 0 ≠ α ∧ Real.sin (x 1) ≠ 0

/-- Schwarzschild's (1916, eq. (14), p. 194) auxiliary radial variable `R(r) = (r³ + α³)^{1/3}`. -/
noncomputable def schwAuxR (α r : ℝ) : ℝ :=
  (r ^ 3 + α ^ 3) ^ ((1 : ℝ) / 3)

/-- Auxiliary radius expressed in Schwarzschild's unimodular radial coordinate `x₁ = r³/3`:
`R(x₁) = (3 x₁ + α³)^{1/3}`. -/
noncomputable def schwAuxR_of_x1 (α x₁ : ℝ) : ℝ :=
  (3 * x₁ + α ^ 3) ^ ((1 : ℝ) / 3)

/-- Schwarzschild's original unimodular exterior metric (eqs. (6)–(14), pp. 191–194) in coordinates
`u = (x₁, x₂, x₃, t)` (`x₁ = r³/3`, `x₂ = −cos θ`, `x₃ = φ`, `x₄ = t`), satisfying `det g = −1` (`√−g = 1`). -/
noncomputable def gSchwUnimod (α : ℝ) : MetricField 4 :=
  fun u =>
    let R := schwAuxR_of_x1 α (u 0)
    Matrix.diagonal
      ![-((R ^ 4 * (1 - α / R))⁻¹),
        -(R ^ 2 / (1 - u 1 ^ 2)),
        -(R ^ 2 * (1 - u 1 ^ 2)),
        1 - α / R]

/-- Coordinate transformation from standard exterior coordinates `x = (R, θ, φ, t)` (`R > α`) to
Schwarzschild's unimodular coordinates `u = ((R³ − α³)/3, −cos θ, φ, t)`. -/
noncomputable def schwCoordMap (α : ℝ) (x : Point 4) : Point 4 :=
  ![(x 0 ^ 3 - α ^ 3) / 3, -Real.cos (x 1), x 2, x 3]

/-- Diagonal Jacobian matrix `∂u^a / ∂x^μ = diag(R², sin θ, 1, 1)` of `schwCoordMap α`. -/
noncomputable def schwJac (x : Point 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![x 0 ^ 2, Real.sin (x 1), 1, 1]

/-- Full Kretschmann curvature invariant `K = R_{abcd} R^{abcd} = g_{ae} g^{bj} g^{ck} g^{dl} R^e_{bcd} R^a_{jkl}`
computed from `EinsteinFormal.Core.riemann`. -/
noncomputable def kretschmann (g : MetricField 4) (x : Point 4) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
    ∑ e : Fin 4, ∑ j : Fin 4, ∑ k : Fin 4, ∑ l : Fin 4,
      g x a e * invMetric g x b j * invMetric g x c k * invMetric g x d l *
        riemann g x e b c d * riemann g x a j k l

end Einstein1916.Schwarzschild
