import EinsteinFormal.Schwarzschild1916.Defs61b
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Definitions for Einstein & Rosen (1935): The Particle Problem (Bridge) & Kruskal Light-Cone Lemma, leg 76

Primary historical sources:
* A. Einstein and N. Rosen, *The Particle Problem in the General Theory of Relativity*,
  Physical Review **48** (1935), 73–77.
* M. D. Kruskal, *Maximal Extension of Schwarzschild Metric*, Physical Review **119** (1960), 1743–1745.
* R. W. Fuller and J. A. Wheeler, *Causality and Multiply Connected Space-Time*,
  Physical Review **128** (1962), 919–929.

Conventions match `EinsteinFormal.Core.CoordinateGR` and `Einstein1916.Schwarzschild` (`c = 1`,
signature `(−, −, −, +)`, Schwarzschild radius `α = 2 G M > 0`, coordinates `x = (u, θ, φ, t)`
with bridge radial coordinate `u = x 0 ∈ ℝ` satisfying `u² = r − α`):

* `erRadius α u`: Schwarzschild radial coordinate `r(u) = u² + α` (Einstein & Rosen 1935, p. 75: the unnumbered
  substitution `u² = r − 2m`, before eq. (5a); here `α = 2m`).
* `gER α`: Einstein–Rosen bridge metric in `(u, θ, φ, t)`:
  `diag(−4(u² + α), −(u² + α)², −(u² + α)² sin² θ, u² / (u² + α))`.
  Finite at `u = 0` (`r = α`), invariant under the sheet reflection `u ↦ −u`, and degenerate at `u = 0` (`g_{tt} = 0`).
* `gERInv α`: explicit diagonal inverse of `gER α` for `u ≠ 0, sin θ ≠ 0`.
* `erChart α x`: regularity domain `0 < α ∧ u ≠ 0 ∧ sin θ ≠ 0`.
* `erReflect x`: sheet involution `(u, θ, φ, t) ↦ (−u, θ, φ, t)`.
* `erToSchwMap α x`, `erToSchwJac x`: map `(u, θ, φ, t) ↦ (u² + α, θ, φ, t)` onto `gSchw α` and Jacobian.
* `erSphereArea α u`: surface area `4 π (u² + α)²` of the constant-`(t, u)` 2-sphere (throat minimum at `u = 0`).
* `erKruskalMap α x`, `erKruskalJac α x`: global two-sheeted Kruskal–Szekeres pullback map (collapsing the
  `t`-direction at the throat `u = 0`) of both bridge sheets `u > 0` (Region I),
  `u = 0` (bifurcation 2-sphere), and `u < 0` (Region III) into Kruskal–Szekeres coordinates `(X, θ, φ, T)`.
-/

namespace Einstein1935.EinsteinRosen

open Matrix
open EinsteinFormal.Core
open Einstein1916.Schwarzschild

/-- Einstein–Rosen radial coordinate `r(u) = u² + α` (`u² = r − α`; Einstein & Rosen 1935, p. 75, unnumbered,
with `α = 2m`). -/
def erRadius (α u : ℝ) : ℝ := u ^ 2 + α

/-- Einstein–Rosen two-sheeted bridge metric `diag(−4(u² + α), −(u² + α)², −(u² + α)² sin² θ, u²/(u² + α))`
in coordinates `x = (u, θ, φ, t)` (signature `(−, −, −, +)`). -/
noncomputable def gER (α : ℝ) : MetricField 4 :=
  fun x => Matrix.diagonal
    ![-(4 * (x 0 ^ 2 + α)),
      -((x 0 ^ 2 + α) ^ 2),
      -((x 0 ^ 2 + α) ^ 2 * Real.sin (x 1) ^ 2),
      x 0 ^ 2 / (x 0 ^ 2 + α)]

/-- Explicit diagonal inverse of `gER α x` on either exterior sheet (`u ≠ 0`, `sin θ ≠ 0`). -/
noncomputable def gERInv (α : ℝ) : MetricField 4 :=
  fun x => Matrix.diagonal
    ![-((4 * (x 0 ^ 2 + α))⁻¹),
      -(((x 0 ^ 2 + α) ^ 2)⁻¹),
      -(((x 0 ^ 2 + α) ^ 2 * Real.sin (x 1) ^ 2)⁻¹),
      (x 0 ^ 2 + α) / x 0 ^ 2]

/-- Regularity domain for `gER α`: `α > 0`, off-throat `u ≠ 0`, and non-polar `sin θ ≠ 0`. -/
def erChart (α : ℝ) (x : Point 4) : Prop :=
  0 < α ∧ x 0 ≠ 0 ∧ Real.sin (x 1) ≠ 0

/-- Sheet-reflection `ℤ₂` involution `(u, θ, φ, t) ↦ (−u, θ, φ, t)` interchanging the two exterior copies. -/
def erReflect (x : Point 4) : Point 4 :=
  ![-(x 0), x 1, x 2, x 3]

/-- Sheet projection `(u, θ, φ, t) ↦ (u² + α, θ, φ, t)` mapping both `u > 0` and `u < 0` onto `r > α`. -/
def erToSchwMap (α : ℝ) (x : Point 4) : Point 4 :=
  ![x 0 ^ 2 + α, x 1, x 2, x 3]

/-- Diagonal Jacobian matrix `diag(2 u, 1, 1, 1)` of `erToSchwMap α`. -/
def erToSchwJac (x : Point 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![2 * x 0, 1, 1, 1]

/-- Area `A(u) = 4 π (u² + α)²` of the constant-`(t, u)` 2-sphere across the Einstein–Rosen bridge. -/
noncomputable def erSphereArea (α u : ℝ) : ℝ :=
  4 * Real.pi * (u ^ 2 + α) ^ 2

/-- Global two-sheeted Kruskal–Szekeres pullback map `(u, θ, φ, t) ↦ (X, θ, φ, T)` (collapsing the
`t`-direction at the throat `u = 0`): Kruskal's (1960) map, Table II, p. 1744, with Einstein–Rosen's `r = u² + α`,
p. 75, and the sign of `u`. Neither paper has the composite.
`X = (u / √α) exp((u² + α)/(2α)) cosh(t/(2α))`, `T = (u / √α) exp((u² + α)/(2α)) sinh(t/(2α))`. -/
noncomputable def erKruskalMap (α : ℝ) (x : Point 4) : Point 4 :=
  let r := x 0 ^ 2 + α
  let S := (x 0 / Real.sqrt α) * Real.exp (r / (2 * α))
  ![S * Real.cosh (x 3 / (2 * α)), x 1, x 2, S * Real.sinh (x 3 / (2 * α))]

/-- Jacobian matrix `∂(X, θ, φ, T) / ∂(u, θ, φ, t)` of `erKruskalMap α` (non-degenerate off
the throat `u ≠ 0`, rank 3 with vanishing `t`-column at `u = 0`). -/
noncomputable def erKruskalJac (α : ℝ) (x : Point 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 0 ^ 2 + α
  let S := (x 0 / Real.sqrt α) * Real.exp (r / (2 * α))
  let S' := (r / (α * Real.sqrt α)) * Real.exp (r / (2 * α))
  !![S' * Real.cosh (x 3 / (2 * α)), 0, 0, (S / (2 * α)) * Real.sinh (x 3 / (2 * α));
     0, 1, 0, 0;
     0, 0, 1, 0;
     S' * Real.sinh (x 3 / (2 * α)), 0, 0, (S / (2 * α)) * Real.cosh (x 3 / (2 * α))]

end Einstein1935.EinsteinRosen
