import EinsteinFormal.Core.CoordinateGR
import EinsteinFormal.Kosmologie1917.Defs50

/-!
# Definitions for Friedmann (1922) and Einstein (1922–1923): non-stationary closed cosmology

Primary historical sources:
* A. Friedmann, *Über die Krümmung des Raumes*, Zeitschrift für Physik **10** (1922), 377–386
  (English translation: *Gen. Relativ. Gravit.* **31** (1999), 1991–2000).
* A. Einstein, *Bemerkung zu der Arbeit von A. Friedmann „Über die Krümmung des Raumes“*,
  Zeitschrift für Physik **11** (1922), 326.
* A. Einstein, *Notiz zu der Arbeit von A. Friedmann „Über die Krümmung des Raumes“*,
  Zeitschrift für Physik **16** (1923), 228.

Conventions match `EinsteinFormal.Core.CoordinateGR` and `Einstein1917.Kosmologie` (`c = 1`, signature `(−, −, −, +)`,
coordinates `x = (x₁, x₂, x₃, x₄) = (χ, θ, φ, t)` indexed by `Fin 4` with `x 3 = t`):
* `gFLRW R x`: closed (`k = +1`) Friedmann–Lemaître–Robertson–Walker metric
  `diag(−R(t)², −R(t)² sin² χ, −R(t)² sin² χ sin² θ, 1)`.
* `gFLRWInv R x`: explicit diagonal inverse of `gFLRW R x`.
* `flrwChart x`: hyperspherical chart regularity condition `sin (x 0) ≠ 0 ∧ sin (x 1) ≠ 0`.
* `FriedmannEq4 lam R t`: Friedmann's spatial equation `2 R R'' + (R')² + 1 − λ R² = 0`.
* `FriedmannEq5 κ lam R ρ t`: Friedmann's energy constraint `3 (R')² + 3 − λ R² = κ ρ R²`.
* `flrwFieldEq κ lam R ρ x`: all 16 components of Einstein's cosmological field equations
  `G_{μν} − ½ g_{μν} S + λ g_{μν} = −κ T_{μν}` (equivalently `Field13a` of `Kosmologie1917`) for comoving dust
  `T^{μν} = T6 (ρ (x 3))`.
* `Tmixed ρ x`: mixed dust energy-momentum tensor `T^μ_ν = diag(0, 0, 0, ρ(x 3))`.
* `covDivMixed g T x ν`: covariant divergence `∇_μ T^μ_ν = ∂_μ T^μ_ν + Γ^μ_{μα} T^α_ν − Γ^α_{μν} T^μ_α`.
-/

namespace Einstein1922.Friedmann

open Matrix Finset
open EinsteinFormal.Core
open Einstein1917.Kosmologie (T6 lowM Rel14)

/-- Closed (`k = +1`) FLRW metric `g_{μν} = diag(−R(t)², −R(t)² sin² x₁, −R(t)² sin² x₁ sin² x₂, 1)`
in hyperspherical coordinates `(x₁, x₂, x₃, x₄) = (χ, θ, φ, t)` (signature `(−, −, −, +)`, `c = 1`). -/
noncomputable def gFLRW (R : ℝ → ℝ) : MetricField 4 :=
  fun x => Matrix.diagonal
    ![-(R (x 3) ^ 2),
      -(R (x 3) ^ 2 * Real.sin (x 0) ^ 2),
      -(R (x 3) ^ 2 * Real.sin (x 0) ^ 2 * Real.sin (x 1) ^ 2),
      1]

/-- Explicit diagonal inverse of `gFLRW R x`. -/
noncomputable def gFLRWInv (R : ℝ → ℝ) : MetricField 4 :=
  fun x => Matrix.diagonal
    ![-(R (x 3) ^ 2)⁻¹,
      -(R (x 3) ^ 2 * Real.sin (x 0) ^ 2)⁻¹,
      -(R (x 3) ^ 2 * Real.sin (x 0) ^ 2 * Real.sin (x 1) ^ 2)⁻¹,
      1]

/-- Non-degenerate coordinate chart domain for hyperspherical angles `(χ, θ)` on `S³`. -/
def flrwChart (x : Point 4) : Prop :=
  Real.sin (x 0) ≠ 0 ∧ Real.sin (x 1) ≠ 0

/-- Friedmann's (1922) spatial dynamical equation (`c = 1`): `2 R R'' + (R')² + 1 − λ R² = 0`. -/
noncomputable def FriedmannEq4 (lam : ℝ) (R : ℝ → ℝ) (t : ℝ) : Prop :=
  2 * R t * deriv (deriv R) t + (deriv R t) ^ 2 + 1 - lam * R t ^ 2 = 0

/-- Friedmann's (1922) energy-density constraint (`c = 1`): `3 (R')² + 3 − λ R² = κ ρ R²`. -/
noncomputable def FriedmannEq5 (κ lam : ℝ) (R ρ : ℝ → ℝ) (t : ℝ) : Prop :=
  3 * (deriv R t) ^ 2 + 3 - lam * R t ^ 2 = κ * ρ t * R t ^ 2

/-- Full 16-component cosmological Einstein field equations `E_{μν} + λ g_{μν} = −κ T_{μν}`
(`einsteinWithLambda lam` with `Core.ricci = B44`, matching `Kosmologie1917.Field13a`) for comoving dust
`T^{μν} = T6 (ρ t)`. -/
noncomputable def flrwFieldEq (κ lam : ℝ) (R ρ : ℝ → ℝ) (x : Point 4) : Prop :=
  ∀ μ ν : Fin 4,
    einsteinWithLambda lam (gFLRW R) x μ ν = -κ * lowM (gFLRW R x) (T6 (ρ (x 3))) μ ν

/-- Mixed energy-momentum tensor `T^μ_ν = diag(0, 0, 0, ρ(t))` of comoving pressureless dust (Friedmann's `(C)`). -/
def Tmixed (ρ : ℝ → ℝ) (x : Point 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![0, 0, 0, ρ (x 3)]

/-- Covariant divergence `∇_μ T^μ_ν = Σ_μ ∂_μ T^μ_ν + Σ_{μ,α} Γ^μ_{μα} T^α_ν − Σ_{μ,α} Γ^α_{μν} T^μ_α`
of a mixed `(1, 1)` tensor field `T`. -/
noncomputable def covDivMixed (g : MetricField 4) (T : Point 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Point 4) (ν : Fin 4) : ℝ :=
  (∑ μ : Fin 4, pderiv (fun z => T z μ ν) μ x)
    + (∑ μ : Fin 4, ∑ α : Fin 4, christoffel2 g μ α μ x * T x α ν)
    - (∑ μ : Fin 4, ∑ α : Fin 4, christoffel2 g μ ν α x * T x μ α)

/-- Closed-form de Sitter scale factor `R(t) = √(3/λ) cosh(√(λ/3) t)` for `λ > 0`. -/
noncomputable def deSitterScale (lam : ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (3 / lam) * Real.cosh (Real.sqrt (lam / 3) * t)

end Einstein1922.Friedmann
