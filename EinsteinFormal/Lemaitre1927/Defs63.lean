import EinsteinFormal.Friedmann1922.Defs60
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions for Lemaître (1927): expanding universe, cosmological redshift, and Hubble–Lemaître law, leg 63

Primary historical sources:
* G. Lemaître, *Un Univers homogène de masse constante et de rayon croissant rendant compte de la vitesse radiale
  des nébuleuses extra-galactiques*, Annales de la Société Scientifique de Bruxelles **47A** (1927), 49–59
  (English translation: *Monthly Notices of the Royal Astronomical Society* **91** (1931), 483–490).
* A. S. Eddington, *On the Instability of Einstein's Spherical World*, Monthly Notices of the Royal Astronomical
  Society **90** (1930), 668–678.

Conventions match `EinsteinFormal.Core.CoordinateGR` and `Einstein1922.Friedmann` (`c = 1`, signature `(−, −, −, +)`,
coordinates `x = (χ, θ, φ, t)` with `x 3 = t`):

* `TfluidFLRW R ρ p x`: covariant perfect-fluid energy-momentum tensor `T_{μν} = (ρ + p) u_μ u_ν − p g_{μν}`
  with isotropic pressure `p(t)` in the closed FLRW metric `gFLRW R`.
* `LemaitreEq2 κ lam R ρ t`: Lemaître's eq. (2), `3 ((R')² + 1) / R² − λ = κ ρ`.
* `LemaitreEq3 κ lam R p t`: Lemaître's eq. (3), `2 R'' / R + ((R')² + 1) / R² − λ = −κ p`.
* `LemaitreEq4 R ρ p t`: Lemaître's conservation law, eqs. (4)–(5), in the form of (5): `d(ρ R³)/dt + p d(R³)/dt = 0`.
* `comovingDist R t₁ t₂`: comoving radial distance `χ = ∫_{t₁}^{t₂} dt / R(t)` along a radial null geodesic.
* `eddLemaitrePotential R_E r`: exact factored Friedmann–Lemaître potential
  `(r − R_E)² (r + 2 R_E) / (3 R_E² r)` for dust with `κ ρ R³ = 2 R_E`, as in Einstein's universe (the
  print's `α` is `κ ρ R³`, with the value `2 R₀` there), and `λ = 1 / R_E²` (`R_E` is the print's `R₀`, (15), p. 54; the
  print's own `R_E`, (17), p. 54, is a different radius).
-/

namespace Einstein1927.Lemaitre

open Matrix MeasureTheory
open EinsteinFormal.Core
open Einstein1922.Friedmann (gFLRW flrwChart)

/-- Covariant perfect-fluid energy-momentum tensor `T_{μν} = (ρ + p) u_μ u_ν − p g_{μν}` in closed
FLRW coordinates `(χ, θ, φ, t)` (`c = 1`, signature `(−, −, −, +)`). -/
noncomputable def TfluidFLRW (R ρ p : ℝ → ℝ) (x : Point 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal
    ![p (x 3) * R (x 3) ^ 2,
      p (x 3) * R (x 3) ^ 2 * Real.sin (x 0) ^ 2,
      p (x 3) * R (x 3) ^ 2 * Real.sin (x 0) ^ 2 * Real.sin (x 1) ^ 2,
      ρ (x 3)]

/-- Lemaître (1927) eq. (2) (`c = 1`): energy-density equation `3 ((R')² + 1) / R² − λ = κ ρ`. -/
noncomputable def LemaitreEq2 (κ lam : ℝ) (R ρ : ℝ → ℝ) (t : ℝ) : Prop :=
  3 * ((deriv R t) ^ 2 + 1) / R t ^ 2 - lam = κ * ρ t

/-- Lemaître (1927) eq. (3) (`c = 1`): pressure equation `2 R'' / R + ((R')² + 1) / R² − λ = −κ p`. -/
noncomputable def LemaitreEq3 (κ lam : ℝ) (R p : ℝ → ℝ) (t : ℝ) : Prop :=
  2 * deriv (deriv R) t / R t + ((deriv R t) ^ 2 + 1) / R t ^ 2 - lam = -κ * p t

/-- Lemaître (1927) eqs. (4)–(5), p. 52, in the form of (5): adiabatic conservation `d(ρ R³)/dt + p d(R³)/dt = 0`. -/
noncomputable def LemaitreEq4 (R ρ p : ℝ → ℝ) (t : ℝ) : Prop :=
  deriv (fun s => ρ s * R s ^ 3) t + p t * deriv (fun s => R s ^ 3) t = 0

/-- Full 16-component cosmological Einstein field equations `G_{μν} + λ g_{μν} = −κ T_{μν}` for a
homogeneous isotropic perfect fluid `(ρ, p)` in `gFLRW R`. -/
noncomputable def lemaitreFieldEq (κ lam : ℝ) (R ρ p : ℝ → ℝ) (x : Point 4) : Prop :=
  ∀ μ ν : Fin 4,
    einsteinWithLambda lam (gFLRW R) x μ ν = -κ * TfluidFLRW R ρ p x μ ν

/-- Comoving radial angular separation `χ = ∫_{t₁}^{t₂} dt / R(t)` traversed by a radial null ray
(`ds² = −R(t)² dχ² + dt² = 0`) between cosmic times `t₁` and `t₂`. -/
noncomputable def comovingDist (R : ℝ → ℝ) (t₁ t₂ : ℝ) : ℝ :=
  ∫ t in t₁..t₂, (R t)⁻¹

/-- Factored Friedmann–Lemaître effective potential `(R')² = (r − R_E)² (r + 2 R_E) / (3 R_E² r)`
for Lemaître's (1927, eq. (11), p. 53, with `β = 0`) dust cosmology with `λ = 1 / R_E²` and `κ ρ R³ = 2 R_E`
(the print's (15)–(16), p. 54, where this radius is written `R₀`). -/
noncomputable def eddLemaitrePotential (R_E r : ℝ) : ℝ :=
  (r - R_E) ^ 2 * (r + 2 * R_E) / (3 * R_E ^ 2 * r)

end Einstein1927.Lemaitre
