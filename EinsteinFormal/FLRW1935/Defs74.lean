import EinsteinFormal.Core.CoordinateGR
import EinsteinFormal.Friedmann1922.Defs60
import EinsteinFormal.Lemaitre1927.Defs63
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions for Robertson (1935–1936), Walker (1937), and Etherington (1933): Unified FLRW Cosmology, leg 74

Primary historical sources:
* H. P. Robertson, *Relativistic Cosmology*, Rev. Mod. Phys. **5** (1933), 62–90.
* H. P. Robertson, *Kinematics and World-Structure*,
  Astrophys. J. **82** (1935), 284–301; **83** (1936), 187–201, 257–271.
* A. G. Walker, *On Milne's Theory of World-Structure*,
  Proc. London Math. Soc. (2) **42** (1937), 90–127.
* I. M. H. Etherington, *On the Definition of Distance in General Relativity*,
  Phil. Mag. (7) **15** (1933), 761–773.

Conventions match `EinsteinFormal.Core.CoordinateGR`, `Einstein1922.Friedmann`, and `Einstein1927.Lemaitre`
(`c = 1`, signature `(−, −, −, +)`, coordinates `x = (r, θ, φ, t)` with `x 0 = r`, `x 3 = t`):

* `gRW k a x`: unified Robertson–Walker metric for arbitrary spatial curvature `k : ℝ` (covering closed `k = +1`,
  flat `k = 0`, and open `k = −1` simultaneously):
  `diag(−a(t)² / (1 − k r²), −a(t)² r², −a(t)² r² sin² θ, 1)`.
* `gRWInv k a x`: explicit diagonal inverse of `gRW k a x`.
* `rwChart k x`: radial/angular non-vanishing domain `r ≠ 0 ∧ 1 − k r² ≠ 0 ∧ sin θ ≠ 0` (metric invertibility
  requires additionally `a(t) ≠ 0`, enforced in `rwLorentzianChart` in `Defs74b`).
* `TfluidRW k a ρ p x`: covariant perfect-fluid energy-momentum tensor `T_{μν} = (ρ + p) u_μ u_ν − p g_{μν}`
  in `gRW k a`.
* `RWEq1 κ lam k a ρ t`, `RWEq2 κ lam k a p t`: unified Friedmann–Robertson–Walker energy and pressure ODEs
  for arbitrary `k : ℝ` (Robertson 1933, (3.2), p. 66, at `c = 1`).
* `gRWFlat a x`, `gRWOpen a x`: explicit flat (`k = 0`) and hyperbolic open (`k = −1`) metrics in comoving
  radial coordinate `χ`.
* `transverseDist k χ`: transverse comoving distance `S_k(χ)` (`sin χ` for `k = 1`, `χ` for `k = 0`,
  `sinh χ` for `k = −1`).
* `cosmoRedshift a tₑ t₀`, `angularDiamDist k a tₑ t₀`, `luminosityDist k a tₑ t₀`: exact cosmological
  redshift `1 + z = a(t₀)/a(tₑ)`, angular-diameter distance `d_A`, and luminosity distance `d_L`.
-/

namespace Einstein1935.FLRW

open Matrix MeasureTheory
open EinsteinFormal.Core
open Einstein1922.Friedmann (gFLRW)
open Einstein1927.Lemaitre (comovingDist)

/-- Unified Robertson–Walker metric in reduced-circumference coordinates `x = (r, θ, φ, t)` for arbitrary
spatial curvature `k : ℝ`: `diag(−a(t)² / (1 − k r²), −a(t)² r², −a(t)² r² sin² θ, 1)`. -/
noncomputable def gRW (k : ℝ) (a : ℝ → ℝ) : MetricField 4 :=
  fun x => Matrix.diagonal
    ![-(a (x 3) ^ 2 / (1 - k * x 0 ^ 2)),
      -(a (x 3) ^ 2 * x 0 ^ 2),
      -(a (x 3) ^ 2 * x 0 ^ 2 * Real.sin (x 1) ^ 2),
      1]

/-- Explicit diagonal inverse of `gRW k a x`. -/
noncomputable def gRWInv (k : ℝ) (a : ℝ → ℝ) : MetricField 4 :=
  fun x => Matrix.diagonal
    ![-((1 - k * x 0 ^ 2) / a (x 3) ^ 2),
      -(a (x 3) ^ 2 * x 0 ^ 2)⁻¹,
      -(a (x 3) ^ 2 * x 0 ^ 2 * Real.sin (x 1) ^ 2)⁻¹,
      1]

/-- Reduced-circumference radial/angular regularity domain for `gRW k a`: `r ≠ 0`, `1 − k r² ≠ 0`, and `sin θ ≠ 0`
(full metric invertibility further requires `a(t) ≠ 0`, and for `k > 0` physical Lorentzian signature requires `0 < 1 − k r²`, see `rwLorentzianChart`). -/
def rwChart (k : ℝ) (x : Point 4) : Prop :=
  x 0 ≠ 0 ∧ 1 - k * x 0 ^ 2 ≠ 0 ∧ Real.sin (x 1) ≠ 0

/-- Covariant perfect-fluid energy-momentum tensor `T_{μν} = (ρ + p) u_μ u_ν − p g_{μν}` in `gRW k a`. -/
noncomputable def TfluidRW (k : ℝ) (a ρ p : ℝ → ℝ) (x : Point 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal
    ![p (x 3) * a (x 3) ^ 2 / (1 - k * x 0 ^ 2),
      p (x 3) * a (x 3) ^ 2 * x 0 ^ 2,
      p (x 3) * a (x 3) ^ 2 * x 0 ^ 2 * Real.sin (x 1) ^ 2,
      ρ (x 3)]

/-- Unified Friedmann–Robertson–Walker energy equation for arbitrary `k : ℝ`:
`3 ((a')² + k) / a² − λ = κ ρ`. -/
noncomputable def RWEq1 (κ lam k : ℝ) (a ρ : ℝ → ℝ) (t : ℝ) : Prop :=
  3 * ((deriv a t) ^ 2 + k) / a t ^ 2 - lam = κ * ρ t

/-- Unified Friedmann–Robertson–Walker pressure equation for arbitrary `k : ℝ`:
`2 a'' / a + ((a')² + k) / a² − λ = −κ p`. -/
noncomputable def RWEq2 (κ lam k : ℝ) (a p : ℝ → ℝ) (t : ℝ) : Prop :=
  2 * deriv (deriv a) t / a t + ((deriv a t) ^ 2 + k) / a t ^ 2 - lam = -κ * p t

/-- Full 16-component cosmological Einstein field equations `G_{μν} + λ g_{μν} = −κ T_{μν}` in `gRW k a`. -/
noncomputable def rwFieldEq (κ lam k : ℝ) (a ρ p : ℝ → ℝ) (x : Point 4) : Prop :=
  ∀ μ ν : Fin 4, einsteinWithLambda lam (gRW k a) x μ ν = -κ * TfluidRW k a ρ p x μ ν

/-- Flat (`k = 0`) Robertson–Walker metric in comoving spherical coordinates `(χ, θ, φ, t)`. -/
noncomputable def gRWFlat (a : ℝ → ℝ) : MetricField 4 :=
  fun x => Matrix.diagonal
    ![-(a (x 3) ^ 2),
      -(a (x 3) ^ 2 * x 0 ^ 2),
      -(a (x 3) ^ 2 * x 0 ^ 2 * Real.sin (x 1) ^ 2),
      1]

/-- Open hyperbolic (`k = −1`) Robertson–Walker metric in comoving coordinates `(χ, θ, φ, t)`:
`diag(−a(t)², −a(t)² sinh² χ, −a(t)² sinh² χ sin² θ, 1)`. -/
noncomputable def gRWOpen (a : ℝ → ℝ) : MetricField 4 :=
  fun x => Matrix.diagonal
    ![-(a (x 3) ^ 2),
      -(a (x 3) ^ 2 * Real.sinh (x 0) ^ 2),
      -(a (x 3) ^ 2 * Real.sinh (x 0) ^ 2 * Real.sin (x 1) ^ 2),
      1]

/-- Coordinate map `(χ, θ, φ, t) ↦ (sin χ, θ, φ, t)` pulling `gRW 1 a` back to closed `gFLRW a`. -/
noncomputable def rwClosedMap (x : Point 4) : Point 4 :=
  ![Real.sin (x 0), x 1, x 2, x 3]

/-- Diagonal Jacobian `diag(cos χ, 1, 1, 1)` of `rwClosedMap`. -/
noncomputable def rwClosedJac (x : Point 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![Real.cos (x 0), 1, 1, 1]

/-- Coordinate map `(χ, θ, φ, t) ↦ (sinh χ, θ, φ, t)` pulling `gRW (−1) a` back to open `gRWOpen a`. -/
noncomputable def rwOpenMap (x : Point 4) : Point 4 :=
  ![Real.sinh (x 0), x 1, x 2, x 3]

/-- Diagonal Jacobian `diag(cosh χ, 1, 1, 1)` of `rwOpenMap`. -/
noncomputable def rwOpenJac (x : Point 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![Real.cosh (x 0), 1, 1, 1]

/-- Transverse comoving distance `S_k(χ)` for spatial curvature `k ∈ {−1, 0, +1}` (generalized to `k : ℝ`):
`sin(√k χ) / √k` for `k > 0`, `χ` for `k = 0`, and `sinh(√(−k) χ) / √(−k)` for `k < 0`. -/
noncomputable def transverseDist (k χ : ℝ) : ℝ :=
  if 0 < k then Real.sin (Real.sqrt k * χ) / Real.sqrt k
  else if k < 0 then Real.sinh (Real.sqrt (-k) * χ) / Real.sqrt (-k)
  else χ

/-- Cosmological redshift `z = a(t₀) / a(tₑ) − 1` between emission time `tₑ` and observation time `t₀`. -/
noncomputable def cosmoRedshift (a : ℝ → ℝ) (tₑ t₀ : ℝ) : ℝ :=
  a t₀ / a tₑ - 1

/-- Angular-diameter distance `d_A(tₑ, t₀) = a(tₑ) · S_k(χ(tₑ, t₀))`. -/
noncomputable def angularDiamDist (k : ℝ) (a : ℝ → ℝ) (tₑ t₀ : ℝ) : ℝ :=
  a tₑ * transverseDist k (comovingDist a tₑ t₀)

/-- Luminosity distance `d_L(tₑ, t₀) = (1 + z) · a(t₀) · S_k(χ(tₑ, t₀)) = (a(t₀)² / a(tₑ)) · S_k(χ)`. -/
noncomputable def luminosityDist (k : ℝ) (a : ℝ → ℝ) (tₑ t₀ : ℝ) : ℝ :=
  (1 + cosmoRedshift a tₑ t₀) * a t₀ * transverseDist k (comovingDist a tₑ t₀)

end Einstein1935.FLRW
