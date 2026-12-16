import EinsteinFormal.Friedmann1922.Defs60
import EinsteinFormal.Schwarzschild1916.Defs61b

/-!
# Definitions for Oppenheimer–Snyder (1939) dust collapse through `r = 2 M`, leg 68

Primary historical source:
* J. R. Oppenheimer & H. Snyder, *On Continued Gravitational Contraction*,
  Phys. Rev. **56** (1939), 455–459.

Relates a closed `k = +1` dust Friedmann–Lemaître interior with the exterior Schwarzschild spacetime and ingoing
Eddington–Finkelstein coordinates (`Einstein1916.Schwarzschild`). The closed interior, the cycloid and the
Eddington–Finkelstein coordinates are not the paper's: its interior is the case `f² = 1` (p. 457), joined to the
exterior Schwarzschild form by continuity (p. 458). The statements use
`gEF` and write the other metric components out; `gFLRW` and `gSchw` are opened but not used.

* `osScale a₀ η`: parametric closed dust scale factor `a(η) = (a₀ / 2) (1 + cos η)` collapsing from rest at `η = 0`
  (`a(0) = a₀`) to `a(π) = 0`.
* `osProperTime a₀ η`: comoving proper time `τ(η) = (a₀ / 2) (η + sin η)` (`τ(0) = 0`, collapse time `τ(π) = (π / 2) a₀`).
* `osSurfaceRadius a₀ χ₀ η`: areal radius `R_s(η) = a(η) sin χ₀` of the comoving dust-ball boundary `χ = χ₀`.
* `osMass a₀ χ₀`: total Schwarzschild gravitational mass `M = (a₀ / 2) sin³ χ₀` (`α = 2 M = a₀ sin³ χ₀`).
* `osDensity κ a₀ η`: interior homogeneous dust density `ρ(η) = 3 a₀ / (κ a(η)³)`.
* `osHorizonAngle χ₀`: conformal angle `η_h = 2 arccos(sin χ₀) = π − 2 χ₀` (`χ₀ ∈ (0, π/2)`),
  at which the stellar surface crosses its Schwarzschild radius `R_s(η_h) = 2 M`.
-/

namespace Einstein1939.OppenheimerSnyder

open EinsteinFormal.Core
open Einstein1922.Friedmann (gFLRW)
open Einstein1916.Schwarzschild (gSchw gEF)

/-- Parametric closed dust (`k = +1`, `λ = 0`) interior scale factor `a(η) = (a₀ / 2) (1 + cos η)`. -/
noncomputable def osScale (a₀ η : ℝ) : ℝ :=
  (a₀ / 2) * (1 + Real.cos η)

/-- Comoving proper time `τ(η) = (a₀ / 2) (η + sin η)` along the collapsing dust cycloid. -/
noncomputable def osProperTime (a₀ η : ℝ) : ℝ :=
  (a₀ / 2) * (η + Real.sin η)

/-- Interior dust proper-time collapse velocity `da/dτ = −sin η / (1 + cos η)`. -/
noncomputable def osScaleDot (η : ℝ) : ℝ :=
  -(Real.sin η / (1 + Real.cos η))

/-- Interior dust proper-time acceleration `d²a/dτ² = −a₀ / (2 a(η)²)`. -/
noncomputable def osScaleDDot (a₀ η : ℝ) : ℝ :=
  -(a₀ / (2 * osScale a₀ η ^ 2))

/-- Homogeneous interior dust mass density `ρ(η) = 3 a₀ / (κ a(η)³)`. -/
noncomputable def osDensity (κ a₀ η : ℝ) : ℝ :=
  3 * a₀ / (κ * osScale a₀ η ^ 3)

/-- Areal radius `R_s(η) = a(η) sin χ₀` of the comoving dust-ball boundary `χ = χ₀`. -/
noncomputable def osSurfaceRadius (a₀ χ₀ η : ℝ) : ℝ :=
  osScale a₀ η * Real.sin χ₀

/-- Proper-time radial velocity `dR_s/dτ = (da/dτ) sin χ₀` of the collapsing stellar surface. -/
noncomputable def osSurfaceRDot (χ₀ η : ℝ) : ℝ :=
  osScaleDot η * Real.sin χ₀

/-- Total Schwarzschild gravitational mass `M = (a₀ / 2) sin³ χ₀` (Schwarzschild radius `α = 2 M = a₀ sin³ χ₀`). -/
noncomputable def osMass (a₀ χ₀ : ℝ) : ℝ :=
  (a₀ / 2) * Real.sin χ₀ ^ 3

/-- Conformal angle `η_h = π − 2 χ₀` at which the dust-ball surface crosses `r = 2 M` (`R_s(η_h) = 2 M`)
(since `1 + cos(π − 2 χ₀) = 1 − cos(2 χ₀) = 2 sin² χ₀`). -/
noncomputable def osHorizonAngle (χ₀ : ℝ) : ℝ :=
  Real.pi - 2 * χ₀

/-- Exterior Schwarzschild coordinate-time rate `dt/dτ = cos χ₀ / (1 − 2M / R_s)` for the collapsing stellar surface. -/
noncomputable def osExtTDot (a₀ χ₀ η : ℝ) : ℝ :=
  Real.cos χ₀ / (1 - 2 * osMass a₀ χ₀ / osSurfaceRadius a₀ χ₀ η)

/-- Ingoing Eddington–Finkelstein null-time rate `dv/dτ = 1 / (cos χ₀ − dR_s/dτ)` along the collapsing
stellar surface. Since `cos² χ₀ − (dR_s/dτ)² = 1 − 2 M / R_s`, this equals `(cos χ₀ + dR_s/dτ) / (1 − 2 M / R_s)`
for `R_s > 2 M` and stays finite and strictly positive across `R_s = 2 M` (where `dR_s/dτ = −cos χ₀`
and `dv/dτ = 1 / (2 cos χ₀)`). -/
noncomputable def osEFVDot (χ₀ η : ℝ) : ℝ :=
  1 / (Real.cos χ₀ - osSurfaceRDot χ₀ η)

end Einstein1939.OppenheimerSnyder
