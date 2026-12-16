import EinsteinFormal.OppenheimerSnyder1939.Defs68

/-!
# Statements for Oppenheimer–Snyder (1939) dust collapse through `r = 2 M`, leg 68

Strictly proof-isolated statement file (imports only `Defs68`). Each statement is a `Prop`, proved in `Proofs68`.

None of the three statements is printed in J. R. Oppenheimer & H. Snyder, Phys. Rev. **56** (1939), 455–459. Their
interior is the marginally bound case `f² = 1` (p. 457), not the closed (`k = +1`) dust ball used here. They match
interior and exterior by continuity (p. 458), with no extrinsic curvature. They
state the approach to `r₀` (`= 2 M`) as a limit: the boundary approaches `r₀` asymptotically, in an infinite exterior
time `t` (abstract, p. 455; p. 456), while for a comoving observer `τ` tends to a finite limit `τ₀` (p. 459). The print
states no crossing of `r₀` at a finite `τ` and has no null coordinate. The statements below treat the closed-interior
analogue.

* `EqOSCycloidInterior` (unprinted; the paper puts `f² = 1`, p. 457, and has in words a contraction towards `r₀`,
  p. 456): parametric closed (`k = +1`, `λ = 0`) dust
  `a(η) = (a₀/2)(1 + cos η)`, `τ(η) = (a₀/2)(η + sin η)` (`a₀ > 0`, `κ > 0`):
  (1) `a(0) = a₀`, `τ(0) = 0`, `a(π) = 0`, finite total collapse proper time `τ(π) = (π/2) a₀`;
  (2) `StrictMonoOn (osProperTime a₀) (Icc 0 π)` and `StrictAntiOn (osScale a₀) (Icc 0 π)`;
  (3) on `η ∈ (0, π)`: exact parametric derivatives `dτ/dη = a(η) > 0`, `da/dη = a(η) * osScaleDot η`,
      `d(osScaleDot)/dη = a(η) * osScaleDDot a₀ η`;
  (4) exact satisfaction of Friedmann's `k = +1, λ = 0` dust equations
      `osScaleDot η ^ 2 + 1 = a₀ / osScale a₀ η`,
      `3 * (osScaleDot η ^ 2 + 1) / osScale a₀ η ^ 2 = κ * osDensity κ a₀ η`,
      `2 * osScale a₀ η * osScaleDDot a₀ η + osScaleDot η ^ 2 + 1 = 0`,
      and constant dust mass conservation `osDensity κ a₀ η * osScale a₀ η ^ 3 = 3 * a₀ / κ`.
* `EqOSJunctionMatching` (unprinted; the print matches by continuity, p. 458, and its surface falls
  as if from rest at infinity (`f² = 1`), where this one has `E = cos χ₀`): scalar boundary identities relating the
  collapsing closed interior dust ball
  at comoving boundary `χ = χ₀ ∈ (0, π/2)` to the exterior Schwarzschild spacetime (its components written out in
  (4); `gSchw` itself is not used) with
  `M = (a₀ / 2) sin³ χ₀`:
  (1) initial stellar radius `R₀ = a₀ sin χ₀` strictly exceeds its Schwarzschild radius `2 M = a₀ sin³ χ₀`;
  (2) exact exterior radial free-fall energy conservation along the stellar surface for all `η ∈ (0, π)`:
      `(dR_s/dτ)² = 2 M / R_s − 2 M / R₀`, with conserved energy `E_s = √(1 − 2 M / R₀) = cos χ₀`;
  (3) the closed-form angular extrinsic-curvature expressions of the two sides agree (one component of the
      Darmois–Israel conditions, which the print does not use; neither side is computed from the metrics here):
      `R_s * √(1 − 2 M / R_s + (dR_s/dτ)²) = osScale a₀ η * sin χ₀ * cos χ₀`;
  (4) exact Schwarzschild timelike normalization along the surface for `R_s > 2 M`:
      `(1 − 2 M / R_s) * (dt/dτ)² − (1 − 2 M / R_s)⁻¹ * (dR_s/dτ)² = 1`.
* `EqOSHorizonFormation` (unprinted; the print states asymptotic approach to `r₀`, not a crossing, pp. 455, 456, 459):
  crossing of `r = 2 M` in finite proper time and divergence of the exterior `dt/dτ`:
  (1) at the conformal angle `η_h = π − 2 χ₀ ∈ (0, π)`: `osSurfaceRadius a₀ χ₀ η_h = 2 * osMass a₀ χ₀` (exact
      crossing of `r = 2 M`), with strictly positive proper time before crossing (`0 < τ(η_h)`) and strictly positive
      finite proper time remaining from the crossing to total collapse (`τ(η_h) < τ(π) = (π/2) a₀`);
  (2) for `0 < η < η_h`: `R_s(η) > 2 M`, and for `η_h < η < π`: `0 < R_s(η) < 2 M` (inside `r = 2 M`);
  (3) ingoing Eddington–Finkelstein values across `r = 2 M`: for ALL `η ∈ (0, π)` (including `η = η_h`),
      `cos χ₀ − dR_s/dτ > 0`, `osEFVDot χ₀ η = 1 / (cos χ₀ − dR_s/dτ) > 0`, at `η = η_h`
      `osEFVDot χ₀ η_h = 1 / (2 cos χ₀)`, and the surface 4-velocity `u = ![dR_s/dτ, 0, 0, dv/dτ]` satisfies
      exact unit timelike normalization in the Eddington–Finkelstein metric `gEF (2 M)` across `R_s = 2 M`;
  (4) exterior Schwarzschild coordinate-time rate `osExtTDot a₀ χ₀ η → +∞` as `η → η_h⁻` (`Tendsto ... (𝓝[<] η_h) atTop`),
      while (1) and (3) give finite values of `osProperTime` and `osEFVDot` at `η_h`. This is a different claim
      from the print's that the exterior time `t` itself tends to infinity, and neither implies the other: a
      divergent rate can have a finite integral, and an unbounded `t` does not make the rate tend to infinity.
-/

namespace Einstein1939.OppenheimerSnyder

open Set Filter Topology
open EinsteinFormal.Core
open Einstein1916.Schwarzschild (gSchw gEF)

/-- Unprinted: parametric closed (`k = +1`, `λ = 0`) dust FLRW interior (cycloid). Oppenheimer & Snyder (1939)
put `f² = 1` (p. 457), the marginally bound case; the closed interior is not their solution. In words they
have a star whose pressure cannot support it contract towards `r₀` (p. 456; abstract, p. 455). -/
def EqOSCycloidInterior : Prop :=
  ∀ a₀ κ : ℝ, 0 < a₀ → 0 < κ →
    osScale a₀ 0 = a₀ ∧ osProperTime a₀ 0 = 0 ∧
    osScale a₀ Real.pi = 0 ∧ osProperTime a₀ Real.pi = Real.pi * a₀ / 2 ∧
    StrictMonoOn (osProperTime a₀) (Icc 0 Real.pi) ∧
    StrictAntiOn (osScale a₀) (Icc 0 Real.pi) ∧
    ∀ η ∈ Ioo 0 Real.pi,
      0 < osScale a₀ η ∧
      HasDerivAt (osProperTime a₀) (osScale a₀ η) η ∧
      HasDerivAt (osScale a₀) (osScale a₀ η * osScaleDot η) η ∧
      HasDerivAt osScaleDot (osScale a₀ η * osScaleDDot a₀ η) η ∧
      osScaleDot η ^ 2 + 1 = a₀ / osScale a₀ η ∧
      3 * (osScaleDot η ^ 2 + 1) / osScale a₀ η ^ 2 = κ * osDensity κ a₀ η ∧
      2 * osScale a₀ η * osScaleDDot a₀ η + osScaleDot η ^ 2 + 1 = 0 ∧
      osDensity κ a₀ η * osScale a₀ η ^ 3 = 3 * a₀ / κ

/-- Unprinted: scalar boundary identities (mass, surface speed, angular extrinsic-curvature scalar, exterior
normalization) relating the collapsing closed (`k = +1`) dust interior at comoving radius `χ₀ ∈ (0, π/2)` to the
exterior Schwarzschild spacetime of mass `M = (a₀ / 2) sin³ χ₀`. Oppenheimer & Snyder's interior is `f² = 1`
(p. 457), their surface falls as if from rest at infinity (here `E = cos χ₀`), and they match by continuity
(p. 458). -/
def EqOSJunctionMatching : Prop :=
  ∀ a₀ χ₀ : ℝ, 0 < a₀ → χ₀ ∈ Ioo 0 (Real.pi / 2) →
    let M := osMass a₀ χ₀
    let R₀ := osSurfaceRadius a₀ χ₀ 0
    0 < M ∧ 2 * M < R₀ ∧ Real.sqrt (1 - 2 * M / R₀) = Real.cos χ₀ ∧
    ∀ η ∈ Ioo 0 Real.pi,
      let R := osSurfaceRadius a₀ χ₀ η
      let Rdot := osSurfaceRDot χ₀ η
      0 < R ∧
      Rdot ^ 2 = 2 * M / R - 2 * M / R₀ ∧
      R * Real.sqrt (1 - 2 * M / R + Rdot ^ 2) = osScale a₀ η * Real.sin χ₀ * Real.cos χ₀ ∧
      (2 * M < R →
        (1 - 2 * M / R) * osExtTDot a₀ χ₀ η ^ 2 - (1 - 2 * M / R)⁻¹ * Rdot ^ 2 = 1)

/-- Unprinted: crossing of `r = 2 M` in finite comoving proper time for the closed (`k = +1`) dust ball,
Eddington–Finkelstein unit normalization of the surface velocity across `R_s = 2 M` (coordinates from the later
sources cited in `Defs61b`), and divergence of the exterior Schwarzschild coordinate-time rate `dt/dτ → +∞` as
`η → η_h⁻`. Oppenheimer & Snyder state only a limit: the boundary approaches `r₀` asymptotically, in an infinite
exterior time `t` (abstract, p. 455; p. 456), while the comoving `τ` tends to a finite `τ₀` (p. 459). A divergent rate
`dt/dτ` and their `t → ∞` are different claims; neither implies the other. -/
def EqOSHorizonFormation : Prop :=
  ∀ a₀ χ₀ : ℝ, 0 < a₀ → χ₀ ∈ Ioo 0 (Real.pi / 2) →
    let M := osMass a₀ χ₀
    let ηh := osHorizonAngle χ₀
    ηh ∈ Ioo 0 Real.pi ∧
    osSurfaceRadius a₀ χ₀ ηh = 2 * M ∧
    0 < osProperTime a₀ ηh ∧ osProperTime a₀ ηh < osProperTime a₀ Real.pi ∧
    (∀ η ∈ Ioo 0 ηh, 2 * M < osSurfaceRadius a₀ χ₀ η) ∧
    (∀ η ∈ Ioo ηh Real.pi, 0 < osSurfaceRadius a₀ χ₀ η ∧ osSurfaceRadius a₀ χ₀ η < 2 * M) ∧
    (∀ η ∈ Ioo 0 Real.pi,
      0 < Real.cos χ₀ - osSurfaceRDot χ₀ η ∧
      0 < osEFVDot χ₀ η ∧
      (∀ θ φ v : ℝ,
        let x : Point 4 := ![osSurfaceRadius a₀ χ₀ η, θ, φ, v]
        let u : Point 4 := ![osSurfaceRDot χ₀ η, 0, 0, osEFVDot χ₀ η]
        ∑ μ : Fin 4, ∑ ν : Fin 4, gEF (2 * M) x μ ν * u μ * u ν = 1)) ∧
    osEFVDot χ₀ ηh = 1 / (2 * Real.cos χ₀) ∧
    Tendsto (osExtTDot a₀ χ₀) (𝓝[<] ηh) atTop

end Einstein1939.OppenheimerSnyder
