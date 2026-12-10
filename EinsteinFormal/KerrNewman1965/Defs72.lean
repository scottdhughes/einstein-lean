import EinsteinFormal.Kerr1963.Defs67
import EinsteinFormal.ReissnerNordstrom1916.Defs66

/-!
# Definitions for Kerr–Newman (1965) charged rotating black holes, leg 72

Primary historical source:
* E. T. Newman, E. Couch, K. Chinnapared, A. Exton, A. Prakash & R. Torrence,
  *Metric of a Rotating, Charged Mass*, J. Math. Phys. **6** (1965), 918–919.

Unifies the rotating Kerr spacetime (`Einstein1963.Kerr`, `Q = 0`) and the static charged Reissner–Nordström
spacetime (`Einstein1916.ReissnerNordstrom`, `a = 0`) in Boyer–Lindquist coordinates `x = (r, θ, φ, t)`
(`c = 1`, signature `(−, −, −, +)`, reusing `kerrSigma`, `emFieldUp`, and `emStressTensor`):

* `knDelta M a Q r = r² − 2 M r + a² + Q²`.
* `knRho M Q r = 2 M r − Q²`.
* `knA M a Q r θ = (r² + a²)² − a² Δ(r) sin² θ`.
* `gKN M a Q x`, `gKNInv M a Q x`: exact Boyer–Lindquist Kerr–Newman metric and its inverse.
* `knChart M a Q x`: chart regularity domain `Σ > 0 ∧ Δ ≠ 0 ∧ sin θ ≠ 0`.
* `knPotential a Q x`: electromagnetic 4-potential `A_μ = (0, 0, −Q r a sin² θ / Σ, Q r / Σ)`.
* `emFieldKN a Q x`: exact Faraday 2-form `F_{μν} = ∂_μ A_ν − ∂_ν A_μ`.
-/

namespace Einstein1965.KerrNewman

open Matrix Finset
open EinsteinFormal.Core
open Einstein1963.Kerr (kerrSigma gKerr)
open Einstein1916.ReissnerNordstrom (rnFactor gRN emFieldRN emFieldUp emStressTensor)

/-- Kerr–Newman horizon function `Δ(r) = r² − 2 M r + a² + Q²`. -/
def knDelta (M a Q r : ℝ) : ℝ :=
  r ^ 2 - 2 * M * r + a ^ 2 + Q ^ 2

/-- Kerr–Newman mass-charge combination `ρ(r) = 2 M r − Q²`. -/
def knRho (M Q r : ℝ) : ℝ :=
  2 * M * r - Q ^ 2

/-- Kerr–Newman auxiliary function `A(r, θ) = (r² + a²)² − a² Δ(r) sin² θ`. -/
noncomputable def knA (M a Q r θ : ℝ) : ℝ :=
  (r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * knDelta M a Q r * Real.sin θ ^ 2

/-- Boyer–Lindquist Kerr–Newman metric (`signature (−, −, −, +)`, `c = 1`, coords `(r, θ, φ, t)`):
`ds² = −(Σ/Δ) dr² − Σ dθ² − (A sin² θ / Σ) dφ² + (1 − (2Mr − Q²)/Σ) dt² + (2(2Mr − Q²) a sin² θ / Σ) dt dφ`. -/
noncomputable def gKN (M a Q : ℝ) : MetricField 4 :=
  fun x =>
    let r := x 0
    let θ := x 1
    let s := Real.sin θ
    let Sig := kerrSigma a r θ
    let Δ := knDelta M a Q r
    let A := knA M a Q r θ
    let ρ := knRho M Q r
    !![-(Sig / Δ), 0, 0, 0;
       0, -Sig, 0, 0;
       0, 0, -(A * s ^ 2 / Sig), ρ * a * s ^ 2 / Sig;
       0, 0, ρ * a * s ^ 2 / Sig, 1 - ρ / Sig]

/-- Explicit inverse of `gKN M a Q x` on `knChart M a Q x`. -/
noncomputable def gKNInv (M a Q : ℝ) : MetricField 4 :=
  fun x =>
    let r := x 0
    let θ := x 1
    let s := Real.sin θ
    let Sig := kerrSigma a r θ
    let Δ := knDelta M a Q r
    let A := knA M a Q r θ
    let ρ := knRho M Q r
    !![-(Δ / Sig), 0, 0, 0;
       0, -Sig⁻¹, 0, 0;
       0, 0, -((Δ - a ^ 2 * s ^ 2) / (Sig * Δ * s ^ 2)), ρ * a / (Sig * Δ);
       0, 0, ρ * a / (Sig * Δ), A / (Sig * Δ)]

/-- Boyer–Lindquist chart regularity domain for Kerr–Newman: `Σ > 0`, `Δ ≠ 0`, and `sin θ ≠ 0`. -/
def knChart (M a Q : ℝ) (x : Point 4) : Prop :=
  0 < kerrSigma a (x 0) (x 1) ∧ knDelta M a Q (x 0) ≠ 0 ∧ Real.sin (x 1) ≠ 0

/-- Kerr–Newman electromagnetic 4-potential `A_μ = (0, 0, −Q r a sin² θ / Σ, Q r / Σ)`. -/
noncomputable def knPotential (a Q : ℝ) (x : Point 4) : Point 4 :=
  let r := x 0
  let s := Real.sin (x 1)
  let Sig := kerrSigma a r (x 1)
  ![0, 0, -(Q * r * a * s ^ 2 / Sig), Q * r / Sig]

/-- Kerr–Newman Faraday electromagnetic 2-form `F_{μν} = ∂_μ A_ν − ∂_ν A_μ`. -/
noncomputable def emFieldKN (a Q : ℝ) (x : Point 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let r := x 0
  let s := Real.sin (x 1)
  let c := Real.cos (x 1)
  let Sig := kerrSigma a r (x 1)
  let K := a ^ 2 * c ^ 2 - r ^ 2
  let r2a2 := r ^ 2 + a ^ 2
  !![0, 0, -(Q * a * s ^ 2 * K / Sig ^ 2), Q * K / Sig ^ 2;
     0, 0, -(2 * Q * r * a * r2a2 * s * c / Sig ^ 2), 2 * Q * r * a ^ 2 * s * c / Sig ^ 2;
     Q * a * s ^ 2 * K / Sig ^ 2, 2 * Q * r * a * r2a2 * s * c / Sig ^ 2, 0, 0;
     -(Q * K / Sig ^ 2), -(2 * Q * r * a ^ 2 * s * c / Sig ^ 2), 0, 0]

end Einstein1965.KerrNewman
