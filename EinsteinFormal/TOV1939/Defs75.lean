import EinsteinFormal.Core.CoordinateGR
import EinsteinFormal.Schwarzschild1916.Defs61
import EinsteinFormal.Schwarzschild1916.Defs62

/-!
# Definitions for Tolman (1939), Oppenheimer–Volkoff (1939), and Buchdahl (1959): Relativistic Stars, leg 75

Primary historical sources:
* R. C. Tolman, *Static Solutions of Einstein's Field Equations for Spheres of Fluid*,
  Phys. Rev. **55** (1939), 364–373.
* J. R. Oppenheimer & G. M. Volkoff, *On Massive Neutron Cores*,
  Phys. Rev. **55** (1939), 374–381.
* H. A. Buchdahl, *General Relativistic Fluid Spheres*,
  Phys. Rev. **116** (1959), 1027–1034.

Geometrized units `G = c = 1` (`κ = 8 π`), signature `(−, −, −, +)`, coordinates `x = (r, θ, φ, t)`
matching `EinsteinFormal.Core.CoordinateGR` and `Einstein1916.Schwarzschild`:

* `gTOV A B x`: general static spherically symmetric stellar metric `diag(−A(r), −r², −r² sin² θ, B(r))`.
* `gTOVInv A B x`: explicit diagonal inverse of `gTOV A B x`.
* `tovChart A B x`: chart regularity domain `0 < r ∧ 0 < A r ∧ 0 < B r ∧ sin θ ≠ 0`.
* `tovMass A r`: enclosed gravitational mass `m(r) = (r / 2)(1 − A(r)⁻¹)` (so `A(r) = (1 − 2 m(r)/r)⁻¹`).
* `tovFieldEq A B ρ p x`: full 16-component static perfect-fluid Einstein equations
  `G_{μν} = −8 π T_{μν}` with `TfluidStatic` from `Schwarzschild1916.Defs62`.
* `TOVMassODE m ρ r`, `TOVPotentialODE B m p r`, `TOVPressureODE m ρ p r`: the mass equation and the
  hydrostatic-equilibrium equation of Oppenheimer–Volkoff, (9) and (10), p. 376, and the potential equation, their (3),
  p. 375, in the form of Buchdahl's (1959) (2.9), p. 1028.
-/

namespace Einstein1939.TOV

open Matrix
open EinsteinFormal.Core
open Einstein1916.Schwarzschild (gSchw gSchwInt schwIntS schwIntB pSchwInt TfluidStatic)

/-- General static spherically symmetric metric `diag(−A(r), −r², −r² sin² θ, B(r))` in areal coordinates
`x = (r, θ, φ, t)` (`c = G = 1`, signature `(−, −, −, +)`). -/
noncomputable def gTOV (A B : ℝ → ℝ) : MetricField 4 :=
  fun x => Matrix.diagonal
    ![-(A (x 0)),
      -(x 0 ^ 2),
      -(x 0 ^ 2 * Real.sin (x 1) ^ 2),
      B (x 0)]

/-- Explicit diagonal inverse of `gTOV A B x`. -/
noncomputable def gTOVInv (A B : ℝ → ℝ) : MetricField 4 :=
  fun x => Matrix.diagonal
    ![-(A (x 0))⁻¹,
      -(x 0 ^ 2)⁻¹,
      -(x 0 ^ 2 * Real.sin (x 1) ^ 2)⁻¹,
      (B (x 0))⁻¹]

/-- Chart regularity domain for `gTOV A B`: `0 < r`, `0 < A r`, `0 < B r`, and `sin θ ≠ 0`. -/
def tovChart (A B : ℝ → ℝ) (x : Point 4) : Prop :=
  0 < x 0 ∧ 0 < A (x 0) ∧ 0 < B (x 0) ∧ Real.sin (x 1) ≠ 0

/-- Enclosed gravitational mass `m(r) = (r / 2)(1 − A(r)⁻¹)`, equivalent to `A(r) = (1 − 2 m(r) / r)⁻¹`:
Oppenheimer–Volkoff's `u`, (8), p. 376; in later work the Misner–Sharp mass. -/
noncomputable def tovMass (A : ℝ → ℝ) (r : ℝ) : ℝ :=
  (r / 2) * (1 - (A r)⁻¹)

/-- Full 16-component static perfect-fluid Einstein field equations `G_{μν} = −8 π T_{μν}` in `gTOV A B`. -/
noncomputable def tovFieldEq (A B ρ p : ℝ → ℝ) (x : Point 4) : Prop :=
  ∀ μ ν : Fin 4,
    einsteinTensor (gTOV A B) x μ ν = -(8 * Real.pi) * TfluidStatic (gTOV A B x) (ρ (x 0)) (p (x 0)) μ ν

/-- Mass equation `dm/dr = 4 π r² ρ(r)`: Oppenheimer–Volkoff (1939), (9), p. 376, with `m` for their `u` of (8). -/
noncomputable def TOVMassODE (m ρ : ℝ → ℝ) (r : ℝ) : Prop :=
  deriv m r = 4 * Real.pi * r ^ 2 * ρ r

/-- Gravitational-potential equation `B'(r) / (2 B(r)) = (m(r) + 4 π r³ p(r)) / (r (r − 2 m(r)))`: Buchdahl (1959),
(2.9), p. 1028, `P = 2 y² ζ_,x / ζ − w`, with `P = 4 π p`, `x = r²`, `ζ = √B`, `w = m / r³` and `y² = 1 − 2 m / r`.
It is also Oppenheimer–Volkoff's (1939) (3), p. 375, solved for `ν′ = B′/B`, with `e^{−λ} = 1 − 2u/r` by their (8),
p. 376; they eliminate `ν′` between it and (5). -/
noncomputable def TOVPotentialODE (B m p : ℝ → ℝ) (r : ℝ) : Prop :=
  deriv B r / (2 * B r) = (m r + 4 * Real.pi * r ^ 3 * p r) / (r * (r - 2 * m r))

/-- Hydrostatic-equilibrium equation of Oppenheimer–Volkoff (1939), (10), p. 376:
`dp/dr = −(ρ(r) + p(r)) (m(r) + 4 π r³ p(r)) / (r (r − 2 m(r)))`. -/
noncomputable def TOVPressureODE (m ρ p : ℝ → ℝ) (r : ℝ) : Prop :=
  deriv p r = -((ρ r + p r) * (m r + 4 * Real.pi * r ^ 3 * p r) / (r * (r - 2 * m r)))

end Einstein1939.TOV
