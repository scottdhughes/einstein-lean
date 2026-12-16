import EinsteinFormal.Kerr1963.Defs67
import EinsteinFormal.ReissnerNordstrom1916.Defs66
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Definitions for Kerr–Newman horizon identities (setting of black-hole mechanics, 1971–1973, and Hawking 1974), leg 71

Primary historical sources:
* D. Christodoulou, *Reversible and Irreversible Transformations in Black-Hole Physics*, Phys. Rev. Lett. **25** (1970),
  1596–1597.
* D. Christodoulou & R. Ruffini, *Reversible Transformations of a Charged Black Hole*,
  Phys. Rev. D **4** (1971), 3552–3555.
* S. W. Hawking, *Gravitational Radiation from Colliding Black Holes*,
  Phys. Rev. Lett. **26** (1971), 1344–1346.
* L. Smarr, *Mass Formula for Kerr Black Holes*,
  Phys. Rev. Lett. **30** (1973), 71–73.
* J. M. Bardeen, B. Carter & S. W. Hawking, *The Four Laws of Black Hole Mechanics*,
  Commun. Math. Phys. **31** (1973), 161–170.
* J. D. Bekenstein, *Black Holes and Entropy*,
  Phys. Rev. D **7** (1973), 2333–2346.
* S. W. Hawking, *Black hole explosions?*, Nature **248** (1974), 30–31;
  *Particle Creation by Black Holes*, Commun. Math. Phys. **43** (1975), 199–220.

Geometrized units `G = c = 1` matching `Einstein1963.Kerr` and `Einstein1916.ReissnerNordstrom`, retaining
explicit Planck's constant `ℏ`, Boltzmann's constant `k_B`, and Planck length `ℓ_P` in the thermodynamic laws:

* `bhRPlus M a Q`, `bhRMinus M a Q`: outer and inner Kerr–Newman horizon radii `M ± √(M² − a² − Q²)`.
* `bhArea M a Q`: event-horizon area `A = 4 π (r_+² + a²)`.
* `bhSurfaceGravity M a Q`: horizon surface gravity `κ = (r_+ − r_-) / (2 (r_+² + a²))` (a closed form in `M, a, Q`,
  independent of `θ, φ` by construction).
* `bhOmegaH M a Q`, `bhPhiH M a Q`: horizon angular velocity `Ω_H = a / (r_+² + a²)` and electrostatic potential
  `Φ_H = Q r_+ / (r_+² + a²)`.
* `crMass A J Q`, `crMassVec v`: the black-hole mass as a function of area, spin and charge
  (Christodoulou–Ruffini, Smarr)
  `M_CR(A, J, Q) = √(((A + 4 π Q²)² + 64 π² J²) / (16 π A))`.
* `firstLawLinearMap M a Q`: exact First-Law differential `(κ / 8π) dA + Ω_H dJ + Φ_H dQ` as a continuous linear
  map `(Fin 3 → ℝ) →L[ℝ] ℝ`.
* `bhEntropy kB lP M a Q`, `bhHawkingTemp hbar kB M a Q`: Bekenstein–Hawking entropy `S_BH = k_B A / (4 ℓ_P²)` and
  Hawking temperature `T_H = ℏ κ / (2 π k_B)` (Hawking 1975, pp. 199 and 203).
-/

namespace Einstein1974.Hawking

open Einstein1963.Kerr (kerrOmegaH kerrIrreducibleMassSq)
open Einstein1916.ReissnerNordstrom (rnFactor)

/-- Outer Kerr–Newman event-horizon radius `r_+ = M + √(M² − a² − Q²)`. -/
noncomputable def bhRPlus (M a Q : ℝ) : ℝ :=
  M + Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2)

/-- Inner Kerr–Newman Cauchy-horizon radius `r_- = M − √(M² − a² − Q²)`. -/
noncomputable def bhRMinus (M a Q : ℝ) : ℝ :=
  M - Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2)

/-- Event-horizon area `A = 4 π (r_+² + a²)` of a Kerr–Newman black hole. -/
noncomputable def bhArea (M a Q : ℝ) : ℝ :=
  4 * Real.pi * (bhRPlus M a Q ^ 2 + a ^ 2)

/-- Event-horizon surface gravity `κ = (r_+ − r_-) / (2 (r_+² + a²))` (independent of `θ, φ` by construction). -/
noncomputable def bhSurfaceGravity (M a Q : ℝ) : ℝ :=
  (bhRPlus M a Q - bhRMinus M a Q) / (2 * (bhRPlus M a Q ^ 2 + a ^ 2))

/-- Event-horizon angular velocity `Ω_H = a / (r_+² + a²)`. -/
noncomputable def bhOmegaH (M a Q : ℝ) : ℝ :=
  a / (bhRPlus M a Q ^ 2 + a ^ 2)

/-- Event-horizon electrostatic potential `Φ_H = Q r_+ / (r_+² + a²)`. -/
noncomputable def bhPhiH (M a Q : ℝ) : ℝ :=
  Q * bhRPlus M a Q / (bhRPlus M a Q ^ 2 + a ^ 2)

/-- Black-hole mass as a function of `(A, J, Q)`: `M_CR(A, J, Q) = √(((A + 4 π Q²)² + 64 π² J²) / (16 π A))`. Smarr
(1973), p. 71, displays `M(A, L, Q)`; Christodoulou–Ruffini (1971), p. 3553, give the mass through the irreducible mass,
(2), with the surface area `16 π m_ir²`, (4). -/
noncomputable def crMass (A J Q : ℝ) : ℝ :=
  Real.sqrt (((A + 4 * Real.pi * Q ^ 2) ^ 2 + 64 * Real.pi ^ 2 * J ^ 2) / (16 * Real.pi * A))

/-- Vectorized Christodoulou–Ruffini mass `v ↦ M_CR(v 0, v 1, v 2)` on `(A, J, Q) ∈ ℝ³`. -/
noncomputable def crMassVec (v : Fin 3 → ℝ) : ℝ :=
  crMass (v 0) (v 1) (v 2)

/-- Exact First-Law differential `(κ / (8 π)) δA + Ω_H δJ + Φ_H δQ` as a continuous linear map on `ℝ³`. -/
noncomputable def firstLawLinearMap (M a Q : ℝ) : (Fin 3 → ℝ) →L[ℝ] ℝ :=
  (bhSurfaceGravity M a Q / (8 * Real.pi)) • ContinuousLinearMap.proj 0 +
  (bhOmegaH M a Q) • ContinuousLinearMap.proj 1 +
  (bhPhiH M a Q) • ContinuousLinearMap.proj 2

/-- Bekenstein–Hawking black-hole entropy `S_BH = k_B A / (4 ℓ_P²)`, with the coefficient `1/4` of Hawking (1975),
pp. 199 and 203. -/
noncomputable def bhEntropy (kB lP M a Q : ℝ) : ℝ :=
  kB * bhArea M a Q / (4 * lP ^ 2)

/-- Hawking's black-hole temperature `T_H = ℏ κ / (2 π k_B)` (Hawking 1975, p. 199). -/
noncomputable def bhHawkingTemp (hbar kB M a Q : ℝ) : ℝ :=
  hbar * bhSurfaceGravity M a Q / (2 * Real.pi * kB)

end Einstein1974.Hawking
