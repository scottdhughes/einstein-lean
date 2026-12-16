import EinsteinFormal.Hawking1974.Defs71
import EinsteinFormal.Schwarzschild1916.Defs61b
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Definitions for Hawking (1975): Particle Creation by Black Holes (Bogoliubov occupation algebra), leg 73

Primary historical source:
* S. W. Hawking, *Particle Creation by Black Holes*,
  Commun. Math. Phys. **43** (1975), 199–220.

Geometrized units `G = c = 1` matching `Einstein1974.Hawking` and `Einstein1916.Schwarzschild`
(`α = 2 M`, surface gravity `κ = 1 / (2 α) = 1 / (4 M)` for Schwarzschild), with explicit `ℏ`, `k_B`,
and Stefan–Boltzmann constant `σ` in the thermal spectrum and evaporation laws:

* `tortoiseRadius α r`: Regge–Wheeler tortoise coordinate `r_* = r + α log (r / α − 1)` on `r > α`.
* `kruskalNullU α r t`, `kruskalNullV α r t`: Kruskal–Szekeres null coordinates `U = T − X = −e^{−κ u}`
  and `V = T + X = e^{κ v}` on Region I (`r > α`).
* `peelingRetarded κ v₀ C v`, `peelingIngoing κ v₀ C u`: exact exponential horizon peeling map
  `u(v) = v₀ − (1/κ) log((v₀ − v)/C)` and inverse `v(u) = v₀ − C exp(−κ (u − v₀))`.
* `hawkingModeUpper ω κ v`, `hawkingModeAnalyticCont ω κ v`: oscillatory mode `exp(i (ω/κ) log v)` on `v > 0`
  and the defined continued mode, with the lower-half-plane rule `log(−v) ↦ log v − i π` built into its definition.
* `bosonOccupation ω κ`, `fermionOccupation ω κ`: exact Bose–Einstein `(e^{2π ω / κ} − 1)⁻¹` and
  Fermi–Dirac `(e^{2π ω / κ} + 1)⁻¹` Bogoliubov occupation numbers.
* `planckOccupation E kB T`: Planck thermal occupation number `(e^{E / (k_B T)} − 1)⁻¹`.
* `schwEvapPower σ hbar kB M`: Stefan–Boltzmann black-hole luminosity `σ A(M) T_H(M)⁴ ∝ M⁻²`.
* `evapLifetime M₀ γ`, `evapMass M₀ γ t`: exact evaporation lifetime `t_evap = M₀³ / (3 γ)` and
  closed-form mass trajectory `M(t) = (M₀³ − 3 γ t)^{1/3}`.
-/

namespace Einstein1975.HawkingRadiation

open Einstein1974.Hawking (bhSurfaceGravity bhArea bhHawkingTemp)
open Einstein1916.Schwarzschild (kruskalMapI kruskalImplicit)

/-- Regge–Wheeler tortoise coordinate `r_*(r) = r + α log (r / α − 1)` on the exterior `r > α`. -/
noncomputable def tortoiseRadius (α r : ℝ) : ℝ :=
  r + α * Real.log (r / α - 1)

/-- Outgoing Kruskal–Szekeres null coordinate `U = T − X = −√(r/α − 1) exp((r − t)/(2α))` on Region I. -/
noncomputable def kruskalNullU (α r t : ℝ) : ℝ :=
  -(Real.sqrt (r / α - 1) * Real.exp (r / (2 * α)) * Real.exp (-t / (2 * α)))

/-- Ingoing Kruskal–Szekeres null coordinate `V = T + X = √(r/α − 1) exp((r + t)/(2α))` on Region I. -/
noncomputable def kruskalNullV (α r t : ℝ) : ℝ :=
  Real.sqrt (r / α - 1) * Real.exp (r / (2 * α)) * Real.exp (t / (2 * α))

/-- Exponential horizon peeling map `u(v) = v₀ − (1/κ) log ((v₀ − v) / C)` mapping past null infinity
coordinate `v < v₀` to future null infinity retarded time `u ∈ ℝ`. Hawking (1975) does not display this map: (2.17)
and (2.18), p. 209, give the phase `−(ω/κ) log((v₀ − v)/(CD))` for `v₀ − v` small and positive, which with the
`e^{iωu}` of (2.12), p. 207, is this map when its `C` equals Hawking's `C D e^{−κ v₀}` (his `C` from (2.16),
p. 208, his `D` from `nᵃ = D Kᵃ`, p. 209); here it is stated for every `v < v₀`. -/
noncomputable def peelingRetarded (κ v₀ C v : ℝ) : ℝ :=
  v₀ - (1 / κ) * Real.log ((v₀ - v) / C)

/-- Inverse horizon peeling map `v(u) = v₀ − C exp(−κ (u − v₀))` tracing late-time rays backward to `v₀⁻`. -/
noncomputable def peelingIngoing (κ v₀ C u : ℝ) : ℝ :=
  v₀ - C * Real.exp (-κ * (u - v₀))

/-- Oscillatory mode `exp(i (ω / κ) log v)` on `v > 0`, a pure phase. Hawking's (2.18), p. 209, has
the phase factor `exp(−i (ω / κ) log((v₀ − v) / (CD)))`, for `v₀ − v` small and positive. -/
noncomputable def hawkingModeUpper (ω κ v : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((ω / κ : ℝ) : ℂ) * (Real.log v : ℂ))

/-- Defined continued mode for `(-v)^{i ω / κ}` across the branch point `v = 0`: the lower-half-plane rule
`log(−v) ↦ log v − i π` is written into the definition. The rule is not in Hawking (1975): the continuation he
makes before (2.21) (§ 2, p. 209) is of the Fourier coefficient `α^{(2)}` in the frequency `ω′`, anticlockwise round
`ω′ = 0`. -/
noncomputable def hawkingModeAnalyticCont (ω κ v : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((ω / κ : ℝ) : ℂ) * ((Real.log v : ℂ) - Complex.I * (Real.pi : ℂ)))

/-- Bosonic Hawking Bogoliubov occupation number `N_ω = (exp(2 π ω / κ) − 1)⁻¹`. -/
noncomputable def bosonOccupation (ω κ : ℝ) : ℝ :=
  (Real.exp (2 * Real.pi * ω / κ) - 1)⁻¹

/-- Fermionic Hawking Bogoliubov occupation number `N_ω = (exp(2 π ω / κ) + 1)⁻¹`. -/
noncomputable def fermionOccupation (ω κ : ℝ) : ℝ :=
  (Real.exp (2 * Real.pi * ω / κ) + 1)⁻¹

/-- Planck thermal occupation number `(exp(E / (k_B T)) − 1)⁻¹`. -/
noncomputable def planckOccupation (E kB T : ℝ) : ℝ :=
  (Real.exp (E / (kB * T)) - 1)⁻¹

/-- Stefan–Boltzmann Hawking radiation luminosity `P(M) = σ A(M) T_H(M)⁴` of a Schwarzschild black hole. -/
noncomputable def schwEvapPower (σ hbar kB M : ℝ) : ℝ :=
  σ * bhArea M 0 0 * (bhHawkingTemp hbar kB M 0 0) ^ 4

/-- Finite Hawking evaporation lifetime `t_evap = M₀³ / (3 γ)` for luminosity law `dM/dt = −γ / M²`. -/
noncomputable def evapLifetime (M₀ γ : ℝ) : ℝ :=
  M₀ ^ 3 / (3 * γ)

/-- Closed-form evaporating Schwarzschild mass trajectory `M(t) = (M₀³ − 3 γ t)^{1/3}`. -/
noncomputable def evapMass (M₀ γ t : ℝ) : ℝ :=
  (M₀ ^ 3 - 3 * γ * t) ^ ((1 : ℝ) / 3)

end Einstein1975.HawkingRadiation
