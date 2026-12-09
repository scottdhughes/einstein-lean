import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions for Einstein (1905), *Über einen die Erzeugung und Verwandlung des Lichtes betreffenden heuristischen Gesichtspunkt*, leg 64

Primary historical source:
* A. Einstein, *Über einen die Erzeugung und Verwandlung des Lichtes betreffenden heuristischen Gesichtspunkt*,
  Annalen der Physik **17** (1905), 132–148 (received 18 March 1905; CPAE 2, Doc. 14).

Defines the exact physical quantities from §§ 1, 4–8 in Einstein's notation (`R` gas constant, `N` Avogadro's number,
`c` speed of light, `α, β` Wien radiation constants, `ν` frequency, `T` absolute temperature, `E` monochromatic
radiation energy, `v` volume, `Π` stopping potential, `ε` elementary charge, `P` work function):

* `rayleighJeansDensity R N c T ν`: § 1 classical equipartition spectral energy density `(R / N) (8 π ν² / c³) T`.
* `wienDensity α β T ν`: § 4 Wien high-frequency blackbody spectral density `α ν³ exp(−β ν / T)`.
* `wienEntropyDensity α β ν ρ`: § 4 radiation entropy density `φ(ρ, ν) = −(ρ / (β ν)) (ln(ρ / (α ν³)) − 1)`.
* `wienTotalEntropy α β ν E v`: § 4 total entropy `S(E, v) = v · φ(E / v, ν)` of energy `E` in volume `v`.
* `boltzmannGasEntropyDiff R N n v v₀`: § 5 Boltzmann entropy difference `(R / N) n ln(v / v₀)` of `n` independent
  gas molecules.
* `stoppingPotential R N β ε P ν`: § 8 photoelectric stopping potential `Π = ((R / N) β ν − P) / ε`.
-/

namespace Einstein1905.Lichtquanten

open MeasureTheory

/-- § 1 (p. 135): Rayleigh–Jeans classical equipartition spectral energy density
`ρ(ν, T) = (R / N) (8 π ν² / c³) T`. -/
noncomputable def rayleighJeansDensity (R N c T ν : ℝ) : ℝ :=
  (R / N) * (8 * Real.pi * ν ^ 2 / c ^ 3) * T

/-- § 4 (p. 139): Wien blackbody spectral energy density `ρ(ν, T) = α ν³ exp(−β ν / T)`. -/
noncomputable def wienDensity (α β T ν : ℝ) : ℝ :=
  α * ν ^ 3 * Real.exp (-(β * ν / T))

/-- § 4 (p. 140): monochromatic Wien radiation entropy density
`φ(ρ, ν) = −(ρ / (β ν)) (ln(ρ / (α ν³)) − 1)`. -/
noncomputable def wienEntropyDensity (α β ν ρ : ℝ) : ℝ :=
  -(ρ / (β * ν)) * (Real.log (ρ / (α * ν ^ 3)) - 1)

/-- § 4 (p. 140): total entropy `S = v · φ(E / v, ν)` of monochromatic energy `E` occupying volume `v`. -/
noncomputable def wienTotalEntropy (α β ν E v : ℝ) : ℝ :=
  v * wienEntropyDensity α β ν (E / v)

/-- § 5 (p. 142): Boltzmann ideal-gas entropy change `S − S₀ = (R / N) n ln(v / v₀)` for `n` independent
molecules transitioning from volume `v₀` to volume `v`. -/
noncomputable def boltzmannGasEntropyDiff (R N n v v₀ : ℝ) : ℝ :=
  (R / N) * n * Real.log (v / v₀)

/-- § 8 (p. 146): photoelectric stopping potential `Π = ((R / N) β ν − P) / ε` satisfying
`Π ε = (R / N) β ν − P`. -/
noncomputable def stoppingPotential (R N β ε P ν : ℝ) : ℝ :=
  ((R / N) * β * ν - P) / ε

end Einstein1905.Lichtquanten
