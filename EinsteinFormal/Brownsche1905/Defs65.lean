import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Definitions for Einstein (1905), *Über die von der molekularkinetischen Theorie der Wärme geforderte Bewegung von in ruhenden Flüssigkeiten suspendierten Teilchen*, leg 65

Primary historical source:
* A. Einstein, *Über die von der molekularkinetischen Theorie der Wärme geforderte Bewegung von in ruhenden
  Flüssigkeiten suspendierten Teilchen*, Annalen der Physik **17** (1905), 549–560 (received 11 May 1905;
  CPAE 2, Doc. 16).

Defines the exact physical quantities from §§ 1, 3, 4 and 5 in Einstein's notation (`R` universal gas constant,
`T` absolute temperature, `N` Avogadro's number, `k` liquid viscosity, `P` suspended spherical particle radius,
`D` diffusion coefficient, `n` total particle count):

* `osmoticPressure R T N ν`: § 1 van 't Hoff osmotic pressure `p = (R T / N) ν`.
* `stokesVelocity K k P`: § 3 Stokes terminal velocity `v = K / (6 π k P)` under driving force `K`.
* `stokesEinsteinD R T N k P`: § 3 Stokes–Einstein diffusion coefficient `D = (R T / N) / (6 π k P)`.
* `brownianDensity n D x t`: § 4 Gaussian heat-kernel distribution `f(x, t) = (n / √(4 π D t)) exp(−x² / (4 D t))`.
-/

namespace Einstein1905.Brownsche

/-- § 1 (p. 551): van 't Hoff osmotic pressure `p = (R T / N) ν` for suspended particle number density `ν`. -/
noncomputable def osmoticPressure (R T N ν : ℝ) : ℝ :=
  (R * T / N) * ν

/-- § 3 (p. 555): Stokes drag terminal velocity `v = K / (6 π k P)` for a sphere of radius `P` in a fluid
of viscosity `k` subject to force `K`. -/
noncomputable def stokesVelocity (K k P : ℝ) : ℝ :=
  K / (6 * Real.pi * k * P)

/-- § 3 (p. 555): Einstein's Stokes–Einstein diffusion coefficient `D = (R T / N) / (6 π k P)`. -/
noncomputable def stokesEinsteinD (R T N k P : ℝ) : ℝ :=
  (R * T / N) / (6 * Real.pi * k * P)

/-- § 4 (p. 558): Einstein's Gaussian probability/number density kernel
`f(x, t) = (n / √(4 π D t)) exp(−x² / (4 D t))` solving the 1D diffusion equation `∂f/∂t = D ∂²f/∂x²`. -/
noncomputable def brownianDensity (n D x t : ℝ) : ℝ :=
  (n / Real.sqrt (4 * Real.pi * D * t)) * Real.exp (-(x ^ 2) / (4 * D * t))

end Einstein1905.Brownsche
