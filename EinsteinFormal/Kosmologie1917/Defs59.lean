import EinsteinFormal.Kosmologie1917.Defs50

/-!
# Definitions for *Kosmologische Betrachtungen zur allgemeinen Relativitätstheorie* (1917), § 1: a density in shells

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1917, 142–152 (session of 8 February
1917); § 1 "Die Newtonsche Theorie", the sentence on the mean density that runs from p. 142 to p. 143, as printed.

None of these definitions is in the paper. They give one spherically symmetric density, in closed form, for the
statement of `Statements59.lean`: shells of fixed width at the radii near e^{πn}, n = 1, 2, …, on which ρ r² stays
above 1/2, with very little matter between them.

* `shT y` is 2 log y + 2 arctan((y − 1) sin(2 log y) / (y − (y − 1) cos(2 log y))), a function that climbs in steps:
  nearly flat except near y = e^{πn}, where its slope is 4 − 2/y.
* `shTp y` is 2 (2y − 1 + y sin(2 log y)) / (y (y² − 2y(y − 1) cos(2 log y) + (y − 1)²)), the derivative of `shT` for
  y > 1/2.
* `shH r` is r³/(1 + r²): r³ near the centre and r − r/(1 + r²) far from it.
* `shellN r` is `shT (1 + shH r)`: up to the factor 4π, the mass inside the radius r.
* `shellRho r` is `shTp (1 + shH r)` (3 + r²)/(1 + r²)², the density; `shellRho r` · r² is the derivative of `shellN`.
* `shellPot K r` is 4πK ∫₁^r `shellN s`/s² ds, the potential as a function of r, with the value 0 at r = 1.
-/

namespace Einstein1917.Kosmologie

/-- 2 log y + 2 arctan((y − 1) sin(2 log y) / (y − (y − 1) cos(2 log y))). -/
noncomputable def shT (y : ℝ) : ℝ :=
  2 * Real.log y
    + 2 * Real.arctan ((y - 1) * Real.sin (2 * Real.log y) / (y - (y - 1) * Real.cos (2 * Real.log y)))

/-- 2 (2y − 1 + y sin(2 log y)) / (y (y² − 2y(y − 1) cos(2 log y) + (y − 1)²)). -/
noncomputable def shTp (y : ℝ) : ℝ :=
  2 * (2 * y - 1 + y * Real.sin (2 * Real.log y))
    / (y * (y ^ 2 - 2 * y * (y - 1) * Real.cos (2 * Real.log y) + (y - 1) ^ 2))

/-- r³/(1 + r²). -/
noncomputable def shH (r : ℝ) : ℝ := r ^ 3 / (1 + r ^ 2)

/-- `shT (1 + shH r)`: up to the factor 4π, the mass of the density `shellRho` inside the radius r. -/
noncomputable def shellN (r : ℝ) : ℝ := shT (1 + shH r)

/-- The density in shells: `shTp (1 + shH r)` (3 + r²)/(1 + r²)². -/
noncomputable def shellRho (r : ℝ) : ℝ := shTp (1 + shH r) * (3 + r ^ 2) / (1 + r ^ 2) ^ 2

/-- The potential of the density in shells as a function of r: 4πK ∫₁^r `shellN s`/s² ds. -/
noncomputable def shellPot (K r : ℝ) : ℝ := 4 * Real.pi * K * ∫ s in (1 : ℝ)..r, shellN s / s ^ 2

end Einstein1917.Kosmologie
