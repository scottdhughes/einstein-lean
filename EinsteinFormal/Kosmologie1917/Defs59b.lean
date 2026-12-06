import EinsteinFormal.Kosmologie1917.Defs59

/-!
# Definitions: *Kosmologische Betrachtungen zur allgemeinen Relativitätstheorie* (1917), § 1, pp. 142–143, leg 59b

A second density for the sentence of pp. 142–143 (leg 59): shells whose width grows like r^(4/5). The step function
`shT` and its derivative `shTp` are leg 59's. With y = 1 + `shH2` r, of order r^(1/5), the steps of `shT` at
y = e^{πn} lie at r near e^{5πn} and have a width of order r^(4/5); the factor y⁴ makes the mass of a shell grow
with its width, so that the density in the shells stays of order 1/r².
-/

namespace Einstein1917.Kosmologie

/-- The radial map of the wide shells, r³ (1 + r²)^(−7/5): r³ near the centre, r^(1/5) (1 + r⁻²)^(−7/5) for r > 0. -/
noncomputable def shH2 (r : ℝ) : ℝ := r ^ 3 * (1 + r ^ 2) ^ (-(7 : ℝ) / 5)

/-- The mass function of the wide shells (the mass inside r, divided by 4π): y⁴ `shT` y at y = 1 + `shH2` r. -/
noncomputable def wideN (r : ℝ) : ℝ := (1 + shH2 r) ^ 4 * shT (1 + shH2 r)

/-- The density of the wide shells: the derivative of `wideN`, divided by r². -/
noncomputable def wideRho (r : ℝ) : ℝ :=
  (4 * (1 + shH2 r) ^ 3 * shT (1 + shH2 r) + (1 + shH2 r) ^ 4 * shTp (1 + shH2 r))
    * ((1 + r ^ 2) ^ (-(12 : ℝ) / 5) * (3 + r ^ 2 / 5))

/-- The radial potential of the wide shells, up to its additive constant: f′(r) = 4πK `wideN` r / r². -/
noncomputable def widePot (K r : ℝ) : ℝ := 4 * Real.pi * K * ∫ s in (1 : ℝ)..r, wideN s / s ^ 2

end Einstein1917.Kosmologie
