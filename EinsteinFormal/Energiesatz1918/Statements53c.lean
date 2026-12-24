import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Statements: no regular coordinate system of the spherical world (p. 452), leg 53c

A. Einstein, *Der Energiesatz in der allgemeinen Relativitätstheorie*, Sitzungsberichte der Königlich Preußischen
Akademie der Wissenschaften 1918, 448–459; § 3, p. 452. Added after the comparison with the print.

A system of coordinates that is regular everywhere is read as three continuous functions on the sphere of radius R in
ℝ⁴ that together map open sets to open sets of ℝ³; a chart in the usual sense, a homeomorphism onto an open set, is
such a map. The time coordinate is left out. The quasi-spherical world in general, of which the sentence speaks, is
not formalized. -/

namespace Einstein1918.Energiesatz

/-- p. 452, "Aber es gibt kein Koordinatensystem, das sich überall regulär verhält", for the sphere of radius R > 0 in
ℝ⁴: no map of the whole sphere to ℝ³ is continuous and open. -/
def EqNoChart452 : Prop :=
  ∀ (R : ℝ), 0 < R → ∀ f : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) R → (Fin 3 → ℝ),
    ¬ (Continuous f ∧ IsOpenMap f)

end Einstein1918.Energiesatz
