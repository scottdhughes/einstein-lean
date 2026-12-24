import EinsteinFormal.DeSitter1918.Defs56

/-!
# Statements: *Kritisches zu einer von Hrn. de Sitter gegebenen Lösung der Gravitationsgleichungen* (1918), leg 56

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1918, 270–272 (session of 7 March
1918; issued 21 March): every display, (1) and (2) (p. 270), ∫_{P₀}^{P} ds, the member after "g =" and ∫₀^{πR/2} dr (p.
271), as printed, with the sentences between them quoted, in whole or in part, in the docstrings or below among what is
not formalized.

Readings, stated once:
* (2) prints "dΘ²", the next line "θ" and p. 271 "Θ": one coordinate, x₃ (`x 2`).
* "g = |g_μν|" is the determinant of the array of (2) in the coordinates r, ψ, θ, t (`gDS`).
* The condition of p. 270 is `Stetig`: every g_μν twice continuously differentiable near the point, and g ≠ 0 there.
* "durch passende Änderung der Koordinatenwahl" and "bei keiner Wahl der Koordinaten" are read with charts and the
  substitution carrying a chart's field back to (2) (`pullG`); the field equations are computed in each chart, not
  carried by covariance.
* "das bei konstantem ψ, Θ und t genommene Integral ∫dr" is the integral of ds = √(−g₁₁) dr along the curve
  r ↦ (r, ψ, θ, t), g₁₁ = −1 (`EqDet271` (v)).
* Every entry of (2) is a smooth function on all of ℝ⁴, so the condition of p. 270 at a point reduces to g ≠ 0 there
  (`Eq2` (i)); the content is in (ii) and in where g vanishes (`EqDet271`).
* "die Fläche r = πR/2" in another chart is read through limits: as r increases to πR/2 at constant ψ, θ, t, the image
  of the point tends to a point of the chart.

Not formalized: that the field equations can hold "nur dann" under the condition of p. 270 (the condition is taken as
the definition `Stetig`; its necessity is not stated); "im Endlichen" for an arbitrary curve (`EqDet271` (v) has the
radial integral of p. 271); "Ferner ist die Stetigkeitsbedingung … nicht so aufzufassen" and "diese Einschränkung der
Stetigkeitsforderung ergibt sich naturgemäß aus der allgemeinen Kovarianz der Gleichungen (1)"; de Sitter's world as a
whole (`EqEcht` leaves out the points of the surface with ψ = π/2; `eqEcht_surface` covers them, with charts solved
for another coordinate); "Bestände die De Sittersche Lösung überall zu Recht, so würde damit gezeigt sein, daß der
durch die Einführung des »λ-Gliedes« von mir beabsichtigte Zweck nicht erreicht wäre" and the sentences after it on
the purpose of the λ-term ("Es darf also kein g_μν-Feld, d. h. kein Raum — Zeit — Kontinuum, möglich sein ohne
Materie, welche es erzeugt"); "dies könnte wohl durch einen Grenzübergang von räumlicher zu flächenhafter Verteilung
der Materie nachgewiesen werden" (p. 272). Noted in the print: g on p. 271 without the factor c² that (2) gives
(`EqDet271` (ii)). -/

namespace Einstein1918.DeSitter

open Matrix Finset
open Einstein1915.Nov4 (Pt pd)
open Einstein1917.Kosmologie (G13 Field13a)

/-- (1) and (2), p. 270, "Die De Sittersche Lösung der Feldgleichungen G_μν − λg_μν = −ϰT_μν + ½ g_μν ϰT (1) lautet
T_μν = 0 (für alle Indices), ds² = …" (2), and p. 272, "In Wahrheit löst das De Sittersche System (2) die Gleichungen
(1) überall, nur nicht in der Fläche r = πR/2": for R > 0 and c > 0, (i) at every point the condition of p. 270 holds
exactly when g ≠ 0; (ii) at every point with g ≠ 0, G_μν = (3/R²) g_μν, and (1) holds there with T_μν = 0 exactly when
λ = 3/R², for every ϰ. -/
def Eq2 : Prop :=
  ∀ R c : ℝ, 0 < R → 0 < c →
    (∀ x : Pt, Stetig (gDS R c) x ↔ (gDS R c x).det ≠ 0)
    ∧ ∀ x : Pt, (gDS R c x).det ≠ 0 →
      (∀ μ ν, G13 (gDS R c) x μ ν = 3 / R ^ 2 * gDS R c x μ ν)
      ∧ ∀ κ lam : ℝ, Field13a κ lam (gDS R c) 0 x ↔ lam = 3 / R ^ 2

/-- p. 271, "Für die De Sittersche Lösung ist nun nach (2) g = −R⁴ sin⁴(r/R) sin²ψ cos²(r/R). g verschwindet also
zunächst für r = 0 und für ψ = 0", "g verschwindet aber auch für r = πR/2", "denn das bei konstantem ψ, Θ und t
genommene Integral ∫₀^{πR/2} dr ist endlich", and p. 272, "Dort wird … die Komponente g₄₄ des Gravitationspotentials
zu null": (i) g = −c²R⁴ sin⁴(r/R) sin²ψ cos²(r/R); (ii) the printed member is g exactly when c² = 1 or both vanish;
(iii) for R > 0, c ≠ 0, 0 ≤ r ≤ πR/2 and 0 ≤ ψ ≤ π, g = 0 exactly when r = 0, r = πR/2, ψ = 0 or ψ = π; (iv) g₄₄ = 0
at r = πR/2; (v) along r ↦ (r, ψ, θ, t), ds/dr = √(−g₁₁) and its integral from 0 to πR/2 is πR/2. -/
def EqDet271 : Prop :=
  (∀ (R c : ℝ) (x : Pt), (gDS R c x).det
      = -(c ^ 2 * R ^ 4 * Real.sin (x 0 / R) ^ 4 * Real.sin (x 1) ^ 2 * Real.cos (x 0 / R) ^ 2))
  ∧ (∀ (R c : ℝ) (x : Pt), (gDS R c x).det = g271 R x ↔ c ^ 2 = 1 ∨ g271 R x = 0)
  ∧ (∀ R c r ψ θ t : ℝ, 0 < R → c ≠ 0 → 0 ≤ r → r ≤ Real.pi * R / 2 → 0 ≤ ψ → ψ ≤ Real.pi →
      ((gDS R c (ptDS r ψ θ t)).det = 0 ↔ r = 0 ∨ r = Real.pi * R / 2 ∨ ψ = 0 ∨ ψ = Real.pi))
  ∧ (∀ R c ψ θ t : ℝ, R ≠ 0 → gDS R c (ptDS (Real.pi * R / 2) ψ θ t) 3 3 = 0)
  ∧ ∀ R c ψ θ t : ℝ,
      ∫ r in (0 : ℝ)..(Real.pi * R / 2), Real.sqrt (-(gDS R c (ptDS r ψ θ t) 0 0)) = Real.pi * R / 2

/-- p. 271, "g verschwindet also zunächst für r = 0 und für ψ = 0. Dieses Verhalten bedeutet aber eine nur scheinbare
Verletzung der Stetigkeitsbedingung, wie durch passende Änderung der Koordinatenwahl leicht bewiesen werden kann": for
R > 0 and c > 0, in the coordinates ξ₁, ξ₂, ξ₃, t of `gHem`, at every point with ρ² < R²: (i) the condition of p. 270
holds and g = −c²; (ii) G_μν = (3/R²) g_μν. (iii) Wherever cos(r/R) ≠ 0 (the points with r = 0 or ψ = 0 and
|r| < πR/2 among them), `PhiHem` maps (r, ψ, θ, t) to a point with ρ² < R² and carries the field back to (2). -/
def EqScheinbar : Prop :=
  ∀ R c : ℝ, 0 < R → 0 < c →
    (∀ y : Pt, y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 < R ^ 2 →
      Stetig (gHem R c) y ∧ (gHem R c y).det = -c ^ 2
      ∧ ∀ μ ν, G13 (gHem R c) y μ ν = 3 / R ^ 2 * gHem R c y μ ν)
    ∧ ∀ x : Pt, Real.cos (x 0 / R) ≠ 0 →
      PhiHem R x 0 ^ 2 + PhiHem R x 1 ^ 2 + PhiHem R x 2 ^ 2 < R ^ 2 ∧ pullG (gHem R c) (PhiHem R) x = gDS R c x

/-- p. 271, "g verschwindet aber auch für r = πR/2, und zwar scheint es sich hier um eine Unstetigkeit zu handeln, die
durch keine Koordinatenwahl beseitigt werden kann" and "Bis zum Beweise des Gegenteils ist also anzunehmen, daß die De
Sittersche Lösung in der im Endlichen gelegenen Fläche r = πR/2 eine echte Singularität aufweist, d. h. den
Feldgleichungen (1) bei keiner Wahl der Koordinaten entspricht"; p. 272, "Das De Sittersche System dürfte also
keineswegs dem Falle einer materielosen Welt, sondern vielmehr dem Falle einer Welt entsprechen, deren Materie ganz in
der Fläche r = πR/2 konzentriert ist". False at every point of the surface with cos ψ ≠ 0, in the coordinates of
Klein's quasi-sphere (`gHyp`): for R > 0 and c > 0, (i) at every y with sHyp > 0 the condition of p. 270 holds,
g = −R²/sHyp, G_μν = (3/R²) g_μν, and for ϰ ≠ 0, (1) with λ = 3/R² holds at y for a contravariant array T exactly when
T = 0; (ii) wherever sin(r/R) cos ψ ≠ 0, `PhiHyp` maps (r, ψ, θ, t) to a point with sHyp > 0 and carries the field
back to (2); (iii) for cos ψ ≠ 0, as r increases to πR/2 at constant ψ, θ, t, the image tends to `pHyp R ψ θ`, a point
with sHyp > 0, the same for every t, and the image of no point with |r| < πR/2. -/
def EqEcht : Prop :=
  ∀ R c : ℝ, 0 < R → 0 < c →
    (∀ y : Pt, 0 < sHyp R y →
      Stetig (gHyp R) y ∧ (gHyp R y).det = -(R ^ 2 / sHyp R y)
      ∧ (∀ μ ν, G13 (gHyp R) y μ ν = 3 / R ^ 2 * gHyp R y μ ν)
      ∧ ∀ κ : ℝ, κ ≠ 0 → ∀ T : Matrix (Fin 4) (Fin 4) ℝ, Field13a κ (3 / R ^ 2) (gHyp R) T y ↔ T = 0)
    ∧ (∀ x : Pt, Real.sin (x 0 / R) * Real.cos (x 1) ≠ 0 →
      0 < sHyp R (PhiHyp R c x) ∧ pullG (gHyp R) (PhiHyp R c) x = gDS R c x)
    ∧ ∀ ψ θ t : ℝ, Real.cos ψ ≠ 0 →
      Filter.Tendsto (fun r => PhiHyp R c (ptDS r ψ θ t))
          (nhdsWithin (Real.pi * R / 2) (Set.Iio (Real.pi * R / 2))) (nhds (pHyp R ψ θ))
      ∧ 0 < sHyp R (pHyp R ψ θ)
      ∧ ∀ x : Pt, |x 0| < Real.pi * R / 2 → PhiHyp R c x ≠ pHyp R ψ θ

end Einstein1918.DeSitter
