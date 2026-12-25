import EinsteinFormal.Grundlage1916.Defs38

/-!
# Statements: *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 22, pp. 818–822, leg 38

A. Einstein, Annalen der Physik 49 (1916), 769–822. § 22 "Verhalten von Masstäben und Uhren im statischen
Gravitationsfelde. Krümmung der Lichtstrahlen. Perihelbewegung der Planetenbahnen", the last section: every display of
pp. 819–822, (70), r, (70a), the rod rows and (71) (p. 819), the tangential row, (71a), the clock rows and (72) (p.
820), the light rows, (73), the ratios, γ and B (p. 821), the γ row, (74) and (75) (p. 822), and the first paragraph of
§ 22 (p. 818), as printed (pp. 818–822), with the sentences between them quoted, in whole or in part, in the docstrings
or below among what is not formalized.

Readings, stated once:
* Indices and layer as in legs 31–37: Lean's 0, 1, 2, 3 are Einstein's 1, 2, 3, 4. The values (4) are leg 25's
  `flatMetric`; ds² = g_{μν} dx_μ dx_ν is leg 21's `quad`. (70) is leg 8's `g4b α`, which agrees with (4b) of 18
  November component by component (its second form, with the g_{ρ4} = 0 stated beside it), and r is its `rr`. "die
  Feldgleichungen (außerhalb der Masse)" are the first row of (53) with T_{μν} = 0, whose left side is leg 30's `row47`,
  and its second row, √−g = 1 (g = −1). The right side of (7) of 18 November is leg 9's `rhs7`.
* "in erster Näherung": a derivative at 0 along a family, with two families. Along leg 37's `gfam h ε`, g = (4) + ε h
  for an arbitrary field h: `EqDet818` (i)–(ii) and `Eq72` (ii)–(iii). Along (70)'s α, g = `g4b α`: every other
  first-order clause, as in legs 8–11. The printed first-order forms, (71)'s 1 − α/2r and the γ row's 1 ± α/2r (1 +
  x₂²/r²), are the value at α = 0 plus α times the derivative there.
* A unit rod "parallel der x-Achse" is dx = d e₁ with ds² = −1, one along x₂ is dx = d e₂, a clock period is
  dx = d e₄ with ds = 1; the coordinate length (period) is the positive root d.
* (68a)'s integral is not formalized in this leg. As in leg 37, the closed form `ballPot` of a homogeneous sphere is an
  input; leg 38b derives it from the integral (`EqBallPotIntegral`). Here `ballPot C ρ₀ R` stands for −C ∫ϱ dτ/r,
  `ballPot (−1) ρ₀ R` for ∫ϱ dτ/r, and `ballMass ρ₀ R` = (4π/3)ρ₀R³ for M. Outside the sphere it is the field of a
  mass M at the origin, "einen im Anfangspunkt des Koordinatensystems befindlichen felderzeugenden Massenpunkt". The
  potential of (67) is g₄₄/2, so in first order g₄₄ = 1 + 2Φ with Φ the (68a) (leg 37's `Eq68a` (i)).
* (70a) and the last member of (74) are stated as printed and compared with the values that (67), (68a) and (72)
  give (`EqAlpha70a`, `Eq74` (iv)); the γ row's last member as printed is `gamPrinted` (`EqGamma822` (v), `Eq74`
  (iii)).
* (73) "und somit die Geschwindigkeit … = γ": a ray in the unit direction n with speed γ is leg 11's `rayVel γ n`,
  dx_i/dx₄ = γ n_i with dx₄ = 1; "Ist die Richtung … gegeben, so liefert die Gleichung (73) die Größen dx₁/dx₄, dx₂/dx₄,
  dx₃/dx₄" is the uniqueness of the nonnegative root along e₂ (`EqGamma822` (iii), from leg 11's `Eq5`; at α = r it is
  0, `light_root_zero`); in every unit direction it is leg 11's `Eq5` (`light_every_direction`). The ray of the figure
  runs along x₂ at x₁ = Δ, x₃ = 0, so its direction is e₂.
* "so ergibt das Huggenssche Prinzip, daß der Lichtstrahl … die Krümmung − dγ/∂n besitzt" (Huygens' principle; the
  print's dγ/∂n is read as ∂γ/∂n): the principle is not formalized; the curvature is used as printed. With n = −e₁,
  toward the origin where x₁ > 0 (B "positiv gerechnet, wenn sie nach dem Ursprung hin konkav ist"), −∂γ/∂n is ∂γ/∂x₁,
  and B = ∫∂γ/∂x₁ dx₂ "in genügender Näherung", the integral along the undeflected ray, is leg 11's `huygens γ Δ` term
  for term (`Eq74` (i)). Leg 11's `EqDeflectionMotion` gives the value 2α/Δ from (7) without the rule.
* (75): its computation is that of 18 November (footnote 1) of p. 822; legs 9–10). `Eq75` states the identification
  with leg 10's (13) and the α it takes. The plane of the orbit, which 18 November takes as given (leg 9's `Polar`),
  is `EqCentral70` and `EqPlanar70`.
* Regularity: carried inline where a clause needs it; the field equations of (70) take r ≠ 0. Sufficient, not shown
  necessary. Lean's totalization is separate from the regularity of a metric: at r = 0 `g4b α` is (4) for every α and
  `c5`, `c5first`, `gamPrinted` are 1; `EqCentral70` holds at α = ±r, where (70) is singular, because the inverse is 0
  there; `EqGamma822` (iii) admits the boundary 1 − α/r = 0 with γ = 0; `Eq75` (i) admits a = 0, T = 0, c = 0 and e² =
  1, where both sides are 0; `Eq74` (ii) leaves the integrability of its integrand implicit
  (`huygens_c5first_integrable`).

Not formalized here: "Wir untersuchen nun die Beeinflussung, welche die metrischen Eigenschaften des Raumes durch das
Feld der Masse M erfahren" and "Der Einheitsmaßstab erscheint also mit Bezug auf das Koordinatensystem in dem gefundenen
Betrage durch das Vorhandensein des Gravitationsfeldes verkürzt, wenn er radial angelegt wird" (prose for `Eq71`);
"Allerdings zeigt ein Blick auf (70a) und (69), daß die zu erwartenden Abweichungen viel zu gering sind, um sich bei der
Vermessung der Erdoberfläche bemerkbar machen zu können" (the Earth's mass and radius are not printed); "Es folgt
daraus, daß die Spektrallinien von der Oberfläche großer Sterne zu uns gelangenden Lichtes nach dem roten Spektralende
verschoben erscheinen müssen" and its footnote (prose after `Eq72`); "Man erkennt leicht, daß die Lichtstrahlen gekrümmt
verlaufen müssen mit Bezug auf das Koordinatensystem, falls die g_{μν} nicht konstant sind" (prose; Huygens' principle)
and the figure; "Ein an der Sonne vorbeigehender Lichtstrahl erfährt demnach eine Biegung von 1,7″, ein am Planeten
Jupiter vorbeigehender eine solche von etwa 0,02″" and "Die Rechnung ergibt für den Planeten Merkur eine Drehung der
Bahn um 43″ pro Jahrhundert" (the masses, radii and orbital elements are not printed), and the agreement with the
astronomers (Leverrier) that follows it; footnote 1)'s reference to Schwarzschild (the first sentence of p. 818 is
stated in leg 37, `EqOnlyG44`); "Berechnet man das Gravitationsfeld um eine Größenordnung genauer, und ebenso mit
entsprechender Genauigkeit die Bahnbewegung …" (the second-order computation of 18 November, legs 9–10).
-/

namespace Einstein1916.Grundlage

open Matrix Finset
open Einstein1915.Nov4 (Pt pd)
open Einstein1915.Nov18 (rr g4b c5 c5first e2 pl huygens rayVel rhs7 Moves u2)

/-- p. 818, § 22's first paragraph, "Man sieht indessen schon daraus, daß noch andere Komponenten der g_{μν} von den
in (4) angegebenen Werten in erster Näherung abweichen müssen, daß letzteres durch die Bedingung g = −1 verlangt
wird": (i) along `gfam h`, for every h and point, g = |g_{μν}| is −1 at ε = 0 and has the first-order part
h₁₁ + h₂₂ + h₃₃ − h₄₄; (ii) so where h₄₄ ≠ 0 and every other component of h is 0, g = −1 fails in first order;
(iii) (70) has, wherever r ≠ 0, (g₁₁ + 1) + (g₂₂ + 1) + (g₃₃ + 1) = g₄₄ − 1 (both −α/r), the condition of (i). -/
def EqDet818 : Prop :=
  (∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt),
    (gfam h 0 y).det = -1
    ∧ HasDerivAt (fun ε => (gfam h ε y).det) (h y 0 0 + h y 1 1 + h y 2 2 - h y 3 3) 0)
  ∧ (∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt), h y 3 3 ≠ 0 →
      (∀ a b : Fin 4, ¬ (a = 3 ∧ b = 3) → h y a b = 0) → ¬ HasDerivAt (fun ε => (gfam h ε y).det) 0 0)
  ∧ ∀ (α : ℝ) (x : Pt), rr x ≠ 0 →
      (g4b α x 0 0 + 1) + (g4b α x 1 1 + 1) + (g4b α x 2 2 + 1) = g4b α x 3 3 - 1

/-- p. 819, (70), "Für einen im Anfangspunkt des Koordinatensystems befindlichen felderzeugenden Massenpunkt erhält
man in erster Näherung die radialsymmetrische Lösung", "δ_{ϱσ} ist dabei 1 bzw. 0, je nachdem ϱ = σ oder ϱ σ [≠], r
ist die Größe +√(x₁² + x₂² + x₃²)", and "Daß durch diese Lösung die Feldgleichungen (außerhalb der Masse) in erster
Näherung erfüllt werden, ist leicht zu verifizieren": (i) `g4b α` has the three rows of (70) and `rr` is the
nonnegative root; (ii) a linear orthogonal substitution of the space coordinates (O orthogonal, O₄₄ = 1,
O_{ϱ4} = O_{4ϱ} = 0) carries (70) into itself; (iii) wherever r ≠ 0, the left side of the first row of (53) with
T_{μν} = 0 (`row47`) is 0 at α = 0 with first-order part 0, and g of the second row is −1 at α = 0 with first-order
part 0. -/
def Eq70 : Prop :=
  (∀ (α : ℝ) (x : Pt),
    (∀ ρ σ : Fin 4, ρ ≠ 3 → σ ≠ 3 → g4b α x ρ σ = -(if ρ = σ then 1 else 0) - α * (x ρ * x σ / rr x ^ 3))
    ∧ (∀ ρ : Fin 4, ρ ≠ 3 → g4b α x ρ 3 = 0 ∧ g4b α x 3 ρ = 0)
    ∧ g4b α x 3 3 = 1 - α / rr x
    ∧ rr x = Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ∧ 0 ≤ rr x)
  ∧ (∀ (α : ℝ) (O : Matrix (Fin 4) (Fin 4) ℝ), O.transpose * O = 1 → (∀ i, i ≠ 3 → O i 3 = 0 ∧ O 3 i = 0) →
      O 3 3 = 1 → ∀ y, Einstein1915.Nov11.gpull (g4b α) (fun z => O.mulVec z) y = g4b α y)
  ∧ ∀ y : Pt, rr y ≠ 0 → ∀ μ ν : Fin 4,
      row47 (g4b 0) y μ ν = 0 ∧ HasDerivAt (fun α => row47 (g4b α) y μ ν) 0 0
      ∧ (g4b 0 y).det = -1 ∧ HasDerivAt (fun α => (g4b α y).det) 0 0

/-- pp. 819–820, (70a), "Dabei ist wegen (68a) α = ϰM/8π, wenn mit M die felderzeugende Masse bezeichnet wird",
against (67), (68a) and (72): for the homogeneous sphere of density ρ₀ and radius R > 0 (`ballPot`, M =
`ballMass ρ₀ R`), for every ϰ and α, at every point outside the sphere: (i) g₄₄ of (70) is 1 + 2Φ, Φ the (68a),
exactly when α = ϰM/4π; (ii) the first-order part α/(2r) of the clock of (70) (`Eq72` (iv)) is the (ϰ/8π) ∫ϱ dτ/r of
(72) exactly when α = ϰM/4π; (iii) g₄₄ of (70) is 1 + Φ (Φ in place of 2Φ) exactly when α = ϰM/8π, the printed
value. -/
def EqAlpha70a : Prop :=
  ∀ (κ ρ₀ R α : ℝ), 0 < R →
    ((∀ x : Pt, R < rr x → g4b α x 3 3 = 1 + 2 * ballPot (κ / (8 * Real.pi)) ρ₀ R x)
        ↔ α = κ * ballMass ρ₀ R / (4 * Real.pi))
    ∧ ((∀ x : Pt, R < rr x → α / (2 * rr x) = κ / (8 * Real.pi) * ballPot (-1) ρ₀ R x)
        ↔ α = κ * ballMass ρ₀ R / (4 * Real.pi))
    ∧ ((∀ x : Pt, R < rr x → g4b α x 3 3 = 1 + ballPot (κ / (8 * Real.pi)) ρ₀ R x)
        ↔ α = κ * ballMass ρ₀ R / (8 * Real.pi))

/-- p. 819, the rows of the radial rod and (71), "Für einen „parallel“ der x-Achse gelegten Einheitsmaßstab wäre
beispielsweise zu setzen ds² = −1; dx₂ = dx₃ = dx₄ = 0, also −1 = g₁₁ dx₁². Liegt der Einheitsmaßstab außerdem auf
der x-Achse, so ergibt die erste der Gleichungen (70) g₁₁ = −(1 + α/r). Aus beiden Relationen folgt in erster
Näherung genau" (71), dx = 1 − α/2r: (i) for every g_{μν} and d, ds² for dx = d e₁ is g₁₁ d²; (ii) where g₁₁ < 0,
−1 = g₁₁ d² with d > 0 exactly when d = 1/√(−g₁₁); (iii) on the x-axis at x₁ = r > 0, g₁₁ of (70) is −(1 + α/r);
(iv) there 1/√(−g₁₁) is 1 at α = 0 with first-order part −1/(2r). -/
def Eq71 : Prop :=
  (∀ (G : Matrix (Fin 4) (Fin 4) ℝ) (d : ℝ), quad G (d • e1) = G 0 0 * d ^ 2)
  ∧ (∀ (G : Matrix (Fin 4) (Fin 4) ℝ) (d : ℝ), G 0 0 < 0 → 0 < d →
      (quad G (d • e1) = -1 ↔ d = 1 / Real.sqrt (-G 0 0)))
  ∧ (∀ α r : ℝ, 0 < r → g4b α (pl r 0) 0 0 = -(1 + α / r))
  ∧ ∀ r : ℝ, 0 < r →
      1 / Real.sqrt (-g4b 0 (pl r 0) 0 0) = 1
      ∧ HasDerivAt (fun α => 1 / Real.sqrt (-g4b α (pl r 0) 0 0)) (-1 / (2 * r)) 0

/-- p. 820, the tangential rod and (71a), "Analog erhält man seine Koordinatenlänge in tangentialer Richtung, indem
man beispielsweise setzt ds² = −1; dx₁ = dx₃ = dx₄ = 0; x₁ = r, x₂ = x₃ = 0. Es ergibt sich −1 = g₂₂ dx₂² = −dx₂².
Bei tangentialer Stellung hat also das Gravitationsfeld des Massenpunktes keinen Einfluß auf die Stablänge. Es gilt
also die Euklidische Geometrie im Gravitationsfelde nicht einmal in erster Näherung, falls man einen und denselben Stab
unabhängig von seinem Ort und seiner Orientierung als Realisierung derselben Strecke auffassen will": at (r, 0, 0),
r > 0, for every α: (i) g₂₂ of (70) is −1 and ds² for dx = d e₂ is −d²; (ii) −1 = g₂₂ d² with d > 0 exactly when
d = 1; (iii) the coordinate lengths of the unit rod, radial 1/√(−g₁₁) and tangential 1/√(−g₂₂), have the first-order
parts −1/(2r) and 0, which differ. -/
def Eq71a : Prop :=
  ∀ r : ℝ, 0 < r →
    (∀ α d : ℝ, g4b α (pl r 0) 1 1 = -1 ∧ quad (g4b α (pl r 0)) (d • e2) = -d ^ 2)
    ∧ (∀ α d : ℝ, 0 < d → (quad (g4b α (pl r 0)) (d • e2) = -1 ↔ d = 1))
    ∧ HasDerivAt (fun α => 1 / Real.sqrt (-g4b α (pl r 0) 0 0)) (-1 / (2 * r)) 0
    ∧ HasDerivAt (fun α => 1 / Real.sqrt (-g4b α (pl r 0) 1 1)) 0 0
    ∧ -1 / (2 * r) ≠ 0

/-- p. 820, the clock rows and (72), "Hier gilt für eine Uhrperiode ds = 1; dx₁ = dx₂ = dx₃ = 0. Also ist
1 = g₄₄ dx₄²; dx₄ = 1/√g₄₄ = 1/√(1 + (g₄₄ − 1)) = 1 − (g₄₄ − 1)/2 oder dx₄ = 1 + ϰ/8π ∫ϱ dτ/r. Die Uhr läuft also
langsamer, wenn sie in der Nähe ponderabler Massen aufgestellt ist": (i) for every g_{μν} and d, ds² for dx = d e₄ is
g₄₄ d², and where g₄₄ > 0, 1 = g₄₄ d² with d > 0 exactly when d = 1/√g₄₄; (ii) along `gfam h`, for every h and
point, 1/√g₄₄ is 1 at ε = 0 with first-order part −h₄₄/2, the 1 − (g₄₄ − 1)/2 of the row; (iii) for h₄₄ = 2Φ, Φ the
(68a) of a homogeneous sphere, −h₄₄/2 is (ϰ/8π) times the closed form of ∫ϱ dτ/r, which for ϰ, ρ₀, R > 0 is > 0 at
every point; (iv) for (70), wherever r ≠ 0, 1/√g₄₄ is 1 at α = 0 with first-order part 1/(2r). -/
def Eq72 : Prop :=
  (∀ (G : Matrix (Fin 4) (Fin 4) ℝ) (d : ℝ), quad G (d • e4) = G 3 3 * d ^ 2
    ∧ (0 < G 3 3 → 0 < d → (quad G (d • e4) = 1 ↔ d = 1 / Real.sqrt (G 3 3))))
  ∧ (∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt),
      1 / Real.sqrt (gfam h 0 y 3 3) = 1
      ∧ HasDerivAt (fun ε => 1 / Real.sqrt (gfam h ε y 3 3)) (-(h y 3 3) / 2) 0)
  ∧ (∀ (κ ρ₀ R : ℝ) (y : Pt),
      -(2 * ballPot (κ / (8 * Real.pi)) ρ₀ R y) / 2 = κ / (8 * Real.pi) * ballPot (-1) ρ₀ R y
      ∧ (0 < κ → 0 < ρ₀ → 0 < R → 0 < κ / (8 * Real.pi) * ballPot (-1) ρ₀ R y))
  ∧ ∀ y : Pt, rr y ≠ 0 →
      1 / Real.sqrt (g4b 0 y 3 3) = 1 ∧ HasDerivAt (fun α => 1 / Real.sqrt (g4b α y 3 3)) (1 / (2 * rr y)) 0

/-- pp. 821–822, the light rows, (73), the ratios and γ, and the γ row: "Gemäß der speziellen Relativitätstheorie ist
die Lichtgeschwindigkeit durch die Gleichung −dx₁² − dx₂² − dx₃² + dx₄² = 0 gegeben, also gemäß der allgemeinen
Relativitätstheorie durch die Gleichung ds² = g_{μν} dx_μ dx_ν = 0. Ist die Richtung, d. h. das Verhältnis
dx₁ : dx₂ : dx₃ gegeben, so liefert die Gleichung (73) die Größen dx₁/dx₄, dx₂/dx₄, dx₃/dx₄ und somit die
Geschwindigkeit √((dx₁/dx₄)² + (dx₂/dx₄)² + (dx₃/dx₄)²) = γ im Sinne der Euklidischen Geometrie definiert", and
"während (73) und (70) ergeben γ = √(−g₄₄/g₂₂) = 1 + α/2r (1 + x₂²/r²)": (i) in the field (4), ds² is
−dx₁² − dx₂² − dx₃² + dx₄²; (ii) for a unit direction n and γ ≥ 0, `rayVel γ n` has the speed γ; (iii) for α ≥ 0, at x
with 1 − α/r ≥ 0, for the direction e₂ and γ ≥ 0, (73) for (70) holds exactly when γ = √(−g₄₄/g₂₂), and that root is
`c5 α x e2`; (iv) √(−g₄₄/g₂₂) is 1 at α = 0 with first-order part −(1 + x₂²/r²)/(2r), so its first-order form is
`c5first α x e2` = 1 − α/2r (1 + x₂²/r²); (v) the printed last member `gamPrinted` has the first-order part
+(1 + x₂²/r²)/(2r), which differs from that of (iv) wherever r ≠ 0. -/
def EqGamma822 : Prop :=
  (∀ y dx : Pt, quad (flatMetric y) dx = -dx 0 ^ 2 - dx 1 ^ 2 - dx 2 ^ 2 + dx 3 ^ 2)
  ∧ (∀ (n : Pt) (γ : ℝ), u2 n = 1 → 0 ≤ γ → vSpeed (rayVel γ n) = γ)
  ∧ (∀ (α γ : ℝ) (x : Pt), 0 ≤ α → 0 ≤ 1 - α / rr x → 0 ≤ γ →
      (quad (g4b α x) (rayVel γ e2) = 0 ↔ γ = Real.sqrt (-g4b α x 3 3 / g4b α x 1 1))
      ∧ Real.sqrt (-g4b α x 3 3 / g4b α x 1 1) = c5 α x e2)
  ∧ (∀ x : Pt,
      Real.sqrt (-g4b 0 x 3 3 / g4b 0 x 1 1) = 1
      ∧ HasDerivAt (fun α => Real.sqrt (-g4b α x 3 3 / g4b α x 1 1)) (-(1 + x 1 ^ 2 / rr x ^ 2) / (2 * rr x)) 0
      ∧ ∀ α : ℝ, c5first α x e2 = 1 - α / (2 * rr x) * (1 + x 1 ^ 2 / rr x ^ 2))
  ∧ ∀ x : Pt, rr x ≠ 0 →
      HasDerivAt (fun α => gamPrinted α x) ((1 + x 1 ^ 2 / rr x ^ 2) / (2 * rr x)) 0
      ∧ (1 + x 1 ^ 2 / rr x ^ 2) / (2 * rr x) ≠ -(1 + x 1 ^ 2 / rr x ^ 2) / (2 * rr x)

/-- pp. 821–822, the curvature, B and (74), "Ist n eine Richtung senkrecht zur Lichtfortpflanzung, so ergibt das
Huggenssche Prinzip, daß der Lichtstrahl [in der Ebene (γ, n) betrachtet] die Krümmung − dγ/∂n besitzt", "so ist die
gesamte Biegung B des Lichtstrahles (positiv gerechnet, wenn sie nach dem Ursprung hin konkav ist) in genügender
Näherung gegeben durch B = ∫_{−∞}^{+∞} ∂γ/∂x₁ dx₂", "Die Ausrechnung ergibt B = 2α/Δ = ϰM/4πΔ": (i) for every γ and
point, −∂γ/∂n for n = −e₁ (toward the origin where x₁ > 0) is ∂γ/∂x₁, so B along x₁ = Δ, x₃ = 0 is `huygens γ Δ`; (ii)
for Δ > 0 and the first-order γ of `EqGamma822` (iv), B = 2α/Δ; (iii) for Δ > 0 and the printed γ (`gamPrinted`), ∂γ/∂x₁
is integrable along the ray and B = −2α/Δ; (iv) for Δ ≠ 0, 2α/Δ = ϰM/4πΔ exactly when α = ϰM/8π, and for α = ϰM/4π, 2α/Δ
= ϰM/2πΔ; (v) with ϰ = 8πK/c² of (69), c ≠ 0, 2α/Δ is 4KM/(c²Δ) for α = ϰM/4π and 2KM/(c²Δ) for α = ϰM/8π. -/
def Eq74 : Prop :=
  (∀ (γ : Pt → ℝ) (y : Pt), -fderiv ℝ γ y (-(Pi.single 0 1 : Pt)) = pd γ 0 y)
  ∧ (∀ α Δ : ℝ, 0 < Δ → huygens (fun x => c5first α x e2) Δ = 2 * α / Δ)
  ∧ (∀ α Δ : ℝ, 0 < Δ →
      MeasureTheory.Integrable (fun y : ℝ => pd (gamPrinted α) 0 (pl Δ y))
      ∧ huygens (gamPrinted α) Δ = -(2 * α / Δ))
  ∧ (∀ κ M α Δ : ℝ, Δ ≠ 0 →
      (2 * α / Δ = κ * M / (4 * Real.pi * Δ) ↔ α = κ * M / (8 * Real.pi))
      ∧ 2 * (κ * M / (4 * Real.pi)) / Δ = κ * M / (2 * Real.pi * Δ))
  ∧ ∀ κ K M c Δ : ℝ, c ≠ 0 → κ = 8 * Real.pi * K / c ^ 2 →
      2 * (κ * M / (4 * Real.pi)) / Δ = 4 * K * M / (c ^ 2 * Δ)
      ∧ 2 * (κ * M / (8 * Real.pi)) / Δ = 2 * K * M / (c ^ 2 * Δ)

/-- p. 822, (75), "Die Bahnellipse eines Planeten erfährt in Richtung der Bahnbewegung eine langsame Drehung vom
Betrage ε = 24π³ a²/(T²c²(1 − e²)) pro Umlauf. In dieser Formel bedeutet a die große Halbachse, c die
Lichtgeschwindigkeit in üblichem Maße, e die Exzentrizität, T die Umlaufszeit in Sekunden", with footnote 1)'s
reference to 18 November 1915: (i) under Kepler's third law in the units of (70), a³(2π/(cT))² = α/2, the advance
3πα/(a(1 − e²)) per revolution of (13) of 18 November is (75) (leg 10's `Eq14`); (ii) with ϰ = 8πK/c² of (69), c ≠ 0
and T ≠ 0, for Newton's a³(2π/T)² = KM, that hypothesis holds exactly when α = ϰM/4π. -/
def Eq75 : Prop :=
  (∀ α a e T c : ℝ, a ^ 3 * (2 * Real.pi / (c * T)) ^ 2 = α / 2 →
    24 * Real.pi ^ 3 * a ^ 2 / (T ^ 2 * c ^ 2 * (1 - e ^ 2)) = 3 * Real.pi * (α / (a * (1 - e ^ 2))))
  ∧ ∀ κ K M a T c α : ℝ, c ≠ 0 → T ≠ 0 → κ = 8 * Real.pi * K / c ^ 2 → a ^ 3 * (2 * Real.pi / T) ^ 2 = K * M →
      (a ^ 3 * (2 * Real.pi / (c * T)) ^ 2 = α / 2 ↔ α = κ * M / (4 * Real.pi))

/-- For (75)'s "Bahnellipse", whose plane 18 November takes as given: for (70) and every α, wherever r ≠ 0, for every
velocity w, the space part of the right side of (7) of 18 November (Σ_στ Γ^ν_στ w_σ w_τ, ν = 1, 2, 3) is x_ν times a
scalar, exactly. -/
def EqCentral70 : Prop :=
  ∀ (α : ℝ) (x w : Pt), rr x ≠ 0 → ∃ K : ℝ, ∀ ν : Fin 4, ν ≠ 3 → rhs7 (g4b α) x w ν = K * x ν

/-- The plane of the orbit: (i) a motion under (7) for (70) (d²x_ν/ds² the right side of (7) for ν = 1, 2, 3) with r ≠ 0
along it, which starts in the plane x₃ = 0 with its velocity in that plane and is not radial there (x₁ dx₂/ds − x₂
dx₁/ds ≠ 0), stays in the plane x₃ = 0 for every s, exactly; (ii) the control: a curve with such a start can leave the
plane (the witness, `planar70_control_strict`, also has r ≥ 1 and obeys (7) for no α). -/
def EqPlanar70 : Prop :=
  (∀ (α : ℝ) (x v : ℝ → Pt), Moves x v → (∀ s, rr (x s) ≠ 0) →
    (∀ s ν, ν ≠ 3 → HasDerivAt (fun s => v s ν) (rhs7 (g4b α) (x s) (v s) ν) s) →
    x 0 2 = 0 → v 0 2 = 0 → x 0 0 * v 0 1 - x 0 1 * v 0 0 ≠ 0 → ∀ s, x s 2 = 0)
  ∧ ∃ x v : ℝ → Pt, Moves x v ∧ x 0 2 = 0 ∧ v 0 2 = 0 ∧ x 0 0 * v 0 1 - x 0 1 * v 0 0 ≠ 0 ∧ ∃ s, x s 2 ≠ 0

end Einstein1916.Grundlage
