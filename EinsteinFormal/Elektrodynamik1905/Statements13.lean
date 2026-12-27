import EinsteinFormal.Elektrodynamik1905.Defs13

/-!
# Statements: §§ 4–5 of *Zur Elektrodynamik bewegter Körper* (1905), pp. 903–907

Same layout as leg 12 (`EinsteinFormal.Elektrodynamik1905.Statements12`): each statement is a `Prop`, proved in
`EinsteinFormal.Elektrodynamik1905.Proofs13`. Pages: pp. 903–906, every display of §§ 4–5 (p. 907 has no display of §
5). Four prose claims with a definite mathematical content are also stated and marked "(prose, not a display)": the
bodies at rest in K seen from k (p. 903), the lag "bis auf Größen vierter und höherer Ordnung" (p. 904), "α ist dann als
der Winkel zwischen den Geschwindigkeiten v und w anzusehen" (p. 906) and the group remark (p. 907).

**The sphere (p. 903).** "Die Gleichung dieser Oberfläche ist in x, y, z ausgedrückt zur Zeit t = 0": the set of
(x, y, z) whose event (x, y, z, 0) has an image on ξ² + η² + ζ² = R² (`Eq903Sphere`). "Achsen" of the
"Rotationsellipsoid" are the semi-axes of its standard equation. The remark that the same holds for bodies at rest in
K seen from k uses the inverse transformation `lorentz V (−v)` of `Eq902Final` (`Eq903Rest`).

**The clock (p. 904).** The clock sits at the origin of k, so y = z = 0 and x = vt (`Eq904Clock`). "bis auf Größen
vierter und höherer Ordnung um ½(v/V)² Sek." is rendered with explicit constants that are ours, not the print's:
(v/V)⁴/8 ≤ (1 − √(1 − (v/V)²)) − ½(v/V)² ≤ (v/V)⁴/2, where 1/8 is the coefficient of (v/V)⁴ in the series and 1/2 an
upper bound for every |v| < V (it is approached as |v| → V); the clock moved from A to B, "um ½ t v²/V² Sek. … nach",
has the upper bound times t ≥ 0 and the lower bound 0 (`Eq904Lag`); `moved_clock_lower` proves the lower bound times t
as well. The polygonal and closed-curve clocks and the equator clock are not formalized.

**The motion (p. 905).** w_ξ, w_η are "Konstanten"; the displayed fractions need 1 + v w_ξ/V² ≠ 0, which is taken as a
hypothesis (|w_ξ| < V gives it). With it the three lines in k and the three lines in K are equivalent (`Eq905Motion`).
U, w and α are definitions (`U`, `wmag`, `alpha`); dx/dt and dy/dt are the `deriv` of the two lines (`Eq905U`). "α ist
dann als der Winkel zwischen den Geschwindigkeiten v und w anzusehen": α = arctg(w_η/w_ξ) is that angle, i.e. w_ξ = w
cos α and w_η = w sin α, when w_ξ > 0 (`Eq905U`); for w_ξ < 0 it is not (`arctg_needs_positive_wxi` of `Proofs13.lean`).

**U for the angle α (p. 906).** The display is stated for the angle: w_ξ = w cos α, w_η = w sin α with w ≥ 0 and any
α, with the printed cos α in the denominator and the hypothesis 0 < 1 + vw cos α/V² (which |v| < V and |w| < V imply;
for a negative denominator the root formula would be negative while U ≥ 0). "v und w in symmetrischer Weise" is the
symmetry of the printed expression in v and w, which holds for all values (`Eq906U`). The collinear case
("Hat auch w die Richtung der X-Achse") takes 0 ≤ v and 0 ≤ w, the two velocities along +X; then U = |v + w|/(…) is
(v + w)/(1 + vw/V²) (`Eq906Collinear`). The κ–λ form uses κ and μ for the print's ϰ and λ (λ is Lean's lambda)
(`Eq906Sub`). The light-speed display evaluates the addition formula at v = V, where β is undefined; the identity is
algebraic and is stated for 0 < V and |w| < V, with the reading inside the domain of § 3 (a ray of k, w_ξ = V, seen
from K) as a third conjunct (`Eq906Light`).

**The group (pp. 906–907).** "an Stelle von v die Größe (v + w)/(1 + vw/V²) tritt" is the composition law
lorentz V w ∘ lorentz V v = lorentz V ((v + w)/(1 + vw/V²)); "eine Gruppe bilden" adds that the composite velocity
again satisfies |u| < V (two-sided, a strengthening of the print's sentence about two velocities smaller than V) and
that v = 0 is the identity; the inverse is the last conjunct of `Eq902Final`, associativity is that of composition
(`Eq906Group`).

The sentences of p. 903 on a body "von beliebiger Gestalt", on the shortening "um so stärker, je größer v ist" and,
as a limit v → V, on v = V are in leg 13b (`Eq903Body`).

Not formalized: "Für Überlichtgeschwindigkeiten werden unsere Überlegungen sinnlos" (Lean's √ of a negative number is
0, a junk value; every statement that uses the transformation assumes |v| < V); "Das Gesetz vom Parallelogramm der
Geschwindigkeiten gilt … nur in erster Annäherung" (p. 905); the polygonal, closed-curve and equator clocks (p. 904);
the third system k′ as a construction (its transformation from K is what `Eq906Group` states); §§ 1–2 and §§ 6–10.
-/

namespace Einstein1905.Elektrodynamik

open Einstein1915.Nov4 (Pt pd)

/-- p. 903, first to third displays: the sphere ξ² + η² + ζ² = R² at rest in k, "in x, y, z ausgedrückt zur Zeit
t = 0", is x²/(√(1 − (v/V)²))² + y² + z² = R², "ein Rotationsellipsoid mit den Achsen R√(1 − (v/V)²), R, R". For
|v| < V, with (ξ, η, ζ, τ) = `lorentz V v (x, y, z, 0)`: ξ² + η² + ζ² = R² exactly when x²/(√(1 − (v/V)²))² + y² + z² =
R²; and for 0 < R that is the ellipsoid x²/(R√(1 − (v/V)²))² + y²/R² + z²/R² = 1. -/
def Eq903Sphere : Prop :=
  ∀ V v R x y z : ℝ, |v| < V →
    let q := lorentz V v (ev x y z 0)
    (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = R ^ 2
      ↔ x ^ 2 / (Real.sqrt (1 - (v / V) ^ 2)) ^ 2 + y ^ 2 + z ^ 2 = R ^ 2)
    ∧ (0 < R →
        (x ^ 2 / (Real.sqrt (1 - (v / V) ^ 2)) ^ 2 + y ^ 2 + z ^ 2 = R ^ 2
          ↔ x ^ 2 / (R * Real.sqrt (1 - (v / V) ^ 2)) ^ 2 + y ^ 2 / R ^ 2 + z ^ 2 / R ^ 2 = 1))

/-- p. 903 (prose, not a display): "die gleichen Resultate [gelten] von im „ruhenden“ System ruhenden Körpern, welche
von einem gleichförmig bewegten System aus betrachtet werden". For |v| < V, with (x, y, z, t) =
`lorentz V (−v) (ξ, η, ζ, 0)` (the inverse transformation, `Eq902Final`): the sphere x² + y² + z² = R² at rest in K is,
in ξ, η, ζ at the time τ = 0, the ellipsoid ξ²/(√(1 − (v/V)²))² + η² + ζ² = R². -/
def Eq903Rest : Prop :=
  ∀ V v R ξ η ζ : ℝ, |v| < V →
    let q := lorentz V (-v) (ev ξ η ζ 0)
    (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = R ^ 2
      ↔ ξ ^ 2 / (Real.sqrt (1 - (v / V) ^ 2)) ^ 2 + η ^ 2 + ζ ^ 2 = R ^ 2)

/-- p. 904, first to third displays: for the clock at the origin of k, τ = 1/√(1 − (v/V)²) (t − vx/V²) and x = vt,
"also" τ = t√(1 − (v/V)²) = t − (1 − √(1 − (v/V)²)) t. For |v| < V: τ = `lorentz V v (x, 0, 0, t) 3` is the first
display; and if x = vt then τ = t√(1 − (v/V)²), which is t − (1 − √(1 − (v/V)²)) t. -/
def Eq904Clock : Prop :=
  ∀ V v x t : ℝ, |v| < V →
    lorentz V v (ev x 0 0 t) 3 = 1 / Real.sqrt (1 - (v / V) ^ 2) * (t - v / V ^ 2 * x)
    ∧ (x = v * t →
        lorentz V v (ev x 0 0 t) 3 = t * Real.sqrt (1 - (v / V) ^ 2)
        ∧ t * Real.sqrt (1 - (v / V) ^ 2) = t - (1 - Real.sqrt (1 - (v / V) ^ 2)) * t)

/-- p. 904 (prose, not a display): the clock "pro Sekunde um (1 − √(1 − (v/V)²)) Sek. oder — bis auf Größen vierter
und höherer Ordnung um ½(v/V)² Sek. zurückbleibt", and the clock moved from A to B "um ½ t v²/V² Sek. (bis auf
Größen vierter und höherer Ordnung) nach, wenn t die Zeit ist, welche die Uhr von A nach B braucht". For |v| < V:
(v/V)⁴/8 ≤ (1 − √(1 − (v/V)²)) − ½(v/V)² ≤ (v/V)⁴/2 (constants ours, see the header); and for 0 ≤ t the lag
t − t√(1 − (v/V)²) exceeds ½ t v²/V² by at least 0 and at most ½ t (v/V)⁴. -/
def Eq904Lag : Prop :=
  ∀ V v : ℝ, |v| < V →
    (v / V) ^ 4 / 8 ≤ (1 - Real.sqrt (1 - (v / V) ^ 2)) - 1 / 2 * (v / V) ^ 2
    ∧ (1 - Real.sqrt (1 - (v / V) ^ 2)) - 1 / 2 * (v / V) ^ 2 ≤ (v / V) ^ 4 / 2
    ∧ ∀ t : ℝ, 0 ≤ t →
        0 ≤ (t - t * Real.sqrt (1 - (v / V) ^ 2)) - 1 / 2 * t * v ^ 2 / V ^ 2
        ∧ (t - t * Real.sqrt (1 - (v / V) ^ 2)) - 1 / 2 * t * v ^ 2 / V ^ 2 ≤ 1 / 2 * t * (v / V) ^ 4

/-- p. 905, first and second displays: a point moves in k by ξ = w_ξ τ, η = w_η τ, ζ = 0 (w_ξ, w_η "Konstanten");
"Führt man … die Größen x, y, z, t ein, so erhält man" x = (w_ξ + v)/(1 + vw_ξ/V²) t, y = √(1 − (v/V)²)/(1 + vw_ξ/V²)
w_η t, z = 0. For |v| < V and 1 + v w_ξ/V² ≠ 0 (a hypothesis the fractions need; the print has none), with
(ξ, η, ζ, τ) = `lorentz V v (x, y, z, t)`: the three lines in k hold exactly when the three lines in K hold. -/
def Eq905Motion : Prop :=
  ∀ V v wξ wη x y z t : ℝ, |v| < V → 1 + v * wξ / V ^ 2 ≠ 0 →
    let q := lorentz V v (ev x y z t)
    (q 0 = wξ * q 3 ∧ q 1 = wη * q 3 ∧ q 2 = 0)
      ↔ (x = (wξ + v) / (1 + v * wξ / V ^ 2) * t
        ∧ y = Real.sqrt (1 - (v / V) ^ 2) / (1 + v * wξ / V ^ 2) * wη * t
        ∧ z = 0)

/-- p. 905, third and fourth displays, "Wir setzen" U² = (dx/dt)² + (dy/dt)², w² = w_ξ² + w_η² "und" α = arctg(w_η/w_ξ)
(printed w_y/w_x), and p. 906 (prose, not a display): "α ist dann als der Winkel zwischen den Geschwindigkeiten v und
w anzusehen". dx/dt and dy/dt are the derivatives of the two lines of p. 905, `velX` and `velY`; U² and w² are the
displays with U, w ≥ 0; α is the definition; and for 0 < w_ξ, α is the angle of (w_ξ, w_η) with the X axis:
w cos α = w_ξ and w sin α = w_η. -/
def Eq905U : Prop :=
  ∀ V v wξ wη t : ℝ,
    deriv (fun s : ℝ => velX V v wξ * s) t = velX V v wξ
    ∧ deriv (fun s : ℝ => velY V v wξ wη * s) t = velY V v wξ wη
    ∧ velX V v wξ = (wξ + v) / (1 + v * wξ / V ^ 2)
    ∧ velY V v wξ wη = Real.sqrt (1 - (v / V) ^ 2) / (1 + v * wξ / V ^ 2) * wη
    ∧ U V v wξ wη ^ 2 = velX V v wξ ^ 2 + velY V v wξ wη ^ 2
    ∧ 0 ≤ U V v wξ wη
    ∧ wmag wξ wη ^ 2 = wξ ^ 2 + wη ^ 2
    ∧ 0 ≤ wmag wξ wη
    ∧ alpha wξ wη = Real.arctan (wη / wξ)
    ∧ (0 < wξ → wmag wξ wη * Real.cos (alpha wξ wη) = wξ ∧ wmag wξ wη * Real.sin (alpha wξ wη) = wη)

/-- p. 906, first display, as printed: "Nach einfacher Rechnung ergibt sich"
U = √((v² + w² + 2vw cos α) − (vw sin α/V)²) / (1 + vw cos α/V²), and "v und w in symmetrischer Weise". For |v| < V,
0 ≤ w and 0 < 1 + vw cos α/V², with w_ξ = w cos α and w_η = w sin α (α the angle between v and w): U is the printed
expression `Uprint`, spelled out; w is the magnitude of (w_ξ, w_η); and the expression is symmetric in v and w. -/
def Eq906U : Prop :=
  ∀ V v w α : ℝ, |v| < V → 0 ≤ w → 0 < 1 + v * w * Real.cos α / V ^ 2 →
    U V v (w * Real.cos α) (w * Real.sin α) = Uprint V v w α
    ∧ Uprint V v w α
        = Real.sqrt ((v ^ 2 + w ^ 2 + 2 * v * w * Real.cos α) - (v * w * Real.sin α / V) ^ 2)
          / (1 + v * w * Real.cos α / V ^ 2)
    ∧ wmag (w * Real.cos α) (w * Real.sin α) = w
    ∧ Uprint V v w α = Uprint V w v α

/-- p. 906, second display: "Hat auch w die Richtung der X-Achse (Ξ-Achse), so erhalten wir" U = (v + w)/(1 + vw/V²).
For |v| < V, 0 ≤ v and 0 ≤ w (both velocities along +X): U with (w_ξ, w_η) = (w, 0), the printed expression at
α = 0, and dx/dt are all (v + w)/(1 + vw/V²); dy/dt = 0; and `addVel` is that quotient. -/
def Eq906Collinear : Prop :=
  ∀ V v w : ℝ, |v| < V → 0 ≤ v → 0 ≤ w →
    U V v w 0 = (v + w) / (1 + v * w / V ^ 2)
    ∧ Uprint V v w 0 = (v + w) / (1 + v * w / V ^ 2)
    ∧ velX V v w = (v + w) / (1 + v * w / V ^ 2)
    ∧ velY V v w 0 = 0
    ∧ addVel V v w = (v + w) / (1 + v * w / V ^ 2)

/-- p. 906, third display: "Setzt man nämlich v = V − ϰ, w = V − λ, wobei ϰ und λ positiv und kleiner als V seien,
so ist" U = V(2V − ϰ − λ)/(2V − ϰ − λ + ϰλ/V) < V. Here κ, μ stand for ϰ, λ (λ is Lean's lambda). For 0 < κ < V and
0 < μ < V: `addVel V (V − κ) (V − μ)` is the printed quotient, and it is less than V. -/
def Eq906Sub : Prop :=
  ∀ V κ μ : ℝ, 0 < κ → κ < V → 0 < μ → μ < V →
    addVel V (V - κ) (V - μ) = V * (2 * V - κ - μ) / (2 * V - κ - μ + κ * μ / V)
    ∧ V * (2 * V - κ - μ) / (2 * V - κ - μ + κ * μ / V) < V

/-- p. 906, fourth display, as printed (w/V): "die Lichtgeschwindigkeit V [kann] durch Zusammensetzung mit einer
„Unterlichtgeschwindigkeit“ nicht geändert werden. Man erhält für diesen Fall" U = (V + w)/(1 + w/V) = V. For 0 < V
and |w| < V: the identity; it is `addVel V V w` (the addition formula at v = V, outside the domain of the
transformation); and, inside that domain, a ray of k (w_ξ = V) has dx/dt = V in K for every |v| < V. -/
def Eq906Light : Prop :=
  ∀ V w : ℝ, 0 < V → |w| < V →
    (V + w) / (1 + w / V) = V
    ∧ addVel V V w = (V + w) / (1 + w / V)
    ∧ ∀ v : ℝ, |v| < V → velX V v V = V

/-- p. 906, fifth display, and p. 907 (prose, not a display): a third system k′ whose origin moves along Ξ with the
velocity w gives, between x, y, z, t and the quantities of k′, "Gleichungen, welche sich von den in § 3 gefundenen nur
dadurch unterscheiden, daß an Stelle von „v“ die Größe (v + w)/(1 + vw/V²) tritt; man sieht daraus, daß solche
Paralleltransformationen — wie dies sein muß — eine Gruppe bilden". For |v| < V and |w| < V: `lorentz V w` after
`lorentz V v` is `lorentz V (addVel V v w)` on every point; the composite velocity again satisfies |u| < V; and
v = 0 gives the identity (the inverse −v is the last conjunct of `Eq902Final`). -/
def Eq906Group : Prop :=
  ∀ V v w : ℝ, |v| < V → |w| < V →
    (∀ p : Pt, lorentz V w (lorentz V v p) = lorentz V (addVel V v w) p)
    ∧ |addVel V v w| < V
    ∧ (∀ p : Pt, lorentz V 0 p = p)

end Einstein1905.Elektrodynamik
