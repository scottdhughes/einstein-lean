import EinsteinFormal.Kosmologie1917.Defs49
import EinsteinFormal.Grundlage1916.Defs29

/-!
# Statements: *Kosmologische Betrachtungen zur allgemeinen Relativitätstheorie* (1917), § 3, leg 49

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1917, 142–152 (session of 8 February
1917). § 3 "Die räumlich geschlossene Welt mit gleichmäßig verteilter Materie", pp. 148–150: every display, (6) (p.
148), the equation of motion, (7), (8), (9), (10) (p. 149), (11), (12) (p. 150), as printed, with the sentences between
them quoted, in whole or in part, in the docstrings or below among what is not formalized.

Readings, stated once:
* "gemäß (5)" (p. 148) is the second (5) of p. 146, leg 48's `T5b`; "als dauernd ruhend" is dx_i/dx₄ = 0, leg 48's
  `uIso a b 0`. The print sets (6) on p. 148 and (7) on p. 149: T⁴⁴ = ρ of (6) presupposes g₄₄ = 1 (`Eq6` (ii)).
* "statisch" is read in two parts: no dependence on x₄ of the components concerned, a vanishing `pd` (`EqMotion149`) and
  invariance under the reversal x₄ ↦ −x₄ (`Eq8`). "in Ruhe verharren" is that the three spatial equations of motion hold
  with d²x_i/ds² = 0 and dx_i/ds = 0, i = 1, 2, 3, at a point where dx₄/ds ≠ 0; "vom Orte unabhängig" is a vanishing
  `pd` of g₄₄ at the point (a gradient where g₄₄ is differentiable, `kink_pd`) and, on an open preconnected region, a
  constant.
* (7): "so können wir für die gesuchte Lösung verlangen" is read as the constant c = g₄₄ > 0 made 1 by the substitution
  x₄′ = √c x₄, the covariant law being leg 22's `cov2` with J = ∂x′/∂x.
* (9), (10): ξ ∈ ℝ⁴. "Eliminiert man ξ₄ aus (9)" is (i) of `Eq11` for a tangent vector and (ii) for a curve. The
  coordinates ξ₁, ξ₂, ξ₃ describe the points of (10) with ξ₄ ≠ 0, one sign of ξ₄ at a time: on (10) ξ₄ = 0 is ρ² = R²,
  where γ_μν has the denominator 0 (`EqHyper149`).
* (12): the coordinates x₁, x₂, x₃ are ξ₁, ξ₂, ξ₃. The array is read on the open ball x₁² + x₂² + x₃² < R² for the
  closed forms that divide by R² − (x₁² + x₂² + x₃²).
* "einen sphärischen Raum vom Krümmungsradius R" is read locally: the curvature tensor of (43) of the Grundlage (leg
  28's `B43`) has at every point of the ball the form of a space of constant curvature 1/R² (`EqCurv150`). Of the global
  topology this leg has only that (10) is compact (`EqHyper149`); legs 59d and 59f have some topological properties of its
  quotient by the antipodal map.
* "das Verhalten von Maßstäben, Uhren und Lichtstrahlen" is read through ds²: a clock at rest, dx_i = 0; a rod at one
  time, dx₄ = 0; a light ray, ds² = 0 (`EqRods150`).

Not formalized: that for a spatially closed world "hätte man überhaupt keine derartigen Grenzbedingungen nötig" (p.
148); the sentences of p. 148 on the metric character and on the approximation by uniform matter, "Wir gehen damit
ähnlich vor wie etwa die Geodäten"; the premise "Es gibt ein Koordinatensystem, relativ zu welchem die Materie als
dauernd ruhend angesehen werden darf" (rest is built into `Eq6` by the velocity `uIso a b 0`); "so liegt die Hypothese
nahe, daß ρ unabhängig vom Orte sei"; "Aus unserer Annahme über die Gleichmäßigkeit der Verteilung der das Feld
erzeugenden Massen folgt, daß auch die Krümmung des gesuchten Meßraumes eine konstante sein muß" (the print gives no
derivation); "Für diese Massenverteilung wird also das gesuchte geschlossene Kontinuum der x₁, x₂, x₃ bei konstantem
x₄ ein sphärischer Raum sein" as a global conclusion (local constant curvature and closedness do not single out the
sphere: the identification of antipodal points keeps (11), `Eq11` (viii)); "deren metrische Eigenschaften mit denen
des physikalischen Raumes bei gleichmäßiger Verteilung der Materie übereinstimmen sollen"; "offenbar" of p. 150 as an
argument; the empirical premise of p. 148 on the velocities of the stars; "für alle Größen" (p. 149) beyond the chosen
components; "dreidimensionales Kontinuum" as a manifold (p. 149); "Der Skalar ρ … kann a priori eine Funktion der
räumlichen Koordinaten sein" (p. 149); the full force of "vollständig bestimmt" (p. 150). Two wordings of the print:
"Diese Punkte dieser Hyperfläche" (p. 149) for "Die Punkte"; "Linsenelement" (p. 150) for "Linienelement". -/

namespace Einstein1917.Kosmologie

open Filter Topology Matrix Finset
open Einstein1915.Nov4 (Pt pd)
open Einstein1916.Grundlage (chr23 gup B43 B44 sqrtg rhs46 Motion46 flatMetric cov2)

/-- p. 148, "Es gibt ein Koordinatensystem, relativ zu welchem die Materie als dauernd ruhend angesehen werden darf.
Relativ zu diesem ist also der kontravariante Energietensor T^μν der Materie gemäß (5) von der einfachen Form: (6)": (i)
for g₄₄ = 1 and matter at rest, the second (5) of p. 146 (leg 48's `T5b` for `uIso a 1 0`) is the array (6); (ii) for
g₄₄ = b > 0 and ρ ≠ 0 it is the array (6) if and only if b = 1, so (6) presupposes (7). -/
def Eq6 : Prop :=
  (∀ a ρ : ℝ, (Matrix.of fun μ ν => T5b ρ (uIso a 1 0) μ ν) = T6 ρ)
  ∧ ∀ a b ρ : ℝ, 0 < b → ρ ≠ 0 → ((Matrix.of fun μ ν => T5b ρ (uIso a b 0) μ ν) = T6 ρ ↔ b = 1)

/-- p. 149, "so folgt aus der Bewegungsgleichung des materiellen Punktes [the equation], daß ein materieller Punkt in
einem statischen Gravitationsfelde nur dann in Ruhe verharren kann, wenn g₄₄ vom Orte unabhängig ist": (i) the equation
of motion is (46) of the Grundlage (leg 29's `rhs46`); (ii) if the g_4α do not depend on x₄ at y, the left side at a
velocity (0, 0, 0, u₄) is a_ν − (u₄²/2) Σ_α g^{να} ∂g₄₄/∂x_α; (iii) if moreover g ≠ 0, g₄₄ ≠ 0 and u₄ ≠ 0 at y, then
with a_i = 0 for i = 1, 2, 3 the three spatial equations hold if and only if every ∂g₄₄/∂x_α vanishes at y (no (8) is
needed); (iv) on an open preconnected region where g ≠ 0, g₄₄ ≠ 0, g₄₄ is differentiable, the g_4α do not depend on x₄
and every point can stay at rest ({44, i} = 0, i = 1, 2, 3), g₄₄ is a constant. -/
def EqMotion149 : Prop :=
  (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (a u : Fin 4 → ℝ) (ν : Fin 4),
      geo149 g y a u ν = 0 ↔ a ν = rhs46 g y u ν)
  ∧ (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (a : Fin 4 → ℝ) (u₄ : ℝ) (ν : Fin 4),
      (∀ α, pd (fun z => g z 3 α) 3 y = 0) →
      geo149 g y a ![0, 0, 0, u₄] ν
        = a ν - u₄ ^ 2 / 2 * ∑ α, gup (g y) ν α * pd (fun z => g z 3 3) α y)
  ∧ (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (a : Fin 4 → ℝ) (u₄ : ℝ),
      (g y).det ≠ 0 → g y 3 3 ≠ 0 → u₄ ≠ 0 → (∀ α, pd (fun z => g z 3 α) 3 y = 0) →
      (∀ i : Fin 3, a i.castSucc = 0) →
      ((∀ i : Fin 3, geo149 g y a ![0, 0, 0, u₄] i.castSucc = 0) ↔ ∀ α, pd (fun z => g z 3 3) α y = 0))
  ∧ ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt), IsOpen U → IsPreconnected U →
      (∀ y ∈ U, (g y).det ≠ 0 ∧ g y 3 3 ≠ 0 ∧ DifferentiableAt ℝ (fun z => g z 3 3) y
        ∧ (∀ α, pd (fun z => g z 3 α) 3 y = 0) ∧ ∀ i : Fin 3, chr23 g 3 3 i.castSucc y = 0) →
      ∀ y ∈ U, ∀ z ∈ U, g y 3 3 = g z 3 3

/-- (7), p. 149, "Da wir ferner Unabhängigkeit von der Zeitkoordinate x₄ für alle Größen voraussetzen, so können wir für
die gesuchte Lösung verlangen, daß für alle x_ν g₄₄ = 1 sei": for g₄₄ = c > 0, the substitution x₄′ = √c x₄ (leg 22's
covariant law with J = diag(1, 1, 1, √c)) gives g′₄₄ = 1, leaves the g_ij (i, j = 1, 2, 3) unchanged and divides g_i4
and g_4i by √c. -/
def Eq7 : Prop :=
  ∀ (G : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ), 0 < c → G 3 3 = c →
    cov2 (Matrix.diagonal ![1, 1, 1, Real.sqrt c]) G 3 3 = 1
    ∧ (∀ i j : Fin 3, cov2 (Matrix.diagonal ![1, 1, 1, Real.sqrt c]) G i.castSucc j.castSucc = G i.castSucc j.castSucc)
    ∧ ∀ i : Fin 3, cov2 (Matrix.diagonal ![1, 1, 1, Real.sqrt c]) G i.castSucc 3 = G i.castSucc 3 / Real.sqrt c
      ∧ cov2 (Matrix.diagonal ![1, 1, 1, Real.sqrt c]) G 3 i.castSucc = G 3 i.castSucc / Real.sqrt c

/-- (8), p. 149, "Wie stets bei statischen Problemen wird ferner g₁₄ = g₂₄ = g₃₄ = 0 zu setzen sein": the reversal of
time x₄′ = −x₄ (leg 22's covariant law with J = diag(1, 1, 1, −1)) leaves the array g fixed if and only if g_i4 = g_4i =
0 for i = 1, 2, 3. -/
def Eq8 : Prop :=
  ∀ G : Matrix (Fin 4) (Fin 4) ℝ,
    (∀ μ ν, cov2 (Matrix.diagonal ![1, 1, 1, -1]) G μ ν = G μ ν) ↔ ∀ i : Fin 3, G i.castSucc 3 = 0 ∧ G 3 i.castSucc = 0

/-- (9), (10), p. 149, "In diesem Raume betrachten wir die Hyperfläche R² = ξ₁² + ξ₂² + ξ₃² + ξ₄², wobei R eine
Konstante bedeutet", p. 150, "da sich vermöge (10) ξ₄ durch ξ₁, ξ₂, ξ₃ ausdrücken läßt" and "eines der beiden Punkte ξ₁
= ξ₂ = ξ₃ = 0": (i) for ε² = 1 and ρ² ≤ R², `chart10 ε R ξ` lies on (10) and has the coordinates ξ; (ii) every point of
(10) with ξ₄ ≠ 0 has ρ² < R² and is `chart10 ε R` of its projection for one ε with ε² = 1; (iii) on (10), ξ₄ = 0 if and
only if ρ² = R²; (iv) for R > 0 the points of (10) with ξ₁ = ξ₂ = ξ₃ = 0 are exactly (0, 0, 0, ±R), and these are two;
(v) the hypersurface (10) is compact. -/
def EqHyper149 : Prop :=
  (∀ (ε R : ℝ) (ξ : Fin 3 → ℝ), ε ^ 2 = 1 → rho2 ξ ≤ R ^ 2 →
      sumSq (chart10 ε R ξ) = R ^ 2 ∧ proj (chart10 ε R ξ) = ξ)
  ∧ (∀ (R : ℝ) (p : Fin 4 → ℝ), sumSq p = R ^ 2 → p 3 ≠ 0 →
      rho2 (proj p) < R ^ 2 ∧ ∃ ε : ℝ, ε ^ 2 = 1 ∧ p = chart10 ε R (proj p))
  ∧ (∀ (R : ℝ) (p : Fin 4 → ℝ), sumSq p = R ^ 2 → (p 3 = 0 ↔ rho2 (proj p) = R ^ 2))
  ∧ (∀ R : ℝ, 0 < R →
      {p : Fin 4 → ℝ | sumSq p = R ^ 2 ∧ proj p = 0} = {![0, 0, 0, R], ![0, 0, 0, -R]}
      ∧ (![0, 0, 0, R] : Fin 4 → ℝ) ≠ ![0, 0, 0, -R])
  ∧ ∀ R : ℝ, IsCompact {p : Fin 4 → ℝ | sumSq p = R ^ 2}

/-- (11), p. 150, "Eliminiert man ξ₄ aus (9), so erhält man für das Linienelement des sphärischen Raumes den Ausdruck
dσ² = γ_μν dξ_μ dξ_ν, γ_μν = δ_μν + ξ_μ ξ_ν/(R² − ρ²)" and "Die gewählten Koordinaten sind bequem, wenn es sich um die
Untersuchung der Umgebung eines der beiden Punkte ξ₁ = ξ₂ = ξ₃ = 0 handelt": (i) at a point p of (10) with ξ₄ ≠ 0, for
every dξ tangent to (10) (Σ p_i dξ_i = 0), (9) equals (11) at its projection; (ii) along every curve ξ(t) in ρ² < R²
differentiable at t, the curve `chart10 ε R ξ(t)` (ε² = 1) has a derivative w at t with the projection dξ/dt, and (9) of
w is (11); (iii) γ_μν = δ_μν at ξ = 0; (iv) for R ≠ 0, the first derivatives of γ_μν along every line through ξ = 0
vanish there; (v) dσ² = Σ dξ_i² + (Σ ξ_i dξ_i)²/(R² − ρ²); (vi) for ρ² < R², dσ² ≥ Σ dξ_i²; (vii) for ρ² < R²,
det γ = R²/(R² − ρ²); (viii) γ_μν(−ξ) = γ_μν(ξ). -/
def Eq11 : Prop :=
  (∀ (R : ℝ) (p dξ : Fin 4 → ℝ), sumSq p = R ^ 2 → p 3 ≠ 0 → ∑ i, p i * dξ i = 0 →
      sumSq dξ = dsig11 R (proj p) (proj dξ))
  ∧ (∀ (ε R : ℝ) (ξ : ℝ → Fin 3 → ℝ) (v : Fin 3 → ℝ) (t : ℝ), ε ^ 2 = 1 → rho2 (ξ t) < R ^ 2 → HasDerivAt ξ v t →
      ∃ w : Fin 4 → ℝ, HasDerivAt (fun τ => chart10 ε R (ξ τ)) w t ∧ proj w = v ∧ sumSq w = dsig11 R (ξ t) v)
  ∧ (∀ (R : ℝ) (i j : Fin 3), gam11 R 0 i j = if i = j then 1 else 0)
  ∧ (∀ (R : ℝ) (w : Fin 3 → ℝ) (i j : Fin 3), R ≠ 0 → HasDerivAt (fun t : ℝ => gam11 R (t • w) i j) 0 0)
  ∧ (∀ (R : ℝ) (ξ dξ : Fin 3 → ℝ), dsig11 R ξ dξ = rho2 dξ + (∑ i, ξ i * dξ i) ^ 2 / (R ^ 2 - rho2 ξ))
  ∧ (∀ (R : ℝ) (ξ dξ : Fin 3 → ℝ), rho2 ξ < R ^ 2 → rho2 dξ ≤ dsig11 R ξ dξ)
  ∧ (∀ (R : ℝ) (ξ : Fin 3 → ℝ), rho2 ξ < R ^ 2 → (Matrix.of (gam11 R ξ)).det = R ^ 2 / (R ^ 2 - rho2 ξ))
  ∧ ∀ (R : ℝ) (ξ : Fin 3 → ℝ) (i j : Fin 3), gam11 R (-ξ) i j = gam11 R ξ i j

/-- (12), p. 150, "Wir haben offenbar für die Potentiale g_μν, deren beide Indizes von 4 abweichen, zu setzen g_μν =
−(δ_μν + x_μ x_ν/(R² − (x₁² + x₂² + x₃²)))", with (7) and (8): (i) the entries of `gE`, its symmetry, and g_ij = −γ_ij
of (11) with ξ_i = x_i; (ii) on the ball x₁² + x₂² + x₃² < R², R > 0: g = −R²/(R² − (x₁² + x₂² + x₃²)), √−g = R/√(R² −
(x₁² + x₂² + x₃²)) and the g^{μν} in closed form; (iii) the array does not depend on x₄; (iv) at the origin it is the
array of p. 151, the values (4) of the Grundlage (leg 25's `flatMetric`), for R ≠ 0 (for R = 0 only by the convention
0/0 = 0, `gE_zero_radius_jump`). -/
def Eq12 : Prop :=
  (∀ (R : ℝ) (x : Pt),
      (∀ i j : Fin 3, gE R x i.castSucc j.castSucc
        = -((if i = j then 1 else 0) + x i.castSucc * x j.castSucc / (R ^ 2 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2))))
      ∧ gE R x 3 3 = 1
      ∧ (∀ i : Fin 3, gE R x i.castSucc 3 = 0 ∧ gE R x 3 i.castSucc = 0)
      ∧ (∀ μ ν, gE R x μ ν = gE R x ν μ)
      ∧ ∀ i j : Fin 3, gE R x i.castSucc j.castSucc = -gam11 R (proj x) i j)
  ∧ (∀ (R : ℝ) (x : Pt), 0 < R → x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < R ^ 2 →
      (gE R x).det = -(R ^ 2 / (R ^ 2 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)))
      ∧ sqrtg (gE R) x = R / Real.sqrt (R ^ 2 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2))
      ∧ ∀ μ ν, gup (gE R x) μ ν = (if μ = 3 ∧ ν = 3 then 1 else 0) - sd μ ν + pj x μ * pj x ν / R ^ 2)
  ∧ (∀ (R : ℝ) (x : Pt) (μ ν : Fin 4), x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < R ^ 2 → pd (fun z => gE R z μ ν) 3 x = 0)
  ∧ ∀ R : ℝ, gE R 0 = flatMetric 0

/-- p. 150, "welche Gleichung in Verbindung mit (7) und (8) das Verhalten von Maßstäben, Uhren und Lichtstrahlen in der
betrachteten vierdimensionalen Welt vollständig bestimmt": as identities of the total array, at every point (the
physical reading of (ii)–(iv) is on the ball, R > 0, where a rod has a positive square, `rod_pos`; outside it,
`exterior_rod`), (i) ds² of (5) for `gE` is −dσ² of (11) + dx₄²; (ii) a clock at rest, dx_i = 0, has ds² = dx₄²; (iii) a
rod at one time, dx₄ = 0, has −ds² = dσ²; (iv) ds² = 0 if and only if dσ² = dx₄² (a light ray); (v) on the ball, R > 0,
the world line of a point at rest is a solution of (46) with s = x₄ (the point can stay at rest). -/
def EqRods150 : Prop :=
  (∀ (R : ℝ) (x : Pt) (dx : Fin 4 → ℝ),
      ds5 (gE R) x dx = -dsig11 R (proj x) (proj dx) + dx 3 ^ 2
      ∧ (proj dx = 0 → ds5 (gE R) x dx = dx 3 ^ 2)
      ∧ (dx 3 = 0 → -ds5 (gE R) x dx = dsig11 R (proj x) (proj dx))
      ∧ (ds5 (gE R) x dx = 0 ↔ dsig11 R (proj x) (proj dx) = dx 3 ^ 2))
  ∧ ∀ (R : ℝ) (a : Fin 3 → ℝ) (s : ℝ), 0 < R → rho2 a < R ^ 2 → Motion46 (gE R) (restLine a) s

/-- p. 149, "daß auch die Krümmung des gesuchten Meßraumes eine konstante sein muß" and "einen sphärischen Raum vom
Krümmungsradius R": at every point of the ball x₁² + x₂² + x₃² < R², R > 0, for the field (7), (8), (12): (i) {μν, τ} =
x_τ h_μν/R² (with x₄ read 0), h_μν the array `hE`; (ii) B^ρ_{μστ} of (43) of the Grundlage is (δ^ρ_σ h_μτ − δ^ρ_τ
h_μσ)/R², with δ the array `sd`; (iii) B_μν of (44) is −(2/R²) h_μν; (iv) for u, v with fourth component 0, Σ h_ρλ
B^λ_{μστ} u_ρ v_μ u_σ v_τ = (h(u, u) h(v, v) − h(u, v)²)/R², that is, for a plane of nonzero area, sectional curvature
1/R² (`sect_quot`); (v) at the origin B_ii = −2/R² for i = 1, 2, 3 and B₄₄ = 0. -/
def EqCurv150 : Prop :=
  (∀ (R : ℝ) (x : Pt), 0 < R → x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < R ^ 2 →
      (∀ μ ν τ, chr23 (gE R) μ ν τ x = pj x τ * hE R x μ ν / R ^ 2)
      ∧ (∀ ρ μ σ τ, B43 (gE R) x ρ μ σ τ = (sd σ ρ * hE R x μ τ - sd τ ρ * hE R x μ σ) / R ^ 2)
      ∧ (∀ μ ν, B44 (gE R) x μ ν = -(2 / R ^ 2) * hE R x μ ν)
      ∧ ∀ u v : Fin 4 → ℝ, u 3 = 0 → v 3 = 0 →
        ∑ ρ, ∑ l, ∑ μ, ∑ σ, ∑ τ, hE R x ρ l * B43 (gE R) x l μ σ τ * u ρ * v μ * u σ * v τ
          = (hq R x u u * hq R x v v - hq R x u v ^ 2) / R ^ 2)
  ∧ ∀ R : ℝ, 0 < R →
      (∀ i : Fin 3, B44 (gE R) 0 i.castSucc i.castSucc = -(2 / R ^ 2)) ∧ B44 (gE R) 0 3 3 = 0

end Einstein1917.Kosmologie
