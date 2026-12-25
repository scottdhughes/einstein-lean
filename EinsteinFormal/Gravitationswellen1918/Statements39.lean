import EinsteinFormal.Gravitationswellen1918.Defs39

/-!
# Statements: *Über Gravitationswellen* (1918), introduction and § 1, pp. 154–156, leg 39

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1918, 154–167 (Gesamtsitzung of 14
February 1918, communicated 31 January). The introduction and § 1 "Lösung der Näherungsgleichungen des
Gravitationsfeldes durch retardierte Potentiale": every display of pp. 154–156 ((2) by its left side, `Eq2`, and its
first-order part, `Eq2a`; the exact equation is `eq2_exact`), (1), x₄ = it and (2) (p. 154), (2a), the scalar row, (3),
(4) and (5) (p. 155), (6) and (7) (p. 156), as printed, with the sentences between them quoted, in whole or in part, in
the docstrings or below among what is not formalized. § 2 opens on p. 156 (leg 40).

Readings, stated once:
* Indices as in the 1915 and 1916 legs: Lean's 0, 1, 2, 3 are Einstein's 1, 2, 3, 4.
* "wählen wir … die Zeitvariable x₄ rein imaginär, indem wir x₄ = it setzen": Lean's x₄ is a real coordinate, and (1)'s
  −δ_μν is the matrix −1. Every row of § 1 is an equation, or with (5) a condition, between derivatives of the g_μν or
  γ_μν in the four variables x₁, …, x₄; the Props state the identities that connect them, over ℝ. The substitution x₄ =
  it is what makes Σ_α ∂²/∂x_α² the wave operator ∂²/∂x² + ∂²/∂y² + ∂²/∂z² − ∂²/∂t²; that interpretation is not
  formalized (below).
* "Die γ_μν sind gegen 1 kleine Größen": (1) along the family `gamFam γ ε`, g_μν = −δ_μν + ε γ_μν, for an arbitrary
  field γ. "Bezeichnet man als kleine Größen nter Ordnung solche, welche in den γ_μν vom nten Grade sind": a quantity
  of order n is one of order εⁿ, and "die Glieder der niedrigsten Ordnung" of an expression that vanishes at ε = 0 are
  its derivative at ε = 0 (`HasDerivAt … 0`), the reading of legs 7, 8, 37 and 38. The energy tensor T_μν is of the
  first order: along the family it is ε T_μν for a fixed T.
* "Lorentz-Transformationen": with x₄ real, the linear substitutions x = Λx′ that keep (1)'s −δ_μν, ΛᵀΛ = 1, the
  rotations of the four real variables; the Lorentz transformations, complex Λ with ΛᵀΛ = 1 under x₄ = it, satisfy the
  same algebra over ℂ (`eq1_complex`), and in a real time coordinate the law is `eq1_real_ii`, `eq1_real_iii`.
* Regularity, carried inline where a clause needs it: each γ_μν C² at the point where the first-order part of (2)
  is taken (the derivative in ε of ∂{}/∂x is taken there), and where mixed second derivatives are exchanged; C³ for
  the coordinate functions ξ where third derivatives are exchanged. Sufficient, not shown necessary.
* "Führe ich ein neues Koordinatensystem ein, so hängen die g_μν des neuen Systems von den 4 willkürlichen Funktionen
  ab": the substitution x = x′ + ε ξ(x′) (`shiftMap`), with the g_μν of the new system by the transformation law
  (`Einstein1915.Nov11.gpull`); the four functions are ξ₁, …, ξ₄.
* (7): the integral is not formalized in this leg. `Eq7` states (6) for a field
  without x₄-dependence, where the integral is that of a static source, with the classical closed form `ballPot` of
  −C ∫ϱ dτ/r for a homogeneous sphere (leg 37) standing for it: the closed form is an input here. Leg 38b
  (`Grundlage1916`) derives it from the integral (`EqBallPotIntegral`) and states the retarded integral for a homogeneous
  sphere whose density depends on the time (`EqRetardedBallPot`); other sources are not treated.

Not formalized here: "Die wichtige Frage, wie die Ausbreitung der Gravitationsfelder erfolgt, ist schon vor anderthalb
Jahren in einer Akademiearbeit von mir behandelt worden. Da aber meine damalige Darstellung des Gegenstandes nicht
genügend durchsichtig und außerdem durch einen bedauerlichen Rechenfehler verunstaltet ist" (the 1916 paper's original
printing is not in the library; § 2's footnote on p. 157 names the error, leg 40); "x₄ = it", "t die »Lichtzeit«" and
"Aus (6) erkennt man, daß sich die Gravitationsfelder mit Lichtgeschwindigkeit ausbreiten" (the interpretation through
imaginary time; the Lean's x₄ is real); "Die γ_μν lassen sich bei gegebenen T_μν aus letzteren nach Art der retardierten
Potentiale berechnen. Sind x, y, z, t die reellen Koordinaten x₁, x₂, x₃, x₄/i des Aufpunktes … so hat man (7)" with t −
r (the retarded integral; its static case is `Eq7`); "Es erscheint zunächst sonderbar, daß man den 10 Gleichungen (4)
für die 10 Funktionen γ′_μν willkürlich noch 4 weitere soll an die Seite stellen können, ohne daß eine Überbestimmung
einträte" (prose; `Eq5` states the first-order identities behind its justification, and not every four relations can be
imposed, `four_relations_not_free`); "Die Gleichungen (2) sind bezüglich beliebiger Substitutionen kovariant" in full
(the exact covariance of G_μν is not formalized; `Eq2` (ii) identifies the left side of (2) with G_μν, and `Eq5` (ii)
states that the left side of (2a) is unchanged under the first-order effect of x = x′ + ε ξ(x′) on the γ_μν; the
source's first-order part is unchanged too, `src_shift`, so (2a) is the same equation before and after, `eq2a_gauge`);
"Diese 4 Funktionen können nun so gewählt werden, daß die g_μν des neuen Systems vier willkürlich vorgeschriebenen
Beziehungen genügen" in general (the existence of ξ, for each ξ_μ a Poisson equation in four variables, the wave
equation under x₄ = it; `Eq5` (iv) states that such a ξ gives (5), and (v) exhibits one); footnote 2, "Von der
Einführung des »λ-Gliedes« … ist dabei Abstand genommen" (the cosmological term of 1917, the c g_μν of leg 30, is absent
from (2) as printed).
-/

namespace Einstein1918.Gravitationswellen

open Matrix Finset Filter Topology
open Einstein1915.Nov4 (Pt pd pd2 chr R13a S13b ricci)
open Einstein1915.Nov18 (rr)
open Einstein1916.Grundlage (delta lap3 ballPot)

/-- p. 154, (1), "Um für alle Indizes g_μν = −δ_μν + γ_μν setzen zu können … In (1) ist δ_μν = 1 bzw. δ_μν = 0, je
nachdem μ = ν oder μ ≠ ν ist. Die γ_μν … bilden einen Tensor vom zweiten Range gegenüber Lorentz-Transformationen":
(i) along `gamFam γ`, g_μν = −δ_μν + ε γ_μν at every point; (ii) a linear substitution x = Λx′ carries the field
−δ_μν into itself exactly when ΛᵀΛ = 1; (iii) for such Λ it carries −δ_μν + ε γ_μν into −δ_μν + ε γ̄_μν with
γ̄(x′) = Λᵀ γ(Λx′) Λ, the law of a tensor of rank two. -/
def Eq1 : Prop :=
  (∀ (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ) (z : Pt) (μ ν : Fin 4),
    gamFam γ ε z μ ν = -delta μ ν + ε * γ z μ ν)
  ∧ (∀ (Λ : Matrix (Fin 4) (Fin 4) ℝ) (y : Pt),
      Einstein1915.Nov11.gpull (fun _ => -1) (linMap Λ) y = -1 ↔ Λᵀ * Λ = 1)
  ∧ ∀ (Λ : Matrix (Fin 4) (Fin 4) ℝ), Λᵀ * Λ = 1 →
      ∀ (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ) (y : Pt),
        Einstein1915.Nov11.gpull (gamFam γ ε) (linMap Λ) y = gamFam (fun z => Λᵀ * γ (Λ *ᵥ z) * Λ) ε y

/-- p. 154, (2), "Wir gehen aus von den für ein beliebiges Koordinatensystem gültigen Feldgleichungen": (i) wherever
the g_μν are symmetric near the point, the left side of (2) is R_μν + S_μν of (13a) and (13b) of 4 November;
(ii) under the hypotheses of that paper's (12)–(13) (an open set where the g_μν are C², symmetric and of nonzero
determinant), it is G_μν of (12), the contraction of the Riemann–Christoffel tensor. -/
def Eq2 : Prop :=
  (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt), (∀ᶠ z in 𝓝 x, ∀ a b, g z a b = g z b a) →
    ∀ μ ν : Fin 4, lhs2 g μ ν x = R13a g μ ν x + S13b g μ ν x)
  ∧ ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
      (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
      (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
      (∀ y ∈ U, (g y).det ≠ 0) →
      ∀ x ∈ U, ∀ μ ν : Fin 4, lhs2 g μ ν x = ricci g μ ν x

/-- pp. 154–155, (2a), "so erhält man, indem man sich bei der Berechnung beider Seiten der Gleichung (2) auf die
Glieder der niedrigsten Ordnung beschränkt, das System von Näherungsgleichungen": for γ with each γ_μν C² at the
point, along `gamFam γ` with the energy tensor ε T: (i) both sides of (2) are 0 at ε = 0; (ii) the first-order part
of the left side is −½ times the left side of (2a); (iii) that of the right side is −½ times the right side of (2a);
(iv) so (2) holds in first order (its two sides have the same first-order part) exactly when (2a) holds. -/
def Eq2a : Prop :=
  ∀ (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt), (∀ a b, ContDiffAt ℝ 2 (fun z => γ z a b) y) →
    ∀ (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (μ ν : Fin 4),
      (lhs2 (gamFam γ 0) μ ν y = 0 ∧ rhs2 (gamFam γ 0) κ (fun a b z => 0 * T a b z) μ ν y = 0)
      ∧ HasDerivAt (fun ε => lhs2 (gamFam γ ε) μ ν y) (-(1 / 2) * lhs2a γ μ ν y) 0
      ∧ HasDerivAt (fun ε => rhs2 (gamFam γ ε) κ (fun a b z => ε * T a b z) μ ν y) (-(1 / 2) * rhs2a κ T μ ν y) 0
      ∧ ((∃ D, HasDerivAt (fun ε => lhs2 (gamFam γ ε) μ ν y) D 0
            ∧ HasDerivAt (fun ε => rhs2 (gamFam γ ε) κ (fun a b z => ε * T a b z) μ ν y) D 0)
          ↔ lhs2a γ μ ν y = rhs2a κ T μ ν y)

/-- p. 155, the scalar row, "Durch Multiplikation dieser Gleichung mit −½ δ_μν und Summation über μ und ν erhält man
nun zunächst (bei geänderter Bezeichnung der Indizes) die skalare Gleichung": for every γ and T, exactly,
(i) Σ_μν (−½ δ_μν) times the left side of (2a) is the left side of the scalar row, (ii) the same for the right sides,
(iii) so (2a) for all μ, ν gives the scalar row. -/
def EqScalar155 : Prop :=
  (∀ (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt), ∑ μ, ∑ ν, -(1 / 2) * delta μ ν * lhs2a γ μ ν y = scalL γ y)
  ∧ (∀ (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (y : Pt), ∑ μ, ∑ ν, -(1 / 2) * delta μ ν * rhs2a κ T μ ν y = scalR κ T y)
  ∧ ∀ (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (y : Pt),
      (∀ μ ν, lhs2a γ μ ν y = rhs2a κ T μ ν y) → scalL γ y = scalR κ T y

/-- p. 155, (3), "wenn man statt γ_μν die Funktionen γ′_μν = γ_μν − ½ δ_μν Σ_α γ_αα einführt": for every γ, at every
point, Σ_α γ′_αα = −Σ_α γ_αα, and (3) applied to γ′ gives γ back, γ_μν = γ′_μν − ½ δ_μν Σ_α γ′_αα (the inverse that
§ 2 prints as (3a), p. 157): the γ′_μν determine the γ_μν. -/
def Eq3 : Prop :=
  ∀ (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (z : Pt),
    ∑ α, prime3 γ z α α = -∑ α, γ z α α ∧ prime3 (prime3 γ) z = γ z

/-- p. 155, (4), "Addiert man die mit δ_μν multiplizierte Gleichung zu Gleichung (2a), so hebt sich zunächst das
zweite Glied der rechten Seite der letzteren Gleichung weg. Die linke Seite läßt sich übersichtlich schreiben, wenn
man statt γ_μν die Funktionen (3) einführt. Die Gleichung nimmt dann die Form an": for γ with each γ_μν C² at the
point, (i) the left side of (2a) plus δ_μν times the left side of the scalar row is the left side of (4) for γ′ of
(3); (ii) the right side of (2a) plus δ_μν times κ Σ_α T_αα is 2κ T_μν; (iii) (2a) for all μ, ν holds exactly when (4)
for γ′ holds for all μ, ν. -/
def Eq4 : Prop :=
  ∀ (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt), (∀ a b, ContDiffAt ℝ 2 (fun z => γ z a b) y) →
    (∀ μ ν : Fin 4, lhs2a γ μ ν y + delta μ ν * scalL γ y = lhs4 (prime3 γ) μ ν y)
    ∧ (∀ (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (μ ν : Fin 4),
        rhs2a κ T μ ν y + delta μ ν * scalR κ T y = 2 * κ * T μ ν y)
    ∧ ∀ (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ),
        (∀ μ ν, lhs2a γ μ ν y = rhs2a κ T μ ν y) ↔ (∀ μ ν, lhs4 (prime3 γ) μ ν y = 2 * κ * T μ ν y)

/-- pp. 155–156, (5), "daß man von den γ′_μν verlangt, daß sie außer den Gleichungen (4) den Relationen (5) genügen
sollen. … Die Gleichungen (2) sind bezüglich beliebiger Substitutionen kovariant … Führe ich ein neues
Koordinatensystem ein, so hängen die g_μν des neuen Systems von den 4 willkürlichen Funktionen ab, welche die
Transformation der Koordinaten definieren. Diese 4 Funktionen können nun so gewählt werden, daß die g_μν des neuen
Systems vier willkürlich vorgeschriebenen Beziehungen genügen. Diese denken wir so gewählt, daß sie im Falle der uns
interessierenden Näherung in die Gleichungen (5) übergehen": (i) for γ continuous and ξ differentiable at the point,
the g_μν of the new system under x = x′ + ε ξ(x′), from −δ_μν + ε γ_μν, are −δ_μν at ε = 0 and have the first-order
part γ_μν − ∂ξ_μ/∂x_ν − ∂ξ_ν/∂x_μ (`gshift`); (ii) for γ C² and ξ C³ at the point, the left side of (2a) is the same for
`gshift γ ξ` as for γ; (iii) for γ C¹ and ξ C² at the point, the left side of (5) for γ′ of `gshift γ ξ` is that for
γ′ of γ minus Σ_α ∂²ξ_μ/∂x_α²; (iv) so a ξ with Σ_α ∂²ξ_μ/∂x_α² equal to the left side of (5) for γ′ of γ gives (5)
in the new system; (v) the control: for γ = `hCtl` (γ_11 = x₁, γ_23 = γ_32 = x₁²) the left side of (5) is ½ for
μ = 1 at every point, ξ = `xiX` gives (5) everywhere, and the new field is not without curvature in first order (the
left side of (2a) at μ = 2, ν = 3 is 2). -/
def Eq5 : Prop :=
  (∀ (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ξ : Pt → Pt) (y : Pt),
    (∀ a b, ContinuousAt (fun z => γ z a b) y) → (∀ a, DifferentiableAt ℝ (fun z => ξ z a) y) →
    Einstein1915.Nov11.gpull (gamFam γ 0) (shiftMap ξ 0) y = -1
    ∧ ∀ a b : Fin 4,
        HasDerivAt (fun ε => Einstein1915.Nov11.gpull (gamFam γ ε) (shiftMap ξ ε) y a b) (gshift γ ξ y a b) 0)
  ∧ (∀ (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ξ : Pt → Pt) (y : Pt),
      (∀ a b, ContDiffAt ℝ 2 (fun z => γ z a b) y) → (∀ a, ContDiffAt ℝ 3 (fun z => ξ z a) y) →
      ∀ μ ν : Fin 4, lhs2a (gshift γ ξ) μ ν y = lhs2a γ μ ν y)
  ∧ (∀ (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ξ : Pt → Pt) (y : Pt),
      (∀ a b, ContDiffAt ℝ 1 (fun z => γ z a b) y) → (∀ a, ContDiffAt ℝ 2 (fun z => ξ z a) y) →
      ∀ μ : Fin 4, div5 (prime3 (gshift γ ξ)) μ y = div5 (prime3 γ) μ y - ∑ α, pd2 (fun z => ξ z μ) α α y)
  ∧ (∀ (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ξ : Pt → Pt) (y : Pt),
      (∀ a b, ContDiffAt ℝ 1 (fun z => γ z a b) y) → (∀ a, ContDiffAt ℝ 2 (fun z => ξ z a) y) →
      (∀ μ, ∑ α, pd2 (fun z => ξ z μ) α α y = div5 (prime3 γ) μ y) →
      ∀ μ : Fin 4, div5 (prime3 (gshift γ ξ)) μ y = 0)
  ∧ (∀ y : Pt, div5 (prime3 hCtl) 0 y = 1 / 2)
  ∧ (∀ (y : Pt) (μ : Fin 4), div5 (prime3 (gshift hCtl xiX)) μ y = 0)
  ∧ ∀ y : Pt, lhs2a (gshift hCtl xiX) 1 2 y = 2

/-- p. 156, (6), "Die letzteren Gleichungen bedeuten also eine von uns gewählte Vorschrift, nach welcher das
Koordinatensystem zu wählen ist. Vermöge (5) erhält man an Stelle von (4) die einfachen Gleichungen": for γ′ with each
component C² at the point and satisfying (5) near it, (i) the left side of (4) is the left side of (6); (ii) so (4)
holds for all μ, ν exactly when (6) does; (iii) the control: for γ′ = `hSq` (γ′_11 = x₁², which violates (5) near every
point) the two left sides differ at μ = ν = 1 (0 and 2). -/
def Eq6 : Prop :=
  (∀ (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt), (∀ a b, ContDiffAt ℝ 2 (fun z => γ' z a b) y) →
    (∀ᶠ z in 𝓝 y, ∀ μ, div5 γ' μ z = 0) →
    (∀ μ ν : Fin 4, lhs4 γ' μ ν y = box6 γ' μ ν y)
    ∧ ∀ (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ),
        (∀ μ ν, lhs4 γ' μ ν y = 2 * κ * T μ ν y) ↔ (∀ μ ν, box6 γ' μ ν y = 2 * κ * T μ ν y))
  ∧ ∀ y : Pt, lhs4 hSq 0 0 y = 0 ∧ box6 hSq 0 0 y = 2

/-- p. 156, (7), "γ′_μν = −κ/2π ∫ T_μν(x₀, y₀, z₀, t − r)/r dV₀", its static case: (i) for a component γ′_μν whose ∂/∂x₄
is 0 at every point (Lean's `pd`) the left side of (6) is Δγ′_μν; (ii) a component equal everywhere to the closed form
`ballPot C ρ₀ R` of −C ∫ρ₀ dV₀/r for a homogeneous sphere (ρ₀ ≠ 0) satisfies (6) with T_μν = ρ₀ inside the sphere
exactly when C = κ/2π, the factor of (7); (iii) outside the sphere its left side of (6) is 0. -/
def Eq7 : Prop :=
  (∀ (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) (y : Pt),
    (∀ z, pd (fun w => γ' w μ ν) 3 z = 0) → box6 γ' μ ν y = lap3 (fun z => γ' z μ ν) y)
  ∧ (∀ (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) (C ρ₀ R κ : ℝ) (x : Pt),
      (∀ z, γ' z μ ν = ballPot C ρ₀ R z) → ρ₀ ≠ 0 → rr x < R →
      (box6 γ' μ ν x = 2 * κ * ρ₀ ↔ C = κ / (2 * Real.pi)))
  ∧ ∀ (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) (C ρ₀ R : ℝ) (x : Pt),
      (∀ z, γ' z μ ν = ballPot C ρ₀ R z) → 0 ≤ R → R < rr x → box6 γ' μ ν x = 0

end Einstein1918.Gravitationswellen
