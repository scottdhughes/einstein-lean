import EinsteinFormal.Gravitationswellen1918.Defs40

/-!
# Statements: *Über Gravitationswellen* (1918), § 2, pp. 156–159, leg 40

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1918, 154–167 (Gesamtsitzung of 14
February 1918, communicated 31 January). § 2 "Die Energiekomponenten des Gravitationsfeldes": every display of pp.
156–159 up to the heading of § 3, the two rows of p. 156, the eight rows of p. 157 ((8), (3a)), the six rows of p. 158
((9), (10), (11), (11a), the light rows) and four rows of p. 159 ((12), (13), the field of 1916, the formula), as
printed, with the sentences between them quoted, in whole or in part, in the docstrings or below among what is not
formalized. (14) on p. 159 opens § 3 (leg 41).

Readings, stated once (those of leg 39 hold unchanged):
* x₄ is a real coordinate and (1)'s −δ_μν the matrix −1, as in leg 39. "x₄ = it" is used, as algebra over ℂ with
  dx₄ = i dt and no calculus, in `Eq10` (ii)–(iii) and `Eq12` (i) only, where the print states values of T_μν and of
  ds² that hold in that form.
* Orders: along `gamFam γ ε` a quantity of order n is of order εⁿ (leg 39). "Größen erster Ordnung genau" is the
  derivative at ε = 0 (`HasDerivAt … 0`), as in leg 39; "bis zu der zweiten Größenordnung genau" for a quantity f(α)
  that vanishes at α = 0 is f(α)/α² → 0 as α → 0 (α ≠ 0): its terms of order one and two vanish.
* The field of (8) and (9): γ′ is the field the solution (7) gives, γ is (3a) of it (`prime3 γ'`; `Eq3` of leg 39 shows
  (3) and (3a) inverse to each other), T_ϱσ is given by (6). (5) is not used in § 2's transformation (`Eq8`).
* The density 𝔗_ϱσ of the general theory is √g T_ϱσ with g = |g_μν| (= 1 for (1)'s −δ_μν); 𝔱_μ^σ has the
  index places of 1916's t_μ^σ (`divT` of leg 34: the first index of the array is the upper one).
* Regularity, inline: γ′ C² at the point where (8) is transformed (products of first derivatives are differentiated,
  second derivatives exchanged); γ differentiable at the point for the replacements of p. 157.
* (7) and (11): the integral is not formalized in this leg (leg 39's `Eq7`; leg 38b for a homogeneous sphere); the homogeneous sphere's closed form `ballPot` stands
  for it (static, T₄₄ = −ρ₀), and (11) is its value outside the sphere, γ′_44 = ϰM/2πr for every R > 0 and ρ₀ ≠ 0.

Not formalized here: the history of p. 156, "Ich habe früher die Energiekomponenten des Gravitationsfeldes für den Fall
explizite angegeben, daß die Koordinatenwahl gemäß der Bedingung g = |g_μν| = 1 erfolgt", and its footnote (`EqDet156`
quotes the sentence for its rows); "Die physikalische Bedeutung der t_μσ macht man sich am leichtesten durch folgende
Überlegung klar. Die t_μσ sind für das Gravitationsfeld, was die T_μσ für die Materie sind" and "Analog ist die Deutung
der auf das Gravitationsfeld sich beziehenden t_μσ" (interpretation; `Eq10` states the values for matter); "die zuerst
von De Sitter angegebenen Werte", "worauf mich Hr. G. Nordström schon vor längerer Zeit brieflich aufmerksam machte" and
footnote 1 of p. 159 (history); "Die Werte für die t_μσ hängen durchaus von der Koordinatenwahl ab" in general (`Eq159`
(iv) shows one formula giving (13) in one system of coordinates and zero in second order in another); "Man könnte
vermuten, daß es durch passende Wahl des Bezugsystems vielleicht stets erzielbar sei, die Energiekomponenten des
Gravitationsfeldes alle zum Verschwinden zu bringen, was höchst bemerkenswert wäre. Es läßt sich aber leicht zeigen, daß
dies im allgemeinen nicht zutrifft" (a statement over all systems of coordinates; no argument is printed); "Dieser
Fehler macht auch eine Neubearbeitung von § 2 und § 3 jener Arbeit nötig" (`EqFn157` states the error's effect on (8)
and (9); the paper of 1916 that the footnote of p. 157 corrects, *Näherungsweise Integration der Feldgleichungen der
Gravitation*, is formalized in legs 45–47, and its (11) is `t9err`); "Unsere Feldgleichungen (6) sind nur in der ersten
Größenordnung richtig, während die Energiegleichungen — wie leicht zu schließen ist — klein von der zweiten
Größenordnung sind" (the first part is leg 39's `Eq2a`; `EqEnergy157` (ii) gives the first-order factors of the second,
and `energy_rhs_order2` its order).
-/

namespace Einstein1918.Gravitationswellen

open Matrix Finset Filter Topology
open Einstein1915.Nov4 (Pt pd pd2 chr)
open Einstein1915.Nov18 (rr g4b)
open Einstein1916.Grundlage (delta ballPot ballMass gup chr23 rhs50 divT)

/-- p. 156, "Ich habe früher die Energiekomponenten des Gravitationsfeldes für den Fall explizite angegeben, daß die
Koordinatenwahl gemäß der Bedingung g = |g_μν| = 1 erfolgt, welche Bedingung im Falle der hier behandelten Näherung
γ = Σ_α γ_αα = 0 lauten würde. Dieselbe ist aber bei unserer jetzigen Koordinatenwahl im allgemeinen nicht erfüllt":
(i) along `gamFam γ`, g = |g_μν| is 1 at ε = 0 and has the first-order part −Σ_α γ_αα, so g = 1 holds in first order
exactly when γ = 0; (ii) for A ≠ 0, the field γ′ = `pm A` (γ′_44 = A/r) satisfies (5) and (6) with T = 0 wherever
r ≠ 0, and its γ of (3a) has Σ_α γ_αα = −A/r ≠ 0 there. -/
def EqDet156 : Prop :=
  (∀ (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (z : Pt),
    (gamFam γ 0 z).det = 1 ∧ HasDerivAt (fun ε => (gamFam γ ε z).det) (-∑ α, γ z α α) 0)
  ∧ ∀ (A : ℝ) (y : Pt), A ≠ 0 → rr y ≠ 0 →
      (∀ μ, div5 (pm A) μ y = 0) ∧ (∀ μ ν, box6 (pm A) μ ν y = 0)
      ∧ ∑ α, prime3 (pm A) y α α = -(A / rr y) ∧ ∑ α, prime3 (pm A) y α α ≠ 0

/-- pp. 156–157, "Die Energiekomponenten 𝔗_μ^σ (der Materie) und 𝔱_μ^σ (des Gravitationsfeldes erfüllen gemäß der
allgemeinen Theorie die Relationen" (the two unnumbered rows; with √−g = 1 they are (57) and (56) of 1916, legs 33–34,
`Eq57` and `Eq56`, derived there from the field equations) "Aus diesen folgt" (the third row), and "Auf der rechten
Seite dieser Gleichung sind im Falle der von uns betrachteten Näherung beide Faktoren kleine Größen von der ersten
Ordnung. … Man darf also ∂g^ϱσ/∂x_μ durch −∂γ_ϱσ/∂x_μ und 𝔗_ϱσ durch T_ϱσ ersetzen. Statt 𝔱_μ^σ führen wir ferner die zu
den T_ϱσ bezüglich des Charakters der Indizes analogen Größen t_ϱσ ein, welche sich dem Werte nach bei dem hier
erstrebten Grade der Annäherung von den 𝔱_ϱ^σ nur durch das Vorzeichen unterscheiden": (i) for any arrays 𝔗_μ^σ, 𝔱_μ^σ
differentiable at y, 𝔗_ϱσ and any field g, the first two rows give the third; (ii) along `gamFam γ` with γ
differentiable at y, ∂g^ϱσ/∂x_μ is 0 at ε = 0 with the first-order part −∂γ_ϱσ/∂x_μ, and √g · εT_ϱσ has the first-order
part T_ϱσ; (iii) for a second-order array ε² t, the contraction Σ_λ ε² t_ϱλ g_λσ with g_λσ = −δ_λσ + εγ_λσ (t read with
its second index upper) is −ε² t plus a term of the third order, exactly; with the first index upper, as declared, the
same holds by `lower_first`, and for symmetric arrays, t of (9) among them, the two contractions agree (`lower_symm`,
`t9_symm`). -/
def EqEnergy157 : Prop :=
  (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (TM tM TL : Fin 4 → Fin 4 → Pt → ℝ) (y : Pt) (μ : Fin 4),
    (∀ σ, DifferentiableAt ℝ (TM σ μ) y ∧ DifferentiableAt ℝ (tM σ μ) y) →
    divT TM μ y + 1 / 2 * ∑ ϱ, ∑ σ, pd (fun z => (g z)⁻¹ ϱ σ) μ y * TL ϱ σ y = 0 →
    ∑ σ, pd (fun z => TM σ μ z + tM σ μ z) σ y = 0 →
    divT tM μ y = 1 / 2 * ∑ ϱ, ∑ σ, pd (fun z => (g z)⁻¹ ϱ σ) μ y * TL ϱ σ y)
  ∧ (∀ (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt), (∀ a b, DifferentiableAt ℝ (fun z => γ z a b) y) →
      ∀ ϱ σ μ : Fin 4,
        pd (fun z => (gamFam γ 0 z)⁻¹ ϱ σ) μ y = 0
        ∧ HasDerivAt (fun ε => pd (fun z => (gamFam γ ε z)⁻¹ ϱ σ) μ y) (-pd (fun z => γ z ϱ σ) μ y) 0)
  ∧ (∀ (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (y : Pt) (ϱ σ : Fin 4),
      HasDerivAt (fun ε => Real.sqrt ((gamFam γ ε y).det) * (ε * T ϱ σ y)) (T ϱ σ y) 0)
  ∧ ∀ (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (t : Fin 4 → Fin 4 → ℝ) (ε : ℝ) (y : Pt) (ϱ σ : Fin 4),
      ∑ l, ε ^ 2 * t ϱ l * gamFam γ ε y l σ = -(ε ^ 2 * t ϱ σ) + ε ^ 3 * ∑ l, t ϱ l * γ y l σ

/-- pp. 157–158, (8), (3a) and the last row of p. 157, "Wir haben dann die t_μσ gemäß der Gleichung (8) zu bestimmen.
Die rechte Seite formen wir um, indem wir beachten, daß wegen (3) (3a) zu setzen ist, und indem wir T_ϱσ vermöge (6)
durch die γ′_ϱσ ausdrücken. Es ergibt sich nach einfacher Umformung", and (9), "Hieraus folgt, daß wir dem
Energiesatz gerecht werden, indem wir setzen": (i) for γ′ with each component C² at y, κ ≠ 0 and T with (6) at y, the
right side of (8) for γ of (3a) is Σ_σ ∂/∂x_σ of the bracket of p. 157 (with Σ_λ in its last term), for every μ;
(5) is not needed; (ii) that bracket is t_μσ of (9) at every point, so t of (9) satisfies (8) wherever (6) holds;
(iii) the bracket as printed, its last term at a single λ, does not: for the field `hW157` (γ′_11 = x₁² + x₂²), which
satisfies (6) with `TW157` everywhere, at the point (1, 1, 0, 0) there is for each λ a μ for which (8) fails. -/
def Eq8 : Prop :=
  (∀ (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt), (∀ a b, ContDiffAt ℝ 2 (fun z => γ' z a b) y) →
    ∀ (κ : ℝ), κ ≠ 0 → ∀ (T : Fin 4 → Fin 4 → Pt → ℝ), (∀ ϱ σ, box6 γ' ϱ σ y = 2 * κ * T ϱ σ y) →
      ∀ μ : Fin 4, rhs8 (prime3 γ') T μ y = ∑ σ, pd (brk157 γ' κ μ σ) σ y)
  ∧ (∀ (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (κ : ℝ) (μ σ : Fin 4) (y : Pt), brk157 γ' κ μ σ y = t9 γ' κ μ σ y)
  ∧ ∀ κ : ℝ, κ ≠ 0 →
      (∀ (ϱ σ : Fin 4) (y : Pt), box6 hW157 ϱ σ y = 2 * κ * TW157 κ ϱ σ y)
      ∧ ∀ l : Fin 4, ∃ μ : Fin 4,
          rhs8 (prime3 hW157) (TW157 κ) μ ![1, 1, 0, 0] ≠ ∑ σ, pd (brk157lit hW157 κ l μ σ) σ ![1, 1, 0, 0]

/-- p. 157, footnote 1, "Der eingangs erwähnte Fehler in meiner früheren Abhandlung besteht darin, daß ich auf der
rechten Seite von (8) ∂γ′_ϱσ/∂x_μ statt ∂γ_ϱσ/∂x_μ eingesetzt hatte": (i) for γ′ differentiable at y and any T, the
right side of (8) with ∂γ′ in place of ∂γ (γ of (3a)) differs from it by ¼ ∂γ′/∂x_μ Σ_ϱ T_ϱϱ; (ii) the difference is not
zero in general: for κ ≠ 0, γ′ = `h44Sq` (γ′_44 = x₁²) satisfies (5) everywhere and (6) with T_44 = 1/κ everywhere, and
the difference at μ = 1 is x₁/2ϰ; (iii) for γ′ C² at y, κ ≠ 0 and T with (6) at y, the right side with ∂γ′ is the
divergence of `t9err`, (9)/4ϰ without its two terms in γ′: what the step of p. 157 gives with the error. -/
def EqFn157 : Prop :=
  (∀ (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt), (∀ a b, DifferentiableAt ℝ (fun z => γ' z a b) y) →
    ∀ (T : Fin 4 → Fin 4 → Pt → ℝ) (μ : Fin 4),
      rhs8 γ' T μ y - rhs8 (prime3 γ') T μ y = 1 / 4 * pd (trp γ') μ y * ∑ ϱ, T ϱ ϱ y)
  ∧ (∀ κ : ℝ, κ ≠ 0 →
      (∀ (μ : Fin 4) (y : Pt), div5 h44Sq μ y = 0)
      ∧ (∀ (μ ν : Fin 4) (y : Pt), box6 h44Sq μ ν y = 2 * κ * T44c κ μ ν y)
      ∧ ∀ y : Pt, rhs8 h44Sq (T44c κ) 0 y - rhs8 (prime3 h44Sq) (T44c κ) 0 y = y 0 / (2 * κ))
  ∧ ∀ (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt), (∀ a b, ContDiffAt ℝ 2 (fun z => γ' z a b) y) →
      ∀ (κ : ℝ), κ ≠ 0 → ∀ (T : Fin 4 → Fin 4 → Pt → ℝ), (∀ ϱ σ, box6 γ' ϱ σ y = 2 * κ * T ϱ σ y) →
        ∀ μ : Fin 4, rhs8 γ' T μ y = ∑ σ, pd (t9err γ' κ μ σ) σ y

/-- p. 158, (10), "Für inkohärente ponderable Materie ist aber bei Beschränkung auf Größen erster Ordnung:
T_μσ = T^μσ = ϱ dx_μ/ds dx_σ/ds (ds² = −Σ_ν dx_ν²). ϱ ist dabei der Dichteskalar der Materie. Die T_11, T_12 · · · T_33
entsprechen also Druckkomponenten; T_14, T_24, T_34 bzw. T_41, T_42, T_43 ist der mit √−1 multiplizierte Vektor der
Impulsdichte oder Dichte des Energiestromes, T_44 die negativ genommene Energiedichte": (i) along `gamFam γ` with
the energy tensor εT, T^μσ = g^μα g^σβ T_αβ has the first-order part T_μσ; (ii) over ℂ with x₄ = it, for |v| < 1,
u = dx/ds = `uC v` has −Σ_ν u_ν² = 1, ϱ u₄u₄ = −ϱ/(1 − |v|²) and ϱ u_k u₄ = i ϱ v_k/(1 − |v|²) (k = 1, 2, 3);
(iii) at rest ϱ u_μ u_σ is −ϱ for μ = σ = 4 and 0 otherwise, the T_μν of `T10rest` inside the sphere. -/
def Eq10 : Prop :=
  (∀ (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (y : Pt) (μ σ : Fin 4),
    HasDerivAt (fun ε => ∑ a, ∑ b, (gamFam γ ε y)⁻¹ μ a * (gamFam γ ε y)⁻¹ σ b * (ε * T a b y)) (T μ σ y) 0)
  ∧ (∀ v : Fin 3 → ℝ, v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 1 →
      -∑ ν, uC v ν ^ 2 = 1
      ∧ (∀ ρ : ℝ, (ρ : ℂ) * uC v 3 * uC v 3 = ((-ρ / (1 - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) : ℝ) : ℂ))
      ∧ ∀ (ρ : ℝ) (k : Fin 3),
          (ρ : ℂ) * uC v k.castSucc * uC v 3
            = Complex.I * ((ρ * v k / (1 - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) : ℝ) : ℂ))
  ∧ ∀ (ρ : ℝ) (μ σ : Fin 4), (ρ : ℂ) * uC 0 μ * uC 0 σ = if μ = 3 ∧ σ = 3 then ((-ρ : ℝ) : ℂ) else 0

/-- p. 158, (11), "Als Beispiel sei zunächst das Feld der ruhenden, punktförmigen Masse M behandelt. Aus (7) und (10)
folgt sogleich γ′_44 = ϰ/2π · M/r, während alle andern γ′_μν verschwinden": for ρ₀ ≠ 0 and R > 0, γ′ = `gp11 κ ρ₀ R`
(the closed form of (7) for a homogeneous sphere at rest, T_44 = −ρ₀ by (10)) satisfies (5) everywhere and (6) with
`T10rest ρ₀ R` wherever r ≠ R; outside the sphere γ′_44 = ϰ/2π · M/r with M = (4π/3)ρ₀R³, and all other γ′_μν are 0. -/
def Eq11 : Prop :=
  ∀ (κ ρ₀ R : ℝ), ρ₀ ≠ 0 → 0 < R →
    (∀ (μ : Fin 4) (y : Pt), div5 (gp11 κ ρ₀ R) μ y = 0)
    ∧ (∀ (μ ν : Fin 4) (y : Pt), rr y ≠ R → box6 (gp11 κ ρ₀ R) μ ν y = 2 * κ * T10rest ρ₀ R μ ν y)
    ∧ ∀ x : Pt, R < rr x →
        gp11 κ ρ₀ R x 3 3 = κ / (2 * Real.pi) * (ballMass ρ₀ R / rr x)
        ∧ ∀ μ ν : Fin 4, ¬(μ = 3 ∧ ν = 3) → gp11 κ ρ₀ R x μ ν = 0

/-- p. 158, (11a), "Für die g_μν erhält man nach (11), (3a) und (1) die zuerst von De Sitter angegebenen Werte":
(i) outside the sphere of `Eq11`, −δ_μν + γ_μν with γ of (3a) for γ′ = `gp11` is the array (11a) with
a = ϰM/4πr; (ii) for γ′ = `pm A` it is (11a) with a = A/2r at every point. -/
def Eq11a : Prop :=
  (∀ (κ ρ₀ R : ℝ) (x : Pt), R < rr x →
    -1 + prime3 (gp11 κ ρ₀ R) x = deSitter (κ * ballMass ρ₀ R / (4 * Real.pi * rr x)))
  ∧ ∀ (A : ℝ) (x : Pt), -1 + prime3 (pm A) x = deSitter (A / (2 * rr x))

/-- pp. 158–159, the light rows and (12), "Die Lichtgeschwindigkeit c, welche allgemein durch die Gleichung 0 = ds² =
Σ_μν g_μν dx_μ dx_ν gegeben ist, ergibt sich hier aus der Relation … Es ist also die Lichtgeschwindigkeit c = √((dx² +
dy² + dz²)/dt²) = 1 − ϰM/4πr bei der von uns bevorzugten Wahl der Koordinaten zwar vom Orte, nicht aber von der Richtung
abhängig. Auch folgt aus (11a), daß kleine starre Körper bei Ortsänderung sich ähnlich bleiben, wobei deren in
Koordinaten gemessene Linearausdehnung sich wie (1 − ϰM/8πr) ändert": (i) over ℂ with dx₄ = i dt, Σ g_μν dx_μ dx_ν = 0
for (11a) exactly when (1 + a)(dx² + dy² + dz²) − (1 − a) dt² = 0; (ii) for −1 < a and dt ≠ 0, then √((dx² + dy² +
dz²)/dt²) = √((1 − a)/(1 + a)), the same for every direction, and this is 1 at a = 0 with derivative −1 (1 − a in first
order); (iii) for a spatial displacement d, −ds² = (1 + a) Σ d_i²; for a > −1, a rod of length ℓ ≥ 0 along any unit
vector has the coordinate length ℓ/√(1 + a), and 1/√(1 + a) has derivative −½ at a = 0 (its value there is 1) (1 − a/2
in first order, a/2 = ϰM/8πr). -/
def Eq12 : Prop :=
  (∀ a dx dy dz dt : ℝ,
    (∑ μ, ∑ ν, ((deSitter a μ ν : ℝ) : ℂ) * ![(dx : ℂ), (dy : ℂ), (dz : ℂ), Complex.I * dt] μ
        * ![(dx : ℂ), (dy : ℂ), (dz : ℂ), Complex.I * dt] ν = 0)
      ↔ (1 + a) * (dx ^ 2 + dy ^ 2 + dz ^ 2) - (1 - a) * dt ^ 2 = 0)
  ∧ (∀ a dx dy dz dt : ℝ, -1 < a → dt ≠ 0 → (1 + a) * (dx ^ 2 + dy ^ 2 + dz ^ 2) - (1 - a) * dt ^ 2 = 0 →
      Real.sqrt ((dx ^ 2 + dy ^ 2 + dz ^ 2) / dt ^ 2) = Real.sqrt ((1 - a) / (1 + a)))
  ∧ Real.sqrt ((1 - 0) / (1 + 0)) = 1 ∧ HasDerivAt (fun a : ℝ => Real.sqrt ((1 - a) / (1 + a))) (-1) 0
  ∧ (∀ (a : ℝ) (d : Fin 3 → ℝ),
      -∑ i : Fin 3, ∑ j : Fin 3, deSitter a i.castSucc j.castSucc * d i * d j = (1 + a) * ∑ i, d i ^ 2)
  ∧ (∀ (a ℓ L : ℝ) (n : Fin 3 → ℝ), -1 < a → 0 ≤ ℓ → 0 ≤ L → ∑ i, n i ^ 2 = 1 →
      ((1 + a) * ∑ i, (L * n i) ^ 2 = ℓ ^ 2 ↔ L = ℓ / Real.sqrt (1 + a)))
  ∧ HasDerivAt (fun a : ℝ => 1 / Real.sqrt (1 + a)) (-(1 / 2)) 0

/-- p. 159, (13), "Gleichung (9) ergibt für die t_μσ in unserem Falle t_μσ = ϰM²/32π² (x_μx_σ/r⁶ − ½ δ_μσ 1/r⁴) (für
die Indizes 1—3), t_14 = t_24 = t_34 = 0, t_44 = −ϰM²/64π² · 1/r⁴": for κ ≠ 0 and r ≠ 0, t_μσ of (9) for γ′ = `pm
(ϰM/2π)`, (11), is (13), exactly. -/
def Eq13 : Prop :=
  ∀ (κ M : ℝ) (x : Pt), κ ≠ 0 → rr x ≠ 0 →
    (∀ μ σ : Fin 4, μ ≠ 3 → σ ≠ 3 →
      t9 (pm (κ * M / (2 * Real.pi))) κ μ σ x
        = κ * M ^ 2 / (32 * Real.pi ^ 2) * (x μ * x σ / rr x ^ 6 - 1 / 2 * delta μ σ * (1 / rr x ^ 4)))
    ∧ (∀ k : Fin 4, k ≠ 3 →
        t9 (pm (κ * M / (2 * Real.pi))) κ k 3 x = 0 ∧ t9 (pm (κ * M / (2 * Real.pi))) κ 3 k x = 0)
    ∧ t9 (pm (κ * M / (2 * Real.pi))) κ 3 3 x = -(κ * M ^ 2 / (64 * Real.pi ^ 2)) * (1 / rr x ^ 4)

/-- p. 159, "Bei Koordinatenwahl gemäß der Bedingung |g| = 1, bei welcher ich für die g_μσ für den Fall des
Massenpunktes früher die Ausdrücke g_μσ = −δ_ϱσ − ϰM/4π · x_μx_σ/r³ (Indizes 1—3), g_14 = g_24 = g_34 = 0, g_44 = 1 −
ϰM/4π · 1/r angegeben habe, verschwinden alle Energiekomponenten des Gravitationsfeldes, wenn man sie mittels der Formel
ϰt_σ^α = … bis zu der zweiten Größenordnung genau ausrechnet": (i) the formula is the right side of (50) of 1916 (leg
31's `rhs50`, with λ for the second α of its first term), exactly; (ii) the field quoted, with δ_μσ for the print's
δ_ϱσ, is `g4b α` (α = ϰM/4π), and its determinant is −(1 − α²/r²), so |g_μν| = −1 (√−g = 1, the real-time form of |g|
= 1) holds in first order; (iii) for r ≠ 0, the formula for `g4b α` is 0 at α = 0 and ϰt_σ^α/α² → 0 as α → 0: all
components vanish to the second order; (iv) beyond the print, for r ≠ 0, the same formula for (11a) in real time (`gDS
q`, q = ϰM/4π) has ϰt_σ^α/q² → L_ασ as q → 0, with L = −½(x_αx_σ/r⁶ − ½ δ_ασ/r⁴) for α, σ ≤ 3, L_44 = 1/4r⁴ ≠ 0, and 0
otherwise: L_ασ q² is −ϰ t_ασ of (13) (for κ ≠ 0, q = ϰM/4π), the sign that separates t_σ^α from t_ασ: the lowering at
the background gives it at the spatial indices, and x₄ = it at 44. -/
def Eq159 : Prop :=
  (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (α σ : Fin 4) (y : Pt), kt159 g α σ y = rhs50 g α σ y)
  ∧ (∀ (α : ℝ) (x : Pt), rr x ≠ 0 →
      (∀ μ σ : Fin 4, μ ≠ 3 → σ ≠ 3 → g4b α x μ σ = -delta μ σ - α * (x μ * x σ / rr x ^ 3))
      ∧ (∀ k : Fin 4, k ≠ 3 → g4b α x k 3 = 0 ∧ g4b α x 3 k = 0)
      ∧ g4b α x 3 3 = 1 - α * (1 / rr x)
      ∧ (g4b α x).det = -(1 - α ^ 2 / rr x ^ 2))
  ∧ (∀ x : Pt, rr x ≠ 0 →
      HasDerivAt (fun α => (g4b α x).det) 0 0
      ∧ ∀ a s : Fin 4, kt159 (g4b 0) a s x = 0
        ∧ Tendsto (fun α => kt159 (g4b α) a s x / α ^ 2) (𝓝[≠] 0) (𝓝 0))
  ∧ ∀ x : Pt, rr x ≠ 0 →
      (∀ a s : Fin 4, a ≠ 3 → s ≠ 3 →
        Tendsto (fun q => kt159 (gDS q) a s x / q ^ 2) (𝓝[≠] 0)
          (𝓝 (-(1 / 2) * (x a * x s / rr x ^ 6 - 1 / 2 * delta a s * (1 / rr x ^ 4)))))
      ∧ (∀ k : Fin 4, k ≠ 3 →
        Tendsto (fun q => kt159 (gDS q) k 3 x / q ^ 2) (𝓝[≠] 0) (𝓝 0)
        ∧ Tendsto (fun q => kt159 (gDS q) 3 k x / q ^ 2) (𝓝[≠] 0) (𝓝 0))
      ∧ Tendsto (fun q => kt159 (gDS q) 3 3 x / q ^ 2) (𝓝[≠] 0) (𝓝 (1 / (4 * rr x ^ 4)))
      ∧ ∀ κ M : ℝ, κ ≠ 0 → ∀ a s : Fin 4,
          (if a ≠ 3 ∧ s ≠ 3 then -(1 / 2) * (x a * x s / rr x ^ 6 - 1 / 2 * delta a s * (1 / rr x ^ 4))
            else if a = 3 ∧ s = 3 then 1 / (4 * rr x ^ 4) else 0) * (κ * M / (4 * Real.pi)) ^ 2
          = -(κ * t9 (pm (κ * M / (2 * Real.pi))) κ a s x)

end Einstein1918.Gravitationswellen
