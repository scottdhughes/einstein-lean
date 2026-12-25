import EinsteinFormal.Naeherung1916.Defs45

/-!
# Statements: *Näherungsweise Integration der Feldgleichungen der Gravitation* (1916), pp. 688–692, leg 45

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1916, 688–696 (Sitzung der
physikalisch-mathematischen Klasse of 22 June 1916). The introduction and § 1 "Integration der Näherungsgleichungen des
Gravitationsfeldes": every display of pp. 688–692, (1) of p. 688, (1) of p. 689 (the number is used twice), (2), (3),
(4), the substituted row and (5) (p. 689), the first row of p. 690, (6), (7), (8), (8a), (9) and the bracket (p. 690),
the momentum-energy law, (7a), the −4ϰ row, (10), (11), (12) and (13) (p. 691) and (14) (p. 692), as printed, with the
sentences between them quoted, in whole or in part, in the docstrings or below among what is not formalized. § 2 opens
on p. 692 (leg 46). The same equations are treated again, with the error corrected, in § 1 and § 2 of *Über
Gravitationswellen* (1918), legs 39–40, whose layer this leg uses.

Readings, stated once:
* Indices as in the 1915–1918 legs: Lean's 0, 1, 2, 3 are Einstein's 1, 2, 3, 4.
* "Dabei bedient man sich mit Vorteil der imaginären Zeitvariable x₄ = it": Lean's x₄ is a real coordinate and (1)'s
  −δ_μν is the matrix −1, as in leg 39. Every row of § 1 except (12) is a relation among the g_μν, γ_μν, γ′_μν, T_μν and
  their derivatives in the four real variables x₁, …, x₄ ((9) through its static closed form), and is stated over ℝ.
  (12) for a mass at rest needs x₄ = it and is stated over ℂ with leg 40's `uC`.
* "Unter »erster Näherung« ist dabei verstanden, daß die … Größen γ_μν … gegen 1 als kleine Größen behandelt werden
  können, deren Quadrate und Produkte gegen die ersten Potenzen vernachlässigt werden dürfen": (1) along the family
  `gamFam γ ε`, g_μν = −δ_μν + ε γ_μν, for an arbitrary field γ, the first-order part of an expression its derivative at
  ε = 0 (`HasDerivAt … 0`), the reading of legs 7, 8, 37–40; the energy tensor is of the first order, ε T_μν.
* g = |g_μν|: for the family it is 1 at ε = 0, so g > 0 near ε = 0 and log√g of (1) is the real logarithm of the real
  root (with x₄ = it the determinant of −δ_μν is 1 as well). The momentum-energy law of p. 691 writes √−g; with x₄ = it,
  g > 0 and √−g = i√g, a constant factor of a homogeneous row; `Eq7a` states the law's factors with √g.
* "Durch Multiplikation mit ∂γ_μν/∂x_σ": the multiplier is printed unprimed (∂γ, not ∂γ′), γ the field of (8).
  `EqEnergy690` states the step with this multiplier and, for comparison, with ∂γ′.
* (9): the retarded integral is not formalized in this leg; `Eq9` states its
  static case with the classical closed form `ballPot` of −C ∫ϱ dV₀/r for a homogeneous sphere (leg 37) standing for
  it, as leg 39's `Eq7` does for (7) of 1918: the closed form is an input here. Leg 38b (`Grundlage1916`) derives it from the
  integral (`EqBallPotIntegral`) and states the retarded integral for a homogeneous sphere whose density depends on the
  time (`EqRetardedBallPot`); other sources are not treated. The point mass of (13) is
  the homogeneous sphere of leg 40 seen from outside.
* Regularity, carried inline where a clause needs it: C² where second derivatives are exchanged or the first-order part
  of a derivative is taken, C³ where third derivatives are exchanged. Sufficient, not shown necessary.

Not formalized here: "aus denselben Gründen wie in der speziellen Relativitätstheorie" and "Daraus folgt dann zunächst,
daß sich die Gravitationsfelder mit Lichtgeschwindigkeit ausbreiten" (the interpretation through imaginary time); "Wir
werden im Anschluß an diese allgemeine Lösung die Gravitationswellen und deren Entstehungsweise untersuchen" (§§ 2–3,
legs 46–47); "Es hat sich gezeigt, daß die von mir vorgeschlagene Wahl des Bezugssystems gemäß der Bedingung g = |g_μν|
= −1 für die Berechnung der Felder in erster Näherung nicht vorteilhaft ist" (the condition in its real-time form, −1,
in a paper with x₄ = it, where the same condition reads |g_μν| = 1 as on p. 156 of 1918; for the field that (13) and (8)
give, the array (11a) of 1918, it fails in first order, leg 40's `EqDet156`, and so it does for the printed (14),
`det_printed14`), with the letter of de Sitter and the footnote "Sitzungsber. XLVII, 1915, S. 833" (the field (4b) of 18
November 1915, legs 8–11); "Die Gleichungen (2) lassen sich durch den Ansatz (3) lösen" as an existence claim (the
reduction is `Eq3`, `Eq6`; the existence of a solution of (6) is the retarded integral, its static case `Eq9`); "Denn es
ist zunächst leicht zu zeigen, daß bei der von uns erstrebten Genauigkeit der Impulsenergiesatz für die Materie durch
die Gleichung (7) ausgedrückt ward" beyond `Eq7a` (iv); "Dabei sind mit x, y, z, t die reellen Koordinaten x₁, x₂, x₃,
x₄/i bezeichnet …" with the inline distance r of p. 690 (the print: z − z for z − z₀); "Sie führten mich auf die im
vorstehenden angegebene einfache Näherungslösung"; "welche sich von den von mir früher angegebenen nur vermöge der Wahl
des Bezugssystems unterscheiden" (the array (11a) of 1918 and the field (4b) of 1915 are related by a substitution in
first order, leg 40's `gDS_pull_g4b`); the exact momentum-energy law as a whole (only its factors); (12) for moving
matter; "Bei der Behandlung der meisten speziellen (nicht prinzipiellen) Probleme … kann man sich damit begnügen"; the
general covariance the introduction invokes.
-/

namespace Einstein1916.Naeherung

open Matrix Finset Filter Topology
open Einstein1915.Nov4 (Pt pd pd2 chr R13a S13b)
open Einstein1915.Nov18 (rr)
open Einstein1916.Grundlage (delta lap3 ballPot ballMass)
open Einstein1918.Gravitationswellen (gamFam linMap shiftMap xiX lhs2 rhs2 lhs2a rhs2a prime3 div5 box6 trp t9 t9err
  gp11 T10rest pm deSitter uC)

/-- p. 688, (1), "Unter »erster Näherung« ist dabei verstanden, daß die durch die Gleichung g_μν = −δ_μν + γ_μν
definierten Größen γ_μν, welche linearen orthogonalen Transformationen gegenüber Tensorcharakter besitzen, gegen 1 als
kleine Größen behandelt werden können", and p. 692, "indem die γ_μν und γ′_μν nicht beliebigen, sondern nur linearen,
orthogonalen Substitutionen gegenüber Tensorcharakter besitzen": (i) along `gamFam γ`, g_μν = −δ_μν + ε γ_μν at every
point; (ii) a linear substitution x = Λx′ with ΛᵀΛ = 1 carries −δ_μν + ε γ_μν into −δ_μν + ε γ̄_μν with
γ̄(x′) = Λᵀ γ(Λx′) Λ, the law of a tensor of rank two, and γ′ of (8a) of γ̄ is Λᵀ γ′(Λx′) Λ by the same law;
(iii) not under every substitution: under x = x′ + ε ξ(x′) with ξ = `xiX` (ξ₁ = x₁²/4, the others 0), the field with
γ = 0 goes into one that is −δ_μν at ε = 0 and whose 11 component has the first-order part −1 at the point (1, 0, 0, 0),
while every law linear in the γ_μν carries γ = 0 into 0. -/
def Eq1 : Prop :=
  (∀ (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ) (z : Pt) (μ ν : Fin 4),
    gamFam γ ε z μ ν = -delta μ ν + ε * γ z μ ν)
  ∧ (∀ (Λ : Matrix (Fin 4) (Fin 4) ℝ), Λᵀ * Λ = 1 →
      ∀ (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ) (y : Pt),
        Einstein1915.Nov11.gpull (gamFam γ ε) (linMap Λ) y = gamFam (fun z => Λᵀ * γ (Λ *ᵥ z) * Λ) ε y
        ∧ prime3 (fun z => Λᵀ * γ (Λ *ᵥ z) * Λ) y = Λᵀ * prime3 γ (Λ *ᵥ y) * Λ)
  ∧ (Einstein1915.Nov11.gpull (gamFam (fun _ => 0) 0) (shiftMap xiX 0) ![1, 0, 0, 0] = -1
      ∧ HasDerivAt (fun ε => Einstein1915.Nov11.gpull (gamFam (fun _ => 0) ε) (shiftMap xiX ε) ![1, 0, 0, 0] 0 0)
          (-1) 0)

/-- p. 689, (1) and (2), "Die Feldgleichungen lauten in ihrer kovarianten Form … Dabei bedeuten die geschweiften
Klammern die bekannten Christoffelschen Symbole, T_μν den kovarianten Energietensor der Materie, T den zugehörigen
Skalar. Die Gleichungen (1) liefern in der uns interessierenden Näherung die durch Entwickeln unmittelbar folgenden
Gleichungen (2). Das letzte Glied der linken Seite stammt von der Größe S_μν, die bei der von mir bevorzugten
Koordinatenwahl verschwindet": (i) where the g_μν are C² at x, symmetric near x and g = |g_μν| > 0 at x, R_μν of (1) is
R_μν of (13a) of 4 November 1915, S_μν of (1) (with ∂² and the minus) is S_μν of (13b), and R_μν + S_μν is leg 39's
`lhs2` (G_μν, leg 39's `Eq2`); (ii) the two sides of (2) are those of (2a) of 1918 with both signs changed (each γ_μν
C² at y for the left side); (iii) for γ with each γ_μν C² at y and symmetric near y, along `gamFam γ` with the energy
tensor ε T, the first-order parts of the two sides of the first row of (1), R_μν + S_μν and −ϰ(T_μν − ½ g_μν T), are
½ times the two sides of (2), so that row holds in first order exactly when (2) holds; (iv) for the same γ, the
first-order part of S_μν is −½ ∂²(Σ_α γ_αα)/∂x_μ∂x_ν, ½ times the last term of the left side of (2); (v) where g is
constant near x, S_μν is 0 at x. -/
def EqField689 : Prop :=
  (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt), (∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) x) →
    (∀ᶠ z in 𝓝 x, ∀ a b, g z a b = g z b a) → 0 < (g x).det →
    ∀ μ ν : Fin 4, R1N g μ ν x = R13a g μ ν x ∧ S1N g μ ν x = S13b g μ ν x
      ∧ R1N g μ ν x + S1N g μ ν x = lhs2 g μ ν x)
  ∧ (∀ (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt), (∀ a b, ContDiffAt ℝ 2 (fun z => γ z a b) y) →
      ∀ μ ν : Fin 4, lhs2N γ μ ν y = -lhs2a γ μ ν y)
  ∧ (∀ (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (μ ν : Fin 4) (y : Pt), rhs2N κ T μ ν y = -rhs2a κ T μ ν y)
  ∧ (∀ (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt), (∀ a b, ContDiffAt ℝ 2 (fun z => γ z a b) y) →
      (∀ᶠ z in 𝓝 y, ∀ a b, γ z a b = γ z b a) →
      ∀ (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (μ ν : Fin 4),
        HasDerivAt (fun ε => R1N (gamFam γ ε) μ ν y + S1N (gamFam γ ε) μ ν y) (1 / 2 * lhs2N γ μ ν y) 0
        ∧ HasDerivAt (fun ε => rhs2 (gamFam γ ε) κ (fun a b z => ε * T a b z) μ ν y) (1 / 2 * rhs2N κ T μ ν y) 0
        ∧ ((∃ D, HasDerivAt (fun ε => R1N (gamFam γ ε) μ ν y + S1N (gamFam γ ε) μ ν y) D 0
              ∧ HasDerivAt (fun ε => rhs2 (gamFam γ ε) κ (fun a b z => ε * T a b z) μ ν y) D 0)
            ↔ lhs2N γ μ ν y = rhs2N κ T μ ν y))
  ∧ (∀ (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt), (∀ a b, ContDiffAt ℝ 2 (fun z => γ z a b) y) →
      (∀ᶠ z in 𝓝 y, ∀ a b, γ z a b = γ z b a) →
      ∀ μ ν : Fin 4,
        HasDerivAt (fun ε => S1N (gamFam γ ε) μ ν y) (-(1 / 2) * pd2 (fun z => ∑ α, γ z α α) μ ν y) 0)
  ∧ ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt), (∀ᶠ z in 𝓝 x, (g z).det = (g x).det) →
      ∀ μ ν : Fin 4, S1N g μ ν x = 0

/-- p. 689, (3), (4), the substituted row and (5), "Die Gleichungen (2) lassen sich durch den Ansatz (3) lösen, wobei
die γ′_μν der zusätzlichen Bedingung (4) genügen. Durch Einsetzen von (3) in (2) erhält man an Stelle der linken Seite
[the row]. Der Beitrag des zweiten, dritten und fünften Gliedes verschwindet, wenn ψ gemäß der Gleichung (5) gewählt
wird, was wir festsetzen": for γ′ and ψ C² at y, (i) the left side of (2) for γ of (3) is the sum of
Σ_α ∂²γ′_μα/∂x_ν∂x_α, Σ_α ∂²γ′_να/∂x_μ∂x_α and the substituted row (with ∂² for its printed single ∂); (ii) where (4)
holds near y those two sums are 0, so the left side of (2) is the row; (iii) the second, third and fifth terms of the
row are together −∂²(Σ_α γ′_αα + 2ψ)/∂x_μ∂x_ν; (iv) where (5) holds near y the row is
−Σ_α ∂²γ′_μν/∂x_α² − δ_μν Σ_α ∂²ψ/∂x_α². -/
def Eq3 : Prop :=
  ∀ (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ψ : Pt → ℝ) (y : Pt), (∀ a b, ContDiffAt ℝ 2 (fun z => γ' z a b) y) →
    ContDiffAt ℝ 2 ψ y →
    (∀ μ ν : Fin 4, lhs2N (sub3 γ' ψ) μ ν y
        = ∑ α, pd2 (fun z => γ' z μ α) ν α y + ∑ α, pd2 (fun z => γ' z ν α) μ α y + row689 γ' ψ μ ν y)
    ∧ ((∀ᶠ z in 𝓝 y, ∀ μ, div5 γ' μ z = 0) → ∀ μ ν : Fin 4, lhs2N (sub3 γ' ψ) μ ν y = row689 γ' ψ μ ν y)
    ∧ (∀ μ ν : Fin 4, -pd2 (trp γ') μ ν y + 2 * pd2 ψ μ ν y - 4 * pd2 ψ μ ν y
        = -pd2 (fun z => trp γ' z + 2 * ψ z) μ ν y)
    ∧ ((∀ᶠ z in 𝓝 y, trp γ' z + 2 * ψ z = 0) →
        ∀ μ ν : Fin 4, row689 γ' ψ μ ν y = -box6 γ' μ ν y - delta μ ν * ∑ α, pd2 ψ α α y)

/-- pp. 689–690, the first row of p. 690 and (6), "Mit Rücksicht hierauf erhält man an Stelle von (2) [the first row]
oder (6)": for γ′ with each component C² at y and ψ of (5), ψ = −½ Σ_α γ′_αα, (i) the substituted row is minus the
left side of the first row of p. 690; (ii) the first row holds for all μ, ν exactly when (6) does; (iii) so where (4)
holds near y, (2) for γ of (8) holds at y for all μ, ν exactly when (6) does. -/
def Eq6 : Prop :=
  ∀ (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt), (∀ a b, ContDiffAt ℝ 2 (fun z => γ' z a b) y) →
    (∀ μ ν : Fin 4, row689 γ' (fun z => -(1 / 2) * trp γ' z) μ ν y = -row690 γ' μ ν y)
    ∧ (∀ (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ),
        (∀ μ ν, row690 γ' μ ν y = rhs2a κ T μ ν y) ↔ (∀ μ ν, box6 γ' μ ν y = 2 * κ * T μ ν y))
    ∧ ((∀ᶠ z in 𝓝 y, ∀ μ, div5 γ' μ z = 0) → ∀ (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ),
        (∀ μ ν, lhs2N (prime3 γ') μ ν y = rhs2N κ T μ ν y) ↔ (∀ μ ν, box6 γ' μ ν y = 2 * κ * T μ ν y))

/-- p. 690, (7), "Es ist hierzu zu bemerken, daß Gleichung (6) mit der Gleichung (4) im Einklang ist. … Führt man an (6)
die Operation Σ_ν ∂/∂x_ν aus, so verschwindet nicht nur vermöge (4) die linke Seite, sondern, wie es sein muß, vermöge
(7) auch die rechte Seite von (6)": for γ′ with each component C³ at y and (4) near y, (i) Σ_ν ∂/∂x_ν of the left side
of (6) is 0 at y; (ii) so where (6) holds near y with ϰ ≠ 0, T satisfies (7) at y. -/
def Eq7 : Prop :=
  ∀ (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt), (∀ a b, ContDiffAt ℝ 3 (fun z => γ' z a b) y) →
    (∀ᶠ z in 𝓝 y, ∀ μ, div5 γ' μ z = 0) →
    (∀ μ : Fin 4, ∑ ν, pd (box6 γ' μ ν) ν y = 0)
    ∧ ∀ (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ), κ ≠ 0 → (∀ᶠ z in 𝓝 y, ∀ μ ν, box6 γ' μ ν z = 2 * κ * T μ ν z) →
        ∀ μ : Fin 4, ∑ ν, pd (T μ ν) ν y = 0

/-- p. 690, (8) and (8a), "Wir merken an, daß wegen (3) und (5) die Gleichungen (8) (8a) bestehen": for every γ′,
(i) γ of (3) with ψ of (5), ψ = −½ Σ_α γ′_αα, is γ_μν = γ′_μν − ½ δ_μν Σ_α γ′_αα, (8); (ii) at every point
Σ_α γ_αα = −Σ_α γ′_αα and γ′_μν = γ_μν − ½ δ_μν Σ_α γ_αα, (8a): the map of (8) is its own inverse. -/
def Eq8 : Prop :=
  ∀ γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ,
    sub3 γ' (fun z => -(1 / 2) * trp γ' z) = prime3 γ'
    ∧ ∀ z : Pt, ∑ α, prime3 γ' z α α = -trp γ' z ∧ prime3 (prime3 γ') z = γ' z

/-- p. 690, (9), "Da sich die γ′_μν nach Art der retardierten Potentiale berechnen lassen, so ist damit unsere Aufgabe
gelöst. Es ist γ′_νμ = −ϰ/2π ∫ T_μν(x₀, y₀, z₀, t − r)/r dV₀", its static case: (i) for a component γ′_μν whose ∂/∂x₄ is
0 at every point (Lean's `pd`) the left side of (6) is Δγ′_μν; (ii) a component equal everywhere to the closed form
`ballPot C ρ₀ R` of −C ∫ρ₀ dV₀/r for a homogeneous sphere (ρ₀ ≠ 0) satisfies (6) with T_μν = ρ₀ inside the sphere
exactly when C = ϰ/2π, the factor of (9); (iii) outside the sphere its left side of (6) is 0. The print's γ′_νμ for the
potential of T_μν matters only for a T that is not symmetric (the T of (12) is); here the potential of T_μν is γ′_μν. -/
def Eq9 : Prop :=
  (∀ (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) (y : Pt),
    (∀ z, pd (fun w => γ' w μ ν) 3 z = 0) → box6 γ' μ ν y = lap3 (fun z => γ' z μ ν) y)
  ∧ (∀ (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) (C ρ₀ R κ : ℝ) (x : Pt),
      (∀ z, γ' z μ ν = ballPot C ρ₀ R z) → ρ₀ ≠ 0 → rr x < R →
      (box6 γ' μ ν x = 2 * κ * ρ₀ ↔ C = κ / (2 * Real.pi)))
  ∧ ∀ (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) (C ρ₀ R : ℝ) (x : Pt),
      (∀ z, γ' z μ ν = ballPot C ρ₀ R z) → 0 ≤ R → R < rr x → box6 γ' μ ν x = 0

/-- pp. 690–691, the bracket and the −4ϰ row, "Für das Folgende bedürfen wir ferner der Energiekomponenten des
Gravitationsfeldes. Wir erhalten sie am einfachsten direkt aus den Gleichungen (6). Durch Multiplikation mit
∂γ_μν/∂x_σ und Summation über μ und ν erhält man auf der linken Seite nach geläufiger Umformung [the bracket] … Hieraus
folgt, daß die rechte Seite von (6) bei der ins Auge gefaßten Umformung −4ϰ Σ ∂T_μν/∂x_ν liefert": (i) for γ′ with
each component C² at y, Σ_α ∂/∂x_α of the bracket (with δ_σα and ∂x_σ) is the left side of (6) multiplied by
∂γ′_μν/∂x_σ and summed over μ and ν; (ii) with the printed multiplier ∂γ_μν/∂x_σ, γ of (8), the left side is that
divergence minus ½ ∂(Σ_α γ′_αα)/∂x_σ · Σ_α Σ_β ∂²γ′_αα/∂x_β², and, where (6) holds at y, minus
ϰ ∂(Σ_α γ′_αα)/∂x_σ Σ_α T_αα; (iii) for every γ and T, the right side of (6) multiplied by ∂γ_μν/∂x_σ and summed,
2ϰ Σ_μν ∂γ_μν/∂x_σ T_μν, is −4ϰ Σ_ν ∂T_σν/∂x_ν plus 4ϰ times the left side of (7a) for g = −δ + γ, so it is
−4ϰ Σ_ν ∂T_σν/∂x_ν where (7a) holds (the print's free index μ for σ); (iv) with the multiplier ∂γ′_μν/∂x_σ instead,
for γ′ differentiable at y and γ of (8) in (7a), that right side exceeds −4ϰ Σ_ν ∂T_σν/∂x_ν + 4ϰ (7a) by
ϰ ∂(Σ_α γ′_αα)/∂x_σ Σ_α T_αα: the same amount as in (ii), on the other side. -/
def EqEnergy690 : Prop :=
  (∀ (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt), (∀ a b, ContDiffAt ℝ 2 (fun z => γ' z a b) y) →
    ∀ σ : Fin 4, ∑ α, pd (brk690 γ' σ α) α y = lhsMul γ' γ' σ y)
  ∧ (∀ (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt), (∀ a b, ContDiffAt ℝ 2 (fun z => γ' z a b) y) →
      ∀ σ : Fin 4, lhsMul (prime3 γ') γ' σ y
          = ∑ α, pd (brk690 γ' σ α) α y - 1 / 2 * pd (trp γ') σ y * ∑ α, box6 γ' α α y
        ∧ ∀ (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ), (∀ ϱ τ, box6 γ' ϱ τ y = 2 * κ * T ϱ τ y) →
          lhsMul (prime3 γ') γ' σ y = ∑ α, pd (brk690 γ' σ α) α y - κ * pd (trp γ') σ y * ∑ α, T α α y)
  ∧ (∀ (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (σ : Fin 4) (y : Pt),
      2 * κ * ∑ μ, ∑ ν, pd (fun z => γ z μ ν) σ y * T μ ν y
        = -4 * κ * ∑ ν, pd (T σ ν) ν y + 4 * κ * lhs7a (gamFam γ 1) T σ y)
  ∧ ∀ (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt), (∀ a b, DifferentiableAt ℝ (fun z => γ' z a b) y) →
      ∀ (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (σ : Fin 4),
        2 * κ * ∑ μ, ∑ ν, pd (fun z => γ' z μ ν) σ y * T μ ν y
          = -4 * κ * ∑ ν, pd (T σ ν) ν y + 4 * κ * lhs7a (gamFam (prime3 γ') 1) T σ y
            + κ * pd (trp γ') σ y * ∑ α, T α α y

/-- p. 691, (10) and (11), "Der Erhaltungssatz lautet also (10), wobei (11) die Energiekomponenten des
Gravitationsfeldes sind", with "Diese Klammergröße drückt bis auf den Proportionalitätsfaktor offenbar die
Energiekomponenten t_σα aus; der Faktor ergibt sich leicht durch Berechnen der rechten Seite": (i) t_μν of (11) is the
bracket of p. 690 over 4ϰ, and is leg 40's `t9err`, t_μν of (9) of 1918 without its two terms in Σ_α γ′_αα;
(ii) for γ′ with each component C² at y, ϰ ≠ 0, T differentiable at y with (6) at y, and γ of (8) in (7a),
Σ_ν ∂(T_μν + t_μν)/∂x_ν for t of (11) is ¼ ∂(Σ_α γ′_αα)/∂x_μ Σ_α T_αα plus the left side of (7a), so where (7a) holds
(10) holds at y exactly when ∂(Σ_α γ′_αα)/∂x_μ Σ_α T_αα = 0; with t of (9) of 1918 in place of (11) it is the left
side of (7a) alone, so (10) holds wherever (6) and (7a) do; (iii) the witness: for ϰ ≠ 0, γ′ = `hN45 ϰ`
(γ′_11 = ϰx₂², γ′_22 = ϰx₁²) and T = `TN45` (T_11 = T_22 = 1) satisfy (4), (6), (7) and (7a) at every point, and
Σ_ν ∂(T_1ν + t_1ν)/∂x_ν = ϰx₁ for t of (11). -/
def Eq10 : Prop :=
  (∀ (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (κ : ℝ) (μ ν : Fin 4) (y : Pt),
    t9err γ' κ μ ν y = brk690 γ' μ ν y / (4 * κ))
  ∧ (∀ (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt), (∀ a b, ContDiffAt ℝ 2 (fun z => γ' z a b) y) →
      ∀ (κ : ℝ), κ ≠ 0 → ∀ (T : Fin 4 → Fin 4 → Pt → ℝ), (∀ a b, DifferentiableAt ℝ (T a b) y) →
        (∀ ϱ τ, box6 γ' ϱ τ y = 2 * κ * T ϱ τ y) →
        ∀ μ : Fin 4,
          ∑ ν, pd (fun z => T μ ν z + t9err γ' κ μ ν z) ν y
              = 1 / 4 * pd (trp γ') μ y * ∑ α, T α α y + lhs7a (gamFam (prime3 γ') 1) T μ y
            ∧ ∑ ν, pd (fun z => T μ ν z + t9 γ' κ μ ν z) ν y = lhs7a (gamFam (prime3 γ') 1) T μ y)
  ∧ ∀ κ : ℝ, κ ≠ 0 →
      (∀ (μ : Fin 4) (y : Pt), div5 (hN45 κ) μ y = 0)
      ∧ (∀ (μ ν : Fin 4) (y : Pt), box6 (hN45 κ) μ ν y = 2 * κ * TN45 μ ν y)
      ∧ (∀ (μ : Fin 4) (y : Pt), ∑ ν, pd (TN45 μ ν) ν y = 0)
      ∧ (∀ (μ : Fin 4) (y : Pt), lhs7a (gamFam (prime3 (hN45 κ)) 1) TN45 μ y = 0)
      ∧ ∀ y : Pt, ∑ ν, pd (fun z => TN45 0 ν z + t9err (hN45 κ) κ 0 ν z) ν y = κ * y 0

/-- p. 691, the momentum-energy law and (7a), "Der Impuls-Energie-Satz der Materie lautet ohne Vernachlässigungen Σ_σ
∂(√−g T_μ^σ)/∂x_σ + ½ Σ_ϱσ ∂g^ϱσ/∂x_μ √−g T_ϱσ = 0. Mit dem von uns gewünschten Grade der Näherung kann man dafür setzen
(7a). Es ist dies die um einen Grad exaktere Formulierung zu Gleichung (7)", with √g for √−g (the Readings): along
`gamFam γ` with the energy tensor ε T, (i) √g T_μ^σ = √g Σ_α g^σα εT_αμ has the first-order part −T_σμ; (ii) for γ
differentiable at y, ∂g^ϱσ/∂x_μ is 0 at ε = 0 and has the first-order part −∂γ_ϱσ/∂x_μ, and ∂g_ϱσ/∂x_μ is ε ∂γ_ϱσ/∂x_μ
exactly; (iii) for T symmetric, the law with each factor replaced by its lowest-order part, Σ_σ ∂(−T_σμ)/∂x_σ + ½ Σ_ϱσ
(−∂γ_ϱσ/∂x_μ) T_ϱσ, is minus the left side of (7a) for g = −δ + γ; (iv) the left side of (7a) for g = −δ + εγ and the
energy tensor εT is ε times the left side of (7) plus ε² times ½ Σ_ϱσ ∂γ_ϱσ/∂x_μ T_ϱσ: (7a) keeps a term of the second
order that (7) drops; it is the exact law through the second order when its T is read as the density −√g T_μ^σ (exactly,
with √g T^ϱσ in the second term, `exact_law_lhs7a`), not for the covariant T (`exact_law_gap`). -/
def Eq7a : Prop :=
  (∀ (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (y : Pt) (μ σ : Fin 4),
    HasDerivAt (fun ε => Real.sqrt (gamFam γ ε y).det * ∑ α, (gamFam γ ε y)⁻¹ σ α * (ε * T α μ y)) (-T σ μ y) 0)
  ∧ (∀ (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt), (∀ a b, DifferentiableAt ℝ (fun z => γ z a b) y) →
      ∀ ϱ σ μ : Fin 4,
        pd (fun z => (gamFam γ 0 z)⁻¹ ϱ σ) μ y = 0
        ∧ HasDerivAt (fun ε => pd (fun z => (gamFam γ ε z)⁻¹ ϱ σ) μ y) (-pd (fun z => γ z ϱ σ) μ y) 0)
  ∧ (∀ (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ) (ϱ σ μ : Fin 4) (y : Pt),
      pd (fun z => gamFam γ ε z ϱ σ) μ y = ε * pd (fun z => γ z ϱ σ) μ y)
  ∧ (∀ (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ), (∀ a b z, T a b z = T b a z) →
      ∀ (μ : Fin 4) (y : Pt),
        ∑ σ, pd (fun z => -T σ μ z) σ y + 1 / 2 * ∑ ϱ, ∑ σ, -pd (fun z => γ z ϱ σ) μ y * T ϱ σ y
          = -lhs7a (gamFam γ 1) T μ y)
  ∧ ∀ (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (ε : ℝ) (μ : Fin 4) (y : Pt),
      lhs7a (gamFam γ ε) (fun a b z => ε * T a b z) μ y
        = ε * ∑ σ, pd (T μ σ) σ y + ε ^ 2 * (1 / 2 * ∑ ϱ, ∑ σ, pd (fun z => γ z ϱ σ) μ y * T ϱ σ y)

/-- p. 691, (12), "Der Energietensor der Materie ist bei Vernachlässigung der Flächenkräfte durch (12) gegeben, mit
Rücksicht darauf, daß in erster Näherung der kovariante Tensor der Energie durch den kontravarianten ersetzt werden
kann. Der Skalar ρ ist die (natürlich gemessene) Massendichte": (i) along `gamFam γ` with the energy tensor ε T,
T^μσ = Σ_αβ g^μα g^σβ εT_αβ has the first-order part T_μσ; (ii) over ℂ with x₄ = it, a mass at rest has
dx/ds = `uC 0` = (0, 0, 0, i), and ρ dx_μ/ds dx_σ/ds is −ρ for μ = σ = 4 and 0 otherwise. -/
def Eq12 : Prop :=
  (∀ (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (y : Pt) (μ σ : Fin 4),
    HasDerivAt (fun ε => ∑ a, ∑ b, (gamFam γ ε y)⁻¹ μ a * (gamFam γ ε y)⁻¹ σ b * (ε * T a b y)) (T μ σ y) 0)
  ∧ (∀ μ : Fin 4, uC 0 μ = if μ = 3 then Complex.I else 0)
  ∧ ∀ (ρ : ℝ) (μ σ : Fin 4), (ρ : ℂ) * uC 0 μ * uC 0 σ = if μ = 3 ∧ σ = 3 then ((-ρ : ℝ) : ℂ) else 0

/-- p. 691, (13), "Als einfachstes Anwendungsbeispiel berechnen wir das Gravitationsfeld eines im Koordinatenursprung
ruhenden Massenpunktes von der Masse M. … Es ergibt sich aus (9) und (12), daß alle γ′_μν bis auf γ′_44 verschwinden,
für welch letztere Komponente sich ergibt γ′_44 = −ϰ/2π · M/r": the point mass seen from outside a homogeneous sphere
of density ρ₀ ≠ 0 and radius R > 0, M = (4π/3)ρ₀R³ (`ballMass`); (i) with T_44 = −ρ₀ from (12) (`Eq12` (ii)), the
closed form of (9), γ′ = `gp11 ϰ ρ₀ R`, satisfies (4) everywhere and (6) with that T (`T10rest ρ₀ R`) wherever r ≠ R,
and outside the sphere γ′_44 = ϰ/2π · M/r while all other γ′_μν vanish; (ii) so for ϰ ≠ 0, outside the sphere γ′_44 is
not −ϰ/2π · M/r; (iii) −ϰ/2π · M/r is the closed form of (9) for T_44 = +ρ₀: outside the sphere
`ballPot (ϰ/2π) ρ₀ R` = −ϰ/2π · M/r. -/
def Eq13 : Prop :=
  ∀ (κ ρ₀ R : ℝ), ρ₀ ≠ 0 → 0 < R →
    ((∀ (μ : Fin 4) (y : Pt), div5 (gp11 κ ρ₀ R) μ y = 0)
      ∧ (∀ (μ ν : Fin 4) (y : Pt), rr y ≠ R → box6 (gp11 κ ρ₀ R) μ ν y = 2 * κ * T10rest ρ₀ R μ ν y)
      ∧ ∀ x : Pt, R < rr x →
          gp11 κ ρ₀ R x 3 3 = κ / (2 * Real.pi) * (ballMass ρ₀ R / rr x)
          ∧ ∀ μ ν : Fin 4, ¬(μ = 3 ∧ ν = 3) → gp11 κ ρ₀ R x μ ν = 0)
    ∧ (κ ≠ 0 → ∀ x : Pt, R < rr x → gp11 κ ρ₀ R x 3 3 ≠ -(κ / (2 * Real.pi)) * (ballMass ρ₀ R / rr x))
    ∧ ∀ x : Pt, R < rr x → ballPot (κ / (2 * Real.pi)) ρ₀ R x = -(κ / (2 * Real.pi)) * (ballMass ρ₀ R / rr x)

/-- p. 692, (14), "Hieraus erhält man mit Hilfe von (8) und (1) für die g_μν die Werte (14). Diese Werte … wurden mir
durch Hrn. de Sitter brieflich mitgeteilt": for γ′ with γ′_44 = A/r and all other components 0 (`pm A`, the form that
(13) has), at a point with r ≠ 0, (i) −δ_μν + γ_μν with γ of (8) is diag(−1 − A/2r, −1 − A/2r, −1 − A/2r, −1 + A/2r);
(ii) it is the printed array (14), all four diagonal entries −1 − a, exactly when A = 0 and a = 0; (iii) for
A = ϰM/2π, the value that (9) and (12) give (`Eq13` (i)), it is the array (11a) of 1918 with a = ϰM/4πr, the values
that p. 158 of 1918 calls "die zuerst von De Sitter angegebenen Werte"; (iv) the printed (14) has the three spatial
entries of (iii) and the 44 entry of the array that the printed (13), A = −ϰM/2π, gives. -/
def Eq14 : Prop :=
  ∀ x : Pt, rr x ≠ 0 →
    (∀ A : ℝ, -1 + prime3 (pm A) x = deSitter (A / (2 * rr x)))
    ∧ (∀ A a : ℝ, -1 + prime3 (pm A) x = printed14 a ↔ A = 0 ∧ a = 0)
    ∧ (∀ κ M : ℝ, -1 + prime3 (pm (κ * M / (2 * Real.pi))) x = deSitter (κ * M / (4 * Real.pi * rr x)))
    ∧ ∀ κ M : ℝ,
        (∀ i : Fin 4, i ≠ 3 → printed14 (κ * M / (4 * Real.pi * rr x)) i i
            = (-1 + prime3 (pm (κ * M / (2 * Real.pi))) x) i i)
        ∧ printed14 (κ * M / (4 * Real.pi * rr x)) 3 3 = (-1 + prime3 (pm (-(κ * M / (2 * Real.pi)))) x) 3 3

end Einstein1916.Naeherung
