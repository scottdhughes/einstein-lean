import EinsteinFormal.Prinzipielles1918.Defs57

/-!
# Statements: *Prinzipielles zur allgemeinen Relativitätstheorie* (1918), leg 57

A. Einstein, Annalen der Physik 55 (1918), 241–244. Every display of the paper is on p. 243: (1), the abbreviation G_μν
= Σ_στ g^{στ}(μσ, τν), the solution g_μν = konst., T_μν = 0, and (2). The prose claims formalized with them: the
constant solution as the reason (1) fails the postulate c), the λ-term excluding it, footnote 1) of p. 243, the sentence
"Ein singularitätenfreies Raum-Zeit-Kontinuum mit überall verschwindendem Energietensor der Materie scheint es nach (2)
nicht zu geben", the static world as a solution of (2), and the "müssen" of pp. 243–244 (its "geschlossen" enters only
negatively, through the flat slices of `EqMuss244` (ii)).

Hypotheses. (1) and (2) are stated at a point for any field g and any covariant field T_μν; where the claim needs it,
the hypotheses are a field C² on an open set, symmetric there, with det g < 0 there (leg 50's `Eq13` (i), leg 28's
`B44_eq_ricci`), or det g ≠ 0 at the point. `EqVac243` uses leg 56's `Stetig` (C² entries and det g ≠ 0 at the point),
the regularity that *Kritisches* (Sitzungsberichte, 7 March 1918, the day after this paper was received) states as
"Forderung der Theorie", at every point of ℝ⁴.

Readings. "scheint es … nicht zu geben" is read as the claim that (2) with T_μν = 0 everywhere has no field regular at
every point of a space-time: `EqVac243` gives one, de Sitter's world in global coordinates, on all of ℝ⁴, with the
inversion `inv57` that carries the field to itself where x₁² + x₂² + x₃² ≠ 0; a second copy of the chart glued by it
covers the one point of each spatial sphere the first chart misses, and the two copies form ℝ × S³ (the gluing, and the
embedding in the hyperboloid −X₀² + X₁² + … + X₄² = R², are not formalized). On de Sitter's solution see CPAE 7, Doc. 4,
note [16]; Klein showed its regularity (CPAE 8, Doc. 566; Einstein's concession, Doc. 567). `EqMuss244` gives the
"müssen" of pp. 243–244 for the one static ansatz of 1917, and, unprinted, what the conclusion rests on: a flat dust
world (the Einstein–de Sitter model in conformal time; Carroll, *Spacetime and Geometry*, ch. 8) solves (1) with a
density the same along each slice x₄ = const; it drops a premise the page states, a density "konstante Größe in der
Welt" (constant in time, a static world): its density falls in time (`rhoDust_lt`), so it does not refute the sentence.

Not formalized: the principles a), b), c) as such; the remarks on Kretschmann and on Newton's theory in covariant form;
"die einfachste"; the elliptic world (leg 49's `Eq11` (viii) has the antipodal identification); the approximation of
"unsere wirkliche Welt" by the spherical one; the completeness of de Sitter's world (geodesic completeness of ℝ × S³).
-/

namespace Einstein1918.Prinzipielles

open Matrix
open Einstein1915.Nov4 (Pt ricci)
open Einstein1918.DeSitter (Stetig pullG)

/-- p. 243, "Diese Feldgleichungen erfüllen aber das Postulat c) nicht; denn sie lassen die Lösung zu g_μν = konst.
(für alle μ und ν), T_μν = 0 (für alle μ und ν)": (i) for every constant field, G_μν = Σ_στ g^{στ}(μσ, τν) vanishes
everywhere; (ii) every constant field with T_μν = 0 satisfies (1) at every point, for every ϰ; (iii) so does the field
(4) of the Grundlage, a constant field with det g = −1. -/
def Eq1Const : Prop :=
  (∀ (A : Matrix (Fin 4) (Fin 4) ℝ) (x : Pt) (μ ν : Fin 4), ricci (constG A) μ ν x = 0)
  ∧ (∀ (A : Matrix (Fin 4) (Fin 4) ℝ) (κ : ℝ) (x : Pt), Field1 κ (constG A) T0 x)
  ∧ (∀ (κ : ℝ) (x : Pt), Field1 κ Einstein1916.Grundlage.flatMetric T0 x)

/-- p. 243, "Das Postulat c) wird aber … erfüllt durch die aus (1) durch Hinzufügung des „λ-Gliedes“ gebildeten
Feldgleichungen (2)", as far as the constant solution goes: (i) a constant field A with det A ≠ 0 and T_μν = 0
satisfies (2) at a point if and only if λ = 0; (ii) det A ≠ 0 is needed: the field A = 0 satisfies (2) with T_μν = 0 for
every λ and ϰ, at every point. -/
def Eq2Const : Prop :=
  (∀ (A : Matrix (Fin 4) (Fin 4) ℝ) (κ lam : ℝ) (x : Pt), A.det ≠ 0 → (Field2 κ lam (constG A) T0 x ↔ lam = 0))
  ∧ ∀ (κ lam : ℝ) (x : Pt), Field2 κ lam (constG 0) T0 x

/-- p. 243, "Als allgemein kovariante Feldgleichungen der Gravitation hatte ich zunächst vorgeschlagen (1)": (1), with
the abbreviation, is (2a) of 25 November 1915 (CPAE 6, Doc. 25; CPAE 7, Doc. 4, note [14]) solved for T_μν, leg 4's
`T2a`: for ϰ ≠ 0 and g symmetric at x with det g ≠ 0 there, (1) holds at x if and only if T_μν = T2a at x for all μ,
ν. -/
def EqNov243 : Prop :=
  ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (κ : ℝ) (x : Pt), κ ≠ 0 →
    (∀ μ ν, g x μ ν = g x ν μ) → (g x).det ≠ 0 →
    (Field1 κ g T x ↔ ∀ μ ν, T μ ν x = Einstein1915.Nov25.T2a g κ μ ν x)

/-- Footnote 1) of p. 243, "Kosmologische Betrachtungen zur allgemeinen Relativitätstheorie. Berl. Ber. 1917,
S. 142": (2) is (13a) of p. 151 of that paper, and (1) its (13), for a field C² on an open set U, symmetric on U, with
det g < 0 on U, and the matter given as a field of contravariant arrays T (the T^μν of 1917): at every point y of U,
(2) for T_μν = g_μα g_νβ T^αβ ⟺ leg 50's `Field13a` for T(y), and (1) ⟺ `Field13`. -/
def EqFn243 : Prop :=
  ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (T : Pt → Matrix (Fin 4) (Fin 4) ℝ) (κ lam : ℝ),
    IsOpen U → (∀ μ ν, ContDiffOn ℝ 2 (fun z => g z μ ν) U) → (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) →
    (∀ z ∈ U, (g z).det < 0) → ∀ y ∈ U,
      (Field2 κ lam g (lowT g T) y ↔ Einstein1917.Kosmologie.Field13a κ lam g (T y) y)
      ∧ (Field1 κ g (lowT g T) y ↔ Einstein1917.Kosmologie.Field13 κ g (T y) y)

/-- p. 243, "Ein singularitätenfreies Raum-Zeit-Kontinuum mit überall verschwindendem Energietensor der Materie scheint
es nach (2) nicht zu geben", refuted: for R > 0, c > 0, de Sitter's world in global time and stereographic space
coordinates, `gSt R c`, is (i) regular in the sense of *Kritisches* (`Stetig`: C² entries, det g ≠ 0) at every point of
ℝ⁴, (ii) symmetric with det g < 0 everywhere, and (iii) satisfies (2) with T_μν = 0 and λ = 3/R² at every point, for
every ϰ; (iv) where x₁² + x₂² + x₃² ≠ 0, `inv57` is an involution there and carries the field to itself (pullG (gSt R c)
inv57 x = gSt R c x); read geometrically, and not stated: a second copy of the chart, glued by `inv57`, covers the point
of each spatial sphere at x₁² + x₂² + x₃² → ∞ with the same regular field; (v) every λ > 0 is 3/R² for some R > 0. -/
def EqVac243 : Prop :=
  (∀ R c : ℝ, 0 < R → 0 < c →
    (∀ x : Pt, Stetig (gSt R c) x)
    ∧ (∀ (x : Pt) (μ ν : Fin 4), gSt R c x μ ν = gSt R c x ν μ)
    ∧ (∀ x : Pt, (gSt R c x).det < 0)
    ∧ (∀ (κ : ℝ) (x : Pt), Field2 κ (3 / R ^ 2) (gSt R c) T0 x)
    ∧ ∀ x : Pt, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≠ 0 →
        inv57 x 0 ^ 2 + inv57 x 1 ^ 2 + inv57 x 2 ^ 2 ≠ 0 ∧ inv57 (inv57 x) = x
        ∧ pullG (gSt R c) inv57 x = gSt R c x)
  ∧ ∀ lam : ℝ, 0 < lam → ∃ R : ℝ, 0 < R ∧ 3 / R ^ 2 = lam

/-- p. 243, "Die einfachste nach (2) denkbare Lösung ist eine statische, in den räumlichen Koordinaten sphärische bzw.
elliptische Welt mit gleichmäßig verteilter, ruhender Materie": for ϰ > 0, λ > 0, with R = √(1/λ) and ρ = 2λ/ϰ (leg 50's
(14)), the static field (7), (8), (12) of 1917, `gE R`, with the matter (6) at rest of the same density ρ everywhere,
satisfies (2) at every point of the ball x₁² + x₂² + x₃² < R², and ρ > 0, R > 0. -/
def EqStatic243 : Prop :=
  ∀ κ lam : ℝ, 0 < κ → 0 < lam →
    0 < 2 * lam / κ ∧ 0 < Real.sqrt (1 / lam)
    ∧ ∀ x : Pt, x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < Real.sqrt (1 / lam) ^ 2 →
        Field2 κ lam (Einstein1917.Kosmologie.gE (Real.sqrt (1 / lam)))
          (lowT (Einstein1917.Kosmologie.gE (Real.sqrt (1 / lam))) (fun _ => Einstein1917.Kosmologie.T6 (2 * lam / κ))) x

/-- pp. 243–244, "Aber es ist sehr wohl möglich, daß die mittlere, („natürlich gemessene“) räumliche Dichte der Materie,
genommen für Räume, die sehr viele Fixsterne umspannen, eine nahezu konstante Größe in der Welt ist. In diesem Falle
müssen die Gleichungen (1) durch ein Zusatzglied vom Charakter des λ-Gliedes ergänzt werden; es muß dann die Welt in
sich geschlossen sein": (i) for the one static ansatz of 1917, the field (7), (8), (12) with the matter (6) at rest, (1)
holds at a point of the ball only if ϰρ = 0, which is true only vacuously: (1) holds at no point of the ball for any ϰ
and ρ (`field1_gE_false`), so the ansatz needs the λ-term with or without matter; (ii) unprinted, what the conclusion
rests on: for ϰ > 0, at every point with x₄ > 0, leg 50's dust field `gDust` with matter at rest in its coordinates, u⁴
= x₄⁻², and density 12/(ϰx₄⁶) satisfies (1) (λ = 0), the density is positive and the same at all points of the slice x₄
= const, and the spatial part of the field there is −x₄⁴ δ_ij, a flat space; the density falls in time (`rhoDust_lt`),
so the field drops the page's premise of a density constant in the world (constant in time, a static world) and does not
refute the sentence. -/
def EqMuss244 : Prop :=
  (∀ (R κ ρ : ℝ) (x : Pt), x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < R ^ 2 →
      Field1 κ (Einstein1917.Kosmologie.gE R)
        (lowT (Einstein1917.Kosmologie.gE R) (fun _ => Einstein1917.Kosmologie.T6 ρ)) x → κ * ρ = 0)
  ∧ ∀ (κ : ℝ) (z : Pt), 0 < κ → 0 < z 3 →
      Field1 κ Einstein1917.Kosmologie.gDust
        (lowT Einstein1917.Kosmologie.gDust
          (fun w => Matrix.of (Einstein1917.Kosmologie.T5b (Einstein1917.Kosmologie.rhoDust κ w)
            (Einstein1917.Kosmologie.uDust w)))) z
      ∧ 0 < Einstein1917.Kosmologie.rhoDust κ z
      ∧ (∀ w : Pt, w 3 = z 3 → Einstein1917.Kosmologie.rhoDust κ w = Einstein1917.Kosmologie.rhoDust κ z)
      ∧ ∀ i j : Fin 3, Einstein1917.Kosmologie.gDust z i.castSucc j.castSucc = if i = j then -(z 3 ^ 4) else 0

end Einstein1918.Prinzipielles
