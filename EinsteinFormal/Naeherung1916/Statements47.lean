import EinsteinFormal.Naeherung1916.Defs47

/-!
# Statements: *Näherungsweise Integration der Feldgleichungen der Gravitation* (1916), § 3, Nachtrag, leg 47

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1916, 688–696 (session of 22 June
1916). § 3 "Energieverlust körperlicher Systeme durch Emission von Gravitationswellen" (pp. 693–696) and the Nachtrag
(p. 696): every display from the Aufpunkt x₁ = R, x₂ = x₃ = 0 (p. 693) to the end of the paper, the retarded γ′₂₂, (19),
the two conservation rows, (20), (21) and ∫T₂₂ dV = ∂²/∂x₄² (∫T₄₄ x₂²/2 dV) (p. 694), (22), (23), (23a), (23b), the
intensity (20), the mean and the radiation (21) (p. 695), the field equations and the Ansatz of the Nachtrag (p. 696),
as printed, with the sentences between them quoted, in whole or in part, in the docstrings or below among what is not
formalized. p. 695 numbers its intensity (20) and its radiation (21) again; they are called the (20) and (21) of p. 695
here.

Readings, stated once:
* x₄ = it with calculus, as in legs 41 and 46: Lean's fourth coordinate is the real time t, a field is complex-valued,
  the paper's ∂/∂x₄ is (1/i) ∂/∂t (`pdx`, and `dx4` for a function of the time alone), ∂/∂t of (18) is the derivative
  along the real time. (4) is `div5x`, t_μσ of (11) is `t11x`, the right side of (18) is `rhs18` (leg 46).
* The material system is leg 42's: `isoSys T a` (the T_μν C³, symmetric, 0 outside |x| ≤ a at every time); "Aus" the
  rows of the conservation law (7) is `divT T μ = 0`; dV is the volume of `Sp`. "die Energiedichte (−T₄₄) auch für
  beliebig bewegte Massen der ponderabeln Dichte ρ gleichzusetzen", stated as an approximation, is the hypothesis
  T₄₄ = −ρ with ρ real. J_αβ = ∫ρ x_α x_β dV is `Jm ρ`, the third time derivatives `J3 ρ`; the indices 1, 2, 3 of the
  paper are Lean's 0, 1, 2 (J₂₂, J₂₃, J₃₃ are `Jm ρ 1 1`, `Jm ρ 1 2`, `Jm ρ 2 2`).
* (9) of p. 690 is leg 42's `ret7` ((7) of 1918), the Aufpunkt x₁ = R, x₂ = x₃ = 0 the point `EuclideanSpace.single 0
  R` of space, and (19) is `far7a` at the component 22 ((7a) of 1918 there).
* "die mittlere Energiestrahlung nach allen Richtungen": the intensity in a direction α is fixed by (20) of p. 695
  and the invariance the paper invokes (`EqMean695` (iv)): it is leg 42's `ext20 A α` with A = J⃛, the sum of the
  squares of the part of A transverse to α; the mean over all directions is `dmean` (leg 42). (20) of p. 695 still
  carries γ′ for γ in (11) (leg 40); the means and totals here are those of (20), not the radiation corrected in 1918.
* "Würde man die Zeit in Sekunden, die Energie in Erg messen": Lean carries no units. The paper's units have c = 1:
  its time τ is light-centimetres, its energy (T₄₄ = −ρ) grams. The two conversions are hypotheses of `EqUnits695`,
  stated there: an energy E in grams is c²E in erg, and the paper's time τ is c times the time in seconds, so a
  quantity J that is J_s at s seconds is J_s(τ/c) at the paper's τ. The Prop proves their consequence.
* The Nachtrag's α_μν are those of γ_μν (unprimed). In the first approximation g_μν = −δ_μν + γ_μν (x₄ = it), and √g = 1
  is read to the first order the paper computes in: the derivative of g along γ is −Σ_α γ_αα (`EqField696` (ii)), that
  of √g half of it, so √g = 1 is Σ_α γ_αα = 0, and then γ′ = γ: § 2's arrays `typA`–`typF` and `rows16` are the same
  objects. With x₄ = it, g = det(−δ) = +1 at zeroth order, so √g (not √−g) is the condition in these coordinates.
* The ten equations "zwischen den Konstanten α_μν" are the Nachtrag's display for the Ansatz with f″ factored out:
  c_ν (αc)_μ + c_μ (αc)_ν = 0, c = (1, 0, 0, i) (`EqField696` (iii), (v); where f″ = 0 the display holds for every α).
* Regularity, inline and at the point: f, F differentiable or C² at x₁ − t as each derivative needs.

Not formalized here: "Die Frage ist dann, ob im Aufpunkt eine nach der positiven x-Achse gerichtete Wellenstrahlung
vorhanden ist, welche Energie transportiert" (the reading of (1/i) t₄₁ as the energy current, as in leg 46); "Ist das
System wenig ausgedehnt und sind seine Energiekomponenten nicht allzu rasch veränderlich, so kann ohne merklichen Fehler
…" beyond the bound of `Eq19`; "welche nichts anderes sind als zeitlich variable Trägheitsmomente" (the name); "Man
erhält aus ihm also die Ausstrahlung A des Systems pro Zeiteinheit durch Multiplikation mit 4πR²" as a balance of energy
(only the arithmetic, `EqTotal695`); "so sieht man, daß A in allen nur denkbaren Fällen einen praktisch verschwindenden
Wert haben muß" beyond the numbers of `EqUnits695`; the paragraph on the atoms, "so scheint es, daß die Quantentheorie
nicht nur die Maxwellsche Elektrodynamik, sondern auch die neue Gravitationstheorie wird modifizieren müssen"; "Es
handelt sich nämlich dabei nicht um »reale« Wellen, sondern um »scheinbare« Wellen, die darauf beruhen, daß als
Bezugssystem ein wellenartig zitterndes Koordinatensystem benutzt wird" beyond `EqGauge696`; "so zeigt unser letztes
Ergebnis doch, daß der Koordinatenwahl gemäß der Bedingung √−g = 1 eine tiefe physikalische Berechtigung zukommt"; the
sentence "Wenn es also auch in dieser Untersuchung sich als bequem herausgestellt hat, die Wahl des Koordinatensystems
von vornherein keiner Beschränkung zu unterwerfen …", a remark on method; the tensor character of J_αβ that the mean
invokes (leg 42's `Jm_turn`, `J3_turn` prove it; `EqMean695` takes the array form).
-/

namespace Einstein1916.Naeherung

open Matrix Finset MeasureTheory
open Einstein1915.Nov4 (Pt)
open Einstein1916.Grundlage (delta)
open Einstein1918.Gravitationswellen (pdx pdc cw wave14 div5x box6x trx gam161 Sp pt3 isoSys divT dx4 vint Jm J3
  ret7 far7a prof wave3 ext20 dmean brk30)

/-- p. 694, "Die Betrachtungen des § 2 zeigen, daß eine solche Strahlung im Aufpunkt nur den Komponenten γ′₂₂, γ′₂₃,
γ′₃₃ geliefert werden kann. Diese allein haben wir also zu berechnen": (i) for every field M(t − x₁) travelling along
the x₁-axis, with M symmetric and differentiable at t − x₁ and (4) at the point, (1/i) t₄₁ of (11) is the right side
of (18), which has only the components 22, 23, 33, whatever the other components of M; (ii) without (4) this fails:
for the field with the component 11 equal to t − x₁ and all others 0, (4) fails, (1/i) t₄₁ of (11) is 1/4ϰ and the
right side of (18) is 0. -/
def EqPlane694 : Prop :=
  (∀ (κ : ℝ) (M : ℝ → Matrix (Fin 4) (Fin 4) ℂ) (y : Pt), (∀ s, (M s)ᵀ = M s) →
    (∀ α β, DifferentiableAt ℝ (fun s => M s α β) (y 3 - y 0)) →
    (∀ μ, div5x (fun z => M (z 3 - z 0)) μ y = 0) →
      t11x (fun z => M (z 3 - z 0)) κ 3 0 y / Complex.I = rhs18 (fun z => M (z 3 - z 0)) κ y)
  ∧ ∀ (κ : ℝ) (y : Pt), κ ≠ 0 →
      div5x (fun z => Matrix.of fun μ ν => if μ = 0 ∧ ν = 0 then ((z 3 - z 0 : ℝ) : ℂ) else 0) 0 y ≠ 0
      ∧ t11x (fun z => Matrix.of fun μ ν => if μ = 0 ∧ ν = 0 then ((z 3 - z 0 : ℝ) : ℂ) else 0) κ 3 0 y / Complex.I
          = 1 / (4 * (κ : ℂ))
      ∧ rhs18 (fun z => Matrix.of fun μ ν => if μ = 0 ∧ ν = 0 then ((z 3 - z 0 : ℝ) : ℂ) else 0) κ y = 0

/-- p. 694, "Aus (9) ergibt sich γ′₂₂ = −ϰ/2π ∫ T₂₂(x₀, y₀, z₀, t − r)/r dV₀. Ist das System wenig ausgedehnt und
sind seine Energiekomponenten nicht allzu rasch veränderlich, so kann ohne merklichen Fehler das Argument t − r durch
das bei der Integration konstante t − R ersetzt werden. Ersetzt man außerdem 1/r durch 1/R, so erhält man die in den
meisten Fällen genügende Näherungsgleichung γ′₂₂ = −ϰ/2πR ∫ T₂₂ dV₀ (19), wobei die Integration in gewöhnlicher
Weise, d. h. bei konstantem Zeitargument zu nehmen ist", with p. 693's Aufpunkt "x₁ = R, x₂ = x₃ = 0": (i) the
Aufpunkt is the point (R, 0, 0) of space, at distance |R| from the origin; (ii) (19) is `far7a` at the component 22,
the integral at the constant time t − R; (iii) for T₂₂ C¹ and 0 outside |x₀| ≤ a at every time, with |T₂₂| ≤ M₀ and
|∂T₂₂/∂t| ≤ M₁, and 0 ≤ a < R, γ′₂₂ of (9) at the Aufpunkt differs from (19) by at most
|ϰ|/2π · V_a · (M₀ a/(R(R − a)) + M₁ a/R), V_a the volume of the ball of radius a (leg 42's `EqFar162`). -/
def Eq19 : Prop :=
  (∀ R : ℝ, (EuclideanSpace.single (0 : Fin 3) R : Sp) 0 = R ∧ (EuclideanSpace.single (0 : Fin 3) R : Sp) 1 = 0
    ∧ (EuclideanSpace.single (0 : Fin 3) R : Sp) 2 = 0 ∧ ‖(EuclideanSpace.single (0 : Fin 3) R : Sp)‖ = |R|)
  ∧ (∀ (κ R t : ℝ) (T : Fin 4 → Fin 4 → Pt → ℂ),
      far7a κ T R 1 1 t = -((κ / (2 * Real.pi * R) : ℝ) : ℂ) * ∫ x₀ : Sp, T 1 1 (pt3 x₀ (t - R)))
  ∧ ∀ (κ a M₀ M₁ R t : ℝ) (T : Fin 4 → Fin 4 → Pt → ℂ), ContDiff ℝ 1 (T 1 1) →
      (∀ (x₀ : Sp) (s : ℝ), a < ‖x₀‖ → T 1 1 (pt3 x₀ s) = 0) → (∀ y, ‖T 1 1 y‖ ≤ M₀) →
      (∀ y, ‖pdc (T 1 1) 3 y‖ ≤ M₁) → 0 ≤ a → a < R →
        ‖ret7 κ T 1 1 (EuclideanSpace.single 0 R) t - far7a κ T R 1 1 t‖
          ≤ |κ| / (2 * Real.pi) * (volume (Metric.closedBall (0 : Sp) a)).toReal
            * (M₀ * a / (R * (R - a)) + M₁ * a / R)

/-- p. 694, "Dieser Ausdruck läßt sich vermittels (7) durch einen für die Berechnung bei materiellen Systemen
bequemeren ersetzen. Aus ∂T₂₁/∂x₁ + ∂T₂₂/∂x₂ + ∂T₂₃/∂x₃ + ∂T₂₄/∂x₄ = 0 folgt durch Multiplikation mit x₂ und
Integration über das ganze System nach partieller Integration des zweiten Gliedes −∫T₂₂ dV + ∂/∂x₄ (∫T₂₄ x₂ dV) = 0.
(20) Ferner folgt aus ∂T₄₁/∂x₁ + ∂T₄₂/∂x₂ + ∂T₄₃/∂x₃ + ∂T₄₄/∂x₄ = 0 durch Multiplikation mit x₂²/2 auf analogem
Wege −∫T₂₄ x₂ dV + ∂/∂x₄ (∫T₄₄ x₂²/2 dV) = 0. (21) Aus (20) und (21) folgt ∫T₂₂ dV = ∂²/∂x₄² (∫T₄₄ x₂²/2 dV)" (the
second numerator of the first row printed ∂·T₂₂): for an isolated system, (i) the row 2 times x₂ and the row 4 times
x₂²/2, integrated, are the left sides of (20) and of (21) with T₄₂ (partial integration, without the conservation law);
(ii) with the row 2 equal to 0, (20); (iii) with the row 4 equal to 0, (21) as printed, with T₂₄ (T symmetric);
(iv) with both, the last row. -/
def EqRows694 : Prop :=
  (∀ (T : Fin 4 → Fin 4 → Pt → ℂ) (a : ℝ), isoSys T a → ∀ t : ℝ,
    vint (fun y => (y 1 : ℂ) * divT T 1 y) t = -vint (T 1 1) t + dx4 (vint fun y => T 1 3 y * (y 1 : ℂ)) t
    ∧ vint (fun y => (y 1 : ℂ) ^ 2 / 2 * divT T 3 y) t
        = -vint (fun y => T 3 1 y * (y 1 : ℂ)) t + dx4 (vint fun y => T 3 3 y * ((y 1 : ℂ) ^ 2 / 2)) t)
  ∧ (∀ (T : Fin 4 → Fin 4 → Pt → ℂ) (a : ℝ), isoSys T a → (∀ y, divT T 1 y = 0) → ∀ t : ℝ,
      -vint (T 1 1) t + dx4 (vint fun y => T 1 3 y * (y 1 : ℂ)) t = 0)
  ∧ (∀ (T : Fin 4 → Fin 4 → Pt → ℂ) (a : ℝ), isoSys T a → (∀ y, divT T 3 y = 0) → ∀ t : ℝ,
      -vint (fun y => T 1 3 y * (y 1 : ℂ)) t + dx4 (vint fun y => T 3 3 y * ((y 1 : ℂ) ^ 2 / 2)) t = 0)
  ∧ ∀ (T : Fin 4 → Fin 4 → Pt → ℂ) (a : ℝ), isoSys T a → (∀ y, divT T 1 y = 0) → (∀ y, divT T 3 y = 0) →
      ∀ t : ℝ, vint (T 1 1) t = dx4 (dx4 (vint fun y => T 3 3 y * ((y 1 : ℂ) ^ 2 / 2))) t

/-- p. 695, continuing the sentence of p. 694 that ends with the last row of `EqRows694`, "oder, indem man reelle
Koordinaten einführt, und indem man sich die Näherung gestattet, die Energiedichte (−T₄₄) auch für beliebig bewegte
Massen der ponderabeln Dichte ρ gleichzusetzen ∫T₂₂ dV = ½ ∂²/∂t² (∫ρy² dV). (22) Man hat also auch γ′₂₂ = −ϰ/4πR ∂²/∂t²
(∫ρy² dV). (23) Auf analoge Weise berechnet man γ′₃₃ = −ϰ/4πR ∂²/∂t² (∫ρz² dV) (23a) γ′₂₃ = −ϰ/4πR ∂²/∂t² (∫ρy² dV).
(23b) Die in (23), (23a) und (23b) auftretenden Integrale … nennen wir im folgenden zur Abkürzung J₂₂, J₃₃, J₂₃" ((23b)
printed with ρy²): for an isolated system with the conservation law and T₄₄ = −ρ, (i) (22); (ii) (23) and (23a) for γ′
of (19) at t, with the J̈ at t − R; (iii) (23b) with ∫ρyz dV, the J₂₃ of the next sentence; (iv) for R ≠ 0, (23b) as
printed, with ∫ρy² dV, holds exactly when ϰ = 0 or J̈₂₃ = J̈₂₂ at t − R; (v) there is such a system, one whose moment
J₂₂ alone varies (radiating across the x₂-axis), for which J̈₂₂ ≠ J̈₂₃ at every time but 0, so that (23b) as printed
fails for ϰ ≠ 0, R ≠ 0 at every t ≠ R. -/
def Eq23 : Prop :=
  (∀ (T : Fin 4 → Fin 4 → Pt → ℂ) (ρ : Pt → ℝ) (a : ℝ), isoSys T a → (∀ μ y, divT T μ y = 0) →
    (∀ y, T 3 3 y = -(ρ y : ℂ)) → ∀ κ R t : ℝ,
      vint (T 1 1) t = ((1 / 2 * deriv (deriv (Jm ρ 1 1)) t : ℝ) : ℂ)
      ∧ far7a κ T R 1 1 t = ((-(κ / (4 * Real.pi * R)) * deriv (deriv (Jm ρ 1 1)) (t - R) : ℝ) : ℂ)
      ∧ far7a κ T R 2 2 t = ((-(κ / (4 * Real.pi * R)) * deriv (deriv (Jm ρ 2 2)) (t - R) : ℝ) : ℂ)
      ∧ far7a κ T R 1 2 t = ((-(κ / (4 * Real.pi * R)) * deriv (deriv (Jm ρ 1 2)) (t - R) : ℝ) : ℂ)
      ∧ (R ≠ 0 →
          (far7a κ T R 1 2 t = ((-(κ / (4 * Real.pi * R)) * deriv (deriv (Jm ρ 1 1)) (t - R) : ℝ) : ℂ)
            ↔ κ = 0 ∨ deriv (deriv (Jm ρ 1 2)) (t - R) = deriv (deriv (Jm ρ 1 1)) (t - R))))
  ∧ ∃ (T : Fin 4 → Fin 4 → Pt → ℂ) (ρ : Pt → ℝ) (a : ℝ), isoSys T a ∧ (∀ μ y, divT T μ y = 0)
      ∧ (∀ y, T 3 3 y = -(ρ y : ℂ)) ∧ ContDiff ℝ 3 ρ ∧ (∀ (x : Sp) (s : ℝ), a < ‖x‖ → ρ (pt3 x s) = 0)
      ∧ ∀ s : ℝ, s ≠ 0 → deriv (deriv (Jm ρ 1 1)) s ≠ deriv (deriv (Jm ρ 1 2)) s

/-- p. 695, "Dann ergibt sich für die Intensität 𝔣_x der Energiestrahlung aus (18) 𝔣_x = ϰ/64π²R² [(∂³J₂₂/∂t³)²
+ 2(∂³J₂₃/∂t³)² + (∂³J₃₃/∂t³)²]. (20)": for ρ C³ and 0 outside |x| ≤ a at every time, and the wave along x₁ whose
γ′₂₂, γ′₂₃, γ′₃₃ are the right sides of (23), (23b) with ∫ρyz dV, and (23a), taken at t − x₁ (all other components 0),
(i) the right side of (18) is the (20) of p. 695 with the J⃛ at t − x₁; (ii) (1/i) t₄₁ of (11) is the right side of
(18) for this wave. -/
def EqInt695 : Prop :=
  ∀ (ρ : Pt → ℝ) (a κ R : ℝ), ContDiff ℝ 3 ρ → (∀ (x : Sp) (s : ℝ), a < ‖x‖ → ρ (pt3 x s) = 0) → ∀ y : Pt,
    rhs18 (wave3 (prof κ R ρ 1 1) (prof κ R ρ 1 2) (prof κ R ρ 2 2)) κ y
        = ((κ / (64 * Real.pi ^ 2 * R ^ 2)
            * (J3 ρ (y 3 - y 0) 1 1 ^ 2 + 2 * J3 ρ (y 3 - y 0) 1 2 ^ 2 + J3 ρ (y 3 - y 0) 2 2 ^ 2) : ℝ) : ℂ)
    ∧ t11x (wave3 (prof κ R ρ 1 1) (prof κ R ρ 1 2) (prof κ R ρ 2 2)) κ 3 0 y / Complex.I
        = rhs18 (wave3 (prof κ R ρ 1 1) (prof κ R ρ 1 2) (prof κ R ρ 2 2)) κ y

/-- p. 695, "Hieraus ergibt sich weiter, daß die mittlere Energiestrahlung nach allen Richtungen gegeben ist durch
ϰ/64π²R² · ⅔ Σ_αβ (∂³J_αβ/∂t³)², wobei über alle 9 Kombinationen der Indizes 1—3 zu summieren ist. Denn dieser
Ausdruck ist einerseits invariant gegenüber räumlichen Drehungen des Koordinatensystems, wie leicht aus dem
(dreidimensionalen) Tensorcharakter von J_αβ folgt; anderseits stimmt er im Falle radialer Symmetrie (J₁₁ = J₂₂ = J₃₃;
J₂₃ = J₃₁ = J₁₂ = 0) mit (20) überein": with A for the array J⃛, (i) Σ_αβ A²_αβ and (Σ_α A_αα)² are both unchanged
by every orthogonal map A ↦ QAQᵀ; (ii) at A = j·1 the bracket of the (20) of p. 695, A₂₂² + 2A₂₃² + A₃₃², is ⅔ Σ A²;
(iii) a Σ A² + b (Σ A_αα)² agrees with that bracket at every A = j·1 exactly when 3a + 9b = 2, so the two reasons
given leave a one-parameter family (⅔, 0 and 7/15, 1/15 among it); (iv) every scalar S′(A, α) unchanged by
A ↦ QAQᵀ, α ↦ Qα for every rotation Q (QᵀQ = 1, det Q = 1) and equal to the bracket of (20) at α = (1, 0, 0) for
symmetric A is `ext20 A α` at every unit α: the invariance fixes the intensity in every direction; (v) for symmetric A
the mean of `ext20 A` over all directions is (7 Σ A² + (Σ A_αα)²)/15, and it is ⅔ Σ A² exactly when A is a multiple
of 1; (vi) at A = diag(1, 0, 0) it is 8/15, the printed factor gives 2/3. -/
def EqMean695 : Prop :=
  (∀ A Q : Matrix (Fin 3) (Fin 3) ℝ, Qᵀ * Q = 1 →
    ∑ μ, ∑ ν, (Q * A * Qᵀ) μ ν ^ 2 = ∑ μ, ∑ ν, A μ ν ^ 2 ∧ (∑ μ, (Q * A * Qᵀ) μ μ) ^ 2 = (∑ μ, A μ μ) ^ 2)
  ∧ (∀ j : ℝ, (j • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 1 1 ^ 2 + 2 * (j • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 1 2 ^ 2
        + (j • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 2 2 ^ 2
      = 2 / 3 * ∑ μ, ∑ ν, (j • (1 : Matrix (Fin 3) (Fin 3) ℝ)) μ ν ^ 2)
  ∧ (∀ a b : ℝ, (∀ j : ℝ, a * ∑ μ, ∑ ν, (j • (1 : Matrix (Fin 3) (Fin 3) ℝ)) μ ν ^ 2
          + b * (∑ μ, (j • (1 : Matrix (Fin 3) (Fin 3) ℝ)) μ μ) ^ 2
        = (j • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 1 1 ^ 2 + 2 * (j • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 1 2 ^ 2
          + (j • (1 : Matrix (Fin 3) (Fin 3) ℝ)) 2 2 ^ 2)
      ↔ 3 * a + 9 * b = 2)
  ∧ (∀ S' : Matrix (Fin 3) (Fin 3) ℝ → (Fin 3 → ℝ) → ℝ,
      (∀ (A Q : Matrix (Fin 3) (Fin 3) ℝ) (α : Fin 3 → ℝ), Qᵀ * Q = 1 → Q.det = 1 →
        S' (Q * A * Qᵀ) (Q *ᵥ α) = S' A α) →
      (∀ A : Matrix (Fin 3) (Fin 3) ℝ, Aᵀ = A → S' A ![1, 0, 0] = A 1 1 ^ 2 + 2 * A 1 2 ^ 2 + A 2 2 ^ 2) →
      ∀ A : Matrix (Fin 3) (Fin 3) ℝ, Aᵀ = A → ∀ α : Fin 3 → ℝ, ∑ i, α i ^ 2 = 1 → S' A α = ext20 A α)
  ∧ (∀ A : Matrix (Fin 3) (Fin 3) ℝ, Aᵀ = A →
      dmean (fun α => ext20 A ⇑α) = (7 * ∑ μ, ∑ ν, A μ ν ^ 2 + (∑ μ, A μ μ) ^ 2) / 15
      ∧ ((7 * ∑ μ, ∑ ν, A μ ν ^ 2 + (∑ μ, A μ μ) ^ 2) / 15 = 2 / 3 * ∑ μ, ∑ ν, A μ ν ^ 2 ↔ ∃ j : ℝ, A = j • 1))
  ∧ dmean (fun α => ext20 (Matrix.diagonal ![1, 0, 0]) ⇑α) = 8 / 15
  ∧ 2 / 3 * ∑ μ, ∑ ν, (Matrix.diagonal ![(1 : ℝ), 0, 0]) μ ν ^ 2 = 2 / 3

/-- p. 695, "Man erhält aus ihm also die Ausstrahlung A des Systems pro Zeiteinheit durch Multiplikation mit 4πR²: A =
ϰ/24π Σ_αβ (∂³J_αβ/∂t³)². (21)": for R ≠ 0 and K for the array J⃛, (i) 4πR² times the printed mean is the (21) of p.
695; for symmetric K, (ii) 4πR² times the mean of the (20) of p. 695 over all directions is ϰ/240π (7 Σ K² + (Σ K_αα)²);
(iii) the (21) of p. 695 differs from it by ϰ/80π times the bracket of (30) of 1918, Σ K² − ⅓ (Σ K_αα)², so exceeds it
for ϰ > 0; (iv) that bracket is ≥ 0, and 0 exactly when K is a multiple of 1 (J⃛ a multiple of 1, as in the radial
case). -/
def EqTotal695 : Prop :=
  ∀ (κ R : ℝ) (K : Matrix (Fin 3) (Fin 3) ℝ), R ≠ 0 →
    4 * Real.pi * R ^ 2 * (κ / (64 * Real.pi ^ 2 * R ^ 2) * (2 / 3 * ∑ μ, ∑ ν, K μ ν ^ 2))
        = κ / (24 * Real.pi) * ∑ μ, ∑ ν, K μ ν ^ 2
    ∧ (Kᵀ = K →
        4 * Real.pi * R ^ 2 * (κ / (64 * Real.pi ^ 2 * R ^ 2) * dmean (fun α => ext20 K ⇑α))
            = κ / (240 * Real.pi) * (7 * ∑ μ, ∑ ν, K μ ν ^ 2 + (∑ μ, K μ μ) ^ 2)
        ∧ κ / (24 * Real.pi) * ∑ μ, ∑ ν, K μ ν ^ 2
            - 4 * Real.pi * R ^ 2 * (κ / (64 * Real.pi ^ 2 * R ^ 2) * dmean (fun α => ext20 K ⇑α))
            = κ / (80 * Real.pi) * brk30 K
        ∧ 0 ≤ brk30 K ∧ (brk30 K = 0 ↔ ∃ j : ℝ, K = j • 1))

/-- p. 695, "Würde man die Zeit in Sekunden, die Energie in Erg messen, so würde zu diesem Ausdruck der Zahlenfaktor
1/c⁴ hinzutreten. Berücksichtigt man außerdem, daß ϰ = 1.87 · 10⁻²⁷, so sieht man, daß A in allen nur denkbaren Fällen
einen praktisch verschwindenden Wert haben muß", with the conventions of the header: c > 0 the speed of light in cm/s,
the paper's time τ = c·(time in seconds), its energy in grams, c² erg per gram. (i) A moment that is J_s at s seconds is
J_s(τ/c) at the paper's τ, and its third derivative in τ is J_s‴(τ/c)/c³. (ii) If the emitted energy E in grams, as a
function of τ, has the rate of the (21) of p. 695, ϰ/24π Σ (d³J_αβ/dτ³)², then the energy in erg as a function of the
seconds, c² E(c s), has the rate ϰ/(24π c³) Σ (J_s,αβ‴)²: the factor is 1/c³. (iii) The printed factor 1/c⁴ gives the
same value exactly when ϰ = 0, Σ (J_s‴)² = 0 or c = 1. (iv) With ϰ = 8πG/c² (ϰ in cm/g), ϰ/(40π c³) = G/(5c⁵), the cgs
form of the modern quadrupole coefficient, with the same power 3 of c. (v) For 6.67·10⁻⁸ ≤ G ≤ 6.68·10⁻⁸ and 2.997·10¹⁰
≤ c ≤ 2.999·10¹⁰ (cgs), 8πG/c² lies between 1.86·10⁻²⁷ and 1.87·10⁻²⁷: the paper's 1.87·10⁻²⁷ is ϰ in cm/g. (vi) For ϰ =
1.87·10⁻²⁷ and 2.997·10¹⁰ ≤ c ≤ 3·10¹⁰, ϰ/(24π c³) lies between 9.1·10⁻⁶¹ and 9.3·10⁻⁶¹, and the printed ϰ/(24π c⁴)
between 3.0·10⁻⁷¹ and 3.1·10⁻⁷¹. -/
def EqUnits695 : Prop :=
  (∀ (c : ℝ) (Js : ℝ → ℝ), c ≠ 0 → ContDiff ℝ 3 Js → ∀ τ : ℝ,
    iteratedDeriv 3 (fun τ' => Js (τ' / c)) τ = iteratedDeriv 3 Js (τ / c) / c ^ 3)
  ∧ (∀ (κ c : ℝ) (Js : Fin 3 → Fin 3 → ℝ → ℝ) (E : ℝ → ℝ), 0 < c → (∀ i j, ContDiff ℝ 3 (Js i j)) →
      (∀ τ : ℝ, HasDerivAt E (κ / (24 * Real.pi) * ∑ i, ∑ j, iteratedDeriv 3 (fun τ' => Js i j (τ' / c)) τ ^ 2) τ) →
      ∀ s : ℝ, HasDerivAt (fun s' => c ^ 2 * E (c * s'))
        (κ / (24 * Real.pi * c ^ 3) * ∑ i, ∑ j, iteratedDeriv 3 (Js i j) s ^ 2) s)
  ∧ (∀ κ c X : ℝ, 0 < c →
      (κ / (24 * Real.pi * c ^ 4) * X = κ / (24 * Real.pi * c ^ 3) * X ↔ κ = 0 ∨ X = 0 ∨ c = 1))
  ∧ (∀ G c : ℝ, c ≠ 0 → 8 * Real.pi * G / c ^ 2 / (40 * Real.pi * c ^ 3) = G / (5 * c ^ 5))
  ∧ (∀ G c : ℝ, 6.67e-8 ≤ G → G ≤ 6.68e-8 → 2.997e10 ≤ c → c ≤ 2.999e10 →
      1.86e-27 < 8 * Real.pi * G / c ^ 2 ∧ 8 * Real.pi * G / c ^ 2 < 1.87e-27)
  ∧ ∀ c : ℝ, 2.997e10 ≤ c → c ≤ 3e10 →
      9.1e-61 < 1.87e-27 / (24 * Real.pi * c ^ 3) ∧ 1.87e-27 / (24 * Real.pi * c ^ 3) < 9.3e-61
      ∧ 3.0e-71 < 1.87e-27 / (24 * Real.pi * c ^ 4) ∧ 1.87e-27 / (24 * Real.pi * c ^ 4) < 3.1e-71

/-- p. 696, the Nachtrag, "Wählt man das Koordinatensystem in gewohnter Weise von vornherein so, daß √g = 1 ist, so
erhält man statt (2) als Feldgleichungen bei Abwesenheit von Materie Σ_α ∂²γ_μα/∂x_ν∂x_α + Σ_α ∂²γ_να/∂x_μ∂x_α − Σ_α
∂²γ_μν/∂x_α² = 0. Führt man in diese Gleichungen direkt den Ansatz γ_μν = α_μν f(x₁ + ix₄) ein, so erhält man zwischen
den Konstanten α_μν 10 Gleichungen": (i) for a field with Σ_α γ_αα = 0 everywhere (the coordinate condition), the left
side of (2) is the left side of the display; (ii) det(−δ) = 1, and the derivative of det(−δ + sα) at s = 0 is −Σ_α α_αα,
so √g = 1 to the first order is Σ_α α_αα = 0; (iii) for symmetric α and f C² at x₁ − t, the display for the Ansatz is f″
(c_ν q_μ + c_μ q_ν), c = (1, 0, 0, i), q = αc; (iv) q is the rows (16) of § 2; (v) where f″ ≠ 0 the ten equations hold
exactly when (16) holds. -/
def EqField696 : Prop :=
  (∀ (Γ : Pt → Matrix (Fin 4) (Fin 4) ℂ) (μ ν : Fin 4) (y : Pt), (∀ z, trx Γ z = 0) → lhs2x Γ μ ν y = lhsNx Γ μ ν y)
  ∧ detg 0 = 1 ∧ (∀ α : Matrix (Fin 4) (Fin 4) ℂ, HasDerivAt (fun s : ℂ => detg (s • α)) (-α.trace) 0)
  ∧ (∀ (α : Matrix (Fin 4) (Fin 4) ℂ) (f : ℝ → ℝ) (y : Pt), αᵀ = α → ContDiffAt ℝ 2 f (y 0 - y 3) →
      ∀ μ ν : Fin 4, lhsNx (wave14 α f) μ ν y
        = (cw ν * (α *ᵥ cw) μ + cw μ * (α *ᵥ cw) ν) * ((deriv (deriv f) (y 0 - y 3) : ℝ) : ℂ))
  ∧ (∀ α : Matrix (Fin 4) (Fin 4) ℂ, αᵀ = α → α *ᵥ cw = rows16 α)
  ∧ ∀ (α : Matrix (Fin 4) (Fin 4) ℂ) (f : ℝ → ℝ) (y : Pt), αᵀ = α → ContDiffAt ℝ 2 f (y 0 - y 3) →
      deriv (deriv f) (y 0 - y 3) ≠ 0 → ((∀ μ ν : Fin 4, lhsNx (wave14 α f) μ ν y = 0) ↔ ∀ μ, rows16 α μ = 0)

/-- p. 696, "aus denen hervorgeht, daß nur α₂₂, α₃₃ und α₂₃ von null verschieden sein können (wobei α₂₂ + α₃₃ = 0). Bei
dieser Wahl des Bezugssystems existieren also nur diejenigen Wellentypen (d, e, f), welche Energie transportieren"
("nur" spaced): for symmetric α, (i) the ten equations with Σ_α α_αα = 0 hold exactly for the superpositions of § 2's
six types with α₂₂ + α₃₃ = 0; (ii) the types a, b, c, e and d − f with v = 1 are linearly independent, and every
superposition of (i) is a combination of them: the solutions form a space of dimension 5, where the claim leaves 2 (true
for a representative modulo a, b, c, `nachtrag_representative`, or with α_μ4 = 0 added, `nachtrag_gauge4`); (iii) for
every v and every f C² at x₁ − t, the waves of the types a, b, c, e and d − f satisfy the display and have Σ_α α_αα = 0;
(iv) the types a, b, c with v = 1 have α₁₁, α₁₂, α₁₃ ≠ 0; (v) the claim is false: not every symmetric solution of the
ten equations with Σ_α α_αα = 0 has only α₂₂, α₂₃, α₃₃ different from 0. -/
def EqTen696 : Prop :=
  (∀ α : Matrix (Fin 4) (Fin 4) ℂ, αᵀ = α →
    ((∀ μ ν : Fin 4, cw ν * (α *ᵥ cw) μ + cw μ * (α *ᵥ cw) ν = 0) ∧ α.trace = 0
      ↔ ∃ u : Fin 6 → ℂ, α = sum17 u ∧ u 3 + u 5 = 0))
  ∧ LinearIndependent ℂ ![typA 1, typB 1, typC 1, typE 1, typD 1 - typF 1]
  ∧ (∀ u : Fin 6 → ℂ, u 3 + u 5 = 0 →
      sum17 u = u 0 • typA 1 + u 1 • typB 1 + u 2 • typC 1 + u 4 • typE 1 + u 3 • (typD 1 - typF 1))
  ∧ (∀ (v : ℂ) (f : ℝ → ℝ) (y : Pt), ContDiffAt ℝ 2 f (y 0 - y 3) →
      ∀ X ∈ ({typA v, typB v, typC v, typE v, typD v - typF v} : Set (Matrix (Fin 4) (Fin 4) ℂ)),
        (∀ μ ν : Fin 4, lhsNx (wave14 X f) μ ν y = 0) ∧ X.trace = 0)
  ∧ typA 1 0 0 ≠ 0 ∧ typB 1 0 1 ≠ 0 ∧ typC 1 0 2 ≠ 0
  ∧ ¬ ∀ α : Matrix (Fin 4) (Fin 4) ℂ, αᵀ = α → (∀ μ ν : Fin 4, cw ν * (α *ᵥ cw) μ + cw μ * (α *ᵥ cw) ν = 0) →
      α.trace = 0 → ∀ μ ν : Fin 4, (μ, ν) ∉ ({(1, 1), (1, 2), (2, 1), (2, 2)} : Finset (Fin 4 × Fin 4)) → α μ ν = 0

/-- p. 696, "Das seltsame Ergebnis, daß Gravitationswellen existieren sollen, welche keine Energie transportieren (Typen
a, b, c), klärt sich in einfacher Weise auf. Es handelt sich nämlich dabei nicht um »reale« Wellen, sondern um
»scheinbare« Wellen, die darauf beruhen, daß als Bezugssystem ein wellenartig zitterndes Koordinatensystem benutzt wird.
… Die übrigen Wellentypen lassen sich also durch diese Koordinatenwahl wegschaffen": (i) det(−δ + s α) = 1 for every s
for the types a, b, c (√g = 1 exactly), and 1 − s²v² for e and for d − f (√g = 1 to the first order); (ii) the types a,
b, c are leg 41's γ array of p. 161 of 1918, gam161 λ = λcᵀ + cλᵀ, for λ = −(iv/2) c, −iv e₂, −iv e₃, each with Σ_ν λ_ν
c_ν = 0; (iii) for every λ and F differentiable at x₁ − t, the shift ξ_ν = λ_ν F(x₁ − t) has ∂ξ_ν/∂x_μ + ∂ξ_μ/∂x_ν = F′
· gam161 λ (the first-order γ that 1918's substitution (19), x′_ν = x_ν − λ_ν φ, produces from a field-free system: leg
41's `Eq19` (iv)) and Σ_μ ∂ξ_μ/∂x_μ = F′ Σ_ν λ_ν c_ν; (iv) the waves a, b, c with f = F′ are such arrays with Σ_μ
∂ξ_μ/∂x_μ = 0, a coordinate wave that keeps Σ_α γ_αα = 0, so the choice √g = 1 does not remove them; (v) no shift of the
family (iii) gives an array with a component 22, 23 or 33: e and d − f are none (the linear shifts give them as constant
arrays, `lin_shift_controls`; no C³ shift gives e or d − f near a point where v f″ ≠ 0, `no_shift_typE_typDF`). -/
def EqGauge696 : Prop :=
  (∀ v s : ℂ, detg (s • typA v) = 1 ∧ detg (s • typB v) = 1 ∧ detg (s • typC v) = 1
    ∧ detg (s • typE v) = 1 - s ^ 2 * v ^ 2 ∧ detg (s • (typD v - typF v)) = 1 - s ^ 2 * v ^ 2)
  ∧ (∀ v : ℂ, typA v = gam161 (-(Complex.I * v / 2) • cw) ∧ typB v = gam161 (Pi.single 1 (-(Complex.I * v)))
      ∧ typC v = gam161 (Pi.single 2 (-(Complex.I * v)))
      ∧ ∑ ν, (-(Complex.I * v / 2) • cw) ν * cw ν = 0 ∧ ∑ ν, (Pi.single 1 (-(Complex.I * v)) : Fin 4 → ℂ) ν * cw ν = 0
      ∧ ∑ ν, (Pi.single 2 (-(Complex.I * v)) : Fin 4 → ℂ) ν * cw ν = 0)
  ∧ (∀ (l : Fin 4 → ℂ) (F : ℝ → ℝ) (y : Pt), DifferentiableAt ℝ F (y 0 - y 3) →
      symd (xiW l F) y = ((deriv F (y 0 - y 3) : ℝ) : ℂ) • gam161 l
      ∧ divxi (xiW l F) y = ((deriv F (y 0 - y 3) : ℝ) : ℂ) * ∑ ν, l ν * cw ν)
  ∧ (∀ (v : ℂ) (F : ℝ → ℝ) (y : Pt), DifferentiableAt ℝ F (y 0 - y 3) →
      wave14 (typA v) (deriv F) y = symd (xiW (-(Complex.I * v / 2) • cw) F) y
      ∧ wave14 (typB v) (deriv F) y = symd (xiW (Pi.single 1 (-(Complex.I * v))) F) y
      ∧ wave14 (typC v) (deriv F) y = symd (xiW (Pi.single 2 (-(Complex.I * v))) F) y
      ∧ divxi (xiW (-(Complex.I * v / 2) • cw) F) y = 0 ∧ divxi (xiW (Pi.single 1 (-(Complex.I * v))) F) y = 0
      ∧ divxi (xiW (Pi.single 2 (-(Complex.I * v))) F) y = 0)
  ∧ ∀ l : Fin 4 → ℂ, gam161 l 1 1 = 0 ∧ gam161 l 1 2 = 0 ∧ gam161 l 2 2 = 0

end Einstein1916.Naeherung
