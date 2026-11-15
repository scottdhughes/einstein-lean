import EinsteinFormal.Elektrodynamik1905.Defs14

/-!
# Statements: §§ 1–2 of *Zur Elektrodynamik bewegter Körper* (1905), pp. 892–897

Same layout as legs 12–13 (`EinsteinFormal.Elektrodynamik1905.Statements13`): each statement is a `Prop`, proved in
`EinsteinFormal.Elektrodynamik1905.Proofs14`. Pages: pp. 894–897: the two displays of p. 894 (the definition of
synchronism, the universal constant V), the text line of p. 895 ("Geschwindigkeit = Lichtweg/Zeitdauer") and the two
displays of pp. 896–897 (the light times along the moving rod), every display of §§ 1–2. Two prose claims with a
definite mathematical content are also stated and marked "(prose, not a display)": the relations 1. and 2. of p. 894
that the print assumes of its definition, with the "Zeit" sentence, and p. 897's "nicht synchron gehend finden".

**The model, and what it presupposes.** The print *defines* the time of K by the synchronism rule; a formal statement
needs a model in which the rule has content. Here t is a parameter, not assumed observable: the time in which, by
principle 2 of p. 895, every light ray moves with the velocity V. A clock at rest in K "von genau derselben
Beschaffenheit" as the clock at A is rendered as a clock of the same rate: it reads t + a with its own constant a
(`clock`). That equal rate is the model's one physical hypothesis. The formal content of the definition is then that
it picks out the clocks with a = b (`Eq894Sync`), so that the common reading, "die Zeit des ruhenden Systems", is
well defined (`Eq894Relations`). Positions are real numbers on the line of the light's travel, which the X axis is
laid along (the rod of § 2 lies on it by the print's choice).

**§ 1 (p. 894).** A at x = 0, B at x = d. A ray leaves A at the time s, meets B at s + d/V, is reflected and meets A
at s + 2d/V; the readings are t_A = `clock a s`, t_B = `clock b (s + d/V)`, t′_A = `clock a (s + 2d/V)`, and the
printed condition t_B − t_A = t′_A − t_B holds exactly when a = b (`Eq894Sync`). The second display,
2AB/(t′_A − t_A) = V, is a stipulation in the print ("der Erfahrung gemäß") and a theorem in the model, where the rays
move with V by hypothesis; the round trip is read on one clock, so no constant and no s enter it (`Eq894Const`). The
relations 1. and 2., which the print assumes, are theorems in the model because `Synchronous V d a b` is a = b for
every distance (`Eq894Relations`).

**§ 2 (pp. 895–897).** "Geschwindigkeit = Lichtweg/Zeitdauer" is stated for the model's rays, with the "Zeitdauer"
both as the elapsed t and "im Sinne der Definition des § 1", read on two synchronous clocks (`Eq895Speed`). The rod's
ends are A at x_A + vt and B at x_A + r + vt, r = r_AB "die Länge des bewegten Stabes — im ruhenden System gemessen"
(operation b): the distance of the ends at one time t); B is the end with the larger x, which the displays presuppose
and the print does not say. The clocks at A and B are "synchron im ruhenden System": they read the time of K, so t_A,
t_B, t′_A are times of K. The ray from A has the velocity V although its emitter moves (principle 2). The two displays
are stated as equivalences, the meeting condition ⟺ the displayed time; the print's "finden wir" is the forward
direction (`Eq896Rod`). The sentence "Mit dem bewegten Stabe bewegte Beobachter würden also die beiden Uhren nicht
synchron gehend finden" is § 1's criterion applied to those readings: it fails exactly when v ≠ 0 (`Eq897Async`).

**Hypotheses.** 0 < V throughout. |v| < V in `Eq896Rod` and `Eq897Async` is load-bearing: at v = V the meeting condition
of the outgoing ray is 0 = r while Lean's r/(V − v) is 0. The hypotheses 0 ≤ d, 0 < d and 0 < r describe the print's
picture (B a second point; a rod of positive length); `Eq894Relations` needs none of them, and `Eq896Rod` holds for
every r (for r < 0 the "meeting" of the outgoing ray lies before the emission). Lean's x/0 = 0 and `Real.sqrt` of a
negative number = 0 never enter the statements.

**What § 2 promises for later.** "finden, daß sie [die Länge des bewegten Stabes im ruhenden System] von l verschieden
ist" (p. 896) and "zwei Ereignisse, welche, von einem Koordinatensystem aus betrachtet, gleichzeitig sind, [sind] von
einem relativ zu diesem System bewegten System aus betrachtet nicht mehr als gleichzeitige Ereignisse aufzufassen"
(p. 897) need the transformation of § 3. They are not stated here; `rod_length_in_K` and `simultaneity_relative` of
`Proofs14.lean` prove them with `lorentz` of leg 12.

Not formalized: principle 1 (the relativity principle) and principle 2 beyond the model above; "universelle
Konstante" beyond the model (the same V at every place, time and direction is the model's hypothesis); the footnote
on simultaneity "an (annähernd) demselben Orte" (p. 893); the observer at the origin and why that definition is
rejected ("nicht unabhängig", p. 893); the equal rate of clocks "von genau derselben Beschaffenheit" (the model's
hypothesis); that the definition is possible "in widerspruchsfreier Weise … für beliebig viele Punkte" beyond what
`Eq894Relations` proves in the model; rays in directions other than the line of travel; operation a) and "Nach dem
Relativitätsprinzip muß die bei der Operation a) zu findende Länge … gleich der Länge l des ruhenden Stabes sein"
(a principle, p. 896); "Die allgemein gebrauchte Kinematik nimmt stillschweigend an …" (p. 896); the resting
observers' verdict "synchron laufend" (the model's premise that the moving clocks read the time of K); §§ 6–10.
-/

namespace Einstein1905.Elektrodynamik

/-- p. 894, first display: "Es gehe nämlich ein Lichtstrahl zur „A-Zeit“ t_A von A nach B ab, werde zur „B-Zeit“ t_B
in B gegen A zu reflektiert und gelange zur „A-Zeit“ t′_A nach A zurück. Die beiden Uhren laufen definitionsgemäß
synchron, wenn t_B − t_A = t′_A − t_B". With A at x = 0 and B at x = d, for 0 < V, 0 ≤ d and any constants a, b and
emission time s: the ray `rayX 0 s V` is at B exactly at the time s + d/V; the reflected ray `rayX d (s + d/V) (−V)`
is at A exactly at s + 2d/V; and with t_A = `clock a s`, t_B = `clock b (s + d/V)`, t′_A = `clock a (s + 2d/V)` the
printed condition holds exactly when a = b. -/
def Eq894Sync : Prop :=
  ∀ V d a b s : ℝ, 0 < V → 0 ≤ d →
    (∀ t : ℝ, rayX 0 s V t = d ↔ t = s + d / V)
    ∧ (∀ t : ℝ, rayX d (s + d / V) (-V) t = 0 ↔ t = s + 2 * d / V)
    ∧ (clock b (s + d / V) - clock a s = clock a (s + 2 * d / V) - clock b (s + d / V) ↔ a = b)

/-- p. 894, second display: "Wir setzen noch der Erfahrung gemäß fest, daß die Größe 2AB/(t′_A − t_A) = V eine
universelle Konstante (die Lichtgeschwindigkeit im leeren Raume) sei." A stipulation in the print; in the model,
where the rays move with V by hypothesis (p. 895, principle 2), a theorem: for 0 < V, 0 < d and any a, s, the round
trip read on the one clock at A is t′_A − t_A = 2d/V (no constant and no s enter: the two-way quantity needs no
synchronization, which is why the display precedes it), and 2d/(t′_A − t_A) = V. -/
def Eq894Const : Prop :=
  ∀ V d a s : ℝ, 0 < V → 0 < d →
    clock a (s + 2 * d / V) - clock a s = 2 * d / V
    ∧ 2 * d / (clock a (s + 2 * d / V) - clock a s) = V

/-- p. 894 (prose, not a display): "Wir nehmen an, daß diese Definition des Synchronismus in widerspruchsfreier Weise
möglich sei, und zwar für beliebig viele Punkte, daß also allgemein die Beziehungen gelten: 1. Wenn die Uhr in B
synchron mit der Uhr in A läuft, so läuft die Uhr in A synchron mit der Uhr in B. 2. Wenn die Uhr in A sowohl mit der
Uhr in B als auch mit der Uhr in C synchron läuft, so laufen auch die Uhren in B und C synchron relativ zueinander",
and "Die „Zeit“ eines Ereignisses ist die mit dem Ereignis gleichzeitige Angabe einer am Orte des Ereignisses
befindlichen, ruhenden Uhr, welche mit einer bestimmten, ruhenden Uhr … synchron läuft." The print assumes 1. and
2.; in the model they are theorems. For 0 < V (the hypotheses 0 < V and 0 ≤ d are the model's; the proofs need none
of them): (i) `Synchronous V d a b` holds exactly when a = b; (ii) 1., with the roles of A and B exchanged (the ray
from B); (iii) 2., for any three distances (in the model `Synchronous` does not depend on the distance, so this
includes three points on one line, d_BC = |d_AC − d_AB|); (iv) the "Zeit" sentence: two synchronous clocks read the
same at every time t, so the reading at the place of an event does not depend on which synchronous clock is there. -/
def Eq894Relations : Prop :=
  ∀ V : ℝ, 0 < V →
    (∀ d a b : ℝ, 0 ≤ d → (Synchronous V d a b ↔ a = b))
    ∧ (∀ d a b : ℝ, 0 ≤ d → Synchronous V d a b → Synchronous V d b a)
    ∧ (∀ dAB dAC dBC a b c : ℝ, 0 ≤ dAB → 0 ≤ dAC → 0 ≤ dBC →
        Synchronous V dAB a b → Synchronous V dAC a c → Synchronous V dBC b c)
    ∧ (∀ d a b : ℝ, 0 ≤ d → Synchronous V d a b → ∀ t : ℝ, clock b t = clock a t)

/-- p. 895, the text line of principle 2, "Geschwindigkeit = Lichtweg/Zeitdauer, wobei „Zeitdauer“ im Sinne der
Definition des § 1 aufzufassen ist". For 0 < V and t₀ < t₁: (a) the ray toward +x from x₀ at t₀ covers the "Lichtweg"
|x(t₁) − x(t₀)| in the "Zeitdauer" t₁ − t₀ of K, and the quotient is V; (b) the same for the ray toward −x; (c) in the
form § 1 gives it, with the "Zeitdauer" read on two clocks, the clock with the constant a at the emission point and
the clock with the constant b at the point the ray reaches at t₁: if the two clocks are synchronous (a = b,
`Eq894Sync`), then |x₁ − x₀|/(`clock b t₁` − `clock a t₀`) = V for x₁ = `rayX x₀ t₀ V t₁`, and likewise for the ray
toward −x. -/
def Eq895Speed : Prop :=
  ∀ V x₀ t₀ t₁ : ℝ, 0 < V → t₀ < t₁ →
    |rayX x₀ t₀ V t₁ - rayX x₀ t₀ V t₀| / (t₁ - t₀) = V
    ∧ |rayX x₀ t₀ (-V) t₁ - rayX x₀ t₀ (-V) t₀| / (t₁ - t₀) = V
    ∧ ∀ a b : ℝ, a = b →
        |rayX x₀ t₀ V t₁ - x₀| / (clock b t₁ - clock a t₀) = V
        ∧ |rayX x₀ t₀ (-V) t₁ - x₀| / (clock b t₁ - clock a t₀) = V

/-- pp. 896–897, the two displays: the rod moves with v along +x, its ends A and B at x_A + vt and x_A + r + vt with
r = r_AB "die Länge des bewegten Stabes — im ruhenden System gemessen" (B the end with the larger x, which the displays
presuppose and the print does not say); the clocks at A and B read the time of K ("synchron im ruhenden System").
"Zur Zeit t_A gehe ein Lichtstrahl von A aus, werde zur Zeit t_B in B reflektiert und gelange zur Zeit t′_A nach A
zurück. Unter Berücksichtigung des Prinzipes von der Konstanz der Lichtgeschwindigkeit finden wir"
t_B − t_A = r_AB/(V − v) "und" t′_A − t_B = r_AB/(V + v). For |v| < V (load-bearing: at v = V the meeting condition of
(a) is 0 = r while Lean's r/(V − v) is 0) and any x_A, r, t_A: (a) the ray `rayX (x_A + v t_A) t_A V` (velocity V
although its emitter moves: principle 2) is at B at the time t_B exactly when t_B − t_A = r/(V − v); (b) the reflected
ray `rayX (x_A + r + v t_B) t_B (−V)` is at A at the time t′_A exactly when t′_A − t_B = r/(V + v). For r < 0 the
"meeting" of (a) lies before the emission. -/
def Eq896Rod : Prop :=
  ∀ V v xA r tA : ℝ, |v| < V →
    (∀ tB : ℝ, rayX (xA + v * tA) tA V tB = xA + r + v * tB ↔ tB - tA = r / (V - v))
    ∧ (∀ tB tA' : ℝ, rayX (xA + r + v * tB) tB (-V) tA' = xA + v * tA' ↔ tA' - tB = r / (V + v))

/-- p. 897 (prose, not a display): "Mit dem bewegten Stabe bewegte Beobachter würden also die beiden Uhren nicht
synchron gehend finden, während im ruhenden System befindliche Beobachter die Uhren als synchron laufend erklären
würden." The moving observers apply § 1's criterion to the readings of `Eq896Rod`: for |v| < V and 0 < r,
(t_B − t_A) − (t′_A − t_B) = r/(V − v) − r/(V + v) = 2rv/(V² − v²), and the criterion r/(V − v) = r/(V + v) holds
exactly when v = 0. That the resting observers find the clocks synchronous is the model's premise: those clocks read
the time of K. -/
def Eq897Async : Prop :=
  ∀ V v r : ℝ, |v| < V → 0 < r →
    r / (V - v) - r / (V + v) = 2 * r * v / (V ^ 2 - v ^ 2)
    ∧ (r / (V - v) = r / (V + v) ↔ v = 0)

end Einstein1905.Elektrodynamik
