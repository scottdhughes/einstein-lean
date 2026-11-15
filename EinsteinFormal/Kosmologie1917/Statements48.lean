import EinsteinFormal.Kosmologie1917.Defs48

/-!
# Statements: *Kosmologische Betrachtungen zur allgemeinen Relativitätstheorie* (1917), §§ 1–2, leg 48

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1917, 142–152 (session of 8 February
1917). The introduction, § 1 "Die Newtonsche Theorie" and § 2 "Die Grenzbedingungen gemäß der allgemeinen
Relativitätstheorie" to the end of p. 147: every display of pp. 142–147, (1) (p. 142), (2) and (3) (p. 144), (4), (5),
the isotropic ds², √−g = 1 = √(A³B), the three momentum components and m√B (p. 145), the second (5) T^μν (p. 146) and
the array of condition a) (p. 147), as printed, with the sentences between them quoted, in whole or in part, in the
docstrings or below among what is not formalized. The number (5) is printed twice (pp. 145, 146): the second is called
the second (5) here.

Readings, stated once:
* (1) and (2) are read at a point, Δ as leg 37's `lap3`, ρ a function of the point, K and λ real constants; "(3) eine
  Lösung der Gleichung (2)" is (2) at every point for the constant field (3).
* § 1's "Wir denken uns nämlich, es lasse sich ein Ort im Weltraum finden, um den herum das Gravitationsfeld der
  Materie, im großen betrachtet, Kugelsymmetrie besitzt" is read as exact symmetry about the origin: φ = f(r) and ρ =
  ρ(r); ρ is the mean density of the footnote of p. 143. "φ im Unendlichen einem Limes zustrebe" is a finite limit of f
  as r → ∞; f → +∞ excludes it. "rascher als 1/r² … herabsinken muß" is a necessary condition, formalized through its
  consequence for densities with ρ(r) r² ≥ c > 0 for all r ≥ r₀ (`Eq1` (vi)), the contrapositive of liminf ρ r² = 0 (for
  a density nonincreasing beyond r₀, `eq1_monotone_necessity`), with the control (vii)–(ix) that ρ r² → 0 alone is not
  enough. The power densities c r^{−p} are the comparison family.
* The Boltzmann law of p. 143 is the hypothesis ρ = ρ_c exp(−β(φ − φ_c)), β real (`boltz`); "im räumlich Unendlichen"
  is any nontrivial filter on the points.
* § 2: A and B are fields; (4), (5) and the momentum row are read at a point y with a = A y, b = B y. "für kleine
  Geschwindigkeiten in erster Näherung" is the derivative at ε = 0 along dx_i/dx₄ = εw_i, the idiom of leg 37; "im
  Fall der Ruhe" is dx_i/dx₄ = 0. "der (negative) Impuls durch die drei ersten Komponenten": the momentum components
  are the negatives of the first three components of (4).
* "im räumlich Unendlichen … verschwinden" (p. 145) is a limit along any filter, on any index type, on which A > 0 and
  the determinant condition A³B = 1 hold eventually.
* The second (5) is read at a point; "alle Komponenten von T^μν gegenüber der letzten Komponente T⁴⁴ sehr klein sein
  müssen" is read through the product identity T^μν = T⁴⁴ v_μ v_ν of `Eq5b` (ii), a ratio where T⁴⁴ ≠ 0 (`eq5b_ratio`),
  the components small where v is (`eq5b_large_v`).

Not formalized here: "in Verbindung mit der Bewegungsgleichung des materiellen Punktes die Newtonsche
Fernwirkungstheorie noch nicht vollständig ersetzt" (the role of the boundary condition); the introduction's
"Grenzbedingungen" as a programme; "daß die von den Himmelskörpern emittierte Strahlung das Newtonsche Weltsystem auf
dem Wege radial nach außen zum Teil verlassen wird" and the escape of stars, "Dieser Fall muß nach der statistischen
Mechanik solange immer wieder eintreten" (p. 143); "daß das Auftreten bedeutender Potentialdifferenzen des
Gravitationsfeldes mit den Tatsachen im Widerspruch ist"; the Boltzmann law itself (a hypothesis of `EqBoltz143`); "Eine
so beschaffene Welt hätte bezüglich des Gravitationsfeldes keinen Mittelpunkt" (p. 144) beyond `Eq3`; "In einer
konsequenten Relativitätstheorie kann es keine Trägheit gegenüber dem »Raume« geben" (p. 145; its consequence for the
isotropic field is `EqInert145`); "eine eingehendere Untersuchung zeigt, daß gleiches auch von den Lichtstrahlen gelten
würde" (p. 146); the computation with Grommer, for which no equation is printed; "daß nirgends, wo es Fixsterne gibt,
das Gravitationspotential (in unserem Falle √B) erheblich größer sein kann als bei uns"; the possibilities a) and b) of
p. 147 as arguments, de Sitter's position, "Erstens setzen diese Grenzbedingungen eine bestimmte Wahl des Bezugssystems
voraus, was dem Geiste des Relativitätsprinzips widerstrebt"; the closed finite world announced on pp. 144–145; the
separation of a mass from all others (p. 145); "Es kann also ein Massenpunkt niemals das System verlassen" (p. 146)
beyond `energy_ge_rest`; "allgemeine Formulierungen" (p. 146); the absence of the conflict with statistical mechanics
and the "(äußerst kleinen)" density (p. 144); the footnote's conditions on the region of the mean density (p. 143); the
inference of p. 147 to the inertia of a single mass point.
-/

namespace Einstein1917.Kosmologie

open Filter Topology
open Einstein1915.Nov4 (Pt pd)
open Einstein1915.Nov18 (rr)
open Einstein1916.Grundlage (lap3 sqrtg flatMetric T58)

/-- p. 142, "Es ist wohlbekannt, daß die Poissonsche Differentialgleichung (1) … Es muß noch die Bedingung hinzutreten,
daß im räumlich Unendlichen das Potential φ einem festen Grenzwerte zustrebt", and § 1, "Dann folgt aus der Poissonschen
Gleichung, daß die mittlere Dichte ρ rascher als 1/r² mit wachsender Entfernung r vom Mittelpunkt zu null herabsinken
muß, damit φ im Unendlichen einem Limes zustrebe": (i) Δ of a radial field f(r) at a point with r ≠ 0 is f″(r) +
2f′(r)/r, for f differentiable near r with f′ differentiable at r; (ii) for p ≠ 2, 3, `radSol K c p` is a radial
solution of (1) for ρ = c r^{−p} off the centre, and (iii) 4πKc log r one for ρ = c/r²; (iv) for Kc > 0, `radSol K c p`
tends to 0 as r → ∞ when p > 2 (p ≠ 3) and to +∞ when p < 2, and (v) 4πKc log r to +∞; (vi) the necessity, in the form
of the contrapositive of liminf ρ r² = 0: if f is C² for r > 0, the radial field f(r) satisfies (1) at every point with
r ≥ r₀ > 0, ρ(r) r² ≥ c > 0 for r ≥ r₀ and K > 0, then f(r) → +∞, so f has no finite limit; (vii)–(ix) the condition ρ
r² → 0 is not sufficient: 4πKc log log r satisfies (1) for r > 1 with ρ = c (1/log r − 1/log² r)/r², which is positive
for r > e and has ρ r² → 0, and for Kc > 0 it tends to +∞. -/
def Eq1 : Prop :=
  (∀ (f : ℝ → ℝ) (x : Pt), rr x ≠ 0 → (∀ᶠ s in 𝓝 (rr x), DifferentiableAt ℝ f s) →
      DifferentiableAt ℝ (deriv f) (rr x) →
      lap3 (fun z => f (rr z)) x = deriv (deriv f) (rr x) + 2 * deriv f (rr x) / rr x)
  ∧ (∀ (K c p : ℝ) (x : Pt), p ≠ 2 → p ≠ 3 → rr x ≠ 0 →
      lap3 (fun z => radSol K c p (rr z)) x = 4 * Real.pi * K * (c * rr x ^ (-p)))
  ∧ (∀ (K c : ℝ) (x : Pt), rr x ≠ 0 →
      lap3 (fun z => 4 * Real.pi * K * c * Real.log (rr z)) x = 4 * Real.pi * K * (c / rr x ^ 2))
  ∧ (∀ K c p : ℝ, 0 < K * c →
      (2 < p → p ≠ 3 → Tendsto (radSol K c p) atTop (𝓝 0)) ∧ (p < 2 → Tendsto (radSol K c p) atTop atTop))
  ∧ (∀ K c : ℝ, 0 < K * c → Tendsto (fun r => 4 * Real.pi * K * c * Real.log r) atTop atTop)
  ∧ (∀ (f ρ : ℝ → ℝ) (K c r₀ : ℝ), 0 < K → 0 < c → 0 < r₀ → ContDiffOn ℝ 2 f (Set.Ioi 0) →
      (∀ x : Pt, r₀ ≤ rr x → lap3 (fun z => f (rr z)) x = 4 * Real.pi * K * ρ (rr x)) →
      (∀ r, r₀ ≤ r → c ≤ ρ r * r ^ 2) → Tendsto f atTop atTop)
  ∧ (∀ (K c : ℝ) (x : Pt), 1 < rr x →
      lap3 (fun z => 4 * Real.pi * K * c * Real.log (Real.log (rr z))) x
        = 4 * Real.pi * K * (c * (1 / Real.log (rr x) - 1 / Real.log (rr x) ^ 2) / rr x ^ 2))
  ∧ (∀ c : ℝ, 0 < c → (∀ r, Real.exp 1 < r → 0 < c * (1 / Real.log r - 1 / Real.log r ^ 2) / r ^ 2)
      ∧ Tendsto (fun r => c * (1 / Real.log r - 1 / Real.log r ^ 2) / r ^ 2 * r ^ 2) atTop (𝓝 0))
  ∧ (∀ K c : ℝ, 0 < K * c → Tendsto (fun r => 4 * Real.pi * K * c * Real.log (Real.log r)) atTop atTop)

/-- p. 143, "In diesem Sinne ist also die Welt nach Newton endlich, wenn sie auch unendlich große Gesamtmasse besitzen
kann": for 2 < p < 3 and K, c > 0, the density c r^{−p} has (i) unbounded mass, the mass ∫₁^R 4πs² c s^{−p} ds of the
shell 1 ≤ r ≤ R tending to +∞ with R, while (ii) the radial solution `radSol K c p` of (1) (`Eq1` (ii)) tends to 0;
(iii) Gauss's law: for r > 0, r² times the derivative of `radSol K c p` at r is K times the mass ∫₀^r 4πs² c s^{−p} ds
inside r. -/
def EqMass143 : Prop :=
  ∀ K c p : ℝ, 0 < K → 0 < c → 2 < p → p < 3 →
    Tendsto (fun R => ∫ s in (1 : ℝ)..R, 4 * Real.pi * s ^ 2 * (c * s ^ (-p))) atTop atTop
    ∧ Tendsto (radSol K c p) atTop (𝓝 0)
    ∧ ∀ r : ℝ, 0 < r →
      r ^ 2 * deriv (radSol K c p) r = K * ∫ s in (0 : ℝ)..r, 4 * Real.pi * s ^ 2 * (c * s ^ (-p))

/-- p. 143, "Wendet man das Boltzmannsche Verteilungsgesetz für Gasmoleküle auf die Sterne an … so folgt, daß das
Newtonsche Sternsystem überhaupt nicht existieren könne. Denn der endlichen Potentialdifferenz zwischen dem Mittelpunkt
und dem räumlich Unendlichen entspricht ein endliches Verhältnis der Dichte. Ein Verschwinden der Dichte im Unendlichen
zieht also ein Verschwinden der Dichte im Mittelpunkt nach sich": for the density `boltz ρc β φc φ` and a nontrivial
filter l on the points, the approach to spatial infinity among them (`spatialInf_neBot`), if φ → φ_∞ along l, (i) the
density tends to ρ_c exp(−β(φ_∞ − φ_c)) along l, (ii) the ratio exp(−β(φ_∞ − φ_c)) is positive and finite, and (iii) if
the density tends to 0 along l, then ρ_c = 0 and the density is 0 at every point; (iv) at every point where φ = φ_c (at
the centre, by the choice of φ_c), the density is ρ_c. -/
def EqBoltz143 : Prop :=
  ∀ (ρc β φc φinf : ℝ) (φ : Pt → ℝ) (l : Filter Pt), l.NeBot → Tendsto φ l (𝓝 φinf) →
    Tendsto (boltz ρc β φc φ) l (𝓝 (ρc * Real.exp (-β * (φinf - φc))))
    ∧ 0 < Real.exp (-β * (φinf - φc))
    ∧ (Tendsto (boltz ρc β φc φ) l (𝓝 0) → ρc = 0 ∧ ∀ x, boltz ρc β φc φ x = 0)
    ∧ ∀ x₀, φ x₀ = φc → boltz ρc β φc φ x₀ = ρc

/-- p. 144, "An die Stelle der Poissonschen Gleichung setzen wir (2) wobei λ eine universelle Konstante bedeutet. Ist ρ₀
die (gleichmäßige) Dichte einer Massenverteilung, so ist (3) eine Lösung der Gleichung (2)": (i) for λ ≠ 0 the constant
field (3) satisfies (2) with ρ = ρ₀ at every point, and (ii) it is the only constant that does; (iii) for λ = 0, that is
for (1), with Kρ₀ ≠ 0 no constant does, while the radial field (2π/3)Kρ₀ r² satisfies (1) and is unbounded; (iv) "Denkt
man sich, ohne an der mittleren Verteilungsdichte etwas zu ändern, die Materie örtlich ungleichmäßig verteilt, so wird
sich über den konstanten φ-Wert der Gleichung (3) ein zusätzliches φ überlagern" (the setting; the zero mean of σ is not
encoded): for λ ≠ 0 the field (3) + ψ satisfies (2) at y for ρ = ρ₀ + σ if and only if Δψ − λψ = 4πKσ there (an equation
of fields for ψ C² near y; otherwise through the totalized derivatives), and then Δψ − 4πKσ = λψ at y: the defect of
Newton's equation for the extra field is the term λψ of "je kleiner λφ gegenüber 4πKρ ist" (printed λ_φ); (v) "welches
in der Nähe dichterer Massen einem Newtonschen Felde um so ähnlicher ist": for λ = μ², μ > 0, the field −KM e^{−μr}/r
(its exterior equation and the bound only) satisfies (2) with ρ = 0 at every point with r ≠ 0 and differs there from
Newton's −KM/r by at most |KM| μ; (vi) "ohne daß für dies Gleichgewicht innere Kräfte der Materie (Druck) nötig wären":
the force −∂φ/∂x_σ of the field (3) is 0 at every point (the print's claim for λ ≠ 0; at λ = 0 `phi3` is the placeholder
0). -/
def Eq3 : Prop :=
  (∀ (K lam ρ₀ : ℝ) (y : Pt), lam ≠ 0 → lhs2 lam (fun _ => phi3 K lam ρ₀) y = 4 * Real.pi * K * ρ₀)
  ∧ (∀ (K lam ρ₀ a : ℝ) (y : Pt), lam ≠ 0 →
      (lhs2 lam (fun _ => a) y = 4 * Real.pi * K * ρ₀ ↔ a = phi3 K lam ρ₀))
  ∧ (∀ K ρ₀ : ℝ, K * ρ₀ ≠ 0 →
      (∀ (a : ℝ) (y : Pt), lap3 (fun _ => a) y ≠ 4 * Real.pi * K * ρ₀)
      ∧ (∀ y : Pt, lap3 (fun z => 2 * Real.pi / 3 * K * ρ₀ * rr z ^ 2) y = 4 * Real.pi * K * ρ₀)
      ∧ ¬ ∃ M : ℝ, ∀ z : Pt, |2 * Real.pi / 3 * K * ρ₀ * rr z ^ 2| ≤ M)
  ∧ (∀ (K lam ρ₀ : ℝ) (ψ σ : Pt → ℝ) (y : Pt), lam ≠ 0 →
      (lhs2 lam (fun z => phi3 K lam ρ₀ + ψ z) y = 4 * Real.pi * K * (ρ₀ + σ y)
        ↔ lhs2 lam ψ y = 4 * Real.pi * K * σ y)
      ∧ (lhs2 lam ψ y = 4 * Real.pi * K * σ y → lap3 ψ y - 4 * Real.pi * K * σ y = lam * ψ y))
  ∧ (∀ (K M μ : ℝ) (x : Pt), 0 < μ → rr x ≠ 0 →
      lhs2 (μ ^ 2) (fun z => -K * M * Real.exp (-μ * rr z) / rr z) x = 0
      ∧ |-K * M * Real.exp (-μ * rr x) / rr x - -K * M / rr x| ≤ |K * M| * μ)
  ∧ (∀ (K lam ρ₀ : ℝ) (σ : Fin 4) (y : Pt), -pd (fun _ => phi3 K lam ρ₀) σ y = 0)

/-- p. 145, "Nach der allgemeinen Relativitätstheorie ist der (negative) Impuls durch die drei ersten Komponenten, die
Energie durch die letzte Komponente des mit √−g multiplizierten kovarianten Tensors (4) gegeben, wobei wie stets (5)
gesetzt ist. In dem besonders übersichtlichen Falle, daß das Koordinatensystem so gewählt werden kann, daß das
Gravitationsfeld in jedem Punkte räumlich isotrop ist, hat man einfacher ds² = −A(dx₁² + dx₂² + dx₃²) + B dx₄². Ist
gleichzeitig noch √−g = 1 = √(A³B), so erhält man für kleine Geschwindigkeiten in erster Näherung aus (4) für die
Impulskomponenten m A/√B dx₁/dx₄ … und für die Energie (im Fall der Ruhe) m√B": for fields A, B and a point y, with
a = A y and b = B y, (i) −g = a³b for `gIso A B`, so √−g = √(a³b) at y; (ii) (5) for `gIso A B` is the isotropic ds²;
(iii) for a, b > 0 and b − a|v|² > 0, `uIso a b v` satisfies g_μν u_μ u_ν = 1 and u_i/u₄ = v_i (it is dx/ds for
dx_i/dx₄ = v_i), and its components of (4) are −m√(a³b) a v_i/√(b − a|v|²) (i = 1, 2, 3) and m√(a³b) b/√(b − a|v|²);
(iv) for a, b > 0, along dx_i/dx₄ = εw_i, the negative of the i-th component of (4) has the derivative
m√(a³b) a w_i/√b at ε = 0, which is the printed m a/√b w_i when a³b = 1; (v) at rest the fourth component of (4) is
m√(a³b) √b, which is m√b when a³b = 1. -/
def Eq4 : Prop :=
  ∀ (A B : Pt → ℝ) (m : ℝ) (y : Pt),
    (-(gIso A B y).det = A y ^ 3 * B y ∧ sqrtg (gIso A B) y = Real.sqrt (A y ^ 3 * B y))
    ∧ (∀ dx : Fin 4 → ℝ, ds5 (gIso A B) y dx = -A y * (dx 0 ^ 2 + dx 1 ^ 2 + dx 2 ^ 2) + B y * dx 3 ^ 2)
    ∧ (0 < A y → 0 < B y → ∀ v : Fin 3 → ℝ, 0 < B y - A y * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) →
        ds5 (gIso A B) y (uIso (A y) (B y) v) = 1
        ∧ (∀ i : Fin 3, uIso (A y) (B y) v i.castSucc / uIso (A y) (B y) v 3 = v i)
        ∧ (∀ i : Fin 3, P4 (gIso A B) m y (uIso (A y) (B y) v) i.castSucc
            = -(m * Real.sqrt (A y ^ 3 * B y) * A y * v i
                / Real.sqrt (B y - A y * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2))))
        ∧ P4 (gIso A B) m y (uIso (A y) (B y) v) 3
            = m * Real.sqrt (A y ^ 3 * B y) * B y / Real.sqrt (B y - A y * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)))
    ∧ (0 < A y → 0 < B y → ∀ (w : Fin 3 → ℝ) (i : Fin 3),
        HasDerivAt (fun ε : ℝ => -P4 (gIso A B) m y (uIso (A y) (B y) (ε • w)) i.castSucc)
          (m * Real.sqrt (A y ^ 3 * B y) * A y / Real.sqrt (B y) * w i) 0
        ∧ (A y ^ 3 * B y = 1 →
          HasDerivAt (fun ε : ℝ => -P4 (gIso A B) m y (uIso (A y) (B y) (ε • w)) i.castSucc)
            (m * (A y / Real.sqrt (B y)) * w i) 0))
    ∧ (0 < A y → 0 < B y →
        P4 (gIso A B) m y (uIso (A y) (B y) 0) 3 = m * Real.sqrt (A y ^ 3 * B y) * Real.sqrt (B y)
        ∧ (A y ^ 3 * B y = 1 → P4 (gIso A B) m y (uIso (A y) (B y) 0) 3 = m * Real.sqrt (B y)))

/-- pp. 145–146, "Aus den Ausdrücken des Impulses folgt, daß m A/√B die Rolle der trägen Masse spielt. Da m eine dem
Massenpunkt unabhängig von seiner Lage eigentümliche Konstante ist, so kann dieser Ausdruck unter Wahrung der
Determinantenbedingung im räumlich Unendlichen nur dann verschwinden, wenn A zu null herabsinkt, während B ins
Unendliche anwächst … Diese Forderung bringt es auch mit sich, daß die potentielle Energie m√B des Punktes im
Unendlichen unendlich groß wird": (i) for A > 0 with A³B = 1, m A/√B = m A²√A (= m A^{5/2}); (ii) along any filter
l, for m > 0 and values A > 0, B with A³B = 1 eventually, m A/√B → 0 if and only if A → 0, and then B → +∞ and
m√B → +∞; (iii) p. 147, "diese aber unterscheiden sich nur wenig von den angegebenen postulierten Werten für das
räumlich Unendliche … und zwar eine beinahe gleich große": m A/√B → m as (A, B) → (1, 1). -/
def EqInert145 : Prop :=
  (∀ m A B : ℝ, 0 < A → A ^ 3 * B = 1 → m * A / Real.sqrt B = m * A ^ 2 * Real.sqrt A)
  ∧ (∀ {ι : Type} (l : Filter ι) (m : ℝ) (A B : ι → ℝ), 0 < m → (∀ᶠ i in l, 0 < A i ∧ A i ^ 3 * B i = 1) →
      (Tendsto (fun i => m * A i / Real.sqrt (B i)) l (𝓝 0) ↔ Tendsto A l (𝓝 0))
      ∧ (Tendsto A l (𝓝 0) → Tendsto B l atTop ∧ Tendsto (fun i => m * Real.sqrt (B i)) l atTop))
  ∧ ∀ m : ℝ, Tendsto (fun AB : ℝ × ℝ => m * AB.1 / Real.sqrt AB.2) (𝓝 (1, 1)) (𝓝 m)

/-- p. 146, "Der kontravariante Energietensor T^μν der ponderabeln Materie ist nämlich gegeben durch (5) wobei ρ die
natürlich gemessene Dichte der Materie bedeutet. Bei geeignet gewähltem Koordinatensystem sind die
Sterngeschwindigkeiten sehr klein gegenüber der Lichtgeschwindigkeit. Man kann daher ds durch √g₄₄ dx₄ ersetzen.
Daran erkennt man, daß alle Komponenten von T^μν gegenüber der letzten Komponente T⁴⁴ sehr klein sein müssen": (i)
the second (5) is (58) of the Grundlage with the pressure 0 (leg 35's `T58`), at every point; (ii) for the components
u = `uIso a b v`, T^μν = T⁴⁴ v_μ v_ν with v₄ = 1, exactly, whatever ds: T^{i4} = T⁴⁴ v_i and T^{ij} = T⁴⁴ v_i v_j; (iii)
at rest (b > 0) u = (0, 0, 0, 1/√b), that is ds = √g₄₄ dx₄, T⁴⁴ = ρ/b, and every other component is 0. -/
def Eq5b : Prop :=
  (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ρ : Pt → ℝ) (u : Fin 4 → Pt → ℝ) (μ ν : Fin 4) (y : Pt),
      T58 g (fun _ => 0) ρ u μ ν y = T5b (ρ y) (fun α => u α y) μ ν)
  ∧ (∀ (a b ρ : ℝ) (v : Fin 3 → ℝ) (μ ν : Fin 4),
      T5b ρ (uIso a b v) μ ν = T5b ρ (uIso a b v) 3 3 * ![v 0, v 1, v 2, 1] μ * ![v 0, v 1, v 2, 1] ν)
  ∧ (∀ a b ρ : ℝ, 0 < b →
      uIso a b 0 = ![0, 0, 0, 1 / Real.sqrt b] ∧ T5b ρ (uIso a b 0) 3 3 = ρ / b
      ∧ ∀ μ ν : Fin 4, (μ, ν) ≠ (3, 3) → T5b ρ (uIso a b 0) μ ν = 0)

/-- p. 147, "a) Man fordert, wie beim Planetenproblem, daß im räumlich Unendlichen die g_μν sich bei passend gewähltem
Bezugssystem den Werten [the array] nähern": (i) at every point the array is the constant field (4) of the Grundlage
(leg 25's `flatMetric`) and the isotropic field `gIso` with A = B = 1, and √−g = 1 there; (ii) "Wenn nur ein einziger
Massenpunkt vorhanden wäre, so besäße er nach dieser Auffassungsweise Trägheit": in this field, for |v| < 1, the
momentum components (the negatives of the first three components of (4)) are m v_i/√(1 − |v|²), with the inertia m,
and the fourth component at rest is m. -/
def EqArray147 : Prop :=
  (∀ y : Pt, flatMetric y = !![-1, 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1]
      ∧ flatMetric y = gIso (fun _ => 1) (fun _ => 1) y ∧ sqrtg flatMetric y = 1)
  ∧ ∀ (m : ℝ) (y : Pt) (v : Fin 3 → ℝ), v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < 1 →
      (∀ i : Fin 3, -P4 flatMetric m y (uIso 1 1 v) i.castSucc
        = m * v i / Real.sqrt (1 - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)))
      ∧ P4 flatMetric m y (uIso 1 1 0) 3 = m

end Einstein1917.Kosmologie
