import EinsteinFormal.Gravitationswellen1918.Defs42

/-!
# Statements: *Über Gravitationswellen* (1918), § 4, pp. 161–164, leg 42

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1918, 154–167 (Gesamtsitzung of 14
February 1918, communicated 31 January). § 4 "Die Emission von Gravitationswellen durch mechanische Systeme": every
display of pp. 162–164 up to the heading of § 5, (7a), ∫T₂₃ dV₀, the two momentum rows, their integrated sum, the energy
row, its integrated form and ∫T₂₃ dV₀ = ½ d²/dx₄² {…} (p. 162), (22)–(27) and the bracket of the formal problem (p.
163), (28), (29), (30) (p. 164), as printed, with the sentences between them, and the first paragraph of § 4 (p. 161),
quoted, in whole or in part, in the docstrings or below among what is not formalized.

Readings, stated once (those of legs 39–41 hold):
* Space and time. dV₀ is the volume of `Sp` (ℝ³ with its Euclidean norm); the point (x₀, y₀, z₀, t) is `pt3 x t`, in
  leg 41's convention: Lean's fourth coordinate is the real time t, x₄ = it, ∂/∂x₄ = (1/i) ∂/∂t (`pdx`), and the
  components with one index 4 are imaginary. d/dx₄ of a function of the time alone is (1/i) d/dt (`dx4`).
* "ein isoliertes mechanisches System": `isoSys T a`, the T_μν C³ (three time derivatives of 𝔍 are used), symmetric,
  and 0 outside |x| ≤ a at every time. The "Impulsgleichungen" and the "Energiegleichung" are `divT T μ = 0` for
  μ = 1, 2, 3 and μ = 4. Both momentum rows of p. 162 end in "= σ" as printed; σ is no quantity of the paper and the
  integrated row needs 0, so they are read with 0 (`EqMom162` (iv): a constant σ there is 0 for an isolated system).
  "die negative Dichte (−ρ) der Materie": T₄₄ = −ρ with ρ real.
* (7a) is the definition of γ′_μν far from the system (`far7a`); its justification, "Die letztgenannte Beschränkung
  bringt es mit sich", is `EqFar162`, an error bound against (7) (`ret7`, the integral that leg 39 did not formalize).
* "nur die Komponenten γ′₂₃ und ½(γ′₂₂ − γ′₃₃) zu bilden": by leg 41's `EqTypes161` (i) the t_μσ of a wave along x₁
  are those of these two components. The wave of (25), (26) is `wave27`, their right sides `prof` taken at t − x₁ ("bei
  großem R in der Nähe der x-Achse auch Funktionen von t − x") with R kept in the factor 1/R.
* "über alle Richtungen des Raumes" gemittelt: `dmean`, the mean over the unit ball of f at x/|x|; `Eq30` (i) shows that
  it is 1 for the constant 1 and unchanged by every orthogonal map.
* "Kugelsymmetrie": ρ(Qx, t) = ρ(x, t) for every rotation Q (QᵀQ = 1, det Q = 1) at every time.
* The factors. (16) as printed has 1/4ϰ where (9) gives 1/2ϰ (leg 41, `Eq16` (i)); (27) and (30) as printed are the
  values with 1/4ϰ, ϰ/64π²R² and ϰ/80π. The statements give the values (9) gives, ϰ/32π²R² and ϰ/40π, and the printed
  ones as controls (`Eq27` (iii), `Eq29` (i), `Eq30` (iv)).
* The earlier paper is Einstein, Sitzungsberichte 1916, 688–696; its formulas enter `EqEarlier164` as formulas only.

Not formalized here: "dessen Schwerpunkt dauernd mit dem Koordinatenursprung zusammenfalle" (not used by (22)–(30));
"Wir fragen nach den in Richtung der positiven x-Achse von dem System gesandten Gravitationswellen" beyond `Eq27`; "in
einer von M. Laue ersonnenen Weise" (the attribution); "𝔍_μν sind die Komponenten des (zeitlich variabeln)
Trägheitsmomentes des materiellen Systems" (the name); S as "die Dichte der in der Richtung (α₁, α₂, α₃) von dem
mechanischen System radial nach außen fließenden Gravitationsstrahlung" beyond `Eq29` (v); 4πR²S̄ as "der Energieverlust
pro Zeiteinheit des mechanischen Systems durch Gravitationswellen" (no balance of energy is formalized); "Bereits in der
früheren Abhandlung ist betont geworden, daß das Endergebnis dieser Betrachtung, welches einen Energieverlust der Körper
infolge der thermischen Agitation verlangen würde, Zweifel an der allgemeinen Gültigkeit der Theorie hervorrufen muß. Es
scheint, daß eine vervollkommnete Quantentheorie eine Modifikation auch der Gravitationstheorie wird bringen müssen."
-/

namespace Einstein1918.Gravitationswellen

open Matrix Finset MeasureTheory
open Einstein1915.Nov4 (Pt)
open Einstein1916.Grundlage (delta)

/-- pp. 161–162, (7a), "Wir betrachten ein isoliertes mechanisches System … Die in demselben vor sich gehenden
Veränderungen seien so langsam und dessen räumliche Ausdehnung sei so gering, daß die dem Abstand irgend zweier
materieller Punkte des Systems entsprechende Lichtzeit als unendlich kurz betrachtet werden kann. … Die letztgenannte
Beschränkung bringt es mit sich, daß wir für genügend großen Abstand R eines Aufpunktes vom Koordinatenursprung an die
Stelle von (7) die Gleichung γ′_μν = −ϰ/2πR ∫T_μν(x₀, y₀, z₀, t − R) dV₀ (7a) setzen dürfen" (2₀ as printed for z₀): for
T_μν C¹ and 0 for |x₀| > a ≥ 0 at every time, with |T_μν| ≤ M₀ and |∂T_μν/∂t| ≤ M₁ everywhere, at a point x at distance
R > a from the origin, |(7) − (7a)| ≤ |ϰ|/2π · V_a · (M₀ a/(R(R − a)) + M₁ a/R), V_a the volume of the ball of radius a.
Against the bound |ϰ| V_a M₀/2πR of (7a), the first term vanishes as R grows, and the second is a M₁/M₀ times it: the
light time across the system times the rate at which the T_μν change. -/
def EqFar162 : Prop :=
  ∀ (κ a M₀ M₁ R t : ℝ) (T : Fin 4 → Fin 4 → Pt → ℂ) (μ ν : Fin 4) (x : Sp),
    ContDiff ℝ 1 (T μ ν) → (∀ (x₀ : Sp) (s : ℝ), a < ‖x₀‖ → T μ ν (pt3 x₀ s) = 0) →
    (∀ y, ‖T μ ν y‖ ≤ M₀) → (∀ y, ‖pdc (T μ ν) 3 y‖ ≤ M₁) → 0 ≤ a → ‖x‖ = R → a < R →
      ‖ret7 κ T μ ν x t - far7a κ T R μ ν t‖
        ≤ |κ| / (2 * Real.pi) * (volume (Metric.closedBall (0 : Sp) a)).toReal
          * (M₀ * a / (R * (R - a)) + M₁ * a / R)

/-- p. 162, "Die auf der rechten Seite von (7a) auftretenden Raumintegrale lassen sich in einer von M. Laue ersonnenen
Weise umformen. Wir wollen hier nur die Berechnung des Integrals ∫T₂₃ dV₀ ausführlich angeben. Multipliziert man die
beiden Impulsgleichungen ∂T₂₁/∂x₁ + ∂T₂₂/∂x₂ + ∂T₂₃/∂x₃ + ∂T₂₄/∂x₄ = σ, ∂T₃₁/∂x₁ + ∂T₃₂/∂x₂ + ∂T₃₃/∂z₃ +
∂T₃₄/∂x₄ = σ mit ½x₃ bzw. ½x₂, integriert beide über das ganze materielle System und addiert sie dann, so erhält man
nach einfacher Umformung durch partielle Integration −∫T₂₃ dV₀ + ½ d/dx₄ {∫(x₃T₂₄ + x₂T₃₄) dV₀} = 0" (σ and ∂z₃ as
printed, for 0 and ∂x₃): for an isolated system, (i) for every μ and every spatial j, ∫ x_j Σ_ν ∂T_μν/∂x_ν dV₀ =
−∫T_μj dV₀ + d/dx₄ ∫x_j T_μ4 dV₀ (the partial integration, without the equations of motion); (ii) the two momentum rows
multiplied by ½x₃ and ½x₂, integrated and added, give −∫T₂₃ dV₀ + ½ d/dx₄ {∫(x₃T₂₄ + x₂T₃₄) dV₀}; (iii) with the two
momentum equations (right sides 0) this is 0, the printed row; (iv) if Σ_ν ∂T_μν/∂x_ν = σ everywhere for a constant σ,
then σ = 0. -/
def EqMom162 : Prop :=
  (∀ (T : Fin 4 → Fin 4 → Pt → ℂ) (a : ℝ), isoSys T a → ∀ μ j : Fin 4, j ≠ 3 → ∀ t : ℝ,
    vint (fun y => (y j : ℂ) * divT T μ y) t = -vint (T μ j) t + dx4 (vint fun y => (y j : ℂ) * T μ 3 y) t)
  ∧ (∀ (T : Fin 4 → Fin 4 → Pt → ℂ) (a : ℝ), isoSys T a → ∀ t : ℝ,
      vint (fun y => 1 / 2 * (y 2 : ℂ) * divT T 1 y) t + vint (fun y => 1 / 2 * (y 1 : ℂ) * divT T 2 y) t
        = -vint (T 1 2) t + 1 / 2 * dx4 (vint fun y => (y 2 : ℂ) * T 1 3 y + (y 1 : ℂ) * T 2 3 y) t)
  ∧ (∀ (T : Fin 4 → Fin 4 → Pt → ℂ) (a : ℝ), isoSys T a → (∀ y, divT T 1 y = 0) → (∀ y, divT T 2 y = 0) →
      ∀ t : ℝ, -vint (T 1 2) t + 1 / 2 * dx4 (vint fun y => (y 2 : ℂ) * T 1 3 y + (y 1 : ℂ) * T 2 3 y) t = 0)
  ∧ ∀ (T : Fin 4 → Fin 4 → Pt → ℂ) (a : ℝ) (μ : Fin 4) (σ : ℂ), isoSys T a → (∀ y, divT T μ y = σ) → σ = 0

/-- p. 162, "Das letztere Integral formen wir wieder mittels der Energiegleichung ∂T₄₁/∂x₁ + ∂T₄₂/∂x₂ + ∂T₄₃/∂x₃ +
∂T₄₄/∂x₄ = 0 um, indem wir diese mit ½x₂x₃ multiplizieren, abermals integrieren und durch partielle Integration
umformen. Wir erhalten −½ ∫(x₃T₄₂ + x₂T₄₃) dV₀ + ½ d/dx₄ {∫x₂x₃T₄₄ dV₀} = 0": for an isolated system, (i) the energy row
multiplied by ½x₂x₃ and integrated is the left side of the printed row; (ii) with the energy equation it is 0. -/
def EqEnergy162 : Prop :=
  (∀ (T : Fin 4 → Fin 4 → Pt → ℂ) (a : ℝ), isoSys T a → ∀ t : ℝ,
    vint (fun y => 1 / 2 * (y 1 : ℂ) * (y 2 : ℂ) * divT T 3 y) t
      = -(1 / 2) * vint (fun y => (y 2 : ℂ) * T 3 1 y + (y 1 : ℂ) * T 3 2 y) t
        + 1 / 2 * dx4 (vint fun y => (y 1 : ℂ) * (y 2 : ℂ) * T 3 3 y) t)
  ∧ ∀ (T : Fin 4 → Fin 4 → Pt → ℂ) (a : ℝ), isoSys T a → (∀ y, divT T 3 y = 0) → ∀ t : ℝ,
      -(1 / 2) * vint (fun y => (y 2 : ℂ) * T 3 1 y + (y 1 : ℂ) * T 3 2 y) t
        + 1 / 2 * dx4 (vint fun y => (y 1 : ℂ) * (y 2 : ℂ) * T 3 3 y) t = 0

/-- pp. 162–163, "Setzt man dies in obige Gleichung ein, so erhält man ∫T₂₃ dV₀ = ½ d²/dx₄² {∫x₂x₃T₄₄ dV₀}, oder da
d²/dx₄² durch −d²/dt², T₄₄ durch die negative Dichte (−ρ) der Materie zu ersetzen ist: ∫T₂₃ dV₀ = ½ 𝔍̈₂₃ (22). Dabei
ist zur Abkürzung 𝔍_μν = ∫x_μ x_ν ρ dV₀ (23) gesetzt … Auf analogem Wege erhält man ∫(T₂₂ − T₃₃) dV₀ =
½(𝔍̈₂₂ − 𝔍̈₃₃) (24)": for an isolated system with the momentum and energy equations, (i) ∫T₂₃ dV₀ =
½ d²/dx₄² {∫x₂x₃T₄₄ dV₀}; (ii) d²/dx₄² is −d²/dt² on every function of the time; and with T₄₄ = −ρ, ρ real, (iii) (22),
(iv) (24), and (v) beyond the print, ∫T_ij dV₀ = ½ 𝔍̈_ij for all i, j = 1, 2, 3. -/
def Eq22 : Prop :=
  (∀ (T : Fin 4 → Fin 4 → Pt → ℂ) (a : ℝ), isoSys T a → (∀ μ y, divT T μ y = 0) → ∀ t : ℝ,
    vint (T 1 2) t = 1 / 2 * dx4 (dx4 (vint fun y => (y 1 : ℂ) * (y 2 : ℂ) * T 3 3 y)) t)
  ∧ (∀ (f : ℝ → ℂ) (t : ℝ), dx4 (dx4 f) t = -deriv (deriv f) t)
  ∧ ∀ (T : Fin 4 → Fin 4 → Pt → ℂ) (ρ : Pt → ℝ) (a : ℝ), isoSys T a → (∀ μ y, divT T μ y = 0) →
      (∀ y, T 3 3 y = -(ρ y : ℂ)) → ∀ t : ℝ,
        vint (T 1 2) t = ((1 / 2 * deriv (deriv (Jm ρ 1 2)) t : ℝ) : ℂ)
        ∧ vint (fun y => T 1 1 y - T 2 2 y) t
            = ((1 / 2 * (deriv (deriv (Jm ρ 1 1)) t - deriv (deriv (Jm ρ 2 2)) t) : ℝ) : ℂ)
        ∧ ∀ i j : Fin 3, vint (T i.castSucc j.castSucc) t = ((1 / 2 * deriv (deriv (Jm ρ i j)) t : ℝ) : ℂ)

/-- p. 163, "Aus (7a) ergibt sich auf Grund von (22) und (24) γ′₂₃ = −ϰ/4πR · 𝔍̈₂₃ (25), (γ′₂₂ − γ′₃₃)/2 =
−ϰ/4πR · (𝔍̈₂₂ − 𝔍̈₃₃)/2 (26). Die 𝔍_μν sind nach (7a), (22), (24) für die Zeit t − R zu nehmen": for an isolated
system with the momentum and energy equations and T₄₄ = −ρ, γ′₂₃ and (γ′₂₂ − γ′₃₃)/2 of (7a) at the time t are the
right sides of (25) and (26) with the 𝔍̈ at t − R. -/
def Eq25 : Prop :=
  ∀ (T : Fin 4 → Fin 4 → Pt → ℂ) (ρ : Pt → ℝ) (κ a R : ℝ), isoSys T a → (∀ μ y, divT T μ y = 0) →
    (∀ y, T 3 3 y = -(ρ y : ℂ)) → ∀ t : ℝ,
      far7a κ T R 1 2 t = prof κ R ρ 1 2 (t - R)
      ∧ (far7a κ T R 1 1 t - far7a κ T R 2 2 t) / 2 = (prof κ R ρ 1 1 (t - R) - prof κ R ρ 2 2 (t - R)) / 2

/-- p. 163, "… also Funktionen von t − R, oder bei großem R in der Nähe der x-Achse auch Funktionen von t − x. (25),
(26) stellen also Gravitationswellen dar, deren Energiefluß längs der x-Achse gemäß (16) die Dichte t₄₁/i =
ϰ/64π²R² [((𝔍⃛₂₂ − 𝔍⃛₃₃)/2)² + 𝔍⃛₂₃²] (27) besitzt": (i) for a, b differentiable at t − x₁, t₄₁/i of (9) for the
wave along x₁ with (γ′₂₂ − γ′₃₃)/2 = a(t − x₁) and γ′₂₃ = b(t − x₁) is 1/2ϰ (a′² + b′²); (ii) for ρ C³ and 0 outside
|x| ≤ a at every time, t₄₁/i of (9) for the wave of (25), (26) in t − x₁ is ϰ/32π²R² [((𝔍⃛₂₂ − 𝔍⃛₃₃)/2)² + 𝔍⃛₂₃²] at
t − x₁; (iii) the printed (27), with 64π²R², holds there exactly when the bracket is 0. -/
def Eq27 : Prop :=
  (∀ (κ : ℝ) (a b : ℝ → ℂ) (y : Pt), κ ≠ 0 → DifferentiableAt ℝ a (y 3 - y 0) → DifferentiableAt ℝ b (y 3 - y 0) →
    t9x (waveTT a b) κ 3 0 y / Complex.I
      = 1 / (2 * (κ : ℂ)) * (deriv a (y 3 - y 0) ^ 2 + deriv b (y 3 - y 0) ^ 2))
  ∧ ∀ (ρ : Pt → ℝ) (a κ R : ℝ), ContDiff ℝ 3 ρ → (∀ (x : Sp) (s : ℝ), a < ‖x‖ → ρ (pt3 x s) = 0) → κ ≠ 0 →
      R ≠ 0 → ∀ y : Pt,
        t9x (wave27 κ R ρ) κ 3 0 y / Complex.I
          = ((κ / (32 * Real.pi ^ 2 * R ^ 2) * brk27 (J3 ρ (y 3 - y 0)) : ℝ) : ℂ)
        ∧ (t9x (wave27 κ R ρ) κ 3 0 y / Complex.I
              = ((κ / (64 * Real.pi ^ 2 * R ^ 2) * brk27 (J3 ρ (y 3 - y 0)) : ℝ) : ℂ)
            ↔ brk27 (J3 ρ (y 3 - y 0)) = 0)

/-- pp. 163–164, "Es sei A_μν ein symmetrischer Tensor (in drei Dimensionen), α_ν ein Vektor. Man sucht einen Skalar S,
der Funktion der A_μν und α_ν ist und in den A_μν ganz und homogen vom zweiten Grade, welcher Skalar für α₁ = 1,
α₂ = α₃ = 0 in ((A₂₂ − A₃₃)/2)² + A₂₃² übergeht. — Der gesuchte Skalar wird eine Funktion der Skalare Σ_μ A_μμ,
Σ_μν A²_μν, Σ_μν A_μν α_μ α_ν, Σ_μστ A_μσ A_μτ α_σ α_τ sein. Mit Rücksicht darauf, daß die beiden letzten Skalare für
α_ν = (1, 0, 0) in A₁₁ bzw. Σ_μ A²_1μ übergehen, findet man nach einiger Überlegung, daß der gesuchte Skalar ist: (28)"
(the first Σ of (28) printed without its index μ), and "Aus (27) ist ersichtlich, daß die Ausstrahlung in keiner
Richtung negativ werden kann": for symmetric A, (i) S at α = (1, 0, 0) is ((A₂₂ − A₃₃)/2)² + A₂₃², and the last two
scalars are A₁₁ and Σ_μ A²_1μ there; (ii) S is the combination with −¼, ½, ¼, ½, −1 of the five scalars of the second
degree in A made from the four, and (iii) the only combination of them that is ((A₂₂ − A₃₃)/2)² + A₂₃² at (1, 0, 0) for
every symmetric A; (iv) S(QAQᵀ, Qα) = S(A, α) for every orthogonal Q; (v) for unit α, S = ½ Σ_μν (PAP − ½ tr(PAP) P)²_μν
with P = 1 − ααᵀ, so S ≥ 0. -/
def Eq28 : Prop :=
  (∀ A : Matrix (Fin 3) (Fin 3) ℝ, Aᵀ = A →
    S28 A ![1, 0, 0] = ((A 1 1 - A 2 2) / 2) ^ 2 + A 1 2 ^ 2
    ∧ ∑ ϱ, ∑ σ, A ϱ σ * ![(1 : ℝ), 0, 0] ϱ * ![(1 : ℝ), 0, 0] σ = A 0 0
    ∧ ∑ μ, ∑ σ, ∑ τ, A μ σ * A μ τ * ![(1 : ℝ), 0, 0] σ * ![(1 : ℝ), 0, 0] τ = ∑ μ, A 0 μ ^ 2)
  ∧ (∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (α : Fin 3 → ℝ),
      S28 A α = ∑ k, ![-(1 / 4), 1 / 2, 1 / 4, 1 / 2, -1] k * inv28 A α k)
  ∧ (∀ c : Fin 5 → ℝ, (∀ A : Matrix (Fin 3) (Fin 3) ℝ, Aᵀ = A →
        ∑ k, c k * inv28 A ![1, 0, 0] k = ((A 1 1 - A 2 2) / 2) ^ 2 + A 1 2 ^ 2)
      ↔ c = ![-(1 / 4), 1 / 2, 1 / 4, 1 / 2, -1])
  ∧ (∀ (A Q : Matrix (Fin 3) (Fin 3) ℝ) (α : Fin 3 → ℝ), Qᵀ * Q = 1 → S28 (Q * A * Qᵀ) (Q *ᵥ α) = S28 A α)
  ∧ ∀ (A : Matrix (Fin 3) (Fin 3) ℝ) (α : Fin 3 → ℝ), Aᵀ = A → ∑ i, α i ^ 2 = 1 →
      S28 A α = 1 / 2 * ∑ μ, ∑ ν, ttA A α μ ν ^ 2 ∧ 0 ≤ S28 A α

/-- p. 164, "Es ist klar, daß S die Dichte der in der Richtung (α₁, α₂, α₃) von dem mechanischen System radial nach
außen fließenden Gravitationsstrahlung ist, wenn A_μν = √ϰ/8πR · 𝔍⃛_μν (29) gesetzt wird", and p. 163, "Diese kann man
durch Transformation oder kürzer durch Zurückführung auf folgende formale Aufgabe lösen": for ϰ ≥ 0, (i) with (29),
S at (1, 0, 0) is the printed (27), ϰ/64π²R² [((𝔍⃛₂₂ − 𝔍⃛₃₃)/2)² + 𝔍⃛₂₃²], and with A = √(2ϰ)/8πR · 𝔍⃛ it is
ϰ/32π²R² […], the value of `Eq27` (ii); (ii) for every unit α there is an orthogonal Q with Qα = (1, 0, 0); (iii) for
such Q, S(A, α) = ((A′₂₂ − A′₃₃)/2)² + A′₂₃² with A′ = QAQᵀ, the bracket in the frame whose x₁-axis is α; (iv) for ρ
continuous and 0 outside |x| ≤ a, the 𝔍 of the system turned by Q are Q𝔍Qᵀ; (v) for ρ C³ so are the 𝔍⃛, and
ϰ/32π²R² times the bracket of (27) for the turned system is S(√(2ϰ)/8πR · 𝔍⃛, α) for the direction α = Qᵀ(1, 0, 0). -/
def Eq29 : Prop :=
  (∀ (κ R : ℝ) (K : Matrix (Fin 3) (Fin 3) ℝ), 0 ≤ κ → Kᵀ = K →
    S28 ((Real.sqrt κ / (8 * Real.pi * R)) • K) ![1, 0, 0] = κ / (64 * Real.pi ^ 2 * R ^ 2) * brk27 K
    ∧ S28 ((Real.sqrt (2 * κ) / (8 * Real.pi * R)) • K) ![1, 0, 0] = κ / (32 * Real.pi ^ 2 * R ^ 2) * brk27 K)
  ∧ (∀ α : Fin 3 → ℝ, ∑ i, α i ^ 2 = 1 → ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, Qᵀ * Q = 1 ∧ Q *ᵥ α = ![1, 0, 0])
  ∧ (∀ (A Q : Matrix (Fin 3) (Fin 3) ℝ) (α : Fin 3 → ℝ), Aᵀ = A → Qᵀ * Q = 1 → Q *ᵥ α = ![1, 0, 0] →
      S28 A α = brk27 (Q * A * Qᵀ))
  ∧ (∀ (ρ : Pt → ℝ) (a t : ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ), Continuous ρ →
      (∀ (x : Sp) (s : ℝ), a < ‖x‖ → ρ (pt3 x s) = 0) → Qᵀ * Q = 1 →
        Matrix.of (fun i j => Jm (turn Q ρ) i j t) = Q * Matrix.of (fun i j => Jm ρ i j t) * Qᵀ)
  ∧ ∀ (ρ : Pt → ℝ) (a t κ R : ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ), ContDiff ℝ 3 ρ →
      (∀ (x : Sp) (s : ℝ), a < ‖x‖ → ρ (pt3 x s) = 0) → Qᵀ * Q = 1 → 0 ≤ κ →
        J3 (turn Q ρ) t = Q * J3 ρ t * Qᵀ
        ∧ κ / (32 * Real.pi ^ 2 * R ^ 2) * brk27 (J3 (turn Q ρ) t)
            = S28 ((Real.sqrt (2 * κ) / (8 * Real.pi * R)) • J3 ρ t) (Qᵀ *ᵥ ![1, 0, 0])

/-- p. 164, "Mittelt man S bei Festhaltung der A_μν über alle Richtungen des Raumes, so erhält man die mittlere Dichte
S̄ der Ausstrahlung. Das mit 4πR² multiplizierte S̄ endlich ist der Energieverlust pro Zeiteinheit des mechanischen
Systems durch Gravitationswellen. Die Rechnung ergibt 4πR²S̄ = ϰ/80π [Σ_μν 𝔍⃛²_μν − ⅓(Σ_μ 𝔍⃛_μμ)²] (30)": (i) the mean
over all directions is 1 for the constant 1 and unchanged when f is composed with an orthogonal map; (ii) the means of
α_i α_j, α₁⁴ and α₁²α₂² are δ_ij/3, 1/5 and 1/15; (iii) for symmetric A, S̄ = (Σ_μν A²_μν − ⅓(Σ_μ A_μμ)²)/5; (iv) for
ϰ ≥ 0, R ≠ 0 and symmetric 𝔍⃛, with (29) 4πR²S̄ is the printed (30), with A = √(2ϰ)/8πR · 𝔍⃛ it is ϰ/40π […], and for
ϰ = 8πG that is G/5 […]. -/
def Eq30 : Prop :=
  (dmean (fun _ => 1) = 1
    ∧ ∀ (f : Sp → ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ), Qᵀ * Q = 1 → dmean (fun α => f (orthE Q α)) = dmean f)
  ∧ (∀ i j : Fin 3, dmean (fun α => α i * α j) = if i = j then 1 / 3 else 0)
  ∧ dmean (fun α => α 0 ^ 4) = 1 / 5 ∧ dmean (fun α => α 0 ^ 2 * α 1 ^ 2) = 1 / 15
  ∧ (∀ A : Matrix (Fin 3) (Fin 3) ℝ, Aᵀ = A → dmean (fun α => S28 A ⇑α) = brk30 A / 5)
  ∧ ∀ (κ R G : ℝ) (K : Matrix (Fin 3) (Fin 3) ℝ), 0 ≤ κ → R ≠ 0 → Kᵀ = K →
      4 * Real.pi * R ^ 2 * dmean (fun α => S28 ((Real.sqrt κ / (8 * Real.pi * R)) • K) ⇑α)
          = κ / (80 * Real.pi) * brk30 K
      ∧ 4 * Real.pi * R ^ 2 * dmean (fun α => S28 ((Real.sqrt (2 * κ) / (8 * Real.pi * R)) • K) ⇑α)
          = κ / (40 * Real.pi) * brk30 K
      ∧ (κ = 8 * Real.pi * G → κ / (40 * Real.pi) * brk30 K = G / 5 * brk30 K)

/-- p. 164, "Man sieht an diesem Ergebnis, daß ein mechanisches System, welches dauernd Kugelsymmetrie behält, nicht
strahlen kann", and "Aus (27) ist ersichtlich, daß die Ausstrahlung in keiner Richtung negativ werden kann, also sicher
auch nicht die totale Ausstrahlung": (i) for ρ continuous, 0 outside |x| ≤ a and unchanged by every rotation at every
time, 𝔍_ij = 𝔍₁₁ δ_ij; (ii) if ρ is also C³, the bracket of (30) for the 𝔍⃛ is 0, and S = 0 in every direction for
every multiple of the 𝔍⃛; (iii) for symmetric K the bracket of (30) is ≥ 0, and 0 exactly when K is a multiple of δ;
(iv) the mean of S over all directions is ≥ 0. -/
def EqSphere164 : Prop :=
  (∀ (ρ : Pt → ℝ) (a t : ℝ), Continuous ρ → (∀ (x : Sp) (s : ℝ), a < ‖x‖ → ρ (pt3 x s) = 0) →
    (∀ Q : Matrix (Fin 3) (Fin 3) ℝ, Qᵀ * Q = 1 → Q.det = 1 → ∀ (x : Sp) (s : ℝ), ρ (pt3 (orthE Q x) s) = ρ (pt3 x s)) →
      ∀ i j : Fin 3, Jm ρ i j t = if i = j then Jm ρ 0 0 t else 0)
  ∧ (∀ (ρ : Pt → ℝ) (a t : ℝ), ContDiff ℝ 3 ρ → (∀ (x : Sp) (s : ℝ), a < ‖x‖ → ρ (pt3 x s) = 0) →
    (∀ Q : Matrix (Fin 3) (Fin 3) ℝ, Qᵀ * Q = 1 → Q.det = 1 → ∀ (x : Sp) (s : ℝ), ρ (pt3 (orthE Q x) s) = ρ (pt3 x s)) →
      brk30 (J3 ρ t) = 0 ∧ ∀ (c : ℝ) (α : Fin 3 → ℝ), ∑ i, α i ^ 2 = 1 → S28 (c • J3 ρ t) α = 0)
  ∧ (∀ K : Matrix (Fin 3) (Fin 3) ℝ, Kᵀ = K → 0 ≤ brk30 K ∧ (brk30 K = 0 ↔ ∃ j : ℝ, K = j • 1))
  ∧ ∀ A : Matrix (Fin 3) (Fin 3) ℝ, Aᵀ = A → 0 ≤ dmean (fun α => S28 A ⇑α)

/-- p. 164, "im Gegensatz zu dem durch einen Rechenfehler entstellten Ergebnis der früheren Abhandlung"
(Sitzungsberichte 1916, 688–696), beyond the print: (i) for g₂₂, g₂₃, g₃₃ differentiable at t − x₁, t₄₁/i of leg
40's t9err (with x₄ = it) for the wave along x₁ with γ′₂₂ = g₂₂, γ′₂₃ = γ′₃₂ = g₂₃, γ′₃₃ = g₃₃ (functions of t − x₁) is
1/4ϰ (g′₂₂² + 2g′₂₃² + g′₃₃²), the earlier paper's (18), while t₄₁/i of (9) is 1/2ϰ [((g′₂₂ − g′₃₃)/2)² + g′₂₃²];
(ii) with that paper's γ′_ij = −ϰ/4πR · 𝔍̈_ij it is ϰ/64π²R² (𝔍⃛₂₂² + 2𝔍⃛₂₃² + 𝔍⃛₃₃²), its (20); (iii) its (21),
ϰ/24π Σ_μν 𝔍⃛²_μν, is > 0 for 𝔍⃛ = jδ with j ≠ 0 and ϰ > 0, where the bracket of (30) is 0; (iv) the combination with 0,
0, 1, 1, −2 of the five scalars of `Eq28` is the only one that is A₂₂² + 2A₂₃² + A₃₃² at (1, 0, 0) for every symmetric
A; (v) that scalar is unchanged by orthogonal maps and has the mean (7 Σ A² + (Σ A_μμ)²)/15 over all directions, which
is ⅔ Σ A² (the factor that gives its (21) from its (20)) exactly when A is a multiple of δ. -/
def EqEarlier164 : Prop :=
  (∀ (κ : ℝ) (g22 g23 g33 : ℝ → ℂ) (y : Pt), κ ≠ 0 → DifferentiableAt ℝ g22 (y 3 - y 0) →
    DifferentiableAt ℝ g23 (y 3 - y 0) → DifferentiableAt ℝ g33 (y 3 - y 0) →
      t9errx (wave3 g22 g23 g33) κ 3 0 y / Complex.I
          = 1 / (4 * (κ : ℂ))
            * (deriv g22 (y 3 - y 0) ^ 2 + 2 * deriv g23 (y 3 - y 0) ^ 2 + deriv g33 (y 3 - y 0) ^ 2)
      ∧ t9x (wave3 g22 g23 g33) κ 3 0 y / Complex.I
          = 1 / (2 * (κ : ℂ))
            * (((deriv g22 (y 3 - y 0) - deriv g33 (y 3 - y 0)) / 2) ^ 2 + deriv g23 (y 3 - y 0) ^ 2))
  ∧ (∀ (ρ : Pt → ℝ) (a κ R : ℝ), ContDiff ℝ 3 ρ → (∀ (x : Sp) (s : ℝ), a < ‖x‖ → ρ (pt3 x s) = 0) → κ ≠ 0 →
      ∀ y : Pt, t9errx (wave3 (prof κ R ρ 1 1) (prof κ R ρ 1 2) (prof κ R ρ 2 2)) κ 3 0 y / Complex.I
        = ((κ / (64 * Real.pi ^ 2 * R ^ 2)
            * (J3 ρ (y 3 - y 0) 1 1 ^ 2 + 2 * J3 ρ (y 3 - y 0) 1 2 ^ 2 + J3 ρ (y 3 - y 0) 2 2 ^ 2) : ℝ) : ℂ))
  ∧ (∀ κ j : ℝ, 0 < κ → j ≠ 0 →
      0 < κ / (24 * Real.pi) * ∑ μ, ∑ ν, (j • (1 : Matrix (Fin 3) (Fin 3) ℝ)) μ ν ^ 2
      ∧ brk30 (j • (1 : Matrix (Fin 3) (Fin 3) ℝ)) = 0)
  ∧ (∀ c : Fin 5 → ℝ, (∀ A : Matrix (Fin 3) (Fin 3) ℝ, Aᵀ = A →
        ∑ k, c k * inv28 A ![1, 0, 0] k = A 1 1 ^ 2 + 2 * A 1 2 ^ 2 + A 2 2 ^ 2)
      ↔ c = ![0, 0, 1, 1, -2])
  ∧ ∀ A : Matrix (Fin 3) (Fin 3) ℝ, Aᵀ = A →
      (∀ α : Fin 3 → ℝ, ext20 A α = ∑ k, ![0, 0, 1, 1, -2] k * inv28 A α k)
      ∧ ext20 A ![1, 0, 0] = A 1 1 ^ 2 + 2 * A 1 2 ^ 2 + A 2 2 ^ 2
      ∧ (∀ (Q : Matrix (Fin 3) (Fin 3) ℝ) (α : Fin 3 → ℝ), Qᵀ * Q = 1 → ext20 (Q * A * Qᵀ) (Q *ᵥ α) = ext20 A α)
      ∧ dmean (fun α => ext20 A ⇑α) = (7 * ∑ μ, ∑ ν, A μ ν ^ 2 + (∑ μ, A μ μ) ^ 2) / 15
      ∧ ((7 * ∑ μ, ∑ ν, A μ ν ^ 2 + (∑ μ, A μ μ) ^ 2) / 15 = 2 / 3 * ∑ μ, ∑ ν, A μ ν ^ 2 ↔ ∃ j : ℝ, A = j • 1)

end Einstein1918.Gravitationswellen
