import EinsteinFormal.Elektrodynamik1905.Defs19

/-!
# Statements: § 10 of *Zur Elektrodynamik bewegter Körper* (1905), pp. 917–921

Same layout as legs 12–18 (`EinsteinFormal.Elektrodynamik1905.Statements18`): each statement is a `Prop`, proved in
`EinsteinFormal.Elektrodynamik1905.Proofs19`. Pages: pp. 917–921, every display of § 10, 27 rows: the law at rest (p.
917, rows 1–3), the same law in k and the transformation equations of §§ 3 and 6 (p. 918, rows 1–10), the system (A) (p.
918, rows 11–13), (A) rewritten with the force of k and the two masses (p. 919, rows 1–6), the kinetic energy W (p. 920,
row 1), A_m/A_e (p. 920, row 2), the potential difference P (p. 921, row 1) and the radius of curvature (p. 921, rows
2–3).

**The electron and its law.** "Ruht das Elektron in einer bestimmten Epoche, so erfolgt in dem nächsten
Zeitteilchen die Bewegung des Elektrons nach den Gleichungen" μ d²x/dt² = εX, … (p. 917): `RestLaw μ ε E x y z t₀`
is the three rows at the instant t₀ for six fields E as one function, with x, y, z the coordinate functions of the
worldline and the second derivatives Mathlib's `deriv (deriv x) t₀` ("in dem nächsten Zeitteilchen" read as: at the
instant); for the fields of K, E = `vals X Y Z L M N` (`Eq917Law`). The condition "ruht" is a hypothesis on the
instant (x′ = y′ = z′ = 0 in K; x′ = v, y′ = z′ = 0 for the system k of p. 918), not part of the predicate.

**The law in k and the transformation (p. 918).** "Aus der oben gemachten Voraussetzung in Verbindung mit dem
Relativitätsprinzip ist klar, daß sich das Elektron … vom System k aus betrachtet nach den Gleichungen bewegt"
μ d²ξ/dτ² = εX′, … : the same predicate for the fields of k, `prime 1 V v X Y Z L M N`, and the worldline referred
to k, given by functions Ξ, H, Z′ of the k-time τ with Ξ(τ(t)) = ξ(t), H(τ(t)) = η(t), Z′(τ(t)) = ζ(t) along the
worldline (`KWorldline`; τ, ξ, η, ζ along the worldline are `kTime`, `kXi`, `kEta`, `kZeta`, the coordinates of
`lorentz V v` of the event, p. 918's τ = β(t − vx/V²), ξ = β(x − vt), η = y, ζ = z; the fields of k at the image
event are X, β(Y − (v/V)N), β(Z + (v/V)M): `Eq918Rest`). The relativity principle is not formalized as a principle:
the law in k is a hypothesis of `Eq918A`. "Mit Hilfe dieser Gleichungen transformieren wir die obigen
Bewegungsgleichungen vom System k auf das System K": the second derivatives along the worldline transform, at an
instant at which x′ = v, y′ = z′ = 0, by d²ξ/dτ² = β³ d²x/dt², d²η/dτ² = β² d²y/dt², d²ζ/dτ² = β² d²z/dt², since
dτ/dt = β(1 − v x′/V²) = 1/β there and dξ/dt = β(x′ − v) = 0 (the electron is at rest in k: dξ/dτ = 0); the chain
rule along the curve, the counterpart of § 6's chain rule for fields (`Eq918Chain`, a step the print performs
without display). With the law in k this gives (A): d²x/dt² = (ε/μ)(1/β³)X, d²y/dt² = (ε/μ)(1/β)(Y − (v/V)N),
d²z/dt² = (ε/μ)(1/β)(Z + (v/V)M) (`Eq918A`). The print's normalization (the electron at the origin at t = 0,
τ = ξ = η = ζ = 0 there) is a special case: the statements are at any instant t₀ and any position
(`Eq917Law`, second part, records that the origin event has k-coordinates 0).

**The masses (p. 919).** (A) rewritten, μβ³ d²x/dt² = εX = εX′, μβ² d²y/dt² = εβ(Y − (v/V)N) = εY′, … (rows 1–3, with
the fields of k at the k-event of the instant); εX′, εY′, εZ′ "die Komponenten der auf das Elektron wirkenden
ponderomotorischen Kraft … in einem in diesem Moment mit dem Elektron … bewegten System betrachtet"; with "Massenzahl ×
Beschleunigungszahl = Kraftzahl" and the accelerations "im ruhenden System K gemessen", the longitudinal mass μ/(√(1 −
(v/V)²))³ = μβ³ and the transverse mass μ/(1 − (v/V)²) = μβ² (`longMass`, `transMass`, definitions, as the print's own
words make them; `Eq919Mass`). "Bei anderer Definition der Kraft und der Beschleunigung andere Zahlen": with the force
of K, ε(Y − (v/V)N), the transverse row reads μβ y″ = ε(Y − (v/V)N) (`transMass_K_force`).

**The kinetic energy (p. 920).** For the electron moving from rest along the X axis under X, with the first equation of
(A) holding "während des ganzen betrachteten Bewegungsvorganges" (at every t with v = x′(t)): W = ∫εX dx = ∫₀^v μβ³ v dv
= μV²{1/√(1 − (v/V)²) − 1}. The work ∫εX dx is the line integral along the motion (`workX`); the middle member is
printed without μ, a misprint: the statement carries the μ (`Eq920Energy`; the printed form is a control that fails and
`energy_printed_false`). Route: by (A)₁, εX x′ = μβ(x′)³ x′ x″ = d/dt [μV² β(x′(t))], since d/dw [V²β(w)] = β(w)³ w;
β(0) = 1. "W wird also für v = V unendlich groß": W → +∞ as v → V from below (`Eq920Energy`, last part). Hypotheses: x
twice continuously differentiable, |x′| < V on [0, T], x′(0) = 0 ("Anfangsgeschwindigkeit 0"); the print's "vom
Koordinatenursprung" and the electrostatic character of X (the physical reading of ∫εX dx as the energy taken from the
field) are not needed for the identity and not assumed.

**The three properties (pp. 920–921).** 1. From (A)₂, y″ = (ε/μ)(1/β)Y − (ε/μ)(1/β)(v/V)N: the deflecting powers
A_e = (ε/μ)(1/β) per unit Y and A_m = (ε/μ)(1/β)(v/V) per unit N (`deflectE`, `deflectM`, a reading of
"Ablenkbarkeit"); "eine elektrische Kraft Y und eine magnetische Kraft N dann gleich stark ablenkend wirken, wenn
Y = N·v/V", and A_m/A_e = v/V (`Eq920Deflection`). 2. P = ∫X dx = (μ/ε)V²{1/√(1 − (v/V)²) − 1}, from the energy
(`potentialX`, `Eq921Potential`). 3. With N "als einzige ablenkende Kraft" (Y = 0 in (A)₂):
−d²y/dt² = v²/R = (ε/μ)(v/V)N√(1 − (v/V)²) and R = V²(μ/ε)·((v/V)/√(1 − (v/V)²))·(1/N) (`Eq921Radius`). R is the
radius of curvature of the plane path (x(t), y(t)), `curvRadius`, the standard −(√(x′² + y′²))³/(x′y″ − y′x″) with
the sign chosen so that v²/R = −y″ at an instant with x′ = v > 0, y′ = 0 (a reading of the print's sign); the
kinematic identity v²/R = −y″ is proved, not assumed.

**Hypotheses.** |v| < V wherever β or the transformation occurs; μ ≠ 0 wherever (A) is derived from the law (the
division by μ; the print's μ is a mass, 0 < μ, needed only for W → +∞); `Twice` (differentiable with differentiable
derivative) for the coordinate functions and Ξ, H, Z′ wherever second derivatives are transformed; `KWorldline` wherever
the worldline is referred to k (the existence of Ξ with Ξ ∘ τ = ξ, from the monotonicity of τ along the worldline, is
not proved: it is a hypothesis); `ContDiff ℝ 2 x` for the energy (the integrand must be integrable); ε ≠ 0, μ ≠ 0, N ≠
0, v > 0 where the print divides by them. Lean's x/0 = 0 and `Real.sqrt` of a negative number = 0 do not enter the
statements under these hypotheses; the interval integral of a non-integrable function is 0 and does not enter under
`ContDiff ℝ 2 x` and |x′| < V on [0, T].

**Not formalized.** The relativity principle as a principle (the law in k is a hypothesis); "für kleine Werte von
t" beyond the instant; "Überlichtgeschwindigkeiten haben … keine Existenzmöglichkeit"; the remark that the results
hold for ponderable material points (a charge added to a material point); the experimental accessibility of the
three relations ("dem Experimente zugänglich"); that they are "ein vollständiger Ausdruck für die Gesetze" of the electron's
motion (p. 921); the closing acknowledgement.

**Further named lemmas** (proved in `Proofs19`): `rest_needs_velocity` (the uniform motion with x′ = w ≠ v is not at
rest in k: Ξ′ ≠ 0), `eqA_at_rest` (at v = 0 (A) is the law of p. 917), `energy_printed_false` (the middle member of W as
printed fails at μ = 2, V = 1, v = 1/2), `energy_ge_newton` (μv²/2 ≤ W), `mass_at_rest` (both masses are μ at v = 0),
`mass_ratio` (longitudinal = β × transverse), `transMass_K_force`, `chain_satisfiable` (the hypotheses of `Eq918Chain`
and `Eq918A` hold for the uniform motion), `work_eq_potential` (W = εP), and helpers.
-/

namespace Einstein1905.Elektrodynamik

open Einstein1915.Nov4 (Pt)

/-- p. 917, rows 1–3: `RestLaw μ ε (vals X Y Z L M N) x y z t₀` is μ d²x/dt² = εX, μ d²y/dt² = εY, μ d²z/dt² = εZ at
the instant t₀, with X, Y, Z at the electron's event (x(t₀), y(t₀), z(t₀), t₀) (displayed); and the print's
normalization "für t = x = y = z = 0 τ = ξ = η = ζ = 0": if the electron is at the origin at t = 0, its
k-coordinates τ, ξ, η, ζ at t = 0 are 0, for every V and v. -/
def Eq917Law : Prop :=
  ∀ (μ ε : ℝ) (X Y Z L M N : Pt → ℝ) (x y z : ℝ → ℝ) (t₀ : ℝ),
    (RestLaw μ ε (vals X Y Z L M N) x y z t₀ ↔
      (μ * deriv (deriv x) t₀ = ε * X (ev (x t₀) (y t₀) (z t₀) t₀)
      ∧ μ * deriv (deriv y) t₀ = ε * Y (ev (x t₀) (y t₀) (z t₀) t₀)
      ∧ μ * deriv (deriv z) t₀ = ε * Z (ev (x t₀) (y t₀) (z t₀) t₀)))
    ∧ (∀ V v : ℝ, x 0 = 0 → y 0 = 0 → z 0 = 0 →
        kTime V v x y z 0 = 0 ∧ kXi V v x y z 0 = 0 ∧ kEta V v x y z 0 = 0 ∧ kZeta V v x y z 0 = 0)

/-- p. 918, rows 1–10. (i) Rows 1–3: `RestLaw μ ε (prime 1 V v X Y Z L M N) Ξ H Z' τ₀` is μ d²ξ/dτ² = εX′,
μ d²η/dτ² = εY′, μ d²ζ/dτ² = εZ′ at the k-time τ₀, with X′, Y′, Z′ the fields of k at the electron's k-event
(Ξ(τ₀), H(τ₀), Z′(τ₀), τ₀) (displayed). (ii) Rows 4–7, left: along the worldline, τ = β(t − (v/V²)x), ξ = β(x − vt),
η = y, ζ = z at every t. (iii) Rows 5–7, right: for |v| < V, the fields of k at the image `lorentz V v p` of any
event p of K are X′ = X, Y′ = β(Y − (v/V)N), Z′ = β(Z + (v/V)M), the values of K at p (§ 6). -/
def Eq918Rest : Prop :=
  ∀ (V v μ ε : ℝ) (X Y Z L M N : Pt → ℝ) (x y z Ξ H Z' : ℝ → ℝ) (τ₀ : ℝ),
    (RestLaw μ ε (prime 1 V v X Y Z L M N) Ξ H Z' τ₀ ↔
      (μ * deriv (deriv Ξ) τ₀ = ε * prime 1 V v X Y Z L M N (ev (Ξ τ₀) (H τ₀) (Z' τ₀) τ₀) 0
      ∧ μ * deriv (deriv H) τ₀ = ε * prime 1 V v X Y Z L M N (ev (Ξ τ₀) (H τ₀) (Z' τ₀) τ₀) 1
      ∧ μ * deriv (deriv Z') τ₀ = ε * prime 1 V v X Y Z L M N (ev (Ξ τ₀) (H τ₀) (Z' τ₀) τ₀) 2))
    ∧ (∀ t : ℝ, kTime V v x y z t = beta V v * (t - v / V ^ 2 * x t)
        ∧ kXi V v x y z t = beta V v * (x t - v * t)
        ∧ kEta V v x y z t = y t
        ∧ kZeta V v x y z t = z t)
    ∧ (|v| < V → ∀ p : Pt,
        prime 1 V v X Y Z L M N (lorentz V v p) 0 = X p
        ∧ prime 1 V v X Y Z L M N (lorentz V v p) 1 = beta V v * (Y p - v / V * N p)
        ∧ prime 1 V v X Y Z L M N (lorentz V v p) 2 = beta V v * (Z p + v / V * M p))

/-- p. 918, "mit Hilfe dieser Gleichungen transformieren wir die obigen Bewegungsgleichungen vom System k auf das
System K": the chain rule along the worldline. For |v| < V, x, y, z and Ξ, H, Z′ twice differentiable, Ξ, H, Z′
the worldline referred to k (`KWorldline`), and an instant t₀ at which x′ = v, y′ = z′ = 0 (the electron moves along
X with the velocity v: at rest in k, "relativ zu … k ruht"): dτ/dt = β(1 − (v/V²)x′) at every t (this first part
uses only the differentiability of x), = 1/β at t₀; dξ/dτ = dη/dτ = dζ/dτ = 0 at τ₀ = τ(t₀); and
d²ξ/dτ² = β³ d²x/dt², d²η/dτ² = β² d²y/dt², d²ζ/dτ² = β² d²z/dt² there. -/
def Eq918Chain : Prop :=
  ∀ (V v : ℝ) (x y z Ξ H Z' : ℝ → ℝ) (t₀ : ℝ), |v| < V →
    Twice x → Twice y → Twice z → Twice Ξ → Twice H → Twice Z' →
    KWorldline V v x y z Ξ H Z' → deriv x t₀ = v → deriv y t₀ = 0 → deriv z t₀ = 0 →
      (∀ t : ℝ, deriv (kTime V v x y z) t = beta V v * (1 - v / V ^ 2 * deriv x t))
      ∧ deriv (kTime V v x y z) t₀ = 1 / beta V v
      ∧ deriv Ξ (kTime V v x y z t₀) = 0
      ∧ deriv H (kTime V v x y z t₀) = 0
      ∧ deriv Z' (kTime V v x y z t₀) = 0
      ∧ deriv (deriv Ξ) (kTime V v x y z t₀) = beta V v ^ 3 * deriv (deriv x) t₀
      ∧ deriv (deriv H) (kTime V v x y z t₀) = beta V v ^ 2 * deriv (deriv y) t₀
      ∧ deriv (deriv Z') (kTime V v x y z t₀) = beta V v ^ 2 * deriv (deriv z) t₀

/-- p. 918, rows 11–13, the system (A). Under the hypotheses of `Eq918Chain` and μ ≠ 0: if the law of p. 917 holds
in k at τ₀ = τ(t₀) with the fields of k (rows 1–3 of p. 918, "in Verbindung mit dem Relativitätsprinzip"), then at
t₀, with X, …, N at the electron's event of K: d²x/dt² = (ε/μ)(1/β³)X, d²y/dt² = (ε/μ)(1/β)(Y − (v/V)N),
d²z/dt² = (ε/μ)(1/β)(Z + (v/V)M). -/
def Eq918A : Prop :=
  ∀ (V v μ ε : ℝ) (X Y Z L M N : Pt → ℝ) (x y z Ξ H Z' : ℝ → ℝ) (t₀ : ℝ), |v| < V → μ ≠ 0 →
    Twice x → Twice y → Twice z → Twice Ξ → Twice H → Twice Z' →
    KWorldline V v x y z Ξ H Z' → deriv x t₀ = v → deriv y t₀ = 0 → deriv z t₀ = 0 →
    RestLaw μ ε (prime 1 V v X Y Z L M N) Ξ H Z' (kTime V v x y z t₀) →
      deriv (deriv x) t₀ = ε / μ * (1 / beta V v ^ 3) * X (worldline x y z t₀)
      ∧ deriv (deriv y) t₀
          = ε / μ * (1 / beta V v) * (Y (worldline x y z t₀) - v / V * N (worldline x y z t₀))
      ∧ deriv (deriv z) t₀
          = ε / μ * (1 / beta V v) * (Z (worldline x y z t₀) + v / V * M (worldline x y z t₀))

/-- p. 919, rows 1–6. For |v| < V and μ ≠ 0: the longitudinal mass μ/(√(1 − (v/V)²))³ and the transverse mass
μ/(1 − (v/V)²) (rows 5–6, displayed), equal to μβ³ and μβ²; and if (A) holds at t₀ (with X, …, N at the electron's
event c of K and X′, Y′, Z′ the fields of k at its k-event `lorentz V v c`): μβ³ d²x/dt² = εX = εX′,
μβ² d²y/dt² = εβ(Y − (v/V)N) = εY′, μβ² d²z/dt² = εβ(Z + (v/V)M) = εZ′ (rows 1–3, each as two equalities), and
"Massenzahl × Beschleunigungszahl = Kraftzahl" with the force of k and the accelerations of K: longitudinal mass ×
d²x/dt² = εX′, transverse mass × d²y/dt² = εY′, transverse mass × d²z/dt² = εZ′. -/
def Eq919Mass : Prop :=
  ∀ (V v μ ε : ℝ) (X Y Z L M N : Pt → ℝ) (x y z : ℝ → ℝ) (t₀ : ℝ), |v| < V → μ ≠ 0 →
    let c := worldline x y z t₀
    let q := lorentz V v c
    longMass V v μ = μ / (Real.sqrt (1 - (v / V) ^ 2)) ^ 3
    ∧ transMass V v μ = μ / (1 - (v / V) ^ 2)
    ∧ longMass V v μ = μ * beta V v ^ 3
    ∧ transMass V v μ = μ * beta V v ^ 2
    ∧ (deriv (deriv x) t₀ = ε / μ * (1 / beta V v ^ 3) * X c →
       deriv (deriv y) t₀ = ε / μ * (1 / beta V v) * (Y c - v / V * N c) →
       deriv (deriv z) t₀ = ε / μ * (1 / beta V v) * (Z c + v / V * M c) →
        (μ * beta V v ^ 3 * deriv (deriv x) t₀ = ε * X c
          ∧ ε * X c = ε * prime 1 V v X Y Z L M N q 0)
        ∧ (μ * beta V v ^ 2 * deriv (deriv y) t₀ = ε * beta V v * (Y c - v / V * N c)
          ∧ ε * beta V v * (Y c - v / V * N c) = ε * prime 1 V v X Y Z L M N q 1)
        ∧ (μ * beta V v ^ 2 * deriv (deriv z) t₀ = ε * beta V v * (Z c + v / V * M c)
          ∧ ε * beta V v * (Z c + v / V * M c) = ε * prime 1 V v X Y Z L M N q 2)
        ∧ longMass V v μ * deriv (deriv x) t₀ = ε * prime 1 V v X Y Z L M N q 0
        ∧ transMass V v μ * deriv (deriv y) t₀ = ε * prime 1 V v X Y Z L M N q 1
        ∧ transMass V v μ * deriv (deriv z) t₀ = ε * prime 1 V v X Y Z L M N q 2)

/-- p. 920, row 1, and "W wird also für v = V unendlich groß". (i) W = μV²{1/√(1 − (v/V)²) − 1}
(`kineticEnergy`, displayed); (ii) for |v| < V, ∫₀^v μβ³w dw = W(v) (the middle member, with the μ the print
drops; w the variable of integration, the print's v); (iii) for μ ≠ 0 and a motion x on the X axis, twice
continuously differentiable, with |x′| < V on [0, T], x′(0) = 0 ("mit der Anfangsgeschwindigkeit 0") and the first
equation of (A) at every t ∈ [0, T] with v = x′(t) ("während des ganzen betrachteten Bewegungsvorganges die erste
der Gleichungen (A) gilt"): ∫εX dx along the motion (`workX`, displayed) equals ∫₀^{x′(T)} μβ³w dw and equals
W(x′(T)); (iv) for 0 < V and 0 < μ, W(v) → +∞ as v → V from below. -/
def Eq920Energy : Prop :=
  ∀ V μ : ℝ,
    (∀ v : ℝ, kineticEnergy V v μ = μ * V ^ 2 * (1 / Real.sqrt (1 - (v / V) ^ 2) - 1))
    ∧ (∀ v : ℝ, |v| < V → ∫ w in (0 : ℝ)..v, μ * beta V w ^ 3 * w = kineticEnergy V v μ)
    ∧ (∀ (ε : ℝ) (X : Pt → ℝ) (x : ℝ → ℝ) (T : ℝ), μ ≠ 0 → ContDiff ℝ 2 x → 0 ≤ T →
        (∀ t ∈ Set.Icc (0 : ℝ) T, |deriv x t| < V) → deriv x 0 = 0 →
        (∀ t ∈ Set.Icc (0 : ℝ) T,
          deriv (deriv x) t = ε / μ * (1 / beta V (deriv x t) ^ 3) * X (ev (x t) 0 0 t)) →
        workX ε X x T = ∫ t in (0 : ℝ)..T, ε * X (ev (x t) 0 0 t) * deriv x t
        ∧ workX ε X x T = ∫ w in (0 : ℝ)..(deriv x T), μ * beta V w ^ 3 * w
        ∧ workX ε X x T = kineticEnergy V (deriv x T) μ)
    ∧ (0 < V → 0 < μ →
        Filter.Tendsto (fun v => kineticEnergy V v μ) (nhdsWithin V (Set.Iio V)) Filter.atTop)

/-- p. 920, row 2, property 1. The deflecting powers A_e = (ε/μ)(1/β) and A_m = (ε/μ)(1/β)(v/V) (`deflectE`,
`deflectM`, displayed); the second equation of (A), between the values a = d²y/dt², Y, N at an instant, reads
a = A_e·Y − A_m·N; and for ε ≠ 0, μ ≠ 0, |v| < V: "eine elektrische Kraft Y und eine magnetische Kraft N dann gleich
stark ablenkend wirken …, wenn Y = N·v/V" (A_e·Y = A_m·N ⟺ Y = N·v/V), and A_m/A_e = v/V. -/
def Eq920Deflection : Prop :=
  ∀ V v μ ε Y N a : ℝ,
    deflectE V v μ ε = ε / μ * (1 / beta V v)
    ∧ deflectM V v μ ε = ε / μ * (1 / beta V v) * (v / V)
    ∧ (a = ε / μ * (1 / beta V v) * (Y - v / V * N) → a = deflectE V v μ ε * Y - deflectM V v μ ε * N)
    ∧ (ε ≠ 0 → μ ≠ 0 → |v| < V →
        (deflectE V v μ ε * Y = deflectM V v μ ε * N ↔ Y = N * v / V)
        ∧ deflectM V v μ ε / deflectE V v μ ε = v / V)

/-- p. 921, row 1, property 2. Under the hypotheses of `Eq920Energy` (iii) (μ ≠ 0, the motion) and ε ≠ 0: the potential difference
P = ∫X dx traversed along the motion (`potentialX`, displayed) is (μ/ε)V²{1/√(1 − (v/V)²) − 1} with v = x′(T) the
velocity attained. -/
def Eq921Potential : Prop :=
  ∀ (V μ ε : ℝ) (X : Pt → ℝ) (x : ℝ → ℝ) (T : ℝ), μ ≠ 0 → ε ≠ 0 → ContDiff ℝ 2 x → 0 ≤ T →
    (∀ t ∈ Set.Icc (0 : ℝ) T, |deriv x t| < V) → deriv x 0 = 0 →
    (∀ t ∈ Set.Icc (0 : ℝ) T,
      deriv (deriv x) t = ε / μ * (1 / beta V (deriv x t) ^ 3) * X (ev (x t) 0 0 t)) →
      potentialX X x T = ∫ t in (0 : ℝ)..T, X (ev (x t) 0 0 t) * deriv x t
      ∧ potentialX X x T = μ / ε * V ^ 2 * (1 / Real.sqrt (1 - (deriv x T / V) ^ 2) - 1)

/-- p. 921, rows 2–3, property 3. For |v| < V: (i) from the second equation of (A) with Y = 0 (N "als einzige
ablenkende Kraft"), between the values a = d²y/dt² and N: −a = (ε/μ)(v/V)N·√(1 − (v/V)²); (ii) the radius of
curvature of the plane path (`curvRadius`, displayed); (iii) at an instant with x′ = v > 0, y′ = 0 and y″ ≠ 0,
v²/R = −d²y/dt² (the kinematic identity the print uses); (iv) with (A)₂ (Y = 0) for y″ at that instant and ε ≠ 0,
μ ≠ 0, N ≠ 0: R = V²(μ/ε)·((v/V)/√(1 − (v/V)²))·(1/N). -/
def Eq921Radius : Prop :=
  ∀ (V v μ ε N a : ℝ) (x y : ℝ → ℝ) (t₀ : ℝ), |v| < V →
    (a = ε / μ * (1 / beta V v) * (0 - v / V * N) →
      -a = ε / μ * (v / V) * N * Real.sqrt (1 - (v / V) ^ 2))
    ∧ curvRadius x y t₀ = -(Real.sqrt (deriv x t₀ ^ 2 + deriv y t₀ ^ 2)) ^ 3
        / (deriv x t₀ * deriv (deriv y) t₀ - deriv y t₀ * deriv (deriv x) t₀)
    ∧ (0 < v → deriv x t₀ = v → deriv y t₀ = 0 → deriv (deriv y) t₀ ≠ 0 →
        v ^ 2 / curvRadius x y t₀ = -deriv (deriv y) t₀)
    ∧ (0 < v → ε ≠ 0 → μ ≠ 0 → N ≠ 0 → deriv x t₀ = v → deriv y t₀ = 0 →
        deriv (deriv y) t₀ = ε / μ * (1 / beta V v) * (0 - v / V * N) →
        curvRadius x y t₀ = V ^ 2 * (μ / ε) * ((v / V) / Real.sqrt (1 - (v / V) ^ 2)) * (1 / N))

end Einstein1905.Elektrodynamik
