import EinsteinFormal.Elektrodynamik1905.Defs16

/-!
# Statements: § 7 of *Zur Elektrodynamik bewegter Körper* (1905), pp. 910–912

Same layout as legs 12–15 (`EinsteinFormal.Elektrodynamik1905.Statements15`): each statement is a `Prop`, proved in
`EinsteinFormal.Elektrodynamik1905.Proofs16`. Pages: pp. 910–912, every display of § 7, 24 rows: the plane wave in K
with its phase Φ (p. 910, 7 rows); the same wave in k, Φ′, and ω′, a′, b′, c′ (p. 911, 11 rows); the Doppler formula ν′
(p. 911) and its form for φ = 0 (p. 912); the aberration cos φ′ and its form for φ = π/2; the amplitude A′² and its form
for φ = 0 (p. 912). Two sentences of the text with a definite mathematical content are stated with them: "für v = −∞, ν
= ∞ ist" (p. 912; the print's −∞ stands for −V and its ν for ν′: the transcriber's note keeps the print) and the closing
sentence, that an observer approaching the source with the speed V would find it "unendlich intensiv".

**The wave and the transformation.** The wave of p. 910 is `planeWave A ω a b c V`, the six fields
X₀ sin Φ, …, N₀ sin Φ with Φ = `phase ω a b c V`, as one function `Pt → Fin 6 → ℝ` of the point of K. "Durch
Anwendung der in § 6 gefundenen Transformationsgleichungen für die elektrischen und magnetischen Kräfte und der in
§ 3 gefundenen Transformationsgleichungen für die Koordinaten und die Zeit" is leg 15's `prime6 1 V v` (the final
fields of p. 909 applied to the wave) as a function of the point q of k. Its six components are the primed amplitudes
`fieldT 1 V v A` (p. 909's lines on the amplitude vector) times sin (Φ (lorentz V (−v) q)), and the whole content of
"erhalten wir unmittelbar" is the identity of phases Φ ∘ lorentz V (−v) = Φ′ with ω′, a′, b′, c′ as printed
(`Eq911Phase`): it needs only β ≠ 0 (|v| < V) and 1 − a v/V ≠ 0, which the direction cosines give (|a| ≤ 1).
`Eq911Fields` then states the six lines of p. 911 verbatim.

**The wave as a solution: a tacit premise.** p. 910 calls the wave "elektrodynamische Wellen", so a solution of the
equations of § 6 in empty space; the amplitude relation of p. 912, A′² = A²(1 − (v/V) cos φ)²/(1 − (v/V)²), is false for
arbitrary amplitude vectors (an electric amplitude along the wave normal, X₀ = 1 and all else 0, has A′² = A²) and holds
under the structure the equations impose on the wave: the electric amplitude normal to the wave normal and the magnetic
amplitude equal to (a, b, c) × (X₀, Y₀, Z₀) (`Transverse`), which with a² + b² + c² = 1 gives also (X₀, Y₀, Z₀) = (L₀,
M₀, N₀) × (a, b, c), the magnetic amplitude normal to the wave normal, and |H₀| = |E₀| (`transverse_cross`). `Eq910Wave`
states that for ω ≠ 0 the wave satisfies the six rows and both divergences of § 6 exactly when `Transverse` holds, and
`Eq912Amplitude` takes `Transverse` as its hypothesis. The print does not write these relations (they are the
counterpart of leg 15's divergence equations: part of what "elektrodynamische Wellen" means). A reading, not a slip;
stated as a hypothesis wherever the amplitude is asserted.

**Readings.** (1) The angle φ: the print substitutes a = cos φ, taking the wave normal n = (a, b, c) (which points
from the source to the observer, as the surfaces Φ = const move along n) for "die Verbindungslinie
Lichtquelle–Beobachter" and the velocity of the observer as (v, 0, 0). With v signed, cos φ = a makes φ the angle of
the wave normal from the +x axis; it is the angle with the observer's velocity for v > 0, and π − that angle for
v < 0 (the formulas hold for every |v| < V with cos φ = a; the print's definition of φ is the reading v > 0, as leg
13's α was). The statements take a = cos φ where the print does. (2) The frequency: ν = ω/2π and ν′ = ω′/2π, read
off Φ and Φ′ ("die von dem Beobachter wahrgenommene Frequenz"); the Doppler formula is ω′/2π with a = cos φ
(`Eq911Doppler`). (3) "für v = −∞, ν = ∞": the formula for φ = 0 is infinite nowhere in |v| < V and tends to +∞
as v → −V from above, which is the sentence's content (`Eq912DopplerZero`); likewise "unendlich intensiv"
(`Eq912AmplitudeZero`). (4) The amplitude A is the Euclidean length of the amplitude vector of the electric force
(`amp2E`) "bez." of the magnetic force (`amp2H`); the two agree under `Transverse`. (5) φ′ "den Winkel zwischen
Wellennormale (Strahlrichtung) im bewegten System und der Verbindungslinie": the wave normal of k is (a′, b′, c′),
a unit vector (`Eq912Aberration`), and cos φ′ is its first component a′, as the print's "so nimmt die Gleichung für
a′ die Form an" says.

**Hypotheses.** |v| < V wherever β or the transformation occurs (0 < V follows); `IsDirection a b c` (a² + b² + c² = 1,
"Richtungskosinus") wherever a′, b′, c′ or Φ′ occur (it gives 1 − a v/V > 0); V ≠ 0 and ω ≠ 0 in `Eq910Wave` (the rows
carry 1/V; a wave with ω = 0 is zero); `Transverse` in `Eq912Amplitude`; 0 < ν and 0 < A² for the two limits. Lean's x/0
= 0 and `Real.sqrt` of a negative number = 0 never enter the statements under these hypotheses. `Filter.Tendsto f
(nhdsWithin (−V) (Set.Ioi (−V))) Filter.atTop` is "f(w) → +∞ as w → −V from above".

**Not formalized.** "Sehr ferne vom Koordinatenursprung … mit genügender Annäherung" (the plane-wave idealization
of the source); that the frequency an observer "wahrnimmt" is ω′/2π; "im Gegensatz zu der üblichen Auffassung";
φ′ as an angle (its cosine is stated); the intensity as A′² (§ 8 makes it energy); the identification of the wave
normal with the ray ("Strahlrichtung"); §§ 8–10.

**Further named lemmas** (proved in `Proofs16`): `transverse_cross` (above), `transverse_in_k` (the k-amplitudes `fieldT
1 V v A` are transverse to the k-normal (a′, b′, c′), from `Eq910Wave` in k with leg 15's `Eq909Final` and
`primed_divFree`), `amplitude_needs_transverse` (the witness above: the printed A′² fails for X₀ = 1, the other
amplitudes 0), `wikisource_root_false` (A′² with √(1 − (v/V)²) in the denominator, as Wikisource has it, fails at a
witness), `doppler_zero_at_V` (the φ = 0 frequency tends to 0 as v → V from below, the receding limit),
`planeWave_differentiable`.
-/

namespace Einstein1905.Elektrodynamik

open Einstein1915.Nov4 (Pt pd)

/-- p. 910, the seven rows: the six fields X = X₀ sin Φ, Y = Y₀ sin Φ, Z = Z₀ sin Φ, L = L₀ sin Φ, M = M₀ sin Φ,
N = N₀ sin Φ and Φ = ω(t − (ax + by + cz)/V) (the components of `planeWave` and `phase` by unfolding); and, for
V ≠ 0, ω ≠ 0 and direction cosines a, b, c: the wave satisfies the Maxwell–Hertz equations and both divergence
equations of § 6 exactly when its amplitudes are transverse (`Transverse`: a X₀ + b Y₀ + c Z₀ = 0 and
(L₀, M₀, N₀) = (a, b, c) × (X₀, Y₀, Z₀)). -/
def Eq910Wave : Prop :=
  ∀ (V ω a b c : ℝ) (A : Fin 6 → ℝ),
    (∀ p : Pt,
      phase ω a b c V p = ω * (p 3 - (a * p 0 + b * p 1 + c * p 2) / V)
      ∧ planeWave A ω a b c V p 0 = A 0 * Real.sin (phase ω a b c V p)
      ∧ planeWave A ω a b c V p 1 = A 1 * Real.sin (phase ω a b c V p)
      ∧ planeWave A ω a b c V p 2 = A 2 * Real.sin (phase ω a b c V p)
      ∧ planeWave A ω a b c V p 3 = A 3 * Real.sin (phase ω a b c V p)
      ∧ planeWave A ω a b c V p 4 = A 4 * Real.sin (phase ω a b c V p)
      ∧ planeWave A ω a b c V p 5 = A 5 * Real.sin (phase ω a b c V p))
    ∧ (V ≠ 0 → ω ≠ 0 → IsDirection a b c →
        (MaxwellHertz6 V (planeWave A ω a b c V) ∧ DivFree6 (planeWave A ω a b c V) ↔ Transverse A a b c))

/-- p. 911, the phase and the four constants: Φ′ = ω′(τ − (a′ξ + b′η + c′ζ)/V) with ω′ = ωβ(1 − a v/V),
a′ = (a − v/V)/(1 − a v/V), b′ = b/(β(1 − a v/V)), c′ = c/(β(1 − a v/V)) (the definitions, displayed); and the
content of "erhalten wir unmittelbar": the phase of the wave of K at the point of K whose image is q is Φ′(q), for
|v| < V and direction cosines a, b, c. -/
def Eq911Phase : Prop :=
  ∀ (V v ω a b c : ℝ), |v| < V → IsDirection a b c →
    (∀ q : Pt, phase' V v ω a b c q
      = omega' V v ω a * (q 3 - (a' V v a * q 0 + b' V v a b * q 1 + c' V v a c * q 2) / V))
    ∧ omega' V v ω a = ω * beta V v * (1 - a * (v / V))
    ∧ a' V v a = (a - v / V) / (1 - a * (v / V))
    ∧ b' V v a b = b / (beta V v * (1 - a * (v / V)))
    ∧ c' V v a c = c / (beta V v * (1 - a * (v / V)))
    ∧ ∀ q : Pt, phase ω a b c V (lorentz V (-v) q) = phase' V v ω a b c q

/-- p. 911, the six lines: the wave seen from k, `prime6 1 V v (planeWave A ω a b c V)` (the fields of p. 909 applied
to the wave of p. 910), has the components X′ = X₀ sin Φ′, Y′ = β(Y₀ − (v/V)N₀) sin Φ′, Z′ = β(Z₀ + (v/V)M₀) sin Φ′,
L′ = L₀ sin Φ′, M′ = β(M₀ + (v/V)Z₀) sin Φ′, N′ = β(N₀ − (v/V)Y₀) sin Φ′ at every point q of k, for |v| < V and
direction cosines a, b, c. -/
def Eq911Fields : Prop :=
  ∀ (V v ω a b c : ℝ) (A : Fin 6 → ℝ), |v| < V → IsDirection a b c → ∀ q : Pt,
    prime6 1 V v (planeWave A ω a b c V) q 0 = A 0 * Real.sin (phase' V v ω a b c q)
    ∧ prime6 1 V v (planeWave A ω a b c V) q 1
        = beta V v * (A 1 - v / V * A 5) * Real.sin (phase' V v ω a b c q)
    ∧ prime6 1 V v (planeWave A ω a b c V) q 2
        = beta V v * (A 2 + v / V * A 4) * Real.sin (phase' V v ω a b c q)
    ∧ prime6 1 V v (planeWave A ω a b c V) q 3 = A 3 * Real.sin (phase' V v ω a b c q)
    ∧ prime6 1 V v (planeWave A ω a b c V) q 4
        = beta V v * (A 4 + v / V * A 2) * Real.sin (phase' V v ω a b c q)
    ∧ prime6 1 V v (planeWave A ω a b c V) q 5
        = beta V v * (A 5 - v / V * A 1) * Real.sin (phase' V v ω a b c q)

/-- p. 911, the Doppler principle "für beliebige Geschwindigkeiten": with ν = ω/2π, ν′ = ω′/2π and a = cos φ,
ν′ = ν(1 − cos φ · v/V)/√(1 − (v/V)²), for |v| < V; and β = 1/√(1 − (v/V)²). -/
def Eq911Doppler : Prop :=
  ∀ (V v ω φ : ℝ), |v| < V →
    omega' V v ω (Real.cos φ) / (2 * Real.pi)
      = ω / (2 * Real.pi) * (1 - Real.cos φ * (v / V)) / Real.sqrt (1 - (v / V) ^ 2)
    ∧ beta V v = 1 / Real.sqrt (1 - (v / V) ^ 2)

/-- p. 912, φ = 0: ν(1 − v/V)/√(1 − (v/V)²) = ν√((1 − v/V)/(1 + v/V)) for |v| < V; and "für v = −∞ [−V], ν [ν′] = ∞":
for ν > 0 the right side tends to +∞ as v → −V from above. -/
def Eq912DopplerZero : Prop :=
  ∀ (V v ν : ℝ), |v| < V →
    ν * (1 - v / V) / Real.sqrt (1 - (v / V) ^ 2) = ν * Real.sqrt ((1 - v / V) / (1 + v / V))
    ∧ (0 < ν → Filter.Tendsto (fun w : ℝ => ν * Real.sqrt ((1 - w / V) / (1 + w / V)))
        (nhdsWithin (-V) (Set.Ioi (-V))) Filter.atTop)

/-- p. 912, the aberration: with a = cos φ, a′ is cos φ′ = (cos φ − v/V)/(1 − (v/V) cos φ); (a′, b′, c′) is a unit
vector (so φ′ exists as the angle of the wave normal of k); and for φ = π/2, cos φ′ = −v/V. For |v| < V and
direction cosines a, b, c. -/
def Eq912Aberration : Prop :=
  ∀ (V v a b c φ : ℝ), |v| < V → IsDirection a b c →
    (a = Real.cos φ → a' V v a = (Real.cos φ - v / V) / (1 - v / V * Real.cos φ))
    ∧ a' V v a ^ 2 + b' V v a b ^ 2 + c' V v a c ^ 2 = 1
    ∧ (φ = Real.pi / 2 → a' V v (Real.cos φ) = -(v / V))

/-- p. 912, the amplitude: A′² = A²(1 − (v/V) cos φ)²/(1 − (v/V)²) with a = cos φ, for the electric amplitude
(A² = X₀² + Y₀² + Z₀², A′² the same of the k-amplitudes `fieldT 1 V v A`, which are the amplitudes of the six lines
of p. 911 by `Eq911Fields`) and for the magnetic amplitude; and A² is the same for both ("der elektrischen oder
magnetischen Kraft"). For |v| < V, direction cosines a, b, c and transverse amplitudes (the tacit premise). -/
def Eq912Amplitude : Prop :=
  ∀ (V v a b c : ℝ) (A : Fin 6 → ℝ), |v| < V → IsDirection a b c → Transverse A a b c →
    amp2E (fieldT 1 V v A) = amp2E A * (1 - v / V * a) ^ 2 / (1 - (v / V) ^ 2)
    ∧ amp2H (fieldT 1 V v A) = amp2H A * (1 - v / V * a) ^ 2 / (1 - (v / V) ^ 2)
    ∧ amp2H A = amp2E A

/-- p. 912, φ = 0: A²(1 − v/V)²/(1 − (v/V)²) = A²(1 − v/V)/(1 + v/V) for |v| < V; and "unendlich intensiv": for
A² > 0 the right side tends to +∞ as v → −V from above. -/
def Eq912AmplitudeZero : Prop :=
  ∀ (V v A2 : ℝ), |v| < V →
    A2 * (1 - v / V) ^ 2 / (1 - (v / V) ^ 2) = A2 * (1 - v / V) / (1 + v / V)
    ∧ (0 < A2 → Filter.Tendsto (fun w : ℝ => A2 * (1 - w / V) / (1 + w / V))
        (nhdsWithin (-V) (Set.Ioi (-V))) Filter.atTop)

end Einstein1905.Elektrodynamik
