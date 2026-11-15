import EinsteinFormal.Elektrodynamik1905.Defs15

/-!
# Definitions for § 7 of *Zur Elektrodynamik bewegter Körper* (1905)

A. Einstein, Annalen der Physik 17 (1905), 891–921, § 7 (pp. 910–912): "Theorie des Doppelerschen Prinzips und der
Aberration". Displays as printed (pp. 910–912).

Coordinates as in legs 12–15: a point of K is `Pt = Fin 4 → ℝ` with index 0 = x, 1 = y, 2 = z, 3 = t, the time last; a
point of k likewise, 0 = ξ, 1 = η, 2 = ζ, 3 = τ; the transformation of § 3 is `lorentz V v` of leg 12, with inverse
`lorentz V (−v)`; the fields of § 6 and their transformation are the layer of leg 15 (`MaxwellHertz6`, `DivFree6`,
`fieldT`, `prime6`). Field values and amplitudes are `Fin 6 → ℝ` in the order X, Y, Z, L, M, N (indices 0–5). `V` is the
speed of light, `v` the velocity of k, |v| < V wherever a statement needs it.
-/

namespace Einstein1905.Elektrodynamik

open Einstein1915.Nov4 (Pt pd)

/-- p. 910, the phase of the wave: Φ = ω(t − (ax + by + cz)/V), for the frequency ω and the direction cosines a, b, c
of the wave normal ("a, b, c die Richtungskosinus der Wellennormalen"). -/
noncomputable def phase (ω a b c V : ℝ) (p : Pt) : ℝ := ω * (p 3 - (a * p 0 + b * p 1 + c * p 2) / V)

/-- p. 910, the wave "im Systeme K": X = X₀ sin Φ, Y = Y₀ sin Φ, Z = Z₀ sin Φ, L = L₀ sin Φ, M = M₀ sin Φ,
N = N₀ sin Φ, as one function of the point of K with values `Fin 6 → ℝ`; A = (X₀, Y₀, Z₀, L₀, M₀, N₀) is the pair of
amplitude vectors ("die Vektoren, welche die Amplitude des Wellenzuges bestimmen"). -/
noncomputable def planeWave (A : Fin 6 → ℝ) (ω a b c V : ℝ) : Pt → Fin 6 → ℝ :=
  fun p i => A i * Real.sin (phase ω a b c V p)

/-- p. 911: ω′ = ωβ(1 − a v/V). -/
noncomputable def omega' (V v ω a : ℝ) : ℝ := ω * beta V v * (1 - a * (v / V))

/-- p. 911: a′ = (a − v/V)/(1 − a v/V). -/
noncomputable def a' (V v a : ℝ) : ℝ := (a - v / V) / (1 - a * (v / V))

/-- p. 911: b′ = b/(β(1 − a v/V)). -/
noncomputable def b' (V v a b : ℝ) : ℝ := b / (beta V v * (1 - a * (v / V)))

/-- p. 911: c′ = c/(β(1 − a v/V)). -/
noncomputable def c' (V v a c : ℝ) : ℝ := c / (beta V v * (1 - a * (v / V)))

/-- p. 911, the phase of the wave in k: Φ′ = ω′(τ − (a′ξ + b′η + c′ζ)/V) with ω′, a′, b′, c′ as printed, as a function
of the point q = (ξ, η, ζ, τ) of k. -/
noncomputable def phase' (V v ω a b c : ℝ) (q : Pt) : ℝ :=
  phase (omega' V v ω a) (a' V v a) (b' V v a b) (c' V v a c) V q

/-- "a, b, c die Richtungskosinus der Wellennormalen": a² + b² + c² = 1. -/
def IsDirection (a b c : ℝ) : Prop := a ^ 2 + b ^ 2 + c ^ 2 = 1

/-- The transverse structure of the amplitudes (unprinted; see the header of `Statements16`): the electric amplitude
is normal to the wave normal, a X₀ + b Y₀ + c Z₀ = 0, and the magnetic amplitude is the cross product
(L₀, M₀, N₀) = (a, b, c) × (X₀, Y₀, Z₀). With a² + b² + c² = 1 these are exactly the conditions under which the wave
of p. 910 satisfies the Maxwell–Hertz equations and both divergence equations of § 6 (`Eq910Wave`). -/
def Transverse (A : Fin 6 → ℝ) (a b c : ℝ) : Prop :=
  a * A 0 + b * A 1 + c * A 2 = 0
    ∧ A 3 = b * A 2 - c * A 1 ∧ A 4 = c * A 0 - a * A 2 ∧ A 5 = a * A 1 - b * A 0

/-- p. 912, A²: the squared amplitude of the electric force, X₀² + Y₀² + Z₀². -/
def amp2E (A : Fin 6 → ℝ) : ℝ := A 0 ^ 2 + A 1 ^ 2 + A 2 ^ 2

/-- p. 912, the squared amplitude of the magnetic force, L₀² + M₀² + N₀². -/
def amp2H (A : Fin 6 → ℝ) : ℝ := A 3 ^ 2 + A 4 ^ 2 + A 5 ^ 2

end Einstein1905.Elektrodynamik
