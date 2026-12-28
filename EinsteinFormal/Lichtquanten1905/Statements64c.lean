import EinsteinFormal.Lichtquanten1905.Defs64
import Mathlib.Probability.ConditionalProbability
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Statements: the number N from the constants of Planck's formula, and the gas law (1905), leg 64c

A. Einstein, *Über einen die Erzeugung und Verwandlung des Lichtes betreffenden heuristischen Gesichtspunkt*, Annalen der Physik
**17** (1905), 132–148. Each statement is a `Prop`, proved in `Proofs64c`:

* `EqAvogadroPlanck1905`: § 2 (pp. 136–137), Planck's formula for large `T/ν`, the comparison of its coefficient with that of § 1, and `N`.
* `EqGasLaw1905`: § 5 (pp. 141–142), `W = (v/v₀)ⁿ`, the logarithm of it, and the gas law of the footnote on p. 142.

Two places of the print do not agree with what surrounds them. On p. 136 the exponent of `α` is printed as `−56`. With it, with the
printed `β` and with `R = 8,31·10⁷`, `L = 3·10¹⁰`, which the paper does not give, the formula of p. 137 is `6,17·10²²` to three
figures (`avogadro_printed_alpha` of `Proofs64c`), and the print has `N = 6,17·10²³`; with the exponent `−57` it is `6,17·10²³` to three figures
(`EqAvogadroPlanck1905`). In the footnote on p. 142 the
last member of the first display, `R (n/N) dv/v`, lacks the factor `T` that the second display has (`gas_footnote_printed`). The
statements use `−57` and the member with `T`.

Not stated here: § 1, the derivation of the coefficient `(R/N)(8π/L³)`; that `1/N` gram is the mass of a hydrogen atom, and the agreement of the value with
those found in other ways (p. 137); that the points move, and that the probability of p. 142 refers to a
moment picked at random ("in einem zufällig herausgegriffenen Zeitmoment"): the statement has the positions at one moment; `S − S₀ = (R/N) lg W`
itself (p. 141; the step to the logarithm is in leg 64b); the law of the osmotic pressure, which the print calls
"gleichlautend" (`Brownsche1905` leg 65d).
-/

namespace Einstein1905.Lichtquanten

open MeasureTheory ProbabilityTheory

/-- § 2 (p. 136): Planck's formula, `ϱ_ν = α ν³ / (e^{βν/T} − 1)`. -/
noncomputable def planckDensity (α β T ν : ℝ) : ℝ := α * ν ^ 3 / (Real.exp (β * ν / T) - 1)

/-- § 2 (pp. 136–137). "Für große Werte von T/ν … geht diese Formel in der Grenze in folgende über: ϱ_ν = (α/β) ν² T": the ratio of the two
is as near to 1 as one likes if `T/ν` is large enough. "Durch Gleichsetzung der Koeffizienten beider Formeln erhält man:
(R/N)(8π/L³) = α/β oder N = (β/α)(8πR/L³)": the ratio of Planck's formula to the density of § 1 has that limit if and only if the
coefficients are equal, and that is the value of `N`. All quantities are positive. The numbers: with `β = 4,866·10⁻¹¹` as printed,
`α = 6,10·10⁻⁵⁷` (the print has the exponent `−56`), and `R = 8,31·10⁷`, `L = 3·10¹⁰`, which the paper does not give, `N` is `6,17·10²³` and `1/N` is
`1,62·10⁻²⁴`, each rounded to the three figures printed. `L` is the speed of light. -/
def EqAvogadroPlanck1905 : Prop :=
  (∀ α β : ℝ, 0 < α → 0 < β → ∀ ε > 0, ∃ M : ℝ, ∀ T ν : ℝ, 0 < T → 0 < ν → M < T / ν →
    |planckDensity α β T ν / (α / β * ν ^ 2 * T) - 1| < ε) ∧
  (∀ R N L α β : ℝ, 0 < R → 0 < N → 0 < L → 0 < α → 0 < β →
    ((∀ ε > 0, ∃ M : ℝ, ∀ T ν : ℝ, 0 < T → 0 < ν → M < T / ν →
        |planckDensity α β T ν / rayleighJeansDensity R N L T ν - 1| < ε) ↔ R / N * (8 * Real.pi / L ^ 3) = α / β) ∧
    (R / N * (8 * Real.pi / L ^ 3) = α / β ↔ N = β / α * (8 * Real.pi * R / L ^ 3))) ∧
  ∀ N : ℝ, N = 4.866e-11 / 6.10e-57 * (8 * Real.pi * 8.31e7 / 3e10 ^ 3) →
    |N - 6.17e23| < 0.005e23 ∧ |1 / N - 1.62e-24| < 0.005e-24

/-- § 5 (pp. 141–142 with the footnote). `n` points in the volume `v₀`, "unabhängig voneinander", with "kein Raumteil … von den
anderen ausgezeichnet": the positions `X i` are independent and each is uniformly distributed over the whole region `B` of volume
`v₀`, `0 < v₀ < ∞`. The probability that all of them are in the measurable part `A` of `B`, of volume `v`, is `W = (v/v₀)ⁿ`; for
`v > 0`, `(R/N) lg W` (p. 141: `S − S₀ = (R/N) lg W`) is the printed `R (n/N) lg(v/v₀)`. The footnote: "Ist E die Energie des Systems, so
erhält man: −d(E − TS) = p dv = T dS …; also p v = R (n/N) T." The second part supposes `S − S₀ = R (n/N) lg(w/v₀)` for every volume
`w > 0` (this is a hypothesis; the first part has the value of `(R/N) lg W`, for a whole number `n` and `w ≤ v₀`, and does not speak
of `S`), with `n` any real number and `v₀ > 0`, and constants `T` and `E` (the footnote does not say that they do not change; p. 141
has "ohne daß an dem System sonst etwas geändert wird"). The pressure `p` is minus the derivative of `E − TS` with respect to the
volume at `v > 0`; then `p = T dS/dv = R (n/N) T/v`. -/
def EqGasLaw1905 : Prop :=
  (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (n : ℕ)
      (X : Fin n → Ω → EuclideanSpace ℝ (Fin 3)) (A B : Set (EuclideanSpace ℝ (Fin 3))) (R N : ℝ),
    MeasurableSet A → MeasurableSet B → A ⊆ B → volume B ≠ 0 → volume B ≠ ⊤ →
    (∀ i, Measurable (X i)) → iIndepFun X P → (∀ i, P.map (X i) = volume[|B]) →
    P.real {ω | ∀ i, X i ω ∈ A} = (volume.real A / volume.real B) ^ n ∧
    (volume A ≠ 0 → R / N * Real.log (P.real {ω | ∀ i, X i ω ∈ A})
      = boltzmannGasEntropyDiff R N n (volume.real A) (volume.real B))) ∧
  ∀ (R N n T E S₀ v₀ p v : ℝ) (S : ℝ → ℝ), 0 < v₀ → 0 < v →
    (∀ w > 0, S w - S₀ = boltzmannGasEntropyDiff R N n w v₀) → p = -deriv (fun w => E - T * S w) v →
    p = T * deriv S v ∧ T * deriv S v = R * (n / N) * T / v ∧ p * v = R * (n / N) * T

end Einstein1905.Lichtquanten
