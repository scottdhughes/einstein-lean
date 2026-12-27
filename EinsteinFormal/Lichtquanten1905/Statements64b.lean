import EinsteinFormal.Lichtquanten1905.Defs64

/-!
# Statements: Boltzmann's principle and the mean energy quantum (1905), leg 64b

A. Einstein, *Über einen die Erzeugung und Verwandlung des Lichtes betreffenden heuristischen Gesichtspunkt*, Annalen der Physik
**17** (1905), 132–148. Each statement is a `Prop`, proved in `Proofs64b`:

* `EqBoltzmannLog1905`: § 5 (pp. 140–141), the step from `φ(W₁·W₂) = φ₁(W₁) + φ₂(W₂)` to the logarithm. The equation alone does not
  give it (`boltzmann_needs_monotone` of `Proofs64b`). The statement supposes that `φ` does not decrease with `W`, which is how it
  reads the premise of p. 140, "wenn ferner jede Entropiezunahme als ein Übergang zu einem wahrscheinlicheren Zustande aufgefaßt
  werden kann"; the print names no such condition at the step itself.
* `EqMeanQuantum1905`: § 6 (p. 143), the last display of the section, with the existence of both integrals.

Not stated here: that the entropy is a function of the probability, and that the probabilities of independent systems multiply
(pp. 140–141, the premises); that `C` is the same for all systems ("eine universelle Konstante", p. 141: here it is one `C` for the three
functions of one equation); `C = R/N` ("wie aus der kinetischen Gastheorie folgt", p. 141); the mean kinetic energy `(3/2)(R/N)T` of
the motion of the centre of mass of a molecule, with which p. 143 compares the result; that the second integral counts the quanta (the reading of the display).
-/

namespace Einstein1905.Lichtquanten

open MeasureTheory

/-- § 5 (p. 141): "Aus diesen Gleichungen folgt: φ(W₁·W₂) = φ₁(W₁) + φ₂(W₂) und hieraus endlich φ₁(W₁) = C lg(W₁) + konst.,
φ₂(W₂) = C lg(W₂) + konst., φ(W) = C lg(W) + konst. Die Größe C ist also eine universelle Konstante". For probabilities in `(0, 1]`, and
also for all positive `W`, and a `φ` that does not decrease: one `C ≥ 0` for the three functions, the constant of `φ` the sum of the
other two, and `φ(W) − φ(W₀) = C lg(W/W₀)`, the form of the display `S − S₀ = (R/N) lg W` of p. 141, where `W` is "die relative
Wahrscheinlichkeit". `lg` is the natural logarithm. The two domains, the sum of the constants and the sign of `C` are not in the print. -/
def EqBoltzmannLog1905 : Prop :=
  ∀ I : Set ℝ, I = Set.Ioc 0 1 ∨ I = Set.Ioi 0 → ∀ φ φ₁ φ₂ : ℝ → ℝ, MonotoneOn φ I →
    (∀ W₁ ∈ I, ∀ W₂ ∈ I, φ (W₁ * W₂) = φ₁ W₁ + φ₂ W₂) →
    ∃ C c₁ c₂ : ℝ, 0 ≤ C ∧
      (∀ W ∈ I, φ₁ W = C * Real.log W + c₁ ∧ φ₂ W = C * Real.log W + c₂ ∧ φ W = C * Real.log W + (c₁ + c₂)) ∧
      ∀ W₀ ∈ I, ∀ W ∈ I, φ W - φ W₀ = C * Real.log (W / W₀)

/-- § 6 (p. 143): "während man für die mittlere Größe des Energiequantums unter Zugrundelegung der Wienschen Formel erhält:
∫₀^∞ α ν³ e^{−βν/T} dν / ∫₀^∞ (N/(Rβν)) α ν³ e^{−βν/T} dν = 3 (R/N) T." For positive `R`, `N`, `α`, `β`, `T`;
both integrals exist (Lebesgue, on `ν > 0`). -/
def EqMeanQuantum1905 : Prop :=
  ∀ R N α β T : ℝ, 0 < R → 0 < N → 0 < α → 0 < β → 0 < T →
    IntegrableOn (fun ν => wienDensity α β T ν) (Set.Ioi 0) ∧
    IntegrableOn (fun ν => N / (R * β * ν) * wienDensity α β T ν) (Set.Ioi 0) ∧
    (∫ ν in Set.Ioi (0 : ℝ), wienDensity α β T ν) / (∫ ν in Set.Ioi (0 : ℝ), N / (R * β * ν) * wienDensity α β T ν)
      = 3 * (R / N) * T

end Einstein1905.Lichtquanten
