import EinsteinFormal.Brownsche1905.Defs65

/-!
# Statements: the total displacement of the suspended particles (1905), leg 65b

A. Einstein, *Über die von der molekularkinetischen Theorie der Wärme geforderte Bewegung von in ruhenden Flüssigkeiten
suspendierten Teilchen*, Annalen der Physik **17** (1905), 549–560. The statement is a `Prop`, proved in `Proofs65b`:

* `EqTotalDisplacement1905`: § 4 (p. 559), "Man kann leicht zeigen, daß die Wurzel aus dem Mittelwert der Quadrate der
  Gesamtverschiebungen der Teilchen den Wert λ_x√3 besitzt."

The print finds the law of the displacement along the X-axis only. That the displacements along the Y- and Z-axes have the same law is a
hypothesis here. That the three are independent is not needed and not supposed. `three_displacements_exist` of `Proofs65b` shows
that the hypotheses can be met.
-/

namespace Einstein1905.Brownsche

open MeasureTheory

/-- § 4 (p. 559): the displacements `X 0`, `X 1`, `X 2` of a particle along the three axes in the time `t`, each distributed with the
density `f(x, t)/n` of p. 558 (`brownianDensity 1 D x t`), `D > 0`, `t > 0`. The square of each is integrable and the root of its mean
is `λ_x = √(2Dt)`; for the total displacement, whose square is the sum of the three squares, the root of the mean square is `λ_x√3`. -/
def EqTotalDisplacement1905 : Prop :=
  ∀ (S : Type) [MeasurableSpace S] (μ : Measure S) (X : Fin 3 → S → ℝ) (D t : ℝ), 0 < D → 0 < t →
    (∀ i, AEMeasurable (X i) μ) →
    (∀ i, μ.map (X i) = volume.withDensity (fun x => ENNReal.ofReal (brownianDensity 1 D x t))) →
    (∀ i, Integrable (fun s => X i s ^ 2) μ ∧ Real.sqrt (∫ s, X i s ^ 2 ∂μ) = Real.sqrt (2 * D * t)) ∧
    Real.sqrt (∫ s, (X 0 s ^ 2 + X 1 s ^ 2 + X 2 s ^ 2) ∂μ) = Real.sqrt (2 * D * t) * Real.sqrt 3

end Einstein1905.Brownsche
