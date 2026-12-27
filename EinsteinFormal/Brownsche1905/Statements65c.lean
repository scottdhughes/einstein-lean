import EinsteinFormal.Brownsche1905.Defs65

/-!
# Statements: the numbers of § 5 and N from λ_x (1905), leg 65c

A. Einstein, *Über die von der molekularkinetischen Theorie der Wärme geforderte Bewegung von in ruhenden Flüssigkeiten
suspendierten Teilchen*, Annalen der Physik **17** (1905), 549–560. The statement is a `Prop`, proved in `Proofs65c`:

* `EqAvogadroBrownian1905`: § 5 (pp. 559–560), `N = (t/λ_x²) · RT/(3πkP)`, and the two displacements of p. 559.

λ_x is the root of the mean square of the displacements along one axis in the time `t`. Its law is in leg 65 (`EqMeanSqDisplacement1905`). The print names no value of `R`; the value used here is ours.
-/

namespace Einstein1905.Brownsche

/-- § 5 (p. 560): "Umgekehrt läßt sich die gefundene Beziehung zur Bestimmung von N benutzen. Man erhält: N = (t/λ_x²) · RT/(3πkP)."
For positive quantities, `λ_x = √(2Dt)` with the `D` of § 3 holds if and only if `N` has this value. The numbers of p. 559:
with `N = 6·10²³`, water of 17° C (`T = 290`, rounded; `k = 1,35·10⁻²`), particles of diameter 0,001 mm (`P = 5·10⁻⁵` cm) and `R = 8,31·10⁷`, which the
print does not give, `λ_x` is `8·10⁻⁵` cm in one second ("0,8 Mikron") and `6·10⁻⁴` cm in one minute ("ca. 6 Mikron"), each to the one
figure printed. -/
def EqAvogadroBrownian1905 : Prop :=
  (∀ R T N k P t l : ℝ, 0 < R → 0 < T → 0 < N → 0 < k → 0 < P → 0 < t → 0 < l →
    (l = Real.sqrt (2 * stokesEinsteinD R T N k P * t) ↔ N = t / l ^ 2 * (R * T / (3 * Real.pi * k * P)))) ∧
  |Real.sqrt (2 * stokesEinsteinD 8.31e7 290 6e23 1.35e-2 5e-5 * 1) - 8e-5| < 0.5e-5 ∧
  |Real.sqrt (2 * stokesEinsteinD 8.31e7 290 6e23 1.35e-2 5e-5 * 60) - 6e-4| < 0.5e-4

end Einstein1905.Brownsche
