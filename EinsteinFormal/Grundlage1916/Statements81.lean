import EinsteinFormal.Grundlage1916.Defs81
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Statements: the rotating system (§ 3, pp. 774–775), leg 81

A. Einstein, *Die Grundlage der allgemeinen Relativitätstheorie*, Annalen der Physik 49 (1916), 769–822; § 3. Added
after the comparison with the print. No other leg covers §§ 1–3 (from p. 769).

`EqDisc775`: the circle of p. 774 measured with rods at rest in K and in the rotating K′, and the clock at its edge.

Readings: K′ is φ = φ′ + ω t, with r, z, t unchanged, and the circle has ω R < 1 in absolute value. A rod or clock at
rest in K′ is read through ds²: the clock's rate against t is √g₄₄, and the rod's length is √(`rodSq`), the length
orthogonal to the world line of the point at rest. This is the modern reading of the print's "Lorentzverkürzung",
which the page applies from K without a formula. The measured lengths are integrals of these over the circle and over
a radius.

Not formalized: everything else of §§ 1–3, among it the two bodies of § 2, the principle of general covariance and its
justification by coincidences (p. 776), "Es gilt daher in bezug auf K′ nicht die Euklidische Geometrie" beyond the
quotient, and what an observer at the origin sees by light (p. 775). -/

namespace Einstein1916.Grundlage

open Matrix Finset EinsteinFormal.Core

/-- pp. 774–775, for a circle of radius R > 0 about the origin with (ωR)² < 1: (i) a clock at rest in K′ on the circle
has g₄₄ = 1 − (ωR)², one at the origin g₄₄ = 1, and for ω ≠ 0 the first runs slower, √g₄₄ < 1 ("die auf der
Kreisperipherie angeordnete Uhr langsamer als die im Anfangspunkt angeordnete Uhr"); (ii) a radius measured with rods
at rest in K′ is R; (iii) the circumference so measured is 2πR/√(1 − (ωR)²); (iv) for ω = 0, rods at rest in K, the
quotient of circumference and diameter is π ("so würde man als Quotienten die Zahl π erhalten"); (v) for ω ≠ 0 it is
greater ("würde eine Zahl sein, die größer ist als π"). -/
def EqDisc775 : Prop := ∀ (ω R : ℝ), 0 < R → (ω * R) ^ 2 < 1 →
  ((∀ y : Point 4, y 0 = R → pullbackMetric (rotMap ω) cylG y 3 3 = 1 - (ω * R) ^ 2) ∧
    (∀ y : Point 4, y 0 = 0 → pullbackMetric (rotMap ω) cylG y 3 3 = 1) ∧
    (ω ≠ 0 → √(1 - (ω * R) ^ 2) < 1)) ∧
  (∫ s in (0 : ℝ)..R, √(rodSq (pullbackMetric (rotMap ω) cylG) ![s, 0, 0, 0] ![1, 0, 0])) = R ∧
  (∫ f in (0 : ℝ)..(2 * Real.pi), √(rodSq (pullbackMetric (rotMap ω) cylG) ![R, f, 0, 0] ![0, 1, 0]))
    = 2 * Real.pi * R / √(1 - (ω * R) ^ 2) ∧
  (ω = 0 → 2 * Real.pi * R / √(1 - (ω * R) ^ 2) / (2 * R) = Real.pi) ∧
  (ω ≠ 0 → Real.pi < 2 * Real.pi * R / √(1 - (ω * R) ^ 2) / (2 * R))

end Einstein1916.Grundlage
