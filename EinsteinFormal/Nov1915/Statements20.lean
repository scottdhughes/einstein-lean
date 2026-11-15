import EinsteinFormal.Nov1915.Statements10

/-!
# Statements: an orbit of (11) between perihelion and aphelion (18 November 1915, pp. 838–839), leg 20

Same layout as `EinsteinFormal.Nov1915.Statements10`: each statement is a `Prop`, proved in
`EinsteinFormal.Nov1915.Proofs20`. No new definition: the cubic of (11) is `P11` (`Defs10.lean`), its roots α₁ < α₂ are
the reciprocal extreme distances of p. 838.

Leg 10 takes the orbit as a hypothesis: `EqPhiInt` an arc x = X(φ) of (11) running monotonically between the roots,
`Eq13` a full revolution perihelion → aphelion → perihelion. No leg constructs one, and the earlier witnesses are
circular, which those two statements exclude (α₁ < α₂). This leg states that such orbits exist, the half-orbit for every
parameter set `EqPhi` admits and the full orbit for every one `Eq12` and `Eq13` admit (`EqPhiInt` itself assumes neither
α > 0 nor the roots nor their smallness): so their hypotheses are satisfiable, the first display of p. 838 is the angle
of an actual arc, and the advance of (13) is the advance of an actual orbit of (11).

**What is claimed.** An arc x = X(φ) on a closed interval of the angle, with its derivative given as a function X′
there, satisfying (11) pointwise, strictly monotone between its turning points, which are the roots of P (where X′² = P
forces X′ = 0). Nothing is claimed about X outside the interval named, except that the two-sided derivative at the
endpoints constrains it there to first order. Lean's junk values as in `Statements10.lean`.

Not formalized here: that the arc is the only solution of (11) with these turning points; the continuation beyond one
revolution; the closeness of the roots ("sehr benachbart": the print says it of the roots, not of the orbit's shape);
the motion in the time s along the orbit. That x = 1/r never meets the third root follows on the interval from the
conjuncts: X stays in [α₁, α₂] by monotonicity, and the third root lies beyond α₂ (`EqFactor`).
-/

namespace Einstein1915.Nov18

/-- p. 838, the arc behind the first display: for α > 0 and roots 0 ≤ α₁ < α₂ of P with α(α₁ + α₂) ≤ ¼ (the hypotheses
of `EqPhi`), there is an arc x = X(φ) of (11) with derivative X′ on an interval [φ₁, φ₂], strictly increasing from the
aphelion α₁ at φ₁ to the perihelion α₂ at φ₂ (at the admitted α₁ = 0, `halfOrbit_admits_zero_root`, α₁ is the boundary
at infinite distance, which the print's planet never meets): the hypotheses of `EqPhiInt` (its positivity of P between
the roots is `EqFactor`), under which `EqPhiInt` makes φ₂ − φ₁ the integral of the first display. -/
def HalfOrbitExists : Prop :=
  ∀ (A B α α₁ α₂ : ℝ), 0 < α → 0 ≤ α₁ → α₁ < α₂ → P11 A B α α₁ = 0 → P11 A B α α₂ = 0 →
    α * (α₁ + α₂) ≤ 1 / 4 →
    ∃ (φ₁ φ₂ : ℝ) (X X' : ℝ → ℝ), φ₁ < φ₂
      ∧ (∀ φ ∈ Set.Icc φ₁ φ₂, HasDerivAt X (X' φ) φ)
      ∧ (∀ φ ∈ Set.Icc φ₁ φ₂, X' φ ^ 2 = P11 A B α (X φ))
      ∧ StrictMonoOn X (Set.Icc φ₁ φ₂) ∧ X φ₁ = α₁ ∧ X φ₂ = α₂

/-- p. 838, the orbit behind (13): for every parameter set admitted by `Eq12` and `Eq13` (α > 0, a > 0, 0 < e < 1, the
reciprocal extreme distances 1/(a(1 + e)) and 1/(a(1 − e)) roots of P, k = α/(a(1 − e²)) ≤ ⅛) there is an orbit x = X(φ)
of (11) with derivative X′ on [φ₀, φ₂] with a middle point φ₁, running from the perihelion x = 1/(a(1 − e)) at φ₀ down
to the aphelion x = 1/(a(1 + e)) at φ₁ and back up to the perihelion at φ₂: exactly the hypotheses of `Eq13`. -/
def OrbitExists : Prop :=
  ∀ (A B α a e : ℝ), 0 < α → 0 < a → 0 < e → e < 1 →
    P11 A B α (1 / (a * (1 + e))) = 0 → P11 A B α (1 / (a * (1 - e))) = 0 →
    α / (a * (1 - e ^ 2)) ≤ 1 / 8 →
    ∃ (φ₀ φ₁ φ₂ : ℝ) (X X' : ℝ → ℝ), φ₀ < φ₁ ∧ φ₁ < φ₂
      ∧ (∀ φ ∈ Set.Icc φ₀ φ₂, HasDerivAt X (X' φ) φ)
      ∧ (∀ φ ∈ Set.Icc φ₀ φ₂, X' φ ^ 2 = P11 A B α (X φ))
      ∧ StrictAntiOn X (Set.Icc φ₀ φ₁) ∧ StrictMonoOn X (Set.Icc φ₁ φ₂)
      ∧ X φ₀ = 1 / (a * (1 - e)) ∧ X φ₁ = 1 / (a * (1 + e)) ∧ X φ₂ = 1 / (a * (1 - e))

/-- p. 838, "Bei einem ganzen Umlauf rückt also das Perihel um ε = 3πα/(a(1 − e²)) im Sinne der Bahnbewegung vor", for
an actual orbit: under the hypotheses of `OrbitExists` there is an orbit of (11) as there, perihelion to perihelion over
[φ₀, φ₂], whose advance (φ₂ − φ₀) − 2π lies between 3πk and 3πk + 32πk², k = α/(a(1 − e²)) (the bounds of `Eq13`). -/
def AdvanceOfOrbit : Prop :=
  ∀ (A B α a e : ℝ), 0 < α → 0 < a → 0 < e → e < 1 →
    P11 A B α (1 / (a * (1 + e))) = 0 → P11 A B α (1 / (a * (1 - e))) = 0 →
    α / (a * (1 - e ^ 2)) ≤ 1 / 8 →
    ∃ (φ₀ φ₁ φ₂ : ℝ) (X X' : ℝ → ℝ), φ₀ < φ₁ ∧ φ₁ < φ₂
      ∧ (∀ φ ∈ Set.Icc φ₀ φ₂, HasDerivAt X (X' φ) φ)
      ∧ (∀ φ ∈ Set.Icc φ₀ φ₂, X' φ ^ 2 = P11 A B α (X φ))
      ∧ StrictAntiOn X (Set.Icc φ₀ φ₁) ∧ StrictMonoOn X (Set.Icc φ₁ φ₂)
      ∧ X φ₀ = 1 / (a * (1 - e)) ∧ X φ₁ = 1 / (a * (1 + e)) ∧ X φ₂ = 1 / (a * (1 - e))
      ∧ 3 * Real.pi * (α / (a * (1 - e ^ 2))) ≤ (φ₂ - φ₀) - 2 * Real.pi
      ∧ (φ₂ - φ₀) - 2 * Real.pi ≤ 3 * Real.pi * (α / (a * (1 - e ^ 2))) + 32 * Real.pi * (α / (a * (1 - e ^ 2))) ^ 2

end Einstein1915.Nov18
