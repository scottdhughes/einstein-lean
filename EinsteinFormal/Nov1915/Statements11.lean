import EinsteinFormal.Nov1915.Defs11

/-!
# Statements: (5) of p. 834 and the light deflection 2α/Δ, *Erklärung der Perihelbewegung des Merkur* (18 November 1915)

Same layout as `EinsteinFormal.Nov1915.Statements10`: each statement is a `Prop`, proved in
`EinsteinFormal.Nov1915.Proofs11`. Page: p. 834, display (5). The deflection 2α/Δ, the earlier α/Δ and the numbers 1.7″,
0.85″ are prose of p. 834; "doppelt so starke Lichtstrahlenkrümmung" is prose of p. 831.

**The speed from (5).** "Die Lichtgeschwindigkeit ist durch die Gleichung (5) bestimmt", Σ g_μν dx_μ dx_ν = 0. A ray
with speed γ (the Euclidean length of dx/dx₄, as in the *Grundlage*) in the unit direction n has dx/dx₄ =
`rayVel γ n`; `Eq5` solves (5) for γ ≥ 0.

**First order.** As in leg 8 (legs 9 and 10 state their steps with exact remainders and explicit two-sided bounds), the
first-order form of a quantity is its value at α = 0 plus α times its α-derivative there (`Eq5First`). The deflection is
computed from the first-order speeds `c5first` and `cOldFirst`, in which it is linear in α, so 2α/Δ and α/Δ are exact
for them. The exact speeds `c5`, `cOld` do not enter the deflection statements.

**Huygens' principle.** "Unter Anwendung von HUYGENS' Prinzip findet man aus (5) und (4b) durch eine einfache
Rechnung": the calculation is not printed. `huygens` (`Defs11.lean`) takes it from Einstein's 1916 version (*Grundlage*
§ 22, CPAE 6 Doc. 30, pp. 198–199): B = ∫ ∂γ/∂x₁ dx₂ along the undeflected ray x₁ = Δ, γ the speed along the ray's
direction e₂, positive toward the sun. That rule is a convention here, not a theorem. `EqDeflectionMotion` checks it,
unprinted, against the equation of motion (7) of p. 835 applied to the ray.

**The earlier field.** The print displays no field for "die früheren Rechnungen, bei welchen die Hypothese Σ T^μ_μ = 0
nicht zugrunde gelegt war". `gOld` (`Defs11.lean`) is a reconstruction: (4b) with its first-order spatial part removed,
g₄₄ = 1 − α/r kept. `EqDeflectionOld`, `EqDouble` and the second halves of `Eq5`, `Eq5First` and `EqDeflectionMotion`
are claims about this reconstruction.

Not formalized: the numbers 1.7″ and 0.85″ (their inputs, the sun's mass and radius, are not printed); the redshift
remark (g₄₄ is the same in both fields by the definition of `gOld`); that Huygens' rule and the null geodesics of (4b)
agree beyond first order; which field the earlier papers actually used.
-/

namespace Einstein1915.Nov18

open Einstein1915.Nov4

/-- p. 834, (5), "die Lichtgeschwindigkeit ist durch die Gleichung (5) bestimmt": for α ≥ 0, at a point x where
1 − α/r ≥ 0, a ray with speed γ ≥ 0 in a unit direction n (n₁² + n₂² + n₃² = 1) satisfies
Σ g_μν (dx_μ/dx₄)(dx_ν/dx₄) = 0 exactly when γ is `c5 α x n` for the field (4b), and exactly when γ is `cOld α x`
for the earlier field `gOld`. -/
def Eq5 : Prop :=
  ∀ (α : ℝ) (x n : Pt) (γ : ℝ), u2 n = 1 → 0 ≤ α → 0 ≤ 1 - α / rr x → 0 ≤ γ →
    (∑ μ, ∑ ν, g4b α x μ ν * rayVel γ n μ * rayVel γ n ν = 0 ↔ γ = c5 α x n)
    ∧ (∑ μ, ∑ ν, gOld α x μ ν * rayVel γ n μ * rayVel γ n ν = 0 ↔ γ = cOld α x)

/-- p. 834, the speed of (5) "in Größen erster Ordnung" (unprinted in this paper): at α = 0 both speeds are 1, their
α-derivatives there are −(1 + (x·n/r)²)/(2r) for (4b) and −1/(2r) for the earlier field, and `c5first`, `cOldFirst`
are value plus α times derivative. -/
def Eq5First : Prop :=
  ∀ x n : Pt,
    c5 0 x n = 1
    ∧ HasDerivAt (fun α => c5 α x n) (-(1 + (xv x n / rr x) ^ 2) / (2 * rr x)) 0
    ∧ cOld 0 x = 1
    ∧ HasDerivAt (fun α => cOld α x) (-1 / (2 * rr x)) 0
    ∧ ∀ α : ℝ, c5first α x n = c5 0 x n + α * (-(1 + (xv x n / rr x) ^ 2) / (2 * rr x))
        ∧ cOldFirst α x = cOld 0 x + α * (-1 / (2 * rr x))

/-- The two integrals of the "einfache Rechnung" (unprinted), over the whole line x₂ ∈ ℝ, for Δ > 0 and
ρ = √(Δ² + x₂²): ∫ Δ/ρ³ dx₂ = 2/Δ and ∫ Δx₂²/ρ⁵ dx₂ = 2/(3Δ), both convergent. -/
def EqRayIntegrals : Prop :=
  ∀ Δ : ℝ, 0 < Δ →
    MeasureTheory.Integrable (fun y : ℝ => Δ / Real.sqrt (Δ ^ 2 + y ^ 2) ^ 3)
    ∧ ∫ y : ℝ, Δ / Real.sqrt (Δ ^ 2 + y ^ 2) ^ 3 = 2 / Δ
    ∧ MeasureTheory.Integrable (fun y : ℝ => Δ * y ^ 2 / Real.sqrt (Δ ^ 2 + y ^ 2) ^ 5)
    ∧ ∫ y : ℝ, Δ * y ^ 2 / Real.sqrt (Δ ^ 2 + y ^ 2) ^ 5 = 2 / (3 * Δ)

/-- p. 834, "Unter Anwendung von HUYGENS' Prinzip findet man aus (5) und (4b) durch eine einfache Rechnung, daß ein an
der Sonne im Abstand Δ vorbeigehender Lichtstrahl eine Winkelablenkung von der Größe 2α/Δ erleidet": for the
first-order speed of (5) and (4b) along the ray's direction e₂, on the line x₁ = Δ > 0, x₃ = 0 the speed is
differentiable at every point, its gradient ∂c/∂x₁ is integrable over x₂, and the Huygens deflection is 2α/Δ (toward
the sun for α > 0). -/
def EqDeflection : Prop :=
  ∀ α Δ : ℝ, 0 < Δ →
    (∀ y : ℝ, DifferentiableAt ℝ (fun x => c5first α x e2) (pl Δ y))
    ∧ MeasureTheory.Integrable (fun y : ℝ => pd (fun x => c5first α x e2) 0 (pl Δ y))
    ∧ huygens (fun x => c5first α x e2) Δ = 2 * α / Δ

/-- p. 834, "während die früheren Rechnungen, bei welchen die Hypothese Σ T^μ_μ = 0 nicht zugrunde gelegt war, den Wert
α/Δ ergeben hatten": the same for the first-order speed of the reconstructed earlier field `gOld`. -/
def EqDeflectionOld : Prop :=
  ∀ α Δ : ℝ, 0 < Δ →
    (∀ y : ℝ, DifferentiableAt ℝ (fun x => cOldFirst α x) (pl Δ y))
    ∧ MeasureTheory.Integrable (fun y : ℝ => pd (fun x => cOldFirst α x) 0 (pl Δ y))
    ∧ huygens (fun x => cOldFirst α x) Δ = α / Δ

/-- p. 831, "daß die Theorie eine stärkere (doppelt so starke) Lichtstrahlenkrümmung durch Gravitationsfelder zur
Konsequenz hat als gemäß meinen früheren Untersuchungen": for every α and Δ > 0 the deflection of `EqDeflection` is
twice that of `EqDeflectionOld`. -/
def EqDouble : Prop :=
  ∀ α Δ : ℝ, 0 < Δ → huygens (fun x => c5first α x e2) Δ = 2 * huygens (fun x => cOldFirst α x) Δ

/-- Unprinted: a check of the Huygens rule against the equation of motion (7) of p. 835, applied to the light ray
with an affine parameter in place of s (ds = 0 for light). Along the undeflected ray x = (Δ, x₂, 0, 0), Δ > 0, with
velocity `u24` = (0, 1, 0, 1), the x₁ component of the right side of (7), Σ Γ^1_στ u_σ u_τ, is differentiable in α
at α = 0 at every point; its first-order part (the α-derivative there) is integrable over x₂, with integral −2/Δ for
(4b) and −1/Δ for the earlier field `gOld`. Times α, these are the first-order changes of dx₁/dx₄ over the whole ray,
−2α/Δ and −α/Δ: turns toward −x₁ (the sun) by the angles 2α/Δ and α/Δ, which `huygens` counts positive in
`EqDeflection` and `EqDeflectionOld`. -/
def EqDeflectionMotion : Prop :=
  ∀ Δ : ℝ, 0 < Δ →
    (∀ y : ℝ, DifferentiableAt ℝ (fun α => rhs7 (g4b α) (pl Δ y) u24 0) 0)
    ∧ MeasureTheory.Integrable (fun y : ℝ => deriv (fun α => rhs7 (g4b α) (pl Δ y) u24 0) 0)
    ∧ ∫ y : ℝ, deriv (fun α => rhs7 (g4b α) (pl Δ y) u24 0) 0 = -2 / Δ
    ∧ (∀ y : ℝ, DifferentiableAt ℝ (fun α => rhs7 (gOld α) (pl Δ y) u24 0) 0)
    ∧ MeasureTheory.Integrable (fun y : ℝ => deriv (fun α => rhs7 (gOld α) (pl Δ y) u24 0) 0)
    ∧ ∫ y : ℝ, deriv (fun α => rhs7 (gOld α) (pl Δ y) u24 0) 0 = -1 / Δ

end Einstein1915.Nov18
