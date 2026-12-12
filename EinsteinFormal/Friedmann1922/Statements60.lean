import EinsteinFormal.Friedmann1922.Defs60

/-!
# Statements for Friedmann (1922) and Einstein (1922–1923), leg 60

Eight `Prop` statements formalizing Alexander Friedmann's 1922 derivation of non-stationary closed cosmological
solutions (*Über die Krümmung des Raumes*, Z. Phys. 10, 377–386) together with Albert Einstein's published
objection (*Bemerkung*, Z. Phys. 11, 326) and subsequent retraction (*Notiz*, Z. Phys. 16, 228).

Strict proof isolation: this file imports only `Defs60` (no `Proofs*`).
-/

namespace Einstein1922.Friedmann

open EinsteinFormal.Core
open Einstein1917.Kosmologie (Rel14)

/-- Closed FLRW metric `gFLRW R` (Friedmann 1922, eq. `(D₃)`, p. 381) is symmetric, has determinant
`−R(t)⁶ sin⁴ χ sin² θ ≠ 0` on the chart domain with `R(t) ≠ 0`, and has explicit inverse `gFLRWInv R`. The
symmetry, determinant and inverse are unprinted (`(D₃)` is a diagonal line element). -/
def EqFriedmannMetric : Prop :=
  ∀ (R : ℝ → ℝ) (x : Point 4),
    (∀ μ ν : Fin 4, gFLRW R x μ ν = gFLRW R x ν μ) ∧
    (gFLRW R x).det = -(R (x 3) ^ 6 * Real.sin (x 0) ^ 4 * Real.sin (x 1) ^ 2) ∧
    (R (x 3) ≠ 0 → flrwChart x →
      (gFLRW R x).det ≠ 0 ∧ invMetric (gFLRW R) x = gFLRWInv R x)

/-- Exact reduction of the 16-component cosmological Einstein field equations `E_{μν} + λ g_{μν} = −κ T_{μν}`
for the closed FLRW metric `gFLRW R` and comoving dust `T6 (ρ t)` to Friedmann's two ODEs (p. 381, multiplied by
`R²`, `c = 1`): `(4) 2 R R'' + (R')² + 1 − λ R² = 0` and `(5) 3 (R')² + 3 − λ R² = κ ρ R²`. -/
def EqFriedmannFieldEquations : Prop :=
  ∀ (κ lam : ℝ) (R ρ : ℝ → ℝ) (x : Point 4),
    ContDiffAt ℝ 2 R (x 3) → R (x 3) ≠ 0 → flrwChart x →
    (flrwFieldEq κ lam R ρ x ↔ FriedmannEq4 lam R (x 3) ∧ FriedmannEq5 κ lam R ρ (x 3))

/-- Exact covariant conservation of Friedmann's comoving dust tensor `T^μ_ν = diag(0, 0, 0, ρ(t))`:
`∇_μ T^μ_ν = 0` for `ν ∈ {0, 1, 2}`, and `∇_μ T^μ_3 = ρ'(t) + 3 (R'(t)/R(t)) ρ(t) = (ρ R³)' / R³`.
Thus `∇_μ T^μ_ν = 0` is equivalent to comoving mass conservation `d/dt (ρ R³) = 0`, NOT `ρ' = 0`. Unprinted as a
computation; Einstein's *Bemerkung* (Z. Phys. 11, p. 326) displays `∂ρ/∂x₄ = 0` at this point, and his *Notiz*
(Z. Phys. 16, p. 228) says the objection rested "auf einem Rechenfehler". -/
def EqFriedmannConservation : Prop :=
  ∀ (R ρ : ℝ → ℝ) (x : Point 4),
    DifferentiableAt ℝ R (x 3) → DifferentiableAt ℝ ρ (x 3) → R (x 3) ≠ 0 → flrwChart x →
    (∀ i : Fin 4, i ≠ 3 → covDivMixed (gFLRW R) (Tmixed ρ) x i = 0) ∧
    covDivMixed (gFLRW R) (Tmixed ρ) x 3 = deriv ρ (x 3) + 3 * (deriv R (x 3) / R (x 3)) * ρ (x 3) ∧
    HasDerivAt (fun s => ρ s * R s ^ 3)
      (R (x 3) ^ 3 * covDivMixed (gFLRW R) (Tmixed ρ) x 3) (x 3)

/-- Mass integral of Friedmann (1922), from the ODEs `(4)` and `(5)`: if, at every point of `(a, b)`, `R` is `C²`
and nonzero, `ρ` is differentiable, and Friedmann's `(4)` and `(5)` hold, with `κ ≠ 0`, then `ρ(t) R(t)³` is
constant on `(a, b)`. Friedmann determines `ρ` from `(5)` in his `(8)`, p. 382. From `(5)` and the first integral
`(6)`, p. 381, one has `ρ = 3A/(κR³)` (`c = 1`), so the constant is `κ ρ R³ = 3A`. The print obtains `(6)` under
`R′ ≠ 0` ("Da `R′` nicht `= 0` ist", p. 381); this statement does not need it. -/
def EqFriedmannBianchiMass : Prop :=
  ∀ (κ lam a b : ℝ) (R ρ : ℝ → ℝ),
    κ ≠ 0 →
    (∀ t ∈ Set.Ioo a b, ContDiffAt ℝ 2 R t ∧ DifferentiableAt ℝ ρ t ∧ R t ≠ 0 ∧
      FriedmannEq4 lam R t ∧ FriedmannEq5 κ lam R ρ t) →
    ∀ s ∈ Set.Ioo a b, ∀ t ∈ Set.Ioo a b, ρ s * R s ^ 3 = ρ t * R t ^ 3

/-- Static specialization of Friedmann (1922) recovering Einstein's (1917) cylindrical static universe
(`Kosmologie1917.Rel14`: `λ = κ ρ / 2 = 1 / R₀²`), which Friedmann quotes as "das bekannte Resultat Einsteins"
(p. 380). He reaches it from the stationary world `(D₁)`; this statement sets `R′ = R″ = 0` in `(4)` and `(5)`. -/
def EqFriedmannStaticLimit : Prop :=
  ∀ (κ lam R₀ ρ₀ : ℝ), R₀ ≠ 0 →
    (FriedmannEq4 lam (fun _ => R₀) 0 ∧ FriedmannEq5 κ lam (fun _ => R₀) (fun _ => ρ₀) 0 ↔
      Rel14 κ ρ₀ lam R₀)

/-- Unprinted in Friedmann (1922): explicit closed-form non-stationary vacuum (`ρ = 0`) solution of Friedmann's
equations for `λ > 0`: `R(t) = √(3/λ) cosh(√(λ/3) t)` solves all 16 field equations everywhere on the chart and has
`R'(t) ≠ 0` for every `t ≠ 0` (the scale factor of the closed slicing of de Sitter spacetime; that identification
is not stated here). Friedmann's de Sitter world `(D₂)`, p. 379, is static. The same function, with `t − t₀` for
`t`, is printed in Lemaître (1927), (12), p. 53, as "la solution de de Sitter" (his case `α = β = 0`). -/
def EqFriedmannDeSitter : Prop :=
  ∀ (κ lam : ℝ), 0 < lam →
    (∀ x : Point 4, flrwChart x → flrwFieldEq κ lam (deSitterScale lam) (fun _ => 0) x) ∧
    (∀ t : ℝ, 0 < deSitterScale lam t) ∧
    (∀ t : ℝ, t ≠ 0 → deriv (deSitterScale lam) t ≠ 0)

/-- Unprinted: Lean refutation of Einstein (1922), *Bemerkung zu der Arbeit von A. Friedmann*
(Z. Phys. 11, 326), confirming Einstein (1923), *Notiz* (Z. Phys. 16, 228): for every `κ > 0` and every `λ : ℝ`,
there exists (existence only) a `C²` non-static positive-density closed universe `(R, ρ)` on `(−ε, ε)` satisfying all
16 cosmological Einstein field equations AND exact covariant conservation `∇_μ T^μ_ν = 0`, yet having
`R'(0) ≠ 0` and `ρ'(0) ≠ 0` (directly disproving Einstein's 1922 deduction that `∇_μ T^μ_ν = 0` leads to
`∂ρ/∂x₄ = 0`, "welche zusammen mit (8) die zeitliche Konstanz des Weltradius R erfordert", p. 326). The witness
and the refutation are unprinted; that non-static solutions exist is Friedmann's result (pp. 380–385), which the
*Notiz* accepts (p. 228). -/
def EqEinstein1922Error : Prop :=
  ∀ (κ lam : ℝ), 0 < κ →
    ∃ (ε : ℝ) (R ρ : ℝ → ℝ), 0 < ε ∧
      (∀ t ∈ Set.Ioo (-ε) ε, ContDiffAt ℝ 2 R t ∧ DifferentiableAt ℝ ρ t ∧ 0 < R t ∧ 0 < ρ t) ∧
      deriv R 0 ≠ 0 ∧
      deriv ρ 0 ≠ 0 ∧
      (∀ x : Point 4, x 3 ∈ Set.Ioo (-ε) ε → flrwChart x →
        flrwFieldEq κ lam R ρ x ∧ ∀ ν : Fin 4, covDivMixed (gFLRW R) (Tmixed ρ) x ν = 0)

/-- Unprinted: parametric cycloid identities in `η` (not stated via `FriedmannEq4`, `FriedmannEq5`) for Friedmann's
`λ = 0` matter-dominated closed universe
(the periodic world of Friedmann 1922, no. 6, p. 385, where the cycloid is not printed):
`R(η) = a (1 − cos η)`, `t(η) = a (η − sin η)` for `a > 0`, `η ∈ (0, 2π)`
satisfies `dt/dη = R(η) > 0`, `(R'/t')² + 1 = 2 a / R`, and `2 R ((R'/t')'/t') + (R'/t')² + 1 = 0`. -/
def EqFriedmannCycloid : Prop :=
  ∀ (a η : ℝ), 0 < a → η ∈ Set.Ioo 0 (2 * Real.pi) →
    let R := fun s => a * (1 - Real.cos s)
    let T := fun s => a * (s - Real.sin s)
    let Rdot := fun s => deriv R s / deriv T s
    0 < R η ∧
    deriv T η = R η ∧
    Rdot η ^ 2 + 1 = 2 * a / R η ∧
    2 * R η * (deriv Rdot η / deriv T η) + Rdot η ^ 2 + 1 = 0

end Einstein1922.Friedmann
