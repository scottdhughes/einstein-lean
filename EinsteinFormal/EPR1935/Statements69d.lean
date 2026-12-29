import EinsteinFormal.EPR1935.Defs69d
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Statements for Einstein, Podolsky & Rosen (1935): the wave functions of the paper, leg 69d

A. Einstein, B. Podolsky and N. Rosen, *Can Quantum-Mechanical Description of Physical Reality Be Considered Complete?*, Physical Review **47** (1935),
777–780. Each statement is a `Prop`, proved in `Proofs69d`:

* `EqPlaneWave1935`: the state (2) of one particle, (4)–(6), p. 778.
* `EqEPRExample1935`: the example of two particles, (9)–(18), pp. 779–780.

Only the equations are stated. The criterion of reality, the condition of completeness, the change of the state by a measurement and the conclusion of the
paper are not formalized.
-/

namespace Einstein1935.EPR

open MeasureTheory Complex SchwartzMap

/-- p. 778: a particle in the state (2), `ψ = e^{(2πi/h) p₀ x}`, for `h > 0`.

1. (4): `(h/2πi) ∂ψ/∂x = p₀ ψ`.
2. (5): `x ψ ≠ a ψ`, for every number `a`.
3. (6): `P(a, b) = ∫_a^b ψ̄ ψ dx = b − a`.
4. "if the operators corresponding to two physical quantities, say `A` and `B`, do not commute … then the precise knowledge of one of them precludes such a
   knowledge of the other", read for the operators (3) and (5) of momentum and coordinate: no differentiable function other than `0` is an eigenfunction of
   both. -/
def EqPlaneWave1935 : Prop :=
  ∀ h : ℝ, 0 < h →
    (∀ p₀ x : ℝ, momentumOp h (planeWave h p₀) x = p₀ * planeWave h p₀ x) ∧
    (∀ (p₀ : ℝ) (a : ℂ), positionOp (planeWave h p₀) ≠ fun x => a * planeWave h p₀ x) ∧
    (∀ p₀ a b : ℝ, ∫ x in a..b, (starRingEnd ℂ) (planeWave h p₀ x) * planeWave h p₀ x = ((b - a : ℝ) : ℂ)) ∧
    (∀ ψ : ℝ → ℂ, Differentiable ℝ ψ → ∀ a b : ℂ, (∀ x, momentumOp h ψ x = a * ψ x) → (∀ x, positionOp ψ x = b * ψ x) → ∀ x, ψ x = 0)

/-- pp. 779–780: the two particles with `Ψ(x₁, x₂) = ∫ e^{(2πi/h)(x₁ − x₂ + x₀) p} dp`, (9), for `h > 0`. `f(x₁)` and `g(x₂)` are arbitrary rapidly decreasing
functions; `Ψ`, `φ_x` and the δ-functions are integrated against them (see `Defs69d`), and the integrals over `p` then converge.

1. (10)–(12): the integrand of (9) is `ψ_p(x₂) u_p(x₁)` with `u_p(x₁) = e^{(2πi/h) p x₁}` and `ψ_p(x₂) = e^{−(2πi/h)(x₂ − x₀) p}`, and
   `Ψ = ∫ ψ_p(x₂) u_p(x₁) dp`.
2. (10), (13): `u_p` and `ψ_p` are eigenfunctions of the momentum of the first and of the second particle, for the eigenvalues `p` and `−p`.
3. (16): `φ_x(x₂) = ∫ e^{(2πi/h)(x − x₂ + x₀) p} dp = h δ(x − x₂ + x₀)`.
4. (14), (15): `Ψ = ∫ φ_x(x₂) v_x(x₁) dx`, where `v_x(x₁) = δ(x₁ − x)` gives `f(x)`.
5. (17): `φ_x` is an eigenfunction of `Q = x₂` for the eigenvalue `x + x₀`.
6. (18): `PQ − QP = h/2πi`, on differentiable functions. -/
def EqEPRExample1935 : Prop :=
  ∀ h x₀ : ℝ, 0 < h →
    ((∀ p x₁ x₂ : ℝ, eprKernel h x₀ p x₁ x₂ = eprPsi h x₀ p x₂ * planeWave h p x₁) ∧
      ∀ f g : 𝓢(ℝ, ℂ), Integrable (fun p : ℝ => ∫ x₁ : ℝ, ∫ x₂ : ℝ, eprKernel h x₀ p x₁ x₂ * (f x₁ * g x₂)) ∧
        eprState h x₀ f g = ∫ p : ℝ, (∫ x₂ : ℝ, eprPsi h x₀ p x₂ * g x₂) * ∫ x₁ : ℝ, planeWave h p x₁ * f x₁) ∧
    (∀ p x : ℝ, momentumOp h (planeWave h p) x = p * planeWave h p x ∧ momentumOp h (eprPsi h x₀ p) x = -p * eprPsi h x₀ p x) ∧
    (∀ (x : ℝ) (g : 𝓢(ℝ, ℂ)), Integrable (fun p : ℝ => ∫ x₂ : ℝ, eprKernel h x₀ p x x₂ * g x₂) ∧ eprPhi h x₀ x g = h * g (x + x₀)) ∧
    (∀ f g : 𝓢(ℝ, ℂ), eprState h x₀ f g = ∫ x : ℝ, eprPhi h x₀ x g * f x) ∧
    (∀ (x : ℝ) (g : 𝓢(ℝ, ℂ)), eprPhi h x₀ x (positionOp g) = (x + x₀) * eprPhi h x₀ x g) ∧
    (∀ (ψ : ℝ → ℂ) (x : ℝ), DifferentiableAt ℝ ψ x →
      momentumOp h (positionOp ψ) x - positionOp (momentumOp h ψ) x = h / (2 * Real.pi * I) * ψ x)

end Einstein1935.EPR
