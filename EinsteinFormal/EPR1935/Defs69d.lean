import Mathlib.Analysis.Distribution.TemperedDistribution
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Definitions for Einstein, Podolsky & Rosen (1935): the wave functions of the paper, leg 69d

A. Einstein, B. Podolsky and N. Rosen, *Can Quantum-Mechanical Description of Physical Reality Be Considered Complete?*, Physical Review **47** (1935),
777–780, equations (2)–(6), p. 778, and (9)–(18), pp. 779–780.

* `planeWave h p x`: `e^{(2πi/h) p x}`, (2) and (10). `momentumOp h`: `(h/2πi) ∂/∂x`, (3) and (13). `positionOp`: multiplication by `x`, (5) and (17).
* `eprKernel h x₀ p x₁ x₂`: the integrand `e^{(2πi/h)(x₁ − x₂ + x₀) p}` of (9). `eprPsi h x₀ p x₂`: `ψ_p(x₂)`, (12).
* `eprState h x₀ f g`, `eprPhi h x₀ x g`: `Ψ` of (9) and `φ_x` of (16), integrated against test functions. The integrands of (9) and (16) have absolute
  value `1`, so that the integrals over `p` do not converge as they stand; they are read here, as is usual for the δ-function of (14) and (16), as linear
  forms on rapidly decreasing functions, with the integral over `p` taken last. This reading is not in the print.
* `momentumDist h`, `positionDist`: the operators (3) and (17) on tempered distributions, among which both the functions (10) and the δ-functions (14) are found.
-/

namespace Einstein1935.EPR

open MeasureTheory Complex SchwartzMap

/-- `e^{(2πi/h) p x}`, (2), p. 778, and (10), p. 779. -/
noncomputable def planeWave (h p x : ℝ) : ℂ := exp (2 * Real.pi * I / h * p * x)

/-- `(h/2πi) ∂/∂x`, (3), p. 778, and (13), p. 780. -/
noncomputable def momentumOp (h : ℝ) (ψ : ℝ → ℂ) : ℝ → ℂ := fun x => h / (2 * Real.pi * I) * deriv ψ x

/-- Multiplication by the independent variable, (5), p. 778, and (17), p. 780. -/
def positionOp (ψ : ℝ → ℂ) : ℝ → ℂ := fun x => (x : ℂ) * ψ x

/-- The integrand of (9), p. 779: `e^{(2πi/h)(x₁ − x₂ + x₀) p}`. -/
noncomputable def eprKernel (h x₀ p x₁ x₂ : ℝ) : ℂ := exp (2 * Real.pi * I / h * (x₁ - x₂ + x₀) * p)

/-- `ψ_p(x₂) = e^{−(2πi/h)(x₂ − x₀) p}`, (12), p. 780. -/
noncomputable def eprPsi (h x₀ p x₂ : ℝ) : ℂ := exp (-(2 * Real.pi * I / h) * (x₂ - x₀) * p)

/-- `Ψ(x₁, x₂)` of (9), p. 779, integrated against `f(x₁) g(x₂)`. -/
noncomputable def eprState (h x₀ : ℝ) (f g : ℝ → ℂ) : ℂ :=
  ∫ p : ℝ, ∫ x₁ : ℝ, ∫ x₂ : ℝ, eprKernel h x₀ p x₁ x₂ * (f x₁ * g x₂)

/-- `φ_x(x₂)`, the first integral of (16), p. 780, integrated against `g(x₂)`. -/
noncomputable def eprPhi (h x₀ x : ℝ) (g : ℝ → ℂ) : ℂ :=
  ∫ p : ℝ, ∫ x₂ : ℝ, eprKernel h x₀ p x x₂ * g x₂

/-- `(h/2πi) ∂/∂x` on tempered distributions. -/
noncomputable def momentumDist (h : ℝ) : 𝓢'(ℝ, ℂ) →L[ℂ] 𝓢'(ℝ, ℂ) :=
  (h / (2 * Real.pi * I) : ℂ) • TemperedDistribution.derivCLM ℂ

/-- Multiplication by `x` on tempered distributions. -/
noncomputable def positionDist : 𝓢'(ℝ, ℂ) →L[ℂ] 𝓢'(ℝ, ℂ) :=
  TemperedDistribution.smulLeftCLM ℂ fun x : ℝ => (x : ℂ)

end Einstein1935.EPR
