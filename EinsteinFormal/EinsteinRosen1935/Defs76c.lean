import EinsteinFormal.EinsteinRosen1935.Defs76
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Definitions for Einstein & Rosen (1935): the field equations without denominators, leg 76c

A. Einstein and N. Rosen, *The Particle Problem in the General Theory of Relativity*, Physical Review **48** (1935), 73–77, § 1 and § 2.

The paper replaces `R_kl = 0`, (3), by (3a), `R*_kl = g² R_kl = 0`, with `g` the determinant of the `g_μν`, and says that "this amounts to introducing in
place of the `g^μν` the cofactors `[g_μν]` of the `g_μν` in `g`" (p. 74). So `R*_kl` is written here with the cofactors, and nothing is divided by `g`:

* `chrStar g μ ν σ`: the Christoffel symbol `Γ^σ_μν` with the cofactors in place of the `g^σα`; it is `g Γ^σ_μν` where `g ≠ 0`.
* `ricciStar g x μ ν`: `R*_μν`. Where `g ≠ 0` it is `g² R_μν`, if the second derivatives of the `g_μν` are continuous (`EqClearedRicci1935`); it is defined
  where `g = 0` too.
* `metricJet g x`: the values at `x` of the `g_μν` and of their first and second derivatives.
* `gHom α`: the metric (1), `ds² = −dx₁² − dx₂² − dx₃² + α² x₁² dx₄²`; `homMap α`: the transformation of note 1, p. 74.
-/

namespace Einstein1935.EinsteinRosen

open Matrix Finset
open EinsteinFormal.Core

/-- The metric components are twice continuously differentiable at `x`. -/
def MetricC2At {n : ℕ} (g : MetricField n) (x : Point n) : Prop :=
  ∀ μ ν : Fin n, ContDiffAt ℝ 2 (fun z => g z μ ν) x

/-- `Σ_α adj(G)_σα [μν, α]`, where `adj(G)` is the adjugate of the matrix `G = (g_μν)`: for symmetric `g_μν` its entries are the cofactors `[g_σα]`. It is
`g Γ^σ_μν` where `g ≠ 0`. -/
noncomputable def chrStar {n : ℕ} (g : MetricField n) (μ ν σ : Fin n) (x : Point n) : ℝ :=
  ∑ α : Fin n, (g x).adjugate σ α * christoffel1 g μ ν α x

/-- `g ∂_c f − f ∂_c g`, with the determinant `g`: the numerator of the quotient rule for `∂_c (f/g)`. It is `g² ∂_c (f/g)` where `f` and `g` are
differentiable and `g ≠ 0`. -/
noncomputable def clearedDeriv {n : ℕ} (g : MetricField n) (f : Point n → ℝ) (c : Fin n) (x : Point n) : ℝ :=
  (g x).det * pderiv f c x - f x * pderiv (fun z => (g z).det) c x

/-- Einstein and Rosen's `R*_μν` of (3a), p. 74, written with the cofactors. -/
noncomputable def ricciStar {n : ℕ} (g : MetricField n) (x : Point n) (μ ν : Fin n) : ℝ :=
  ∑ ρ : Fin n, (-clearedDeriv g (chrStar g μ ν ρ) ρ x + clearedDeriv g (chrStar g μ ρ ρ) ν x
    + ∑ α : Fin n, chrStar g μ ρ α x * chrStar g α ν ρ x
    - ∑ α : Fin n, chrStar g μ ν α x * chrStar g α ρ ρ x)

/-- Names of the `g_μν`, the `∂_c g_μν` and the `∂_c ∂_d g_μν`. -/
abbrev JetIndex (n : ℕ) :=
  (Fin n × Fin n) ⊕ (Fin n × Fin n × Fin n) ⊕ (Fin n × Fin n × Fin n × Fin n)

/-- The values at `x` of the `g_μν` and of their first and second derivatives. -/
noncomputable def metricJet {n : ℕ} (g : MetricField n) (x : Point n) : JetIndex n → ℝ :=
  Sum.elim (fun p => g x p.1 p.2)
    (Sum.elim (fun p => pderiv (fun z => g z p.1 p.2.1) p.2.2 x)
      (fun p => pderiv2 (fun z => g z p.1 p.2.1) p.2.2.1 p.2.2.2 x))

/-- The metric (1), p. 74: `ds² = −dx₁² − dx₂² − dx₃² + α² x₁² dx₄²`. -/
noncomputable def gHom (α : ℝ) : MetricField 4 :=
  fun x => Matrix.diagonal ![-1, -1, -1, α ^ 2 * x 0 ^ 2]

/-- The transformation of note 1, p. 74: `ξ₁ = x₁ cosh αx₄`, `ξ₂ = x₂`, `ξ₃ = x₃`, `ξ₄ = x₁ sinh αx₄`. -/
noncomputable def homMap (α : ℝ) (x : Point 4) : Point 4 :=
  ![x 0 * Real.cosh (α * x 3), x 1, x 2, x 0 * Real.sinh (α * x 3)]

/-- The Jacobian matrix `∂ξ/∂x` of `homMap α`. -/
noncomputable def homJac (α : ℝ) (x : Point 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.cosh (α * x 3), 0, 0, α * x 0 * Real.sinh (α * x 3);
     0, 1, 0, 0;
     0, 0, 1, 0;
     Real.sinh (α * x 3), 0, 0, α * x 0 * Real.cosh (α * x 3)]

/-- A metric for comparison, not in the paper: `ds² = −dx₁² − dx₂² − dx₃² + x₁ dx₄²`. -/
noncomputable def gLin : MetricField 4 :=
  fun x => Matrix.diagonal ![-1, -1, -1, x 0]

end Einstein1935.EinsteinRosen
