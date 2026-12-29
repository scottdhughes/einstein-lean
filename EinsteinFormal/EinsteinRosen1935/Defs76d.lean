import EinsteinFormal.EinsteinRosen1935.Defs76c
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Definitions for Einstein & Rosen (1935), § 3: combined field, electricity, leg 76d

A. Einstein and N. Rosen, *The Particle Problem in the General Theory of Relativity*, Physical Review **48** (1935), 73–77, § 3 (pp. 76–77).
Coordinates `x = (r, θ, φ, t)` or `(u, θ, φ, t)`, signature `(−, −, −, +)`; the potential is written `φ_μ`.

* `fieldTensor φ`: `φ_μν = ∂φ_μ/∂x^ν − ∂φ_ν/∂x^μ`; `maxwellDiv g φ x μ`: `φ_μν;σ g^νσ`, the left side of (6).
* `emTensor g φ x i k`: `T_ik = ¼ g_ik φ_αβ φ^αβ − φ_iα φ_k^α`, (7).
* `maxwellStar`, `fieldStar`: the left sides of (9), written with the cofactors `[g_μν]` in place of the `g^μν`, so that nothing is divided by `g`.
* `gCharge m q`, `potCharge ε`: the solution (8), with `q = ε²`; with `q = −ε²` the solution of note 4.
* `gCharge0 ε`, `potCharge0 ε`: the solution (8a). `gChargeM m ε`, `potChargeM m ε`: the same for every mass, with an unprinted substitution.
-/

namespace Einstein1935.EinsteinRosen

open Matrix Finset
open EinsteinFormal.Core

/-- `φ_μν = ∂φ_μ/∂x^ν − ∂φ_ν/∂x^μ`, p. 76. -/
noncomputable def fieldTensor {n : ℕ} (φ : Point n → Fin n → ℝ) : MetricField n :=
  fun x => Matrix.of fun μ ν => pderiv (fun z => φ z μ) ν x - pderiv (fun z => φ z ν) μ x

/-- The left side of (6), p. 76: `φ_μν;σ g^νσ`. -/
noncomputable def maxwellDiv {n : ℕ} (g : MetricField n) (φ : Point n → Fin n → ℝ) (x : Point n) (μ : Fin n) : ℝ :=
  ∑ ν : Fin n, ∑ σ : Fin n, covDerivTensor2 g (fieldTensor φ) x μ ν σ * invMetric g x ν σ

/-- `φ_αβ φ^αβ`, with the indices raised by the matrix `h` (`h = g^μν`, or the cofactors). -/
noncomputable def fieldSq {n : ℕ} (h : Matrix (Fin n) (Fin n) ℝ) (F : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ α : Fin n, ∑ β : Fin n, ∑ γ : Fin n, ∑ δ : Fin n, F α β * F γ δ * h α γ * h β δ

/-- `φ_iα φ_k^α`, with the index raised by the matrix `h`. -/
noncomputable def fieldProd {n : ℕ} (h : Matrix (Fin n) (Fin n) ℝ) (F : Matrix (Fin n) (Fin n) ℝ) (i k : Fin n) : ℝ :=
  ∑ α : Fin n, ∑ β : Fin n, F i α * F k β * h α β

/-- (7), p. 76: `T_ik = ¼ g_ik φ_αβ φ^αβ − φ_iα φ_k^α`. -/
noncomputable def emTensor {n : ℕ} (g : MetricField n) (φ : Point n → Fin n → ℝ) (x : Point n) (i k : Fin n) : ℝ :=
  1 / 4 * g x i k * fieldSq (invMetric g x) (fieldTensor φ x) - fieldProd (invMetric g x) (fieldTensor φ x) i k

/-- `g² φ_μν;σ g^νσ` of (9), p. 77, written with the cofactors. -/
noncomputable def maxwellStar {n : ℕ} (g : MetricField n) (φ : Point n → Fin n → ℝ) (x : Point n) (μ : Fin n) : ℝ :=
  ∑ ν : Fin n, ∑ σ : Fin n, ((g x).det * pderiv (fun z => fieldTensor φ z μ ν) σ x
    - ∑ τ : Fin n, chrStar g σ μ τ x * fieldTensor φ x τ ν
    - ∑ τ : Fin n, chrStar g σ ν τ x * fieldTensor φ x μ τ) * (g x).adjugate ν σ

/-- `g² (R_ik + φ_iα φ_k^α − ¼ g_ik φ_αβ φ^αβ)` of (9), p. 77, written with the cofactors. -/
noncomputable def fieldStar {n : ℕ} (g : MetricField n) (φ : Point n → Fin n → ℝ) (x : Point n) (i k : Fin n) : ℝ :=
  ricciStar g x i k + (g x).det * fieldProd (g x).adjugate (fieldTensor φ x) i k
    - 1 / 4 * g x i k * fieldSq (g x).adjugate (fieldTensor φ x)

/-- The static metric `ds² = −A dx₁² − B (dθ² + sin²θ dφ²) + C dt²` with `A`, `B`, `C` functions of `x₁`. -/
noncomputable def gStatic (A B C : ℝ → ℝ) : MetricField 4 :=
  fun x => Matrix.diagonal ![-A (x 0), -B (x 0), -(B (x 0) * Real.sin (x 1) ^ 2), C (x 0)]

/-- `φ₁ = φ₂ = φ₃ = 0`, `φ₄ = P(x₁)`. -/
def potStatic (P : ℝ → ℝ) : Point 4 → Fin 4 → ℝ := fun x => ![0, 0, 0, P (x 0)]

/-- `1 − 2m/r − q/2r²`; `q = ε²` in (8), p. 77, and `q = −ε²` in note 4. -/
noncomputable def chargeFactor (m q r : ℝ) : ℝ := 1 - 2 * m / r - q / (2 * r ^ 2)

/-- The metric (8), p. 77, for `q = ε²`. -/
noncomputable def gCharge (m q : ℝ) : MetricField 4 :=
  gStatic (fun r => 1 / chargeFactor m q r) (fun r => r ^ 2) (chargeFactor m q)

/-- The potential of (8), p. 77: `φ₄ = ε/r`. -/
noncomputable def potCharge (ε : ℝ) : Point 4 → Fin 4 → ℝ := potStatic fun r => ε / r

/-- The metric (8a), p. 77: `ds² = −du² − (u² + ε²/2)(dθ² + sin²θ dφ²) + [2u²/(2u² + ε²)] dt²`. -/
noncomputable def gCharge0 (ε : ℝ) : MetricField 4 :=
  gStatic (fun _ => 1) (fun u => u ^ 2 + ε ^ 2 / 2) (fun u => 2 * u ^ 2 / (2 * u ^ 2 + ε ^ 2))

/-- The potential of (8a), p. 77: `φ₄ = ε/(u² + ε²/2)^½`. -/
noncomputable def potCharge0 (ε : ℝ) : Point 4 → Fin 4 → ℝ := potStatic fun u => ε / Real.sqrt (u ^ 2 + ε ^ 2 / 2)

/-- `r₀ = m + (m² + ε²/2)^½`: for `ε ≠ 0` the positive zero of `1 − 2m/r − ε²/2r²`. -/
noncomputable def rCharge (m ε : ℝ) : ℝ := m + Real.sqrt (m ^ 2 + ε ^ 2 / 2)

/-- For `ε ≠ 0`, the metric (8) in the variable `u` with `r = r₀ + u²`, `r₀ = rCharge m ε`, continued to `u = 0`. The other zero of `1 − 2m/r − ε²/2r²` is
`2m − r₀`. -/
noncomputable def gChargeM (m ε : ℝ) : MetricField 4 :=
  gStatic (fun u => 4 * (rCharge m ε + u ^ 2) ^ 2 / (2 * rCharge m ε - 2 * m + u ^ 2)) (fun u => (rCharge m ε + u ^ 2) ^ 2)
    (fun u => u ^ 2 * (2 * rCharge m ε - 2 * m + u ^ 2) / (rCharge m ε + u ^ 2) ^ 2)

/-- The potential of (8) in the variable `u` of `gChargeM`. -/
noncomputable def potChargeM (m ε : ℝ) : Point 4 → Fin 4 → ℝ := potStatic fun u => ε / (rCharge m ε + u ^ 2)

/-- `x₁ ↦ ρ(x₁)`, the other coordinates unchanged. -/
def radialMap (ρ : ℝ → ℝ) (x : Point 4) : Point 4 := ![ρ (x 0), x 1, x 2, x 3]

/-- The Jacobian matrix `diag(ρ′(x₁), 1, 1, 1)`, with `d` for `ρ′(x₁)`. -/
def radialJac (d : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![d, 1, 1, 1]

end Einstein1935.EinsteinRosen
