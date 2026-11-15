import EinsteinFormal.Nov1915.Defs8

/-!
# Definitions for *Die Grundlage der allgemeinen Relativitätstheorie* (1916), §§ 4–5

A. Einstein, Annalen der Physik 49 (1916), 769–822; displays as printed.

The coordinate layer is the 1915 one (`EinsteinFormal.Nov1915.Defs`): a point is `x : Pt = Fin 4 → ℝ`, Lean's index
0, 1, 2, 3 is Einstein's 1, 2, 3, 4, and `pd f c x` is ∂f/∂x_c at x. The differentials dX_ν, dx_σ of § 4 and the
components A^ν, A_ν of § 5 are arrays `Fin 4 → ℝ` at a point; a matrix `Fin 4 → Fin 4 → ℝ` carries the coefficients
α_νσ of (2) or the ∂x'_σ/∂x_ν of (5).

* `mink` is the right side of (1), `quad g` the sum (3) with coefficients g, `g3 a` the coefficients that inserting (2)
  into (1) produces, `eta4` (leg 8) the constant values (4).
* A substitution of § 5 is a map `φ : Pt → Pt`, x' = φ(x); `jac φ x σ ν` is ∂x'_σ/∂x_ν at x. In the transformation laws
  the Jacobian is any matrix `J` with `J σ ν` = ∂x'_σ/∂x_ν; the print's ∂x_ν/∂x'_σ is `J⁻¹ ν σ`, the inverse matrix
  (Lean's `Matrix.inv`, which is 0 when the determinant is 0: the statements that use it assume `J.det ≠ 0`, except
  `EqZeroCovariant`, true for every J since `cov1` of a singular J is 0, `cov1_singular`).
* `contra1 J` is the law (5a), `cov1 J` the law (7).
-/

namespace Einstein1916.Grundlage

open Einstein1915.Nov4 (Pt pd)
open Einstein1915.Nov18 (eta4)

/-- The right side of (1), p. 777: ds² = −dX₁² − dX₂² − dX₃² + dX₄², as a function of the dX. -/
def mink (dX : Fin 4 → ℝ) : ℝ := -dX 0 ^ 2 - dX 1 ^ 2 - dX 2 ^ 2 + dX 3 ^ 2

/-- The sum of (3), p. 778: Σ_στ g_στ dx_σ dx_τ, over all 4 × 4 pairs. -/
def quad (g : Matrix (Fin 4) (Fin 4) ℝ) (dx : Fin 4 → ℝ) : ℝ := ∑ σ, ∑ τ, g σ τ * dx σ * dx τ

/-- The coefficients that inserting (2), dX_ν = Σ_σ α_νσ dx_σ, into (1) produces:
g_στ = Σ_ν ε_ν α_νσ α_ντ with ε = (−1, −1, −1, +1) the diagonal of (4). `a ν σ` is α_νσ. -/
def g3 (a : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun σ τ => ∑ ν, eta4 ν ν * a ν σ * a ν τ

/-- The Jacobian of a substitution x' = φ(x) at x: `jac φ x σ ν` = ∂x'_σ/∂x_ν. -/
noncomputable def jac (φ : Pt → Pt) (x : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun σ ν => pd (fun y => φ y σ) ν x

/-- (5a), p. 780: the contravariant law A^{σ'} = Σ_ν (∂x'_σ/∂x_ν) A^ν, with `J σ ν` = ∂x'_σ/∂x_ν. -/
def contra1 (J : Matrix (Fin 4) (Fin 4) ℝ) (A : Fin 4 → ℝ) (σ : Fin 4) : ℝ := ∑ ν, J σ ν * A ν

/-- (7), p. 781: the covariant law A'_σ = Σ_ν (∂x_ν/∂x'_σ) A_ν, with ∂x_ν/∂x'_σ = `J⁻¹ ν σ`. -/
noncomputable def cov1 (J : Matrix (Fin 4) (Fin 4) ℝ) (A : Fin 4 → ℝ) (σ : Fin 4) : ℝ := ∑ ν, J⁻¹ ν σ * A ν

end Einstein1916.Grundlage
