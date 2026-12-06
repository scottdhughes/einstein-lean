import EinsteinFormal.Energiesatz1918.Defs54

/-!
# Definitions: *Der Energiesatz in der allgemeinen Relativitätstheorie* (1918), (6) and the four-vector, leg 55

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1918, 448–459. § 2, p. 451, (6)
and the sentences around it; § 3, p. 454, "Da die 𝔘^ν_σ für lineare Substitutionen Tensorcharakter haben"; § 5,
pp. 457–458.

For a linear substitution x′ = Ax + b (A invertible), so that ∂x′_ν/∂x_α = A_να and ∂x_β/∂x′_σ = (A⁻¹)_βσ:
* `gLin A b g` is the field in the new coordinates, g′_μν(x′) = (∂x_α/∂x′_μ)(∂x_β/∂x′_ν) g_αβ(x) =
  ((A⁻¹)ᵀ g(x) A⁻¹)_μν, x = A⁻¹(x′ − b);
* `ULin A b U` carries a complex U (`U ν σ` is 𝔘^ν_σ) to the new coordinates as a mixed tensor density of weight 1,
  𝔘′^ν_σ(x′) = |det A|⁻¹ Σ_αβ A_να (A⁻¹)_βσ 𝔘^α_β(x); the density weight is |∂x/∂x′| = |det A|⁻¹, as √−g′ =
  √−g/|det A|;
* dx′/ds = A dx/ds, written `A *ᵥ u` in the statements.
`Lor Λ`: Λ is a Lorentz transformation that keeps the direction of time, Λᵀ η Λ = η with η = `etaG` =
diag(−1, −1, −1, 1), and Λ₄₄ > 0. Leg 53's `gTr`, `TTr`, `uTr` are the case A = diag(ε), ε_μ = ±1.
-/

namespace Einstein1918.Energiesatz

open Matrix Finset MeasureTheory
open Einstein1915.Nov4 (Pt pd)

/-- The field in the coordinates x′ = Ax + b: g′(x′) = (A⁻¹)ᵀ g(A⁻¹(x′ − b)) A⁻¹. -/
noncomputable def gLin (A : Matrix (Fin 4) (Fin 4) ℝ) (b : Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  (A⁻¹)ᵀ * g (A⁻¹ *ᵥ (x - b)) * A⁻¹

/-- A complex carried to the coordinates x′ = Ax + b as a mixed tensor density of weight 1:
𝔘′^ν_σ(x′) = |det A|⁻¹ Σ_α Σ_β A_να (A⁻¹)_βσ 𝔘^α_β(A⁻¹(x′ − b)). -/
noncomputable def ULin (A : Matrix (Fin 4) (Fin 4) ℝ) (b : Pt) (U : Fin 4 → Fin 4 → Pt → ℝ) (ν σ : Fin 4) (x : Pt) :
    ℝ :=
  |A.det|⁻¹ * ∑ α, ∑ β, A ν α * A⁻¹ β σ * U α β (A⁻¹ *ᵥ (x - b))

/-- Λ is a Lorentz transformation keeping the direction of time: Λᵀ η Λ = η, η = diag(−1, −1, −1, 1), Λ₄₄ > 0. -/
def Lor (Λ : Matrix (Fin 4) (Fin 4) ℝ) : Prop := Λᵀ * etaG * Λ = etaG ∧ 0 < Λ 3 3

end Einstein1918.Energiesatz
