import EinsteinFormal.Grundlage1916.Defs26

/-!
# Definitions for *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 11

A. Einstein, Annalen der Physik 49 (1916), 769–822; § 11 "Einige Spezialfälle von besonderer Bedeutung", pp. 795–799,
the displays as printed.

The layer is that of legs 21–26. A point is `Pt`; ∂/∂x_σ is `Einstein1915.Nov4.pd`; g^{μν} is leg 24's `gup` of the
array g_{μν} at the point, [μν, α] is `Einstein1915.Nov4.br`, {μν, τ} is leg 25's `chr23`. A contravariant field of
rank 2 is `A : Pt → Matrix (Fin 4) (Fin 4) ℝ` with `A z α β` = A^{αβ} at z; a mixed field `M` has `M z μ α` = A_μ^α
(the covariant index first, as leg 22's `mixed2`).

* `sqrtg g z` is √−g at z, g = |g_{μν}| the determinant (the real square root; it is 0 where g ≥ 0).
* `div35 g A y` is the right side of (35), (1/√−g) ∂(√−g A^ν)/∂x_ν, for a contravariant four-vector field A.
* `rot36 A y` is (36), ∂A_μ/∂x_ν − ∂A_ν/∂x_μ.
* `B37 A y μ ν σ` is the last member of (37), ∂A_{μν}/∂x_σ + ∂A_{νσ}/∂x_μ + ∂A_{σμ}/∂x_ν.
* `ext38 g A y α β σ` is (38), ∂A^{αβ}/∂x_σ + {σϰ, α} A^{ϰβ} + {σϰ, β} A^{αϰ}, the derivative index last.
* `ext39 g M y μ α σ` is (39), ∂A_μ^α/∂x_σ − {σμ, τ} A_τ^α + {στ, α} A_μ^τ.
* `dField` is the field g_{μν} = diag(−(1 + x₁), −1, −1, +1), the values (4) with g₁₁ perturbed: the data of the
  controls `Eq34Printed` and `EqDivFormPrinted`.
-/

namespace Einstein1916.Grundlage

open Matrix Finset
open Einstein1915.Nov4 (Pt pd pd2 br)

/-- √−g at z: the square root of minus the determinant g = |g_{μν}| of the array at z. -/
noncomputable def sqrtg (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (z : Pt) : ℝ := Real.sqrt (-(g z).det)

/-- (35), p. 797, "Φ = (1/√−g) ∂/∂x_ν(√−g A^ν)", at y, summed over ν, for a contravariant four-vector field A
(`A z ν` = A^ν at z). -/
noncomputable def div35 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (A : Pt → Fin 4 → ℝ) (y : Pt) : ℝ :=
  (sqrtg g y)⁻¹ * ∑ ν, pd (fun z => sqrtg g z * A z ν) ν y

/-- (36), p. 797, "B_{μν} = ∂A_μ/∂x_ν − ∂A_ν/∂x_μ", at y. -/
noncomputable def rot36 (A : Pt → Fin 4 → ℝ) (y : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => pd (fun z => A z μ) ν y - pd (fun z => A z ν) μ y

/-- (37), p. 797, the last member, "∂A_{μν}/∂x_σ + ∂A_{νσ}/∂x_μ + ∂A_{σμ}/∂x_ν", at y. -/
noncomputable def B37 (A : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (μ ν σ : Fin 4) : ℝ :=
  pd (fun z => A z μ ν) σ y + pd (fun z => A z ν σ) μ y + pd (fun z => A z σ μ) ν y

/-- (38), p. 798, "A_σ^{αβ} = ∂A^{αβ}/∂x_σ + {σϰ, α} A^{ϰβ} + {σϰ, β} A^{αϰ}", at y, summed over ϰ, for a
contravariant field A of rank 2 (`A z α β` = A^{αβ}). -/
noncomputable def ext38 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (A : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt)
    (α β σ : Fin 4) : ℝ :=
  pd (fun z => A z α β) σ y + ∑ κ, chr23 g σ κ α y * A y κ β + ∑ κ, chr23 g σ κ β y * A y α κ

/-- (39), p. 798, "A_{μσ}^α = ∂A_μ^α/∂x_σ − {σμ, τ} A_τ^α + {στ, α} A_μ^τ", at y, summed over τ, for a mixed field
of rank 2 (`M z μ α` = A_μ^α). -/
noncomputable def ext39 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (M : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt)
    (μ α σ : Fin 4) : ℝ :=
  pd (fun z => M z μ α) σ y - ∑ τ, chr23 g σ μ τ y * M y τ α + ∑ τ, chr23 g σ τ α y * M y μ τ

/-- The field g_{μν} = diag(−(1 + x₁), −1, −1, +1) (Lean's index 0 for x₁), symmetric and C^∞, with g = −1 at the
origin. -/
noncomputable def dField : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun z => Matrix.diagonal ![-1 - z 0, -1, -1, 1]

end Einstein1916.Grundlage
