import EinsteinFormal.Grundlage1916.Defs27

/-!
# Definitions for *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 12

A. Einstein, Annalen der Physik 49 (1916), 769–822; § 12 "Der Riemann-Christoffelsche Tensor", pp. 799–801, the displays
as printed.

The layer is that of legs 21–27. A point is `Pt`; ∂/∂x_σ is `Einstein1915.Nov4.pd`, and `pd2 f a b` is ∂/∂x_b of
∂f/∂x_a; {μν, τ} is leg 25's `chr23 g μ ν τ y` = g^{τα} [μν, α]; (26) is leg 26's `ext1` (the bracket {μν, τ} as
printed), (27) is `ext2` (the derivative index last); √−g is leg 27's `sqrtg`, lg the natural logarithm.

* `Amst g A y μ σ τ` is A_{μστ} of p. 800: (27) applied to the field A_{μν} = ∂A_μ/∂x_ν − {μν, ϱ} A_ϱ of p. 799, the
  Erweiterung of the four-vector field A, with σ, τ in the places of ν, σ of (27) ("bei etwas geänderter Benennung
  der Indizes").
* `B43 g y ϱ μ σ τ` is (43), B^ϱ_{μστ} = −∂{μσ, ϱ}/∂x_τ + ∂{μτ, ϱ}/∂x_σ − {μσ, α}{ατ, ϱ} + {μτ, α}{ασ, ϱ}, summed over
  α; the contravariant index ϱ first.
* `B44 g y μ ν` is B_{μν} of (44), "Durch Verjüngung von (43) bezüglich der Indizes τ und ϱ": Σ_ϱ B^ϱ_{μνϱ}.
* `R44 g y μ ν` is R_{μν} of (44), −∂{μν, α}/∂x_α + {μα, β}{νβ, α}, summed over α and β.
* `S44 g y μ ν` is S_{μν} of (44), ∂² lg√−g/∂x_μ∂x_ν − {μν, α} ∂ lg√−g/∂x_α, summed over α, the second derivative as
  `pd2` (the print has a single ∂ above ∂x_μ ∂x_ν, `Statements28.lean`).
* `dil2` is the linear change of coordinates x′ = 2x: the data of the fourth part of `EqFlatNecessary`.
-/

namespace Einstein1916.Grundlage

open Matrix Finset
open Einstein1915.Nov4 (Pt pd pd2 br)

/-- A_{μστ} of pp. 799–800, "Man setze in (27) A_{μν} = ∂A_μ/∂x_ν − {μν, ϱ} A_ϱ, d. h. die Erweiterung des Vierervektors
A_ν ein. Dann erhält man (bei etwas geänderter Benennung der Indizes) den Tensor dritten Ranges": (27) of the field
(26) of A at y, the derivative index τ last. -/
noncomputable def Amst (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (A : Pt → Fin 4 → ℝ) (y : Pt) (μ σ τ : Fin 4) : ℝ :=
  ext2 g (fun z => ext1 g A z) y μ σ τ

/-- (43), p. 800, "B^ϱ_{μστ} = −∂/∂x_τ {μσ, ϱ} + ∂/∂x_σ {μτ, ϱ} − {μσ, α}{ατ, ϱ} + {μτ, α}{ασ, ϱ}", at y, summed over
α. -/
noncomputable def B43 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (ρ μ σ τ : Fin 4) : ℝ :=
  -pd (chr23 g μ σ ρ) τ y + pd (chr23 g μ τ ρ) σ y
    - ∑ α, chr23 g μ σ α y * chr23 g α τ ρ y + ∑ α, chr23 g μ τ α y * chr23 g α σ ρ y

/-- B_{μν} of (44), p. 801, "Durch Verjüngung von (43) bezüglich der Indizes τ und ϱ": Σ_ϱ B^ϱ_{μνϱ} at y. -/
noncomputable def B44 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (μ ν : Fin 4) : ℝ := ∑ ρ, B43 g y ρ μ ν ρ

/-- R_{μν} of (44), p. 801, "R_{μν} = −∂/∂x_α {μν, α} + {μα, β}{νβ, α}", at y, summed over α and β. -/
noncomputable def R44 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (μ ν : Fin 4) : ℝ :=
  -∑ α, pd (chr23 g μ ν α) α y + ∑ α, ∑ β, chr23 g μ α β y * chr23 g ν β α y

/-- S_{μν} of (44), p. 801, "S_{μν} = ∂ lg√−g/∂x_μ∂x_ν − {μν, α} ∂ lg√−g/∂x_α", at y, summed over α, with the second
derivative ∂² lg√−g/∂x_μ∂x_ν (`pd2`: ∂/∂x_ν of ∂ lg√−g/∂x_μ); lg the natural logarithm. -/
noncomputable def S44 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (μ ν : Fin 4) : ℝ :=
  pd2 (fun z => Real.log (sqrtg g z)) μ ν y - ∑ α, chr23 g μ ν α y * pd (fun z => Real.log (sqrtg g z)) α y

/-- The linear change of coordinates x′ = 2x, with inverse x = x′/2. -/
noncomputable def dil2 : Pt ≃ Pt where
  toFun x := (2 : ℝ) • x
  invFun x := (2 : ℝ)⁻¹ • x
  left_inv x := by
    show (2 : ℝ)⁻¹ • ((2 : ℝ) • x) = x
    rw [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]
  right_inv x := by
    show (2 : ℝ) • ((2 : ℝ)⁻¹ • x) = x
    rw [smul_smul, mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul]

end Einstein1916.Grundlage
