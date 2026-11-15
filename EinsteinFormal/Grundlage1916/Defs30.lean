import EinsteinFormal.Grundlage1916.Defs29

/-!
# Definitions for *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 14

A. Einstein, Annalen der Physik 49 (1916), 769–822; § 14 "Die Feldgleichungen der Gravitation bei Abwesenheit von
Materie", pp. 802–804, the display as printed.

The layer is that of legs 21–29. A point is `Pt` (Lean's index 0, 1, 2, 3 for Einstein's 1, 2, 3, 4); a field of
fundamental tensors is `g : Pt → Matrix (Fin 4) (Fin 4) ℝ`; B^ϱ_{μστ} of (43) is leg 28's `B43 g y ϱ μ σ τ`, B_{μν} of
(44) its `B44 g y μ ν`; Γ^τ_{μν} of (45) is leg 29's `Gam45 g μ ν τ y` (the upper index last); √−g is leg 27's
`sqrtg`; g^{μν} is leg 24's `gup` of the array g_{μν} (`gup g μ ν` = (g⁻¹)_{νμ}).

* `row47 g y μ ν` is the left side of the first row of (47) at y, with the sums over α and β written out.
* `trB g y` is g^{αβ} B_{αβ} at y, summed over α and β.
* `Blam g lam y μ ν` is the tensor of footnote 1) of p. 804, B_{μν} + λ g_{μν} (g^{αβ} B_{αβ}), at y, with `lam` for λ.
* `ppG` is the data of `EqTooStrong`: g₁₁ = g₂₂ = −1, g₃₃ = x₁² − x₂², g₃₄ = g₄₃ = 1 in Einstein's indices, every other
  g_{μν} 0.
* `dsG` is the data of `EqFootnoteLam` and `EqCosmoTerm`: g_{μν} = diag(−e^{2x₄}, −e^{2x₄}, −e^{2x₄}, 1) in Einstein's
  indices.
-/

namespace Einstein1916.Grundlage

open Matrix Finset
open Einstein1915.Nov4 (Pt pd br)

/-- The left side of the first row of (47), p. 803, "∂Γ^α_{μν}/∂x_α + Γ^α_{μβ} Γ^β_{να}", at y, summed over α and β. -/
noncomputable def row47 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (μ ν : Fin 4) : ℝ :=
  ∑ α, pd (fun z => Gam45 g μ ν α z) α y + ∑ α, ∑ β, Gam45 g μ β α y * Gam45 g ν α β y

/-- g^{αβ} B_{αβ} of footnote 1) of p. 804, at y, summed over α and β. -/
noncomputable def trB (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) : ℝ := ∑ α, ∑ β, gup (g y) α β * B44 g y α β

/-- Footnote 1) of p. 804, "dem Tensor B_{μν} + λ g_{μν} (g^{αβ} B_{αβ})", at y, `lam` for the constant λ. -/
noncomputable def Blam (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (lam : ℝ) (y : Pt) (μ ν : Fin 4) : ℝ :=
  B44 g y μ ν + lam * g y μ ν * trB g y

/-- The field g₁₁ = g₂₂ = −1, g₃₃ = x₁² − x₂², g₃₄ = g₄₃ = 1 (Einstein's indices), every other g_{μν} 0: in Lean's
indices g₀₀ = g₁₁ = −1, g₂₂ = x₀² − x₁², g₂₃ = g₃₂ = 1. -/
noncomputable def ppG : Pt → Matrix (Fin 4) (Fin 4) ℝ :=
  fun z => !![-1, 0, 0, 0; 0, -1, 0, 0; 0, 0, z 0 ^ 2 - z 1 ^ 2, 1; 0, 0, 1, 0]

/-- The field g_{μν} = diag(−e^{2x₄}, −e^{2x₄}, −e^{2x₄}, 1) (Einstein's indices; Lean's x₃ for x₄). -/
noncomputable def dsG : Pt → Matrix (Fin 4) (Fin 4) ℝ :=
  fun z => Matrix.diagonal ![-Real.exp (2 * z 3), -Real.exp (2 * z 3), -Real.exp (2 * z 3), 1]

end Einstein1916.Grundlage
