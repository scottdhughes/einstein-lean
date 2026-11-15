import EinsteinFormal.Grundlage1916.Defs33

/-!
# Definitions for *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 18

A. Einstein, Annalen der Physik 49 (1916), 769–822; § 18 "Der Impulsenergiesatz für die Materie als Folge der
Feldgleichungen", pp. 809–810, the displays as printed.

The layer is that of legs 21–33. A point is `Pt` (Lean's index 0, 1, 2, 3 for Einstein's 1, 2, 3, 4); a field of
fundamental tensors is `g : Pt → Matrix (Fin 4) (Fin 4) ℝ`; g^{μν} is leg 24's `gup` (`gup g μ ν` = (g⁻¹)_{νμ});
∂g^{μν}/∂x_σ is leg 31's `gdu g σ y μ ν`; Γ^τ_{μν} is leg 29's `Gam45 g μ ν τ y`; t^α_σ is leg 31's `t49 g κ α σ y`
and the energy tensor of matter T^α_σ leg 32's array `T α σ y` (the upper index first, both), with T_{μν} leg 32's
`Tlow g T μ ν y` and T^{αβ} its `Tup g T α β y`; the contraction (41) of (39) is built from leg 27's `ext39`.

* `gdg g σ y` is g_{μν} ∂g^{μν}/∂x_σ of p. 809, at y, summed over μ and ν.
* `dgT g T σ y` is ∂g^{μν}/∂x_σ T_{μν}, the second term of the unnumbered row of p. 809 and of (57) without its factor
  ½, at y, summed over μ and ν.
* `divT T σ y` is ∂T_σ^α/∂x_α, the first term of (57) and the left side of (57a), at y, summed over α.
* `rhs57a g T σ y` is the right side of (57a), −Γ^α_{σβ} T_α^β, at y, summed over α and β (T_α^β is `T β α`).
* `div41T g T μ y` is the divergence A_μ of (41) of the mixed tensor A_μ^σ = T^σ_μ: the contraction over α = σ of its
  extension (39), at y.
* `gW` is the field diag(−e^{x₁}, −e^{x₁}, −e^{−2x₁}, 1) and `TW κ` the array T^α_σ = δ^α_σ c_α e^{−x₁}/κ with
  (c₁, c₂, c₃, c₄) = (½, −3/2, 0, −1), the witness of `EqRow809Printed`.
* `gN` is the field diag(−e^{x₁}, −e^{−x₁}, −1, 1) and `TN κ` the array T^α_σ = δ^α_σ c_α e^{−x₁}/κ with
  (c₁, c₂, c₃, c₄) = (0, 0, −½, −½), the witness of `EqOnlyConst810`.
* `TA` is the constant array with T^1_2 = 1 and every other component 0 (Lean's T 0 1), and `Tid` the constant array
  T^α_σ = δ^α_σ.

(Lean's x₀ is Einstein's x₁ throughout.)
-/

namespace Einstein1916.Grundlage

open Matrix Finset
open Einstein1915.Nov4 (Pt pd)

/-- g_{μν} ∂g^{μν}/∂x_σ of p. 809, "mit Rücksicht auf das Verschwinden von g_{μν} ∂g^{μν}/∂x_σ", at y, summed over μ
and ν. -/
noncomputable def gdg (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (σ : Fin 4) (y : Pt) : ℝ :=
  ∑ μ, ∑ ν, g y μ ν * gdu g σ y μ ν

/-- ∂g^{μν}/∂x_σ T_{μν} of p. 809, the second term of the unnumbered row and of (57) without the factor ½, at y,
summed over μ and ν, with T_{μν} of footnote 1) of p. 807 (`Tlow`). -/
noncomputable def dgT (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (σ : Fin 4) (y : Pt) : ℝ :=
  ∑ μ, ∑ ν, gdu g σ y μ ν * Tlow g T μ ν y

/-- ∂T_σ^α/∂x_α, the first term of (57), p. 809, and the left side of (57a), p. 810, at y, summed over α. -/
noncomputable def divT (T : Fin 4 → Fin 4 → Pt → ℝ) (σ : Fin 4) (y : Pt) : ℝ :=
  ∑ α, pd (T α σ) α y

/-- The right side of (57a), p. 810, "−Γ^α_{σβ} T_α^β", at y, summed over α and β (T_α^β = `T β α`). -/
noncomputable def rhs57a (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (σ : Fin 4) (y : Pt) : ℝ :=
  -∑ α, ∑ β, Gam45 g σ β α y * T β α y

/-- The divergence A_μ of (41), p. 799, of the mixed tensor A_μ^σ = T^σ_μ: the sum over σ of its extension (39)
(leg 27's `ext39`) with α = σ, at y. -/
noncomputable def div41T (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (μ : Fin 4) (y : Pt) : ℝ :=
  ∑ σ, ext39 g (fun z => Matrix.of fun a b => T b a z) y μ σ σ

/-- The field g_{μν} = diag(−e^{x₁}, −e^{x₁}, −e^{−2x₁}, 1) (Lean's x₀ for Einstein's x₁), at every point. -/
noncomputable def gW : Pt → Matrix (Fin 4) (Fin 4) ℝ :=
  fun z => Matrix.diagonal ![-Real.exp (z 0), -Real.exp (z 0), -Real.exp (-2 * z 0), 1]

/-- The array T^α_σ = δ^α_σ c_α e^{−x₁}/κ, (c₁, c₂, c₃, c₄) = (½, −3/2, 0, −1), the upper index first. -/
noncomputable def TW (κ : ℝ) : Fin 4 → Fin 4 → Pt → ℝ :=
  fun α σ z => if α = σ then ![1 / 2, -3 / 2, 0, -1] α * Real.exp (-z 0) / κ else 0

/-- The field g_{μν} = diag(−e^{x₁}, −e^{−x₁}, −1, 1) (Lean's x₀ for Einstein's x₁), at every point. -/
noncomputable def gN : Pt → Matrix (Fin 4) (Fin 4) ℝ :=
  fun z => Matrix.diagonal ![-Real.exp (z 0), -Real.exp (-z 0), -1, 1]

/-- The array T^α_σ = δ^α_σ c_α e^{−x₁}/κ, (c₁, c₂, c₃, c₄) = (0, 0, −½, −½), the upper index first. -/
noncomputable def TN (κ : ℝ) : Fin 4 → Fin 4 → Pt → ℝ :=
  fun α σ z => if α = σ then ![0, 0, -1 / 2, -1 / 2] α * Real.exp (-z 0) / κ else 0

/-- The constant array with T^1_2 = 1 (Lean's `T 0 1`) and every other component 0. -/
noncomputable def TA : Fin 4 → Fin 4 → Pt → ℝ := fun α σ _ => if α = 0 ∧ σ = 1 then 1 else 0

/-- The constant array T^α_σ = δ^α_σ. -/
noncomputable def Tid : Fin 4 → Fin 4 → Pt → ℝ := fun α σ _ => if α = σ then 1 else 0

end Einstein1916.Grundlage
