import EinsteinFormal.Grundlage1916.Defs32

/-!
# Definitions for *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 17

A. Einstein, Annalen der Physik 49 (1916), 769–822; § 17 "Die Erhaltungssätze im allgemeinen Falle", pp. 808–809, the
displays as printed.

The layer is that of legs 21–32. A point is `Pt` (Lean's index 0, 1, 2, 3 for Einstein's 1, 2, 3, 4); a field of
fundamental tensors is `g : Pt → Matrix (Fin 4) (Fin 4) ℝ`; g^{μν} is leg 24's `gup` (`gup g μ ν` = (g⁻¹)_{νμ});
Γ^τ_{μν} is leg 29's `Gam45 g μ ν τ y`; ∂/∂x_c is `pd · c` and ∂²/∂x_a∂x_b is `pd2 · a b` (the derivative in a taken
first); the left side of (52) is leg 31's `div51`, its right side leg 32's `rhs52`; t^α_σ is leg 31's `t49 g κ α σ y`
and the energy tensor of matter T^α_σ leg 32's array `T α σ y` (the upper index first, both).

* `P52a g σ μ α y` is the bracket of (52a), g^{σβ} Γ^α_{μβ} − ½ δ^σ_μ g^{λβ} Γ^α_{λβ}, at y, summed over β and λ.
* `div52a g σ μ y` is the left side of (52a), the sum over α of ∂/∂x_α of `P52a g σ μ α`, at y.
* `gE` is the field diag(−1, −1, −1, e^{x₄}) (Lean's x₃ for Einstein's x₄), the field of `Eq55`.
* `TQ` is the array T^σ_μ = ¼ δ^σ_μ x₁ (Lean's x₀), the matter of `EqWhyHalf`.
-/

namespace Einstein1916.Grundlage

open Matrix Finset
open Einstein1915.Nov4 (Pt pd)

/-- The bracket of (52a), p. 808, "g^{σβ} Γ^α_{μβ} − ½ δ_μ^σ g^{λβ} Γ^α_{λβ}", at y, summed over β and λ. -/
noncomputable def P52a (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (σ μ α : Fin 4) (y : Pt) : ℝ :=
  ∑ β, gup (g y) σ β * Gam45 g μ β α y
    - 1 / 2 * (if σ = μ then 1 else 0) * ∑ l, ∑ β, gup (g y) l β * Gam45 g l β α y

/-- The left side of (52a), p. 808, "∂/∂x_α (g^{σβ} Γ^α_{μβ} − ½ δ_μ^σ g^{λβ} Γ^α_{λβ})", at y, summed over α. -/
noncomputable def div52a (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (σ μ : Fin 4) (y : Pt) : ℝ :=
  ∑ α, pd (P52a g σ μ α) α y

/-- The field g_{μν} = diag(−1, −1, −1, e^{x₄}) (Lean's x₃ for Einstein's x₄), at every point. -/
noncomputable def gE : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun z => Matrix.diagonal ![-1, -1, -1, Real.exp (z 3)]

/-- The array T^σ_μ = ¼ δ^σ_μ x₁ (Lean's x₀), the upper index first. -/
noncomputable def TQ : Fin 4 → Fin 4 → Pt → ℝ := fun σ μ z => if σ = μ then z 0 / 4 else 0

end Einstein1916.Grundlage
