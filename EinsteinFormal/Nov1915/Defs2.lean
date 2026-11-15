import EinsteinFormal.Nov1915.Defs

/-!
# More coordinate definitions for *Zur allgemeinen Relativitätstheorie* (4 November 1915)

Adds to `EinsteinFormal.Nov1915.Defs` (same conventions: `Pt = Fin 4 → ℝ`, Lean's index 0 is
Einstein's 1, `g x μ ν` is g_μν, `(g x)⁻¹ μ ν` is g^μν, every Σ runs over `Fin 4`) what §§ 1–3 need
beyond (6) and (13): the divergence of (5) and (5a), the field components Γ of (15), and the mixed
form T^ν_σ of a contravariant tensor.

A contravariant tensor A^{α₁⋯α_l s} of rank l + 1 is a function `A α s` of the multi-index
`α : Fin l → Fin 4` (α₁ ⋯ α_l) and the last index `s`, over which (5) and (5a) take the divergence.
For l = 1, `A ![μ] ν` is A^{μν}.
-/

namespace Einstein1915.Nov4

variable (g : Pt → Matrix (Fin 4) (Fin 4) ℝ)

/-- The divergence (5) of a contravariant tensor of rank l + 1, a contravariant tensor of rank l:
A^{α₁⋯α_l} = Σ_s ∂A^{α₁⋯α_l s}/∂x_s
  + Σ_sτ [{sτ, α₁} A^{τ α₂⋯α_l s} + ⋯ + {sτ, α_l} A^{α₁⋯α_{l−1} τ s}]
  + Σ_sτ {sτ, s} A^{α₁⋯α_l τ}.
The k-th term of the bracket has τ in place of α_k (`Function.update α k τ`). -/
noncomputable def div5 (l : ℕ) (A : (Fin l → Fin 4) → Fin 4 → Pt → ℝ) (α : Fin l → Fin 4)
    (x : Pt) : ℝ :=
  ∑ s, pd (A α s) s x
    + ∑ s, ∑ τ, ∑ k : Fin l, chr g s τ (α k) x * A (Function.update α k τ) s x
    + ∑ s, ∑ τ, chr g s τ s x * A α τ x

/-- The divergence (5a), which the paper adopts in place of (5): (5) without its last term. -/
noncomputable def div5a (l : ℕ) (A : (Fin l → Fin 4) → Fin 4 → Pt → ℝ) (α : Fin l → Fin 4)
    (x : Pt) : ℝ :=
  ∑ s, pd (A α s) s x
    + ∑ s, ∑ τ, ∑ k : Fin l, chr g s τ (α k) x * A (Function.update α k τ) s x

/-- The components of the gravitational field, (15): Γ^σ_μν = −{μν, σ}. `Γ g μ ν σ` is Γ^σ_μν. -/
noncomputable def Γ (μ ν σ : Fin 4) (x : Pt) : ℝ := -chr g μ ν σ x

/-- The mixed tensor T^ν_σ = Σ_μ g_σμ T^{μν} of a contravariant tensor T^{μν} (`T μ ν`), as the 1914
paper introduces it under its (41a). -/
noncomputable def mixed (T : Fin 4 → Fin 4 → Pt → ℝ) (ν σ : Fin 4) (x : Pt) : ℝ := ∑ μ, g x σ μ * T μ ν x

end Einstein1915.Nov4
