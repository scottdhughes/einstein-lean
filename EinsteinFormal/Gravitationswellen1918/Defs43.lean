import EinsteinFormal.Gravitationswellen1918.Defs42

/-!
# Definitions for *Über Gravitationswellen* (1918), § 5

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1918, 154–167; § 5 "Einwirkung von
Gravitationswellen auf mechanische Systeme", pp. 164–166, the displays as printed.

The layer is that of legs 41 and 42 (`Defs41`, `Defs42`): a point of space-time is `Pt`, its fourth coordinate the real
time t, Einstein's x₄ = it; ∂/∂x_c is `pdx` ((1/i) ∂/∂t for c = 4), ∂/∂t is `pdc _ 3`; `vint F t` is ∫ F dV at the
time t; `waveTT a b` is the wave along x₁ with (γ₂₂ − γ₃₃)/2 = a, γ₂₃ = γ₃₂ = b, functions of t − x₁.

* `matEq Tm gup Tl μ y` is the left side of the momentum-energy equation of matter: `Tm μ σ` is 𝔗_μ^σ, `gup y` the array
  of the g^ϱσ at y, `Tl ϱ σ` is 𝔗_ϱσ.
* `rhs31 γ T t` is the right side of (31), `rhs33 γ T t` that of (33), both summed over all ordered pairs ϱσ.
* `lit23 b` is the field along x₁ whose only nonzero entry is the entry 2, 3 (not symmetric).

Indices: Einstein's 1, 2, 3, 4 are Lean's 0, 1, 2, 3.
-/

namespace Einstein1918.Gravitationswellen

open Matrix Finset MeasureTheory
open Einstein1915.Nov4 (Pt)

/-- The left side of the momentum-energy equation of matter, p. 165,
Σ_σ ∂𝔗_μ^σ/∂x_σ + ½ Σ_ϱσ ∂g^ϱσ/∂x_μ 𝔗_ϱσ with x₄ = it, at y. -/
noncomputable def matEq (Tm : Fin 4 → Fin 4 → Pt → ℂ) (gup : Pt → Matrix (Fin 4) (Fin 4) ℂ)
    (Tl : Fin 4 → Fin 4 → Pt → ℂ) (μ : Fin 4) (y : Pt) : ℂ :=
  ∑ σ, pdx (Tm μ σ) σ y + 1 / 2 * ∑ ϱ, ∑ σ, pdx (fun z => gup z ϱ σ) μ y * Tl ϱ σ y

/-- The right side of (31), p. 165, ½ ∫dV Σ_ϱσ (∂γ_ϱσ/∂t T_ϱσ) at the time t, the sum over all ordered pairs ϱσ. -/
noncomputable def rhs31 (γ : Pt → Matrix (Fin 4) (Fin 4) ℂ) (T : Fin 4 → Fin 4 → Pt → ℂ) (t : ℝ) : ℂ :=
  1 / 2 * vint (fun y => ∑ ϱ, ∑ σ, pdc (fun z => γ z ϱ σ) 3 y * T ϱ σ y) t

/-- The right side of (33), p. 165, ½ Σ_ϱσ ∂γ_ϱσ/∂t · ∫T_ϱσ dV at the time t, the sum over all ordered pairs ϱσ and
∂γ_ϱσ/∂t taken at the origin. -/
noncomputable def rhs33 (γ : Pt → Matrix (Fin 4) (Fin 4) ℂ) (T : Fin 4 → Fin 4 → Pt → ℂ) (t : ℝ) : ℂ :=
  1 / 2 * ∑ ϱ, ∑ σ, pdc (fun z => γ z ϱ σ) 3 (pt3 0 t) * vint (T ϱ σ) t

/-- The field along the x₁-axis, a function of t − x₁, whose only nonzero entry is the entry 2, 3, equal to b; its
entry 3, 2 is 0. -/
noncomputable def lit23 (b : ℝ → ℂ) : Pt → Matrix (Fin 4) (Fin 4) ℂ :=
  fun z => !![0, 0, 0, 0; 0, 0, b (z 3 - z 0), 0; 0, 0, 0, 0; 0, 0, 0, 0]

end Einstein1918.Gravitationswellen
