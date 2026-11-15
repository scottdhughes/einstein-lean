import EinsteinFormal.Nov1915.Defs3

/-!
# Definitions for *Die Feldgleichungen der Gravitation* (25 November 1915)

A. Einstein, Sitzungsberichte der Preußischen Akademie der Wissenschaften 1915, 844–847; displays as printed.

Same coordinate layer as the 4 November paper (`EinsteinFormal.Nov1915.Defs`): `g x μ ν` is g_μν,
`(g x)⁻¹ μ ν` is g^μν, every Σ runs over `Fin 4`, index λ of the paper is written `l`. The paper's
symbols are those of the 4 November paper:
* G_im of (1) is the contraction (12) of the Riemann tensor (10), `ricci`;
* R_im of (3) and (6), Σ_l ∂Γ^l_im/∂x_l + Σ_ρl Γ^l_iρ Γ^ρ_ml with Γ^l_im = −{im, l} (4), is the left
  side of the 4 November (16a), `L16a` (the same expression, with α, β for l, ρ);
* T^λ_σ = Σ_ν g^{λν} T_σν, the mixed form in (5) and (7), is `Tmix` of `Defs3`;
* the divergence "im Sinne des allgemeinen Differentialkalkuls" of a contravariant T^{μν} is (5) of the
  4 November paper, `div5` with l = 1: Σ_s ∂T^{μs}/∂x_s + Σ_sτ {sτ, μ} T^{τs} + Σ_sτ {sτ, s} T^{μτ}.

The matter tensor T_im is covariant. For κ ≠ 0, (2a) and (6) determine it from the metric (`T2a`, `T6`).
-/

namespace Einstein1915.Nov25

open Einstein1915.Nov4

variable (g : Pt → Matrix (Fin 4) (Fin 4) ℝ)

/-- The scalar of a covariant tensor, (5): Σ_ρσ g^{ρσ} T_ρσ. -/
noncomputable def scal (T : Fin 4 → Fin 4 → Pt → ℝ) (x : Pt) : ℝ :=
  ∑ ρ, ∑ σ, (g x)⁻¹ ρ σ * T ρ σ x

/-- The T_im that (2a) assigns to the metric. Contracting (2a) with g^{im} gives G = κT (as
Σ g^{im} g_im = 4), so T_im = (½ g_im G − G_im)/κ, where G = Σ_ρσ g^{ρσ} G_ρσ. -/
noncomputable def T2a (κ : ℝ) (i m : Fin 4) (x : Pt) : ℝ :=
  (1 / 2 * g x i m * scal g (ricci g) x - ricci g i m x) / κ

/-- The T_im that (6) assigns: the same with the R_im of (6) (`L16a`) in place of G_im. -/
noncomputable def T6 (κ : ℝ) (i m : Fin 4) (x : Pt) : ℝ :=
  (1 / 2 * g x i m * scal g (L16a g) x - L16a g i m x) / κ

/-- The contravariant T^{μν} = Σ_αβ g^{μα} g^{νβ} T_αβ of a covariant T_αβ, as a rank-2 tensor in the
form `div5` takes (multi-index `α : Fin 1 → Fin 4`, last index ν). -/
noncomputable def up (T : Fin 4 → Fin 4 → Pt → ℝ) (α : Fin 1 → Fin 4) (ν : Fin 4) (x : Pt) : ℝ :=
  ∑ a, ∑ b, (g x)⁻¹ (α 0) a * (g x)⁻¹ ν b * T a b x

end Einstein1915.Nov25
