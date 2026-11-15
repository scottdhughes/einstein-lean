import Mathlib

/-!
# Coordinate definitions for *Zur allgemeinen Relativitätstheorie* (4 November 1915)

A. Einstein, Sitzungsberichte der Preußischen Akademie der Wissenschaften 1915, 778–786; displays as printed.

The paper works in coordinates x₁, …, x₄ with a field of components g_μν. Here:
* a point is `x : Pt = Fin 4 → ℝ`; Lean's index `0 : Fin 4` is Einstein's index 1, and so on;
* the field is `g : Pt → Matrix (Fin 4) (Fin 4) ℝ`, and `g x μ ν` is g_μν at x;
* g^μν at x is the inverse matrix `(g x)⁻¹ μ ν` (Einstein's normalized minors of the g_μν);
* every Σ over an index runs over `Fin 4`.

The paper does not define the Christoffel symbols; it uses the brackets of the absolute
differential calculus. `br` and `chr` below are the definitions that its (6) spells out:
Σ_s {sτ, s} = ½ Σ_{αs} g^{sα} (∂g_sα/∂x_τ + ∂g_τα/∂x_s − ∂g_sτ/∂x_α).
-/

namespace Einstein1915.Nov4

/-- A point of coordinate space, (x₁, x₂, x₃, x₄). -/
abbrev Pt := Fin 4 → ℝ

/-- `pd f c x` is ∂f/∂x_c at x: the derivative of `f` at `x` along the c-th coordinate axis. -/
noncomputable def pd (f : Pt → ℝ) (c : Fin 4) (x : Pt) : ℝ := fderiv ℝ f x (Pi.single c 1)

/-- `pd2 f a b x` is ∂²f/∂x_a∂x_b at x, taken as ∂/∂x_b of ∂f/∂x_a. -/
noncomputable def pd2 (f : Pt → ℝ) (a b : Fin 4) (x : Pt) : ℝ := pd (pd f a) b x

variable (g : Pt → Matrix (Fin 4) (Fin 4) ℝ)

/-- The Christoffel symbol of the first kind, Einstein's `[μν over α]`:
[μν, α] = ½ (∂g_μα/∂x_ν + ∂g_να/∂x_μ − ∂g_μν/∂x_α). -/
noncomputable def br (μ ν α : Fin 4) (x : Pt) : ℝ :=
  1 / 2 * (pd (fun y => g y μ α) ν x + pd (fun y => g y ν α) μ x - pd (fun y => g y μ ν) α x)

/-- The Christoffel symbol of the second kind, Einstein's `{μν over σ}` = Σ_α g^{σα} [μν, α]. -/
noncomputable def chr (μ ν σ : Fin 4) (x : Pt) : ℝ := ∑ α, (g x)⁻¹ σ α * br g μ ν α x

/-- The Riemann–Christoffel tensor (ik, lm) of (10):
½ (∂²g_im/∂x_k∂x_l + ∂²g_kl/∂x_i∂x_m − ∂²g_il/∂x_k∂x_m − ∂²g_mk/∂x_l∂x_i)
+ Σ_ρσ g^{ρσ} ([im, ρ][kl, σ] − [il, ρ][km, σ]). -/
noncomputable def riem (i k l m : Fin 4) (x : Pt) : ℝ :=
  1 / 2 * (pd2 (fun y => g y i m) k l x + pd2 (fun y => g y k l) i m x
      - pd2 (fun y => g y i l) k m x - pd2 (fun y => g y m k) l i x)
    + ∑ ρ, ∑ σ, (g x)⁻¹ ρ σ * (br g i m ρ x * br g k l σ x - br g i l ρ x * br g k m σ x)

/-- {ik, lm} = Σ_ρ g^{kρ} (iρ, lm), the first two members of the first (13). -/
noncomputable def curly (i k l m : Fin 4) (x : Pt) : ℝ := ∑ ρ, (g x)⁻¹ k ρ * riem g i ρ l m x

/-- G_im = Σ_kl g^{kl} (ik, lm), (12). -/
noncomputable def ricci (i m : Fin 4) (x : Pt) : ℝ := ∑ k, ∑ l, (g x)⁻¹ k l * riem g i k l m x

/-- R_im of (13a), with the sum over l (printed without Σ) written out:
−Σ_l ∂{im, l}/∂x_l + Σ_lρ {il, ρ}{ρm, l}. -/
noncomputable def R13a (i m : Fin 4) (x : Pt) : ℝ :=
  -(∑ l, pd (chr g i m l) l x) + ∑ l, ∑ ρ, chr g i l ρ x * chr g ρ m l x

/-- S_im of (13b), with the sums over l and ρ (printed without Σ) written out:
Σ_l ∂{il, l}/∂x_m − Σ_lρ {im, ρ}{ρl, l}. -/
noncomputable def S13b (i m : Fin 4) (x : Pt) : ℝ :=
  ∑ l, pd (chr g i l l) m x - ∑ l, ∑ ρ, chr g i m ρ x * chr g ρ l l x

end Einstein1915.Nov4
