import EinsteinFormal.Nov1915.Defs5

/-!
# Definitions for *Zur allgemeinen Relativitätstheorie (Nachtrag)* (11 November 1915)

A. Einstein, Sitzungsberichte der Preußischen Akademie der Wissenschaften 1915, 799–801; displays as printed.

Same coordinate layer as the 4 November paper: `g x μ ν` is g_μν, `(g x)⁻¹ μ ν` is g^μν, every Σ runs
over `Fin 4`, index λ is written `l`. The addendum's symbols are those of the 4 November paper:
* G_im of (13) is `ricci`, R_im of (13a) is `R13a`, S_im of (13b) is `S13b` (leg 1; the addendum quotes
  (13a), (13b) with the sums Σ_l, Σ_ρl that those definitions write out);
* the field equations (16b), G_μν = −κ T_μν, are for a covariant T_μν; its Σ_σ T^σ_σ is
  Σ_σ `Tmix g T σ σ` (leg 3), as in (21a) of 4 November;
* T^ν_σ = Σ_μ g_σμ T^{μν} of a contravariant T^{μν} is `mixed` (leg 2).
-/

namespace Einstein1915.Nov11

open Einstein1915.Nov4

variable (g : Pt → Matrix (Fin 4) (Fin 4) ℝ)

/-- The energy tensor of incoherent dust, p. 799 (contravariant): T^{μν} = √−g ρ₀ (dx_μ/ds)(dx_ν/ds), with
ρ₀ = `ρ x` and dx_μ/ds = `u x μ`. -/
noncomputable def Tdust (ρ : Pt → ℝ) (u : Pt → Fin 4 → ℝ) (μ ν : Fin 4) (x : Pt) : ℝ :=
  Real.sqrt (-(g x).det) * ρ x * u x μ * u x ν

/-- The left side of (21a) as printed on p. 801, with ∂x_α in the inner derivative:
Σ_αβ ∂(g^{αβ} ∂lg√−g/∂x_α)/∂x_α. The 4 November (21a) has ∂x_β there (`lhs21a`, leg 3). -/
noncomputable def lhs21aP (x : Pt) : ℝ :=
  ∑ α, ∑ β, pd (fun y => (g y)⁻¹ α β * pd (fun z => Real.log (Real.sqrt (-(g z).det))) α y) α x

/-- The matrix ∂x_μ/∂x'_a (row μ, column a) of a change of coordinates x = φ(x'), at x' = `y`. -/
noncomputable def jac (φ : Pt → Pt) (y : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ a => pd (fun z => φ z μ) a y

/-- The g'_ab of the coordinates x', at x' = `y`, by the transformation law of the covariant g_μν:
g'_ab = Σ_μν (∂x_μ/∂x'_a)(∂x_ν/∂x'_b) g_μν(φ(x')). -/
noncomputable def gpull (φ : Pt → Pt) (y : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  (jac φ y).transpose * g (φ y) * jac φ y

end Einstein1915.Nov11
