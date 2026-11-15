import EinsteinFormal.Nov1915.Defs4

/-!
# Definitions for (8)–(10) of *Die Feldgleichungen der Gravitation* (25 November 1915)

The energy components t^λ_σ of the gravitational field, (8a), their scalar t, (8b), and the bracket of
(9) and (10). The right side of (8a) is that of (20b) of 4 November (`rhs20b`, leg 3), which there is
printed without the κ that (8a) has. As elsewhere, index λ of the paper is `l`, and T_im is covariant;
T^λ_σ = Σ_ν g^{νλ} T_σν is `Tmix` (leg 3).
-/

namespace Einstein1915.Nov25

open Einstein1915.Nov4

variable (g : Pt → Matrix (Fin 4) (Fin 4) ℝ)

/-- t^λ_σ of (8a), κ t^λ_σ = ½ δ^λ_σ Σ_μναβ g^{μν} Γ^α_μβ Γ^β_να − Σ_μνα g^{μν} Γ^α_μσ Γ^λ_να, solved for
t^λ_σ (for κ ≠ 0). The second Σ of (8a) is printed without its indices μ, ν, α. -/
noncomputable def t8a (κ : ℝ) (l σ : Fin 4) (x : Pt) : ℝ := rhs20b g l σ x / κ

/-- t of (8b): Σ_σ t^σ_σ. -/
noncomputable def t8b (κ : ℝ) (x : Pt) : ℝ := ∑ σ, t8a g κ σ σ x

/-- A covariant t_σρ for the first member of (8b), which the paper does not define: t^λ_σ with λ
lowered, t_σρ = Σ_λ g_ρλ t^λ_σ. Its `Tmix` is t^λ_σ again, as T^λ_σ is the `Tmix` of T_σν. -/
noncomputable def tlow (κ : ℝ) (σ ρ : Fin 4) (x : Pt) : ℝ := ∑ l, g x ρ l * t8a g κ l σ x

/-- The left side of (9) and the bracket of (10): Σ_αβ ∂²g^{αβ}/∂x_α∂x_β − κ(T + t), with T the scalar
(5) of the covariant T_im (`scal`) and t that of (8b). -/
noncomputable def br9 (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (x : Pt) : ℝ :=
  ∑ α, ∑ β, pd2 (fun y => (g y)⁻¹ α β) α β x - κ * (scal g T x + t8b g κ x)

end Einstein1915.Nov25
