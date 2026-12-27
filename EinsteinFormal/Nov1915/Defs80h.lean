import EinsteinFormal.Nov1915.Defs80

/-!
# Definitions for the third order at a point, leg 80h

`pd3 f a b c x` is ∂³f/∂x_a∂x_b∂x_c at x, and `lgdet g y` is lg √−g at y. The third derivatives occur in none of the
displayed equations of the paper.
-/

namespace Einstein1915.Nov25

open Einstein1915.Nov4

/-- ∂³f/∂x_a∂x_b∂x_c at x, taken as ∂/∂x_c of ∂²f/∂x_a∂x_b. -/
noncomputable def pd3 (f : Pt → ℝ) (a b c : Fin 4) (x : Pt) : ℝ := pd (pd2 f a b) c x

/-- lg √−g at y, g the determinant of the g_μν. -/
noncomputable def lgdet (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) : ℝ := Real.log (Real.sqrt (-(g y).det))

/-- Σ_μν g^{μν} Γ^α_μν at y, with Γ^α_μν = −{μν, α} as in leg 2. -/
noncomputable def conG (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (α : Fin 4) (y : Pt) : ℝ :=
  ∑ μ, ∑ ν, (g y)⁻¹ μ ν * Γ g μ ν α y

end Einstein1915.Nov25
