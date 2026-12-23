import EinsteinFormal.Nov1915.Defs6

/-!
# Definitions for the covariance claims of the November 1915 papers, leg 80

New coordinates x' are given by x = φ(x'), as in leg 6: `jac φ y` is the matrix ∂x_μ/∂x'_a at x' = `y`, and
`gpull g φ y` is g'_ab there, by the transformation law of the covariant g_μν.
-/

namespace Einstein1915.Nov4

open Einstein1915.Nov11

/-- The transformation law of a covariant tensor of rank two at x' = `y`:
A'_im = Σ_ab (∂x_a/∂x'_i)(∂x_b/∂x'_m) A_ab, with `A` the components A_ab at x = φ(y). -/
noncomputable def tlaw (φ : Pt → Pt) (y : Pt) (A : Fin 4 → Fin 4 → ℝ) (i m : Fin 4) : ℝ :=
  ∑ a, ∑ b, jac φ y a i * jac φ y b m * A a b

end Einstein1915.Nov4
