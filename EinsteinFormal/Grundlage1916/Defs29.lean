import EinsteinFormal.Grundlage1916.Defs28

/-!
# Definitions for *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 13

A. Einstein, Annalen der Physik 49 (1916), 769–822; § 13 "Bewegungsgleichung des materiellen Punktes im
Gravitationsfeld. Ausdruck für die Feldkomponenten der Gravitation", pp. 801–802, the displays as printed.

The layer is that of legs 21–28. A point is `Pt` (Lean's index 0, 1, 2, 3 for Einstein's 1, 2, 3, 4); a field of
fundamental tensors is `g : Pt → Matrix (Fin 4) (Fin 4) ℝ`; {μν, τ} is leg 25's `chr23 g μ ν τ y`; a curve is
`x : ℝ → Pt`, s ↦ x(s), with dx_ν/ds = `deriv x s ν` and d²x_τ/ds² = `deriv (deriv x) s τ`; the constant field (4) of
p. 778 is leg 25's `flatMetric`; leg 21's `g3 a` is the array of coefficients that inserting dX_ν = Σ_σ a_νσ dx_σ into
(1) produces.

* `Gam45 g μ ν τ y` is Γ^τ_{μν} of (45), −{μν, τ}, in the argument order of `chr23` (the upper index last).
* `rhs46 g y u τ` is the right side of (46), Γ^τ_{μν} u_μ u_ν summed over μ and ν, at the point y for the velocity u.
  The print has dx_ν/ds twice; see `Statements29`.
* `Motion46 g x s` is (46) at the parameter value s: d²x_τ/ds² = Γ^τ_{μν} dx_μ/ds dx_ν/ds for each τ.
* `line a b` is the four-dimensional straight line s ↦ a + s b.
* `flatPull φ` is the field that the constant values (4) of a system K₀ give in a system K₁ whose points x′ have the
  K₀ coordinates φ(x′): at x′, `g3` of the Jacobian ∂φ_ν/∂x′_σ.
* `fnField` is the data of `EqFootnoteSecond`: g_{μν} = diag(−1, −(1 + x₁²), −1, 1).
-/

namespace Einstein1916.Grundlage

open Matrix Finset
open Einstein1915.Nov4 (Pt pd br)

/-- (45), p. 802, "Γ^τ_{μν} = −{μν, τ}", at the point y; `Gam45 g μ ν τ y` is Γ^τ_{μν}. -/
noncomputable def Gam45 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ ν τ : Fin 4) (y : Pt) : ℝ := -chr23 g μ ν τ y

/-- The right side of (46), p. 802, Γ^τ_{μν} dx_μ/ds dx_ν/ds summed over μ and ν, at the point y with u for dx/ds. -/
noncomputable def rhs46 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y u : Pt) (τ : Fin 4) : ℝ :=
  ∑ μ, ∑ ν, Gam45 g μ ν τ y * u μ * u ν

/-- (46), p. 802, in the corrected reading d²x_τ/ds² = Γ^τ_{μν} dx_μ/ds dx_ν/ds (the print has dx_ν/ds twice), for the
curve x at the parameter value s, each τ. -/
def Motion46 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : ℝ → Pt) (s : ℝ) : Prop :=
  ∀ τ, deriv (deriv x) s τ = rhs46 g (x s) (deriv x s) τ

/-- p. 802, "eine vierdimensionale Gerade": the line s ↦ a + s b. -/
def line (a b : Pt) : ℝ → Pt := fun s => a + s • b

/-- The field of K₁ that the constant values (4) of K₀ give, for K₀ coordinates φ(x′) of the point x′ of K₁: at x′,
g_{στ} = Σ_ν ε_ν (∂φ_ν/∂x′_σ)(∂φ_ν/∂x′_τ), ε the diagonal of (4) (leg 21's `g3` of the Jacobian of φ). -/
noncomputable def flatPull (φ : Pt → Pt) : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun z => g3 (jac φ z)

/-- The field g_{μν} = diag(−1, −(1 + x₁²), −1, 1): at the origin it has the values (4) and every first derivative 0. -/
noncomputable def fnField : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun z => Matrix.diagonal ![-1, -(1 + z 0 ^ 2), -1, 1]

end Einstein1916.Grundlage
