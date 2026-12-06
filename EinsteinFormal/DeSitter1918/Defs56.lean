import EinsteinFormal.Kosmologie1917.Defs50

/-!
# Definitions: *Kritisches zu einer von Hrn. de Sitter gegebenen Lösung der Gravitationsgleichungen* (1918), leg 56

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1918, 270–272 (session of 7 March
1918), every display, as printed.

The layer is that of legs 48–50: a point is `Pt` (Lean's index 0, 1, 2, 3 for Einstein's 1, 2, 3, 4); (1) of the paper
is (13a) of 1917, leg 50's `Field13a κ lam g T y`, with leg 50's `G13` for G_μν (the second row of (13) of 1917) and the
contravariant array T. For (2) the coordinates are "r, ψ, θ, t als Koordinaten (x₁ ··· x₄)": `x 0` is r, `x 1` is ψ,
`x 2` is θ, `x 3` is t.

* `gDS R c x` is the array of (2) at x: diag(−1, −R² sin²(r/R), −R² sin²(r/R) sin²ψ, c² cos²(r/R)).
* `g271 R x` is the member after "g =" on p. 271, as printed: −R⁴ sin⁴(r/R) sin²ψ cos²(r/R).
* `Stetig g y` is the condition of p. 270 at y: every g_μν twice continuously differentiable near y and g ≠ 0 at y.
  The g^μν are not named: where g ≠ 0 they are rational in the g_μν.
* `pullG G Φ x` is the field G carried back by the substitution Φ, Σ_ab (∂Φ_a/∂x_μ)(∂Φ_b/∂x_ν) G_ab(Φ(x)), with
  the Grundlage's `jac`: (11) of the Grundlage read from the new coordinates to the old.
* `gHem R c` is a field in the coordinates ξ₁, ξ₂, ξ₃, t on ξ₁² + ξ₂² + ξ₃² < R²: −γ_μν of (11) of 1917 (leg 49's
  `hE`) in the first three indices and c²(R² − ρ²)/R² for g₄₄; `PhiHem R` is ξ = R sin(r/R)(sin ψ cos θ, sin ψ sin θ,
  cos ψ), t unchanged.
* `gHyp R` is a field in coordinates y₁, …, y₄ on `sHyp R y` > 0, sHyp = R² − y₁² − y₂² − y₃² + y₄²: ε_μν − (εy)_μ(εy)_ν
  / sHyp with ε = diag(−1, −1, −1, 1). It is the line element −dZ₁² − dZ₂² − dZ₃² − dZ₄² + dZ₀² on the quasi-sphere
  −Z₀² + Z₁² + Z₂² + Z₃² + Z₄² = R² in the coordinates y = (Z₁, Z₂, Z₄, Z₀), Z₃ = √sHyp. This is (1) of Klein to
  Einstein, 16 June 1918 (CPAE 8, Doc. 566), ξ² + η² + ζ² + v² − ω² = R² with dξ² + dη² + dζ² + dv² − dω² = −ds², solved
  for ξ = Z₃, with y = (η, ζ, v, ω). `PhiHyp R c` is y = (R sin(r/R) sin ψ cos θ, R sin(r/R) sin ψ sin θ, R cos(r/R)
  Cosh(ct/R), R cos(r/R) Sinh(ct/R)), his substitution (2) with t₀ = 0, under which ξ = R sin(r/R) cos ψ; `pHyp R ψ θ`
  is (R sin ψ cos θ, R sin ψ sin θ, 0, 0).
-/

namespace Einstein1918.DeSitter

open Matrix Finset
open Einstein1915.Nov4 (Pt pd)
open Einstein1917.Kosmologie (G13 Field13a hE)

/-- (2), p. 270, "ds² = −dr² − R² sin²(r/R)[dψ² + sin²ψ dΘ²] + cos²(r/R) c² dt²": the array g_μν at x = (r, ψ, θ, t). -/
noncomputable def gDS (R c : ℝ) (x : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-1, -(R ^ 2 * Real.sin (x 0 / R) ^ 2), -(R ^ 2 * Real.sin (x 0 / R) ^ 2 * Real.sin (x 1) ^ 2),
    c ^ 2 * Real.cos (x 0 / R) ^ 2]

/-- p. 271, "Für die De Sittersche Lösung ist nun nach (2) g = −R⁴ sin⁴(r/R) sin²ψ cos²(r/R)", as printed. -/
noncomputable def g271 (R : ℝ) (x : Pt) : ℝ :=
  -(R ^ 4 * Real.sin (x 0 / R) ^ 4 * Real.sin (x 1) ^ 2 * Real.cos (x 0 / R) ^ 2)

/-- The field G carried back by the substitution Φ: Σ_a Σ_b (∂Φ_a/∂x_μ)(∂Φ_b/∂x_ν) G_ab(Φ(x)). -/
noncomputable def pullG (G : Pt → Matrix (Fin 4) (Fin 4) ℝ) (Φ : Pt → Pt) (x : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => ∑ a, ∑ b, Einstein1916.Grundlage.jac Φ x a μ * Einstein1916.Grundlage.jac Φ x b ν * G (Φ x) a b

/-- The field −γ_μν ⊕ c²(R² − ρ²)/R² in the coordinates ξ₁, ξ₂, ξ₃, t, ρ² = ξ₁² + ξ₂² + ξ₃²; γ is (11) of 1917. -/
noncomputable def gHem (R c : ℝ) (x : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν =>
    (if μ = 3 ∧ ν = 3 then c ^ 2 * (R ^ 2 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)) / R ^ 2 else 0) - hE R x μ ν

/-- ξ = R sin(r/R)(sin ψ cos θ, sin ψ sin θ, cos ψ), t unchanged. -/
noncomputable def PhiHem (R : ℝ) (x : Pt) : Pt :=
  ![R * Real.sin (x 0 / R) * Real.sin (x 1) * Real.cos (x 2), R * Real.sin (x 0 / R) * Real.sin (x 1) * Real.sin (x 2),
    R * Real.sin (x 0 / R) * Real.cos (x 1), x 3]

/-- R² − y₁² − y₂² − y₃² + y₄², the square of the solved coordinate Z₃. -/
def sHyp (R : ℝ) (y : Pt) : ℝ := R ^ 2 - y 0 ^ 2 - y 1 ^ 2 - y 2 ^ 2 + y 3 ^ 2

/-- ε = diag(−1, −1, −1, 1) as signs: `sgn μ` is ε_μμ. -/
def sgn (μ : Fin 4) : ℝ := if μ = 3 then 1 else -1

/-- The quasi-sphere's line element in the coordinates y: ε_μν − ε_μμ y_μ ε_νν y_ν / sHyp. -/
noncomputable def gHyp (R : ℝ) (y : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => (if μ = ν then sgn μ else 0) - sgn μ * y μ * (sgn ν * y ν) / sHyp R y

/-- y = (R sin(r/R) sin ψ cos θ, R sin(r/R) sin ψ sin θ, R cos(r/R) Cosh(ct/R), R cos(r/R) Sinh(ct/R)). -/
noncomputable def PhiHyp (R c : ℝ) (x : Pt) : Pt :=
  ![R * Real.sin (x 0 / R) * Real.sin (x 1) * Real.cos (x 2), R * Real.sin (x 0 / R) * Real.sin (x 1) * Real.sin (x 2),
    R * Real.cos (x 0 / R) * Real.cosh (c * x 3 / R), R * Real.cos (x 0 / R) * Real.sinh (c * x 3 / R)]

/-- (R sin ψ cos θ, R sin ψ sin θ, 0, 0). -/
noncomputable def pHyp (R ψ θ : ℝ) : Pt := ![R * Real.sin ψ * Real.cos θ, R * Real.sin ψ * Real.sin θ, 0, 0]

/-- The condition of p. 270 at y, "wenn sowohl die g_μν, wie die zugehörigen kontravarianten g^μν (nebst ihren ersten
Ableitungen) stetig und differenzierbar sind; im besonderen darf also die Determinante g = |g_μν| nirgends im Endlichen
verschwinden": every g_μν twice continuously differentiable near y, and g ≠ 0 at y. -/
def Stetig (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) : Prop :=
  (∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) y) ∧ (g y).det ≠ 0

/-- The point (r, ψ, θ, t). -/
def ptDS (r ψ θ t : ℝ) : Pt := ![r, ψ, θ, t]

end Einstein1918.DeSitter
