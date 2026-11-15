import EinsteinFormal.Gravitationswellen1918.Defs39

/-!
# Definitions for *Über Gravitationswellen* (1918), § 2

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1918, 154–167; § 2 "Die
Energiekomponenten des Gravitationsfeldes", pp. 156–159, the displays as printed.

The layer is that of leg 39 (`Defs39`): a point is `Pt`, x₄ a real coordinate, (1) along `gamFam γ ε`, γ′ of (3)
`prime3`, the left sides of (5) and (6) `div5` and `box6`. From the 1916 legs: δ is `delta`, g^{μν} of a matrix `gup`
(leg 24), {μν, τ} = Σ_α g^{τα}[μν, α] `chr23` (leg 25), the right side of (50) `rhs50` (leg 31), the closed form of
−C ∫ϱ dτ/r for a homogeneous sphere `ballPot` and its mass (4π/3)ϱ₀R³ `ballMass` (legs 37, 38); the field (70) of
1916, the field (4b) of 18 November 1915, is `Einstein1915.Nov18.g4b α`, r its `rr`.

* `rhs8 γ T μ y` is the right side of (8), ½ Σ_ϱσ ∂γ_ϱσ/∂x_μ T_ϱσ; `trp γ' z` is γ′ = Σ_α γ′_αα of (3a).
* `brk157 γ' κ μ σ y` is the bracket of the last row of p. 157, with Σ_λ in its last term (the print has none);
  `brk157lit γ' κ l μ σ y` the same with that term at the single λ = l. `t9 γ' κ μ σ y` is t_μσ of (9).
  `t9err γ' κ μ σ y` is (9)/4ϰ without its two terms in γ′.
* `gp11 κ ρ₀ R` is γ′ with γ′_44 the closed form of (7) for a homogeneous sphere at rest (T_44 = −ρ₀), all other
  components 0; `T10rest ρ₀ R` is that T_μν; `pm A` is γ′ with γ′_44 = A/r, all other components 0 ((11)).
* `deSitter a` is the array (11a) with a for ϰM/4πr; `gDS q x` is (11a) in real time x₄ = t, with q for ϰM/4π.
* `uC v` is dx_ν/ds of (10) with x₄ = it, over ℂ, for the velocity v.
* `kt159 g α σ y` is the formula ϰt_σ^α of p. 159.
* Witnesses: `h44Sq` (γ′_44 = x₁²) with `T44c κ` (T_44 = 1/κ); `hW157` (γ′_11 = x₁² + x₂²) with `TW157 κ`
  (T_11 = 2/κ).
-/

namespace Einstein1918.Gravitationswellen

open Matrix Finset
open Einstein1915.Nov4 (Pt pd pd2 chr)
open Einstein1915.Nov18 (rr)
open Einstein1916.Grundlage (delta ballPot gup chr23)

/-- The right side of (8), p. 157, ½ Σ_ϱσ ∂γ_ϱσ/∂x_μ T_ϱσ, at y. -/
noncomputable def rhs8 (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (μ : Fin 4) (y : Pt) : ℝ :=
  1 / 2 * ∑ ϱ, ∑ σ, pd (fun z => γ z ϱ σ) μ y * T ϱ σ y

/-- (3a), p. 157, "γ′" = Σ_α γ′_αα, at z. -/
noncomputable def trp (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (z : Pt) : ℝ := ∑ α, γ' z α α

/-- The bracket of the last row of p. 157, 1/4ϰ (Σ_αβ ∂γ′_αβ/∂x_μ ∂γ′_αβ/∂x_σ − ½ ∂γ′/∂x_μ ∂γ′/∂x_σ)
− 1/8ϰ δ_μσ (Σ_αβλ (∂γ′_αβ/∂x_λ)² − ½ Σ_λ (∂γ′/∂x_λ)²), at y, with Σ_λ in the last term (absent in the print). -/
noncomputable def brk157 (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (κ : ℝ) (μ σ : Fin 4) (y : Pt) : ℝ :=
  1 / (4 * κ) * (∑ α, ∑ β, pd (fun z => γ' z α β) μ y * pd (fun z => γ' z α β) σ y
      - 1 / 2 * pd (trp γ') μ y * pd (trp γ') σ y)
    - 1 / (8 * κ) * delta μ σ
      * (∑ α, ∑ β, ∑ l, pd (fun z => γ' z α β) l y ^ 2 - 1 / 2 * ∑ l, pd (trp γ') l y ^ 2)

/-- The bracket of the last row of p. 157 as printed, its last term (∂γ′/∂x_λ)² without Σ_λ, read at the single
λ = l, at y. -/
noncomputable def brk157lit (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (κ : ℝ) (l μ σ : Fin 4) (y : Pt) : ℝ :=
  1 / (4 * κ) * (∑ α, ∑ β, pd (fun z => γ' z α β) μ y * pd (fun z => γ' z α β) σ y
      - 1 / 2 * pd (trp γ') μ y * pd (trp γ') σ y)
    - 1 / (8 * κ) * delta μ σ
      * (∑ α, ∑ β, ∑ k, pd (fun z => γ' z α β) k y ^ 2 - 1 / 2 * pd (trp γ') l y ^ 2)

/-- t_μσ of (9), p. 158, from 4ϰ t_μσ = (Σ_αβ ∂γ′_αβ/∂x_μ ∂γ′_αβ/∂x_σ − ½ ∂γ′/∂x_μ ∂γ′/∂x_σ)
− ½ δ_μσ (Σ_αβλ (∂γ′_αβ/∂x_λ)² − ½ Σ_λ (∂γ′/∂x_λ)²), at y. -/
noncomputable def t9 (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (κ : ℝ) (μ σ : Fin 4) (y : Pt) : ℝ :=
  ((∑ α, ∑ β, pd (fun z => γ' z α β) μ y * pd (fun z => γ' z α β) σ y
      - 1 / 2 * pd (trp γ') μ y * pd (trp γ') σ y)
    - 1 / 2 * delta μ σ * (∑ α, ∑ β, ∑ l, pd (fun z => γ' z α β) l y ^ 2 - 1 / 2 * ∑ l, pd (trp γ') l y ^ 2))
    / (4 * κ)

/-- (9)/4ϰ without its two terms in γ′: (Σ_αβ ∂γ′_αβ/∂x_μ ∂γ′_αβ/∂x_σ − ½ δ_μσ Σ_αβλ (∂γ′_αβ/∂x_λ)²)/4ϰ, at y. -/
noncomputable def t9err (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (κ : ℝ) (μ σ : Fin 4) (y : Pt) : ℝ :=
  (∑ α, ∑ β, pd (fun z => γ' z α β) μ y * pd (fun z => γ' z α β) σ y
    - 1 / 2 * delta μ σ * ∑ α, ∑ β, ∑ l, pd (fun z => γ' z α β) l y ^ 2) / (4 * κ)

/-- γ′ for a homogeneous sphere of density ρ₀ and radius R at rest: γ′_44 = `ballPot (κ/2π) (−ρ₀) R`, the closed
form of (7) with T_44 = −ρ₀, all other components 0. -/
noncomputable def gp11 (κ ρ₀ R : ℝ) : Pt → Matrix (Fin 4) (Fin 4) ℝ :=
  fun z => Matrix.of fun a b => if a = 3 ∧ b = 3 then ballPot (κ / (2 * Real.pi)) (-ρ₀) R z else 0

/-- T_μν of (10) for the sphere of `gp11` at rest: T_44 = −ρ₀ where r < R, 0 elsewhere; all other components 0. -/
noncomputable def T10rest (ρ₀ R : ℝ) : Fin 4 → Fin 4 → Pt → ℝ :=
  fun a b z => if a = 3 ∧ b = 3 ∧ rr z < R then -ρ₀ else 0

/-- (11): γ′_44 = A/r, all other components 0. -/
noncomputable def pm (A : ℝ) : Pt → Matrix (Fin 4) (Fin 4) ℝ :=
  fun z => Matrix.of fun a b => if a = 3 ∧ b = 3 then A / rr z else 0

/-- (11a), p. 158, with a for ϰM/4πr: the diagonal array −1 − a, −1 − a, −1 − a, −1 + a. -/
noncomputable def deSitter (a : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-1 - a, -1 - a, -1 - a, -1 + a]

/-- (11a) in real time x₄ = t (g₄₄ = 1 − q/r), with q for ϰM/4π: diag(−1 − q/r, −1 − q/r, −1 − q/r, 1 − q/r). -/
noncomputable def gDS (q : ℝ) (x : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-1 - q / rr x, -1 - q / rr x, -1 - q / rr x, 1 - q / rr x]

/-- dx_ν/ds of (10) with x₄ = it, over ℂ, for a particle with velocity v = (dx₁/dt, dx₂/dt, dx₃/dt):
(v₁, v₂, v₃, i)/√(1 − |v|²), so that ds² = −Σ_ν dx_ν² = (1 − |v|²) dt². -/
noncomputable def uC (v : Fin 3 → ℝ) : Fin 4 → ℂ :=
  fun ν => ![(v 0 : ℂ), (v 1 : ℂ), (v 2 : ℂ), Complex.I] ν / ((Real.sqrt (1 - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) : ℝ) : ℂ)

/-- The formula of p. 159, ϰt_σ^α = ½ δ_σ^α Σ_μνλβ g^{μν} {μλ, β}{νβ, λ} − Σ_μνλ g^{μν} {μλ, α}{νσ, λ}, at y. -/
noncomputable def kt159 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (α σ : Fin 4) (y : Pt) : ℝ :=
  1 / 2 * delta α σ * ∑ μ, ∑ ν, ∑ l, ∑ β, gup (g y) μ ν * chr23 g μ l β y * chr23 g ν β l y
    - ∑ μ, ∑ ν, ∑ l, gup (g y) μ ν * chr23 g μ l α y * chr23 g ν σ l y

/-- γ′_44 = x₁², all other components 0: a witness. -/
noncomputable def h44Sq : Pt → Matrix (Fin 4) (Fin 4) ℝ :=
  fun z => Matrix.of fun a b => if a = 3 ∧ b = 3 then z 0 ^ 2 else 0

/-- T_44 = 1/κ, all other components 0 (T of (6) for `h44Sq`). -/
noncomputable def T44c (κ : ℝ) : Fin 4 → Fin 4 → Pt → ℝ := fun a b _ => if a = 3 ∧ b = 3 then 1 / κ else 0

/-- γ′_11 = x₁² + x₂², all other components 0: a witness. -/
noncomputable def hW157 : Pt → Matrix (Fin 4) (Fin 4) ℝ :=
  fun z => Matrix.of fun a b => if a = 0 ∧ b = 0 then z 0 ^ 2 + z 1 ^ 2 else 0

/-- T_11 = 2/κ, all other components 0 (T of (6) for `hW157`). -/
noncomputable def TW157 (κ : ℝ) : Fin 4 → Fin 4 → Pt → ℝ := fun a b _ => if a = 0 ∧ b = 0 then 2 / κ else 0

end Einstein1918.Gravitationswellen
