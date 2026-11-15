import EinsteinFormal.Gravitationswellen1918.Defs40

/-!
# Definitions for *Näherungsweise Integration der Feldgleichungen der Gravitation* (1916), introduction and § 1

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1916, 688–696; the introduction and
§ 1 "Integration der Näherungsgleichungen des Gravitationsfeldes", pp. 688–692, the displays as printed.

The layer is that of *Über Gravitationswellen* (1918), legs 39–40, which treats the same equations: a point is `Pt`
(Lean's index 0, 1, 2, 3 for Einstein's 1, 2, 3, 4), x₄ a real coordinate; (1) of p. 688 along `gamFam γ ε`; the left
side of (2) of 1918 `lhs2` (R_μν + S_μν of 4 November 1915 in its log-free form), the right side `rhs2`, the two sides
of (2a) of 1918 `lhs2a`, `rhs2a`; γ′ of (3) of 1918 `prime3` (which is (8a) here, and also (8), the map being an
involution); Σ_ν ∂γ′_μν/∂x_ν `div5` ((4) here); Σ_α ∂²γ′_μν/∂x_α² `box6` (the left side of (6) here and in 1918); Σ_α
γ′_αα `trp`; t_μσ of (9) of 1918 `t9`; `t9err` ((11) here, exactly); the static sphere `gp11`, `T10rest`, the field
γ′_44 = A/r `pm`, the array (11a) of 1918 `deSitter`, dx/ds over ℂ `uC` (leg 40). {μν, σ} is `Einstein1915.Nov4.chr`
(with the inverse matrix), ∂/∂x_c `pd`, ∂²/∂x_a∂x_b `pd2`, δ_μν leg 24's `delta`, the closed form of −C ∫ϱ dτ/r for a
homogeneous sphere leg 37's `ballPot`, its mass leg 38's `ballMass`, r `rr`.

* `R1N g μ ν x` and `S1N g μ ν x` are R_μν and S_μν of (1), p. 689, S_μν with ∂² for the printed single ∂ and the
  minus the print lacks, log√g the natural logarithm of the real root of g = |g_μν|.
* `lhs2N γ μ ν y` and `rhs2N κ T μ ν y` are the two sides of (2).
* `sub3 γ' ψ` is γ of (3), γ′_μν + ψ δ_μν; `row689 γ' ψ μ ν y` the substituted row of p. 689, with ∂² for the printed
  single ∂ of its first term.
* `row690 γ' μ ν y` is the left side of the first row of p. 690 (its right side is `rhs2a`).
* `brk690 γ' σ α y` is the bracket of p. 690, with δ_σα for the printed ∂_σα and ∂x_σ for the printed ∂x_τ in its first
  factor (the print's ∂/∂x_α before it has no Σ_α; the sum over α is written where it is used).
* `lhsMul γ γ' σ y` is Σ_μν ∂γ_μν/∂x_σ · Σ_α ∂²γ′_μν/∂x_α², the left side of (6) multiplied by ∂γ_μν/∂x_σ and summed
  over μ and ν.
* `lhs7a g T μ y` is the left side of (7a), Σ_σ ∂T_μσ/∂x_σ + ½ Σ_ϱσ ∂g_ϱσ/∂x_μ T_ϱσ.
* `printed14 a` is the array (14) as printed, with a for ϰM/4πr: all four diagonal entries −1 − a.
* Witness: `hN45 κ` (γ′_11 = κx₂², γ′_22 = κx₁²) with `TN45` (T_11 = T_22 = 1).
-/

namespace Einstein1916.Naeherung

open Matrix Finset
open Einstein1915.Nov4 (Pt pd pd2 chr)
open Einstein1916.Grundlage (delta)
open Einstein1918.Gravitationswellen (box6 trp)

/-- R_μν of (1), p. 689, "R_μν = −Σ_α ∂/∂x_α {μν, α} + Σ_αβ {μα, β}{νβ, α}", at x. -/
noncomputable def R1N (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) (x : Pt) : ℝ :=
  -(∑ α, pd (chr g μ ν α) α x) + ∑ α, ∑ β, chr g μ α β x * chr g ν β α x

/-- S_μν of (1), p. 689, ∂² log√g/∂x_μ∂x_ν − Σ_α {μν, α} ∂ log√g/∂x_α, at x (the print: a single ∂ in the first term
and no minus before Σ_α); log√g is `Real.log (Real.sqrt (g z).det)`. -/
noncomputable def S1N (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) (x : Pt) : ℝ :=
  pd2 (fun z => Real.log (Real.sqrt (g z).det)) μ ν x
    - ∑ α, chr g μ ν α x * pd (fun z => Real.log (Real.sqrt (g z).det)) α x

/-- The left side of (2), p. 689: Σ_α ∂²γ_μα/∂x_ν∂x_α + Σ_α ∂²γ_να/∂x_μ∂x_α − Σ_α ∂²γ_μν/∂x_α²
− ∂²/∂x_μ∂x_ν (Σ_α γ_αα), at y. -/
noncomputable def lhs2N (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) (y : Pt) : ℝ :=
  ∑ α, pd2 (fun z => γ z μ α) ν α y + ∑ α, pd2 (fun z => γ z ν α) μ α y - ∑ α, pd2 (fun z => γ z μ ν) α α y
    - pd2 (fun z => ∑ α, γ z α α) μ ν y

/-- The right side of (2), p. 689, −2ϰ(T_μν − ½ δ_μν Σ T_αα), at y. -/
noncomputable def rhs2N (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (μ ν : Fin 4) (y : Pt) : ℝ :=
  -2 * κ * (T μ ν y - 1 / 2 * delta μ ν * ∑ α, T α α y)

/-- (3), p. 689, γ_μν = γ′_μν + ψ δ_μν. -/
noncomputable def sub3 (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ψ : Pt → ℝ) : Pt → Matrix (Fin 4) (Fin 4) ℝ :=
  fun z => γ' z + ψ z • (1 : Matrix (Fin 4) (Fin 4) ℝ)

/-- The substituted row of p. 689, −Σ_α ∂²γ′_μν/∂x_α² − ∂²/∂x_μ∂x_ν (Σ_α γ′_αα) + 2 ∂²ψ/∂x_μ∂x_ν
− δ_μν Σ_α ∂²ψ/∂x_α² − 4 ∂²ψ/∂x_μ∂x_ν, at y (the print: a single ∂ in the numerator of the first term). -/
noncomputable def row689 (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ψ : Pt → ℝ) (μ ν : Fin 4) (y : Pt) : ℝ :=
  -box6 γ' μ ν y - pd2 (trp γ') μ ν y + 2 * pd2 ψ μ ν y - delta μ ν * ∑ α, pd2 ψ α α y - 4 * pd2 ψ μ ν y

/-- The left side of the first row of p. 690, Σ_α ∂²/∂x_α² (γ′_μν − ½ δ_μν Σ_α γ′_αα), at y. -/
noncomputable def row690 (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) (y : Pt) : ℝ :=
  ∑ α, pd2 (fun z => γ' z μ ν - 1 / 2 * delta μ ν * trp γ' z) α α y

/-- The bracket of p. 690, Σ_μν ∂γ′_μν/∂x_σ ∂γ′_μν/∂x_α − ½ δ_σα Σ_μνβ (∂γ′_μν/∂x_β)², at y (the print: ∂x_τ in the
first factor, ∂_σα for δ_σα). -/
noncomputable def brk690 (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (σ α : Fin 4) (y : Pt) : ℝ :=
  ∑ μ, ∑ ν, pd (fun z => γ' z μ ν) σ y * pd (fun z => γ' z μ ν) α y
    - 1 / 2 * delta σ α * ∑ μ, ∑ ν, ∑ β, pd (fun z => γ' z μ ν) β y ^ 2

/-- p. 690, "Durch Multiplikation mit ∂γ_μν/∂x_σ und Summation über μ und ν" applied to the left side of (6):
Σ_μν ∂γ_μν/∂x_σ · Σ_α ∂²γ′_μν/∂x_α², at y, for a multiplier field γ and the field γ′ of (6). -/
noncomputable def lhsMul (γ γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (σ : Fin 4) (y : Pt) : ℝ :=
  ∑ μ, ∑ ν, pd (fun z => γ z μ ν) σ y * box6 γ' μ ν y

/-- The left side of (7a), p. 691, Σ_σ ∂T_μσ/∂x_σ + ½ Σ_ϱσ ∂g_ϱσ/∂x_μ T_ϱσ, at y. -/
noncomputable def lhs7a (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (μ : Fin 4) (y : Pt) : ℝ :=
  ∑ σ, pd (T μ σ) σ y + 1 / 2 * ∑ ϱ, ∑ σ, pd (fun z => g z ϱ σ) μ y * T ϱ σ y

/-- (14) as printed, p. 692, with a for ϰM/4πr: the diagonal array −1 − a, −1 − a, −1 − a, −1 − a. -/
noncomputable def printed14 (a : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![-1 - a, -1 - a, -1 - a, -1 - a]

/-- γ′_11 = κx₂², γ′_22 = κx₁², all other components 0: a witness. -/
noncomputable def hN45 (κ : ℝ) : Pt → Matrix (Fin 4) (Fin 4) ℝ :=
  fun z => Matrix.of fun a b => if a = 0 ∧ b = 0 then κ * z 1 ^ 2 else if a = 1 ∧ b = 1 then κ * z 0 ^ 2 else 0

/-- T_11 = T_22 = 1, all other components 0 (T of (6) for `hN45 κ`, κ ≠ 0). -/
noncomputable def TN45 : Fin 4 → Fin 4 → Pt → ℝ := fun a b _ => if (a = 0 ∧ b = 0) ∨ (a = 1 ∧ b = 1) then 1 else 0

end Einstein1916.Naeherung
