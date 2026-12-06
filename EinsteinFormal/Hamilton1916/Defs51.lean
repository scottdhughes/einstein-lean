import EinsteinFormal.Energiesatz1918.Defs53b

/-!
# Definitions for *Hamiltonsches Prinzip und allgemeine Relativitätstheorie* (1916), leg 51 (jet level)

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1916, 1111–1116 (session of 26
October 1916), the displays as printed.

The layer is that of legs 3, 52 and 53. A point is `Pt` (Lean's index 0, 1, 2, 3 for Einstein's 1, 2, 3, 4); ∂/∂x_c is
`pd`, and `pd2 f a b` is ∂/∂x_b of ∂f/∂x_a. "𝔥 eine Funktion der g^{μν}, g^{μν}_σ … und q^{μν}_στ" (p. 1111, q for g as
printed, a slip of the print; the parenthesis names ∂²q^{μν}/∂x_σ∂x_τ): at one
point the g^{μν} and the g^{μν}_c are independent variables, a matrix `G` for g^{μν} and an array `D` with `D c μ ν` for
g^{μν}_c (leg 3's jet); the lower metric is `G⁻¹`. On it leg 53's `sG G` is √−g, `chrG G D μ ν α` is {μν, α} and
`PG G D` is the bracket of the footnote of p. 1113, g^{μν}({μα, β}{νβ, α} − {μν, α}{αβ, β}). Leg 53's `GsG κ lam G D` =
(1/ϰ)√−g `PG` + (2λ/ϰ)√−g: the paper's 𝔊* (footnote 2 of p. 1113) is ϰ = 1, λ = 0, its G being fixed "bis auf einen
konstanten Faktor"; the λ-term is that of the 1918 *Energiesatz*, which takes (20) from this paper.

* `symE μ ν` is the symmetric matrix ½(E_μν + E_νμ) (E_μν the matrix unit); `symE3 α μ ν` is the array with `symE μ ν`
  in the slot c = α and 0 elsewhere.
* `dFg F G D μ ν` = d/dε F(G + ε symE μ ν, D) at ε = 0 and `dFd F G D μ ν α` = d/dε F(G, D + ε symE3 α μ ν) at ε = 0:
  the paper's ∂F/∂g^{μν} and ∂F/∂g^{μν}_α, in its convention Σ_μν ∂F/∂g^{μν} dg^{μν} = dF for symmetric dg^{μν} (the
  footnote of p. 1112 sums over every index that occurs twice). Statements that use them also state that the derivative
  exists.
* `dG11 G dx μ ν` is the right side of (11), Σ_α (g^{μα} ∂Δx_ν/∂x_α + g^{να} ∂Δx_μ/∂x_α), with `dx s n` for ∂Δx_s/∂x_n;
  `dD12 G D dx ddx c μ ν` is the right side of (12) for σ = c, ∂(Δg^{μν})/∂x_c − Σ_α g^{μν}_α ∂Δx_α/∂x_c, with
  ∂(Δg^{μν})/∂x_c expanded by the product rule and `ddx s n a` for ∂²Δx_s/∂x_n∂x_a.
* `S14 F G D ν σ` is (14) for a function F of the g^{μν}, g^{μν}_σ: 2 ∂F/∂g^{μσ} g^{μν} + 2 ∂F/∂g^{μσ}_α g^{μν}_α +
  F δ^ν_σ − ∂F/∂g^{μα}_ν g^{μα}_σ, summed over μ and α.
* `Dlin A D c μ ν` = Σ A_μa A_νb g^{ab}_e (A⁻¹)_ec: the g^{μν}_c of the system x′ = Ax, in which g^{μν} becomes AGAᵀ.
* (2): `jet1 Gu x` is the array of the ∂g^{μν}/∂x_c of a field `Gu : Pt → Fin 4 → Fin 4 → ℝ` of the g^{μν} (no tensor
  character used, footnote 2 of p. 1111); `h2nd a Gu x` = Σ a^{στ}_{μν}(g) g^{μν}_στ, the part of 𝔥 linear in the
  g^{μν}_στ with coefficients a depending only on the g^{μν} (`a G σ τ μ ν`); `Wdiv a Gu σ x` = Σ a^{στ}_{μν}(g)
  g^{μν}_τ, the integrand of the boundary integral F; `h1st a G D` = −Σ (∂a^{στ}_{μν}/∂g^{ρλ}) g^{ρλ}_σ g^{μν}_τ, what
  the partial integration leaves in 𝔥*, a function of the g^{μν}, g^{μν}_σ only.
* (11), (12) along a field: `phiE ξ ε x` is x′ = x + εξ(x) (Δx_ν = εξ_ν, (10)); `jacE ξ ε x` the matrix
  ∂x′_ν/∂x_a = δ_νa + ε ∂ξ_ν/∂x_a; `dxF ξ x` and `ddxF ξ x` the ∂ξ_s/∂x_n and ∂²ξ_s/∂x_n∂x_a at x; `jetU Gu x` the
  ∂g^{μν}/∂x_c of a matrix field of the g^{μν}. `xi0` is ξ = (x₂², 0, 0, 0) and `gFlatUp` the constant g^{μν} =
  diag(−1, −1, −1, 1), the data of the non-vacuity part of `Eq11_12`.
-/

namespace Einstein1916.Hamilton

open Matrix Finset
open Einstein1915.Nov4 (Pt pd pd2)

/-- ½(E_μν + E_νμ): the symmetric direction of the variable g^{μν}. -/
noncomputable def symE (μ ν : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun a b => (if a = μ ∧ b = ν then 1 / 2 else 0) + (if a = ν ∧ b = μ then 1 / 2 else 0)

/-- The symmetric direction of the variable g^{μν}_α: `symE μ ν` in the slot c = α. -/
noncomputable def symE3 (α μ ν : Fin 4) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  fun c a b => if c = α then symE μ ν a b else 0

/-- ∂F/∂g^{μν} at the jet (G, D): the derivative along `symE μ ν`. -/
noncomputable def dFg (F : Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → ℝ) → ℝ)
    (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) : ℝ :=
  deriv (fun ε : ℝ => F (G + ε • symE μ ν) D) 0

/-- ∂F/∂g^{μν}_α at the jet (G, D): the derivative along `symE3 α μ ν`. -/
noncomputable def dFd (F : Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → ℝ) → ℝ)
    (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (μ ν α : Fin 4) : ℝ :=
  deriv (fun ε : ℝ => F G (D + ε • symE3 α μ ν)) 0

/-- The right side of (11), p. 1114, "Δg^{μν} = g^{μα} ∂Δx_ν/∂x_α + g^{να} ∂Δx_μ/∂x_α", at the jet, with
`dx s n` = ∂Δx_s/∂x_n. -/
noncomputable def dG11 (G dx : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => ∑ α, (G μ α * dx ν α + G ν α * dx μ α)

/-- The right side of (12), p. 1114, "Δg^{μν}_σ = ∂(Δg^{μν})/∂x_σ − g^{μν}_α ∂Δx_α/∂x_σ", at the jet, for σ = c, with
∂(Δg^{μν})/∂x_c from (11) by the product rule and `ddx s n a` = ∂²Δx_s/∂x_n∂x_a. -/
noncomputable def dD12 (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (dx : Matrix (Fin 4) (Fin 4) ℝ)
    (ddx : Fin 4 → Fin 4 → Fin 4 → ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  fun c μ ν => ∑ α, (D c μ α * dx ν α + G μ α * ddx ν α c + D c ν α * dx μ α + G ν α * ddx μ α c)
    - ∑ α, D α μ ν * dx α c

/-- (14), p. 1114, "S^ν_σ = 2 ∂𝔊*/∂g^{μσ} g^{μν} + 2 ∂𝔊*/∂g^{μσ}_α g^{μν}_α + 𝔊* δ^ν_σ − ∂𝔊*/∂g^{μα}_ν g^{μα}_σ", for a
function F of the g^{μν} and g^{μν}_σ in place of 𝔊*, at the jet, summed over μ and α. -/
noncomputable def S14 (F : Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → ℝ) → ℝ)
    (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (ν σ : Fin 4) : ℝ :=
  2 * ∑ μ, dFg F G D μ σ * G μ ν + 2 * ∑ μ, ∑ α, dFd F G D μ σ α * D α μ ν
    + F G D * Einstein1918.Energiesatz.dl ν σ - ∑ μ, ∑ α, dFd F G D μ α ν * D σ μ α

/-- The g^{μν}_c of the system x′ = Ax (A constant): Σ A_μa A_νb g^{ab}_e (A⁻¹)_ec, summed over a, b, e. -/
noncomputable def Dlin (A : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  fun c μ ν => ∑ a, ∑ b, ∑ e, A μ a * A ν b * D e a b * A⁻¹ e c

/-! ## (2): the partial integration of § 1 -/

/-- The ∂g^{μν}/∂x_c of a field of the g^{μν} at x, `jet1 Gu x c μ ν`. -/
noncomputable def jet1 (Gu : Pt → Fin 4 → Fin 4 → ℝ) (x : Pt) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  fun c μ ν => pd (fun z => Gu z μ ν) c x

/-- The part of 𝔥 linear in the g^{μν}_στ, "daß 𝔥 in den g^{μν}_στ linear sei, und zwar derart, daß die Koeffizienten
der q^{μν}_στ [q for g, as printed] nur von den g^{μν} abhängen" (p. 1112): Σ a^{στ}_{μν}(g^{..}) ∂²g^{μν}/∂x_σ∂x_τ at
x. -/
noncomputable def h2nd (a : (Fin 4 → Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (Gu : Pt → Fin 4 → Fin 4 → ℝ)
    (x : Pt) : ℝ :=
  ∑ σ, ∑ τ, ∑ μ, ∑ ν, a (Gu x) σ τ μ ν * pd2 (fun z => Gu z μ ν) σ τ x

/-- W^σ = Σ a^{στ}_{μν}(g^{..}) g^{μν}_τ at x: the vector whose divergence the partial integration splits off, and
whose flux through the boundary is the F of (2). -/
noncomputable def Wdiv (a : (Fin 4 → Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (Gu : Pt → Fin 4 → Fin 4 → ℝ)
    (σ : Fin 4) (x : Pt) : ℝ :=
  ∑ τ, ∑ μ, ∑ ν, a (Gu x) σ τ μ ν * pd (fun z => Gu z μ ν) τ x

/-- What the partial integration leaves of the part `h2nd` in 𝔥*, as a function of g^{μν} (`G`) and g^{μν}_σ
(`D σ`) only: −Σ (∂a^{στ}_{μν}/∂g along g^{..}_σ) g^{μν}_τ. -/
noncomputable def h1st (a : (Fin 4 → Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (G : Fin 4 → Fin 4 → ℝ)
    (D : Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  -∑ σ, ∑ τ, ∑ μ, ∑ ν, fderiv ℝ (fun G' => a G' σ τ μ ν) G (D σ) * D τ μ ν

/-! ## (11), (12) along a field -/

/-- x′ = x + εξ(x): the transformation (10) with Δx_ν = εξ_ν. -/
def phiE (ξ : Fin 4 → Pt → ℝ) (ε : ℝ) (x : Pt) : Pt := fun ν => x ν + ε * ξ ν x

/-- ∂x′_ν/∂x_a = δ_νa + ε ∂ξ_ν/∂x_a at x. -/
noncomputable def jacE (ξ : Fin 4 → Pt → ℝ) (ε : ℝ) (x : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun ν a => (if ν = a then 1 else 0) + ε * pd (ξ ν) a x

/-- ∂ξ_s/∂x_n at x, `dxF ξ x s n`. -/
noncomputable def dxF (ξ : Fin 4 → Pt → ℝ) (x : Pt) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun s n => pd (ξ s) n x

/-- ∂²ξ_s/∂x_n∂x_a at x (as ∂/∂x_a of ∂ξ_s/∂x_n), `ddxF ξ x s n a`. -/
noncomputable def ddxF (ξ : Fin 4 → Pt → ℝ) (x : Pt) : Fin 4 → Fin 4 → Fin 4 → ℝ := fun s n a => pd2 (ξ s) n a x

/-- ∂g^{μν}/∂x_c at x of a matrix field of the g^{μν}, `jetU Gu x c μ ν`. -/
noncomputable def jetU (Gu : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  fun c μ ν => pd (fun z => Gu z μ ν) c x

/-- ξ = (x₂², 0, 0, 0). -/
def xi0 : Fin 4 → Pt → ℝ := fun s x => if s = 0 then x 1 ^ 2 else 0

/-- The constant g^{μν} = diag(−1, −1, −1, 1). -/
def gFlatUp : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun _ => Matrix.diagonal ![-1, -1, -1, 1]

end Einstein1916.Hamilton
