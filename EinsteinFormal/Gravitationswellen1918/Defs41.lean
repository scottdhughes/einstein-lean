import EinsteinFormal.Gravitationswellen1918.Defs40

/-!
# Definitions for *Über Gravitationswellen* (1918), § 3

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1918, 154–167; § 3 "Die ebene
Gravitationswelle", pp. 159–161, the displays as printed.

§ 3 differentiates in x₄ = it. A point is `Pt` as before, but its fourth coordinate is here the real time t, and
Einstein's coordinates of the point are (x₁, x₂, x₃, it) (`xE`). A field is complex-valued; ∂F/∂z_c along a real
coordinate is `pdc F c`, and the paper's ∂/∂x_c is `pdx F c`: ∂/∂x_c for c = 1, 2, 3 and (1/i) ∂/∂t for c = 4. With
x₄ = it the argument x₁ + ix₄ of (14) and (19) is x₁ − t. δ_μν is leg 24's `delta`.

* `cw` is c_μ = ∂(x₁ + ix₄)/∂x_μ = (1, 0, 0, i).
* `wave14 α f` is (14), γ′_μν = α_μν f(x₁ − t), for complex α_μν and a real function f of one real variable.
* `div5x`, `box6x`, `trx` and `t9x` are the left sides of (5) and (6), γ′ = Σ_α γ′_αα and t_μσ of (9), with `pdx`.
* `prime3x G` is (3) applied to a constant array G.
* `brk16 α` is the bracket of (16), ((α₂₂ − α₃₃)/2)² + α₂₃².
* `scheme17 a b c d` is (17) with a, b, c, d for α, β, γ, δ.
* `gam161 l` is the array γ_μν/φ′ of p. 161, `gp20 l` the array (20) with iλ₁ + λ₄ as the first entry of its fourth
  row, `gp20lit l` (20) as printed (iλ₂ + λ₄ there), for l = (λ₁, λ₂, λ₃, λ₄).
* `coord19 l φ z` is x′ of (19) in Einstein's coordinates; `jac19 l p` is δ_νμ − λ_ν p c_μ.
* `aProper a b` is the array with α₂₂ = a, α₃₃ = −a, α₂₃ = α₃₂ = b and all others 0; `rot45` the rotation by 45° about
  the x₁-axis.
-/

namespace Einstein1918.Gravitationswellen

open Matrix Finset
open Einstein1915.Nov4 (Pt)
open Einstein1916.Grundlage (delta)

/-- ∂F/∂z_c at x for a complex-valued F of the real coordinates (x₁, x₂, x₃, t): the derivative of `F` at `x` along
the c-th coordinate axis. -/
noncomputable def pdc (F : Pt → ℂ) (c : Fin 4) (x : Pt) : ℂ := fderiv ℝ F x (Pi.single c 1)

/-- ∂F/∂x_c with x₄ = it: ∂F/∂x_c for c = 1, 2, 3, and (1/i) ∂F/∂t for c = 4. -/
noncomputable def pdx (F : Pt → ℂ) (c : Fin 4) (x : Pt) : ℂ :=
  if c = 3 then -Complex.I * pdc F 3 x else pdc F c x

/-- c_μ = ∂(x₁ + ix₄)/∂x_μ = (1, 0, 0, i). -/
noncomputable def cw : Fin 4 → ℂ := ![1, 0, 0, Complex.I]

/-- Einstein's coordinates (x₁, x₂, x₃, x₄ = it) of the point with the real coordinates (x₁, x₂, x₃, t). -/
noncomputable def xE (z : Pt) : Fin 4 → ℂ := ![(z 0 : ℂ), (z 1 : ℂ), (z 2 : ℂ), Complex.I * (z 3 : ℂ)]

/-- (14), p. 159, γ′_μν = α_μν f(x₁ + ix₄), with x₁ + ix₄ = x₁ − t. -/
noncomputable def wave14 (α : Matrix (Fin 4) (Fin 4) ℂ) (f : ℝ → ℝ) : Pt → Matrix (Fin 4) (Fin 4) ℂ :=
  fun z => Matrix.of fun μ ν => α μ ν * (f (z 0 - z 3) : ℂ)

/-- The left side of (5) with x₄ = it, Σ_α ∂γ′_μα/∂x_α, at y. -/
noncomputable def div5x (Γ : Pt → Matrix (Fin 4) (Fin 4) ℂ) (μ : Fin 4) (y : Pt) : ℂ :=
  ∑ α, pdx (fun z => Γ z μ α) α y

/-- The left side of (6) with x₄ = it, Σ_α ∂²γ′_μν/∂x_α², at y. -/
noncomputable def box6x (Γ : Pt → Matrix (Fin 4) (Fin 4) ℂ) (μ ν : Fin 4) (y : Pt) : ℂ :=
  ∑ α, pdx (fun z => pdx (fun w => Γ w μ ν) α z) α y

/-- γ′ = Σ_α γ′_αα, at z. -/
noncomputable def trx (Γ : Pt → Matrix (Fin 4) (Fin 4) ℂ) (z : Pt) : ℂ := ∑ α, Γ z α α

/-- t_μσ of (9), p. 158, with x₄ = it, from 4ϰ t_μσ = (Σ_αβ ∂γ′_αβ/∂x_μ ∂γ′_αβ/∂x_σ − ½ ∂γ′/∂x_μ ∂γ′/∂x_σ)
− ½ δ_μσ (Σ_αβλ (∂γ′_αβ/∂x_λ)² − ½ Σ_λ (∂γ′/∂x_λ)²), at y. -/
noncomputable def t9x (Γ : Pt → Matrix (Fin 4) (Fin 4) ℂ) (κ : ℝ) (μ σ : Fin 4) (y : Pt) : ℂ :=
  ((∑ α, ∑ β, pdx (fun z => Γ z α β) μ y * pdx (fun z => Γ z α β) σ y
      - 1 / 2 * pdx (trx Γ) μ y * pdx (trx Γ) σ y)
    - 1 / 2 * (delta μ σ : ℂ)
      * (∑ α, ∑ β, ∑ l, pdx (fun z => Γ z α β) l y ^ 2 - 1 / 2 * ∑ l, pdx (trx Γ) l y ^ 2))
    / (4 * (κ : ℂ))

/-- (3), p. 155, applied to a constant array: G′_μν = G_μν − ½ δ_μν Σ_α G_αα. -/
noncomputable def prime3x (G : Matrix (Fin 4) (Fin 4) ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun μ ν => G μ ν - 1 / 2 * (delta μ ν : ℂ) * ∑ α, G α α

/-- The bracket of (16), p. 160, ((α₂₂ − α₃₃)/2)² + α₂₃². -/
noncomputable def brk16 (α : Matrix (Fin 4) (Fin 4) ℂ) : ℂ := ((α 1 1 - α 2 2) / 2) ^ 2 + α 1 2 ^ 2

/-- (17), p. 160, the array of the α_μν with α, β, γ, δ written a, b, c, d. -/
noncomputable def scheme17 (a b c d : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![a, b, c, Complex.I * a;
     b, d, 0, Complex.I * b;
     c, 0, d, Complex.I * c;
     Complex.I * a, Complex.I * b, Complex.I * c, -a]

/-- The array γ_μν/φ′ of p. 161, for l = (λ₁, λ₂, λ₃, λ₄). -/
noncomputable def gam161 (l : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![2 * l 0, l 1, l 2, Complex.I * l 0 + l 3;
     l 1, 0, 0, Complex.I * l 1;
     l 2, 0, 0, Complex.I * l 2;
     Complex.I * l 0 + l 3, Complex.I * l 1, Complex.I * l 2, 2 * Complex.I * l 3]

/-- (20), p. 161, γ′_μν/φ′, with iλ₁ + λ₄ as the first entry of the fourth row (the print has iλ₂ + λ₄). -/
noncomputable def gp20 (l : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![l 0 - Complex.I * l 3, l 1, l 2, Complex.I * l 0 + l 3;
     l 1, -l 0 - Complex.I * l 3, 0, Complex.I * l 1;
     l 2, 0, -l 0 - Complex.I * l 3, Complex.I * l 2;
     Complex.I * l 0 + l 3, Complex.I * l 1, Complex.I * l 2, -l 0 + Complex.I * l 3]

/-- (20) as printed, with iλ₂ + λ₄ as the first entry of the fourth row. -/
noncomputable def gp20lit (l : Fin 4 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![l 0 - Complex.I * l 3, l 1, l 2, Complex.I * l 0 + l 3;
     l 1, -l 0 - Complex.I * l 3, 0, Complex.I * l 1;
     l 2, 0, -l 0 - Complex.I * l 3, Complex.I * l 2;
     Complex.I * l 1 + l 3, Complex.I * l 1, Complex.I * l 2, -l 0 + Complex.I * l 3]

/-- (19), p. 160, x′_ν = x_ν − λ_ν φ(x₁ + ix₄), in Einstein's coordinates of the point z. -/
noncomputable def coord19 (l : Fin 4 → ℂ) (φ : ℝ → ℝ) (z : Pt) : Fin 4 → ℂ :=
  fun ν => xE z ν - l ν * (φ (z 0 - z 3) : ℂ)

/-- δ_νμ − λ_ν p c_μ: ∂x′_ν/∂x_μ for (19) with φ′ = p. -/
noncomputable def jac19 (l : Fin 4 → ℂ) (p : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun ν μ => (delta ν μ : ℂ) - l ν * p * cw μ

/-- The array with α₂₂ = a, α₃₃ = −a, α₂₃ = α₃₂ = b, all other entries 0. -/
noncomputable def aProper (a b : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 0;
     0, a, b, 0;
     0, b, -a, 0;
     0, 0, 0, 0]

/-- The rotation by 45° about the x₁-axis, x = Λx′: x₂ = (x₂′ − x₃′)/√2, x₃ = (x₂′ + x₃′)/√2. -/
noncomputable def rot45 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, Real.sqrt 2 / 2, -(Real.sqrt 2 / 2), 0;
     0, Real.sqrt 2 / 2, Real.sqrt 2 / 2, 0;
     0, 0, 0, 1]

end Einstein1918.Gravitationswellen
