import EinsteinFormal.Gravitationswellen1918.Defs41

/-!
# Definitions for *Näherungsweise Integration der Feldgleichungen der Gravitation* (1916), § 2

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1916, 688–696; § 2 "Ebene
Gravitationswellen", pp. 692–693, the displays as printed–f) and (18)).

§ 2 differentiates in x₄ = it, as § 3 of *Über Gravitationswellen* (1918) does, and the layer is that of leg 41: a point
is `Pt` with the real time t as its fourth coordinate, Einstein's coordinates (x₁, x₂, x₃, it) are `xE`, a field is
complex-valued, ∂F/∂z_c along a real coordinate is `pdc F c` (c = 3: ∂/∂t), and the paper's ∂/∂x_c is `pdx F c` ((1/i)
∂/∂t for c = 4). The wave (15), γ′_μν = α_μν f(x₁ + ix₄), is leg 41's `wave14 α f` (the same Ansatz as (14) of 1918);
Σ_ν ∂γ′_μν/∂x_ν, the left side of (4) here, is `div5x`; Σ_α ∂²γ′_μν/∂x_α², the left side of (6) here, is `box6x`; γ′ =
Σ_α γ′_αα is `trx`; t_μσ of (9) of 1918, the energy components with the error of 1916 corrected (leg 40), is `t9x`; c_μ
= (1, 0, 0, i) is `cw`; (20) of 1918, as repaired in leg 41 (iλ₁ + λ₄ for the printed iλ₂ + λ₄), is `gp20`. δ_μν is leg
24's `delta`.

* `t11x Γ κ μ σ y` is t_μσ of (11), p. 691, with x₄ = it: 4ϰ t_μσ = Σ_αβ ∂γ′_αβ/∂x_μ ∂γ′_αβ/∂x_σ
  − ½ δ_μσ Σ_αβτ (∂γ′_αβ/∂x_τ)² (leg 40's `t9err` in the complex layer).
* `rows16 α μ` is the left side of the μ-th row of (16) as printed: α₁₁ + iα₁₄, α₁₂ + iα₂₄, α₁₃ + iα₃₄, α₁₄ + iα₄₄.
* `typA v`, …, `typF v` are the six types of (17), each with the entries "nicht explizite genannt" zero and the
  symmetric partner of every named entry: a) α₁₄ = α₄₁ = v, α₁₁ = −iv, α₄₄ = iv; b) α₂₄ = α₄₂ = v, α₁₂ = α₂₁ = −iv;
  c) α₃₄ = α₄₃ = v, α₁₃ = α₃₁ = −iv; d) α₂₂ = v; e) α₂₃ = α₃₂ = v; f) α₃₃ = v.
* `sum17 u` is the superposition of the six types with the parameters u = (α₁₄, α₂₄, α₃₄, α₂₂, α₂₃, α₃₃).
* `rotX θ` is the rotation by θ about the x₁-axis, x = Λx′, as a complex array.
* `rhs18 Γ κ y` is the right side of (18), 1/4ϰ [(∂γ′₂₂/∂t)² + 2(∂γ′₂₃/∂t)² + (∂γ′₃₃/∂t)²].
* `a12N` is the array with α₁₂ = 1 and every other entry 0 (not symmetric).
-/

namespace Einstein1916.Naeherung

open Matrix Finset
open Einstein1915.Nov4 (Pt)
open Einstein1916.Grundlage (delta)
open Einstein1918.Gravitationswellen (pdx pdc)

/-- t_μσ of (11), p. 691, with x₄ = it, from 4ϰ t_μσ = Σ_αβ ∂γ′_αβ/∂x_μ ∂γ′_αβ/∂x_σ − ½ δ_μσ Σ_αβτ (∂γ′_αβ/∂x_τ)²,
at y. -/
noncomputable def t11x (Γ : Pt → Matrix (Fin 4) (Fin 4) ℂ) (κ : ℝ) (μ σ : Fin 4) (y : Pt) : ℂ :=
  (∑ α, ∑ β, pdx (fun z => Γ z α β) μ y * pdx (fun z => Γ z α β) σ y
    - 1 / 2 * (delta μ σ : ℂ) * ∑ α, ∑ β, ∑ l, pdx (fun z => Γ z α β) l y ^ 2) / (4 * (κ : ℂ))

/-- The left sides of the four rows of (16), p. 692, as printed: α₁₁ + iα₁₄, α₁₂ + iα₂₄, α₁₃ + iα₃₄, α₁₄ + iα₄₄. -/
noncomputable def rows16 (α : Matrix (Fin 4) (Fin 4) ℂ) : Fin 4 → ℂ :=
  ![α 0 0 + Complex.I * α 0 3, α 0 1 + Complex.I * α 1 3, α 0 2 + Complex.I * α 2 3, α 0 3 + Complex.I * α 3 3]

/-- Type a) of (17): α₁₄ = α₄₁ = v, α₁₁ = −iv, α₄₄ = iv, all other entries 0. -/
noncomputable def typA (v : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![-Complex.I * v, 0, 0, v;
     0, 0, 0, 0;
     0, 0, 0, 0;
     v, 0, 0, Complex.I * v]

/-- Type b) of (17): α₂₄ = α₄₂ = v, α₁₂ = α₂₁ = −iv, all other entries 0. -/
noncomputable def typB (v : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, -Complex.I * v, 0, 0;
     -Complex.I * v, 0, 0, v;
     0, 0, 0, 0;
     0, v, 0, 0]

/-- Type c) of (17): α₃₄ = α₄₃ = v, α₁₃ = α₃₁ = −iv, all other entries 0. -/
noncomputable def typC (v : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, -Complex.I * v, 0;
     0, 0, 0, 0;
     -Complex.I * v, 0, 0, v;
     0, 0, v, 0]

/-- Type d) of (17): α₂₂ = v, all other entries 0. -/
noncomputable def typD (v : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 0;
     0, v, 0, 0;
     0, 0, 0, 0;
     0, 0, 0, 0]

/-- Type e) of (17): α₂₃ = α₃₂ = v, all other entries 0. -/
noncomputable def typE (v : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 0;
     0, 0, v, 0;
     0, v, 0, 0;
     0, 0, 0, 0]

/-- Type f) of (17): α₃₃ = v, all other entries 0. -/
noncomputable def typF (v : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 0;
     0, 0, 0, 0;
     0, 0, v, 0;
     0, 0, 0, 0]

/-- The superposition of the six types of (17) with the parameters u = (α₁₄, α₂₄, α₃₄, α₂₂, α₂₃, α₃₃). -/
noncomputable def sum17 (u : Fin 6 → ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  typA (u 0) + typB (u 1) + typC (u 2) + typD (u 3) + typE (u 4) + typF (u 5)

/-- The rotation by θ about the x₁-axis, x = Λx′: x₂ = x₂′ cos θ − x₃′ sin θ, x₃ = x₂′ sin θ + x₃′ cos θ. -/
noncomputable def rotX (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1, 0, 0, 0;
     0, (Real.cos θ : ℂ), -(Real.sin θ : ℂ), 0;
     0, (Real.sin θ : ℂ), (Real.cos θ : ℂ), 0;
     0, 0, 0, 1]

/-- The right side of (18), p. 693, 1/4ϰ [(∂γ′₂₂/∂t)² + 2(∂γ′₂₃/∂t)² + (∂γ′₃₃/∂t)²], ∂/∂t along the real time, at
y. -/
noncomputable def rhs18 (Γ : Pt → Matrix (Fin 4) (Fin 4) ℂ) (κ : ℝ) (y : Pt) : ℂ :=
  (pdc (fun z => Γ z 1 1) 3 y ^ 2 + 2 * pdc (fun z => Γ z 1 2) 3 y ^ 2 + pdc (fun z => Γ z 2 2) 3 y ^ 2)
    / (4 * (κ : ℂ))

/-- The array with α₁₂ = 1 and every other entry 0. -/
noncomputable def a12N : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0

end Einstein1916.Naeherung
