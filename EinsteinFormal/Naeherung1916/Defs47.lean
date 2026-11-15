import EinsteinFormal.Gravitationswellen1918.Defs42
import EinsteinFormal.Naeherung1916.Defs46

/-!
# Definitions for *Näherungsweise Integration der Feldgleichungen der Gravitation* (1916), § 3 and the Nachtrag

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1916, 688–696; § 3 "Energieverlust
körperlicher Systeme durch Emission von Gravitationswellen", pp. 693–696, and the Nachtrag, p. 696, the displays as
printed.

§ 3 and the Nachtrag differentiate in x₄ = it, as § 2 does, on the layer of leg 41: a point is `Pt` with the real time
t as its fourth coordinate, a field is complex-valued, `pdc F c` is ∂F along a real coordinate (c = 3: ∂/∂t), the
paper's ∂/∂x_c is `pdx F c`, γ′ = Σ_α γ′_αα is `trx`, Σ_α ∂²γ_μν/∂x_α² is `box6x`, c_μ = (1, 0, 0, i) is `cw`. The
material system is that of leg 42 (§ 4 of *Über Gravitationswellen*, 1918, where the same computation is redone):
`isoSys`, `divT`, `dx4`, `vint`, `Jm`, `J3`, `ret7` ((9) of 1916 is (7) of 1918), `far7a` ((19) is (7a) of 1918 at
the component 22), `prof`, `wave3`, `ext20`, `dmean`, `brk30`. § 2's arrays are leg 46's: `t11x`, `rows16`,
`typA`–`typF`, `sum17`, `rhs18`. δ_μν is leg 24's `delta`.

* `lhsNx Γ μ ν y` is the left side of the Nachtrag's display, Σ_α ∂²γ_μα/∂x_ν∂x_α + Σ_α ∂²γ_να/∂x_μ∂x_α
  − Σ_α ∂²γ_μν/∂x_α², with x₄ = it.
* `lhs2x Γ μ ν y` is the left side of (2), p. 689, with x₄ = it: `lhsNx` − ∂²/∂x_μ∂x_ν (Σ_α γ_αα) (the counterpart of
  leg 45's `lhs2N` in the complex layer, each mixed second derivative taken in the other order, the same for C² fields).
* `detg α` is det(−δ_μν + α_μν), the determinant g of the first approximation g_μν = −δ_μν + γ_μν with x₄ = it.
* `xiW e F ν z` is ξ_ν = e_ν F(x₁ − t), a coordinate shift travelling along x₁ with constant amplitudes e_ν; `symd ξ y`
  is the array ∂ξ_ν/∂x_μ + ∂ξ_μ/∂x_ν, and `divxi ξ y` is Σ_μ ∂ξ_μ/∂x_μ.
-/

namespace Einstein1916.Naeherung

open Matrix Finset
open Einstein1915.Nov4 (Pt)
open Einstein1916.Grundlage (delta)
open Einstein1918.Gravitationswellen (pdx pdc box6x trx)

/-- The left side of the Nachtrag's display, p. 696, with x₄ = it: Σ_α ∂²γ_μα/∂x_ν∂x_α + Σ_α ∂²γ_να/∂x_μ∂x_α
− Σ_α ∂²γ_μν/∂x_α², at y. -/
noncomputable def lhsNx (Γ : Pt → Matrix (Fin 4) (Fin 4) ℂ) (μ ν : Fin 4) (y : Pt) : ℂ :=
  ∑ α, pdx (fun z => pdx (fun w => Γ w μ α) α z) ν y + ∑ α, pdx (fun z => pdx (fun w => Γ w ν α) α z) μ y
    - box6x Γ μ ν y

/-- The left side of (2), p. 689, with x₄ = it: the left side of the Nachtrag's display − ∂²/∂x_μ∂x_ν (Σ_α γ_αα), at
y. -/
noncomputable def lhs2x (Γ : Pt → Matrix (Fin 4) (Fin 4) ℂ) (μ ν : Fin 4) (y : Pt) : ℂ :=
  lhsNx Γ μ ν y - pdx (fun z => pdx (trx Γ) ν z) μ y

/-- det(−δ_μν + α_μν), the determinant g of g_μν = −δ_μν + α_μν (x₄ = it). -/
noncomputable def detg (α : Matrix (Fin 4) (Fin 4) ℂ) : ℂ := (-1 + α).det

/-- ξ_ν = e_ν F(x₁ − t), a coordinate shift travelling along the x₁-axis, at z. -/
noncomputable def xiW (e : Fin 4 → ℂ) (F : ℝ → ℝ) (ν : Fin 4) (z : Pt) : ℂ := e ν * (F (z 0 - z 3) : ℂ)

/-- The array ∂ξ_ν/∂x_μ + ∂ξ_μ/∂x_ν (x₄ = it), at y. -/
noncomputable def symd (ξ : Fin 4 → Pt → ℂ) (y : Pt) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun μ ν => pdx (ξ ν) μ y + pdx (ξ μ) ν y

/-- Σ_μ ∂ξ_μ/∂x_μ (x₄ = it), at y. -/
noncomputable def divxi (ξ : Fin 4 → Pt → ℂ) (y : Pt) : ℂ := ∑ μ, pdx (ξ μ) μ y

end Einstein1916.Naeherung
