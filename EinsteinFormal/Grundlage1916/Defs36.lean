import EinsteinFormal.Grundlage1916.Defs35

/-!
# Definitions for *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 20

A. Einstein, Annalen der Physik 49 (1916), 769–822; § 20 "Maxwellsche elektromagnetische Feldgleichungen für das
Vakuum", pp. 812–815, the displays as printed.

The layer is that of legs 21–35. A point is `Pt` (Lean's index 0, 1, 2, 3 for Einstein's 1, 2, 3, 4); a field of
fundamental tensors is `g : Pt → Matrix (Fin 4) (Fin 4) ℝ`; g^{μν} is leg 24's `gup`, √−g leg 27's `sqrtg`; a mixed
array T^α_σ is `T α σ y` (the upper index first), with leg 32's `Tlow`, `Tup` and leg 34's `divT`, `dgT`, `rhs57a`.

The field: the four-potential φ_ν is `φ : Pt → Fin 4 → ℝ`; (59) is leg 27's `rot36 φ` ((36) of φ); a covariant array
F_{ϱσ} is `F : Pt → Matrix (Fin 4) (Fin 4) ℝ`, a contravariant one F^{μν} is `G` of the same type; (60) with ∂x_σ in
its third term is leg 27's `B37 F y ϱ σ τ` (the last member of (37)); F^{μν} of (62) is leg 24's `up2` at each point;
the current J^μ is `J : Pt → Fin 4 → ℝ`. Three-component fields are `Pt → Fin 3 → ℝ`, with x, y, z, t Lean's 0, 1,
2, 3 (x₄ = t, as in (60b), (63a)).

* `P60 F y ϱ σ τ` is the left side of (60) as printed, ∂F_{ϱσ}/∂x_τ + ∂F_{στ}/∂x_ϱ + ∂F_{τϱ}/∂x_ϱ, at y, with ϱ, σ, τ
  held fixed (see the header of `Statements36`).
* `row60a F y k` is the k-th row of (60a) at y.
* `h61 F y`, `e61 F y` are 𝔥 and 𝔢 of (61) at y; `h64 G y`, `e64 G y` are 𝔥′ and 𝔢′ of (64).
* `rot3 A y`, `div3 A y`, `dt3 A y` are rot A, div A and ∂A/∂t at y.
* `up62 g F y` is F^{μν} of (62), g^{μα} g^{νβ} F_{αβ} at y, summed over α and β.
* `div63 G y μ` is the left side of (63), ∂G^{μν}/∂x_ν at y, summed over ν.
* `i65 J y` is 𝔦 = (J¹, J², J³) at y; `kap65 F J y σ` is ϰ_σ of (65), F_{σμ} J^μ at y, summed over μ.
* `ff g F y` is F_{αβ} F^{αβ} at y, summed over α and β.
* `T66 g F ν σ y` is T_σ^ν of (66a), −F_{σα} F^{να} + ¼ δ_σ^ν F_{αβ} F^{αβ}, at y (the upper index first).
* `t66 g F σ y` is the second term of (66) with its sign, −½ g^{τμ} ∂g_{μν}/∂x_σ T_τ^ν at y, summed over τ, μ, ν.
* `X66 g F σ y` is the second term of the unnumbered row of p. 814 that splits the bracket,
  ¼ F_{αβ} F_{μν} ∂(g^{μα} g^{νβ})/∂x_σ at y, summed over α, β, μ, ν.
* `row815 g F σ y` is the unnumbered row of p. 815 with ∂g_{ϱτ}/∂x_σ, −½ F^{μτ} F_{μν} g^{νϱ} ∂g_{ϱτ}/∂x_σ at y,
  summed over μ, τ, ν, ϱ; `row815P g F ϱ y` is the printed row −½ F^{μτ} F_{μν} g^{νϱ} ∂g_{στ}/∂x_σ under the
  summation convention of p. 781, summed over μ, τ, ν, σ, with ϱ free.
* `phiC` is the potential φ = (0, 0, x₁²/2, 0); `F14` the constant field F_{14} = 1 = −F_{41}, all other components 0;
  `F1424` the constant field F_{14} = F_{24} = 1 = −F_{41} = −F_{42}, all other components 0.

(Lean's x₃ is Einstein's x₄ throughout.)
-/

namespace Einstein1916.Grundlage

open Matrix Finset
open Einstein1915.Nov4 (Pt pd)

/-- The left side of (60) as printed, p. 812, "∂F_{ϱσ}/∂x_τ + ∂F_{στ}/∂x_ϱ + ∂F_{τϱ}/∂x_ϱ" (the third denominator
∂x_ϱ), at y, with ϱ, σ, τ held fixed. -/
noncomputable def P60 (F : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (ρ σ τ : Fin 4) : ℝ :=
  pd (fun z => F z ρ σ) τ y + pd (fun z => F z σ τ) ρ y + pd (fun z => F z τ ρ) ρ y

/-- The four rows of (60a), p. 812, at y, as printed: "∂F_{23}/∂x_4 + ∂F_{34}/∂x_2 + ∂F_{42}/∂x_3",
"∂F_{34}/∂x_1 + ∂F_{41}/∂x_3 + ∂F_{13}/∂x_4", "∂F_{41}/∂x_2 + ∂F_{12}/∂x_4 + ∂F_{24}/∂x_1",
"∂F_{12}/∂x_3 + ∂F_{23}/∂x_1 + ∂F_{31}/∂x_2" (Lean's indices one lower). -/
noncomputable def row60a (F : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) : Fin 4 → ℝ :=
  ![pd (fun z => F z 1 2) 3 y + pd (fun z => F z 2 3) 1 y + pd (fun z => F z 3 1) 2 y,
    pd (fun z => F z 2 3) 0 y + pd (fun z => F z 3 0) 2 y + pd (fun z => F z 0 2) 3 y,
    pd (fun z => F z 3 0) 1 y + pd (fun z => F z 0 1) 3 y + pd (fun z => F z 1 3) 0 y,
    pd (fun z => F z 0 1) 2 y + pd (fun z => F z 1 2) 0 y + pd (fun z => F z 2 0) 1 y]

/-- 𝔥 of (61), p. 813, "F_{23} = 𝔥_x, F_{31} = 𝔥_y, F_{12} = 𝔥_z", at y. -/
def h61 (F : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) : Fin 3 → ℝ := ![F y 1 2, F y 2 0, F y 0 1]

/-- 𝔢 of (61), p. 813, "F_{14} = 𝔢_x, F_{24} = 𝔢_y, F_{34} = 𝔢_z", at y. -/
def e61 (F : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) : Fin 3 → ℝ := ![F y 0 3, F y 1 3, F y 2 3]

/-- 𝔥′ of (64), p. 813, "F^{23} = 𝔥′_x, F^{31} = 𝔥′_y, F^{12} = 𝔥′_z", at y, for a contravariant array G. -/
def h64 (G : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) : Fin 3 → ℝ := ![G y 1 2, G y 2 0, G y 0 1]

/-- 𝔢′ of (64), p. 813, "F^{14} = −𝔢′_x, F^{24} = −𝔢′_y, F^{34} = −𝔢′_z", at y, for a contravariant array G. -/
def e64 (G : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) : Fin 3 → ℝ := ![-G y 0 3, -G y 1 3, -G y 2 3]

/-- rot A of three-dimensional vector analysis at y (x, y, z Lean's 0, 1, 2). -/
noncomputable def rot3 (A : Pt → Fin 3 → ℝ) (y : Pt) : Fin 3 → ℝ :=
  ![pd (fun z => A z 2) 1 y - pd (fun z => A z 1) 2 y, pd (fun z => A z 0) 2 y - pd (fun z => A z 2) 0 y,
    pd (fun z => A z 1) 0 y - pd (fun z => A z 0) 1 y]

/-- div A of three-dimensional vector analysis at y. -/
noncomputable def div3 (A : Pt → Fin 3 → ℝ) (y : Pt) : ℝ :=
  pd (fun z => A z 0) 0 y + pd (fun z => A z 1) 1 y + pd (fun z => A z 2) 2 y

/-- ∂A/∂t at y, t = x₄ (Lean's 3). -/
noncomputable def dt3 (A : Pt → Fin 3 → ℝ) (y : Pt) : Fin 3 → ℝ := fun k => pd (fun z => A z k) 3 y

/-- F^{μν} of (62), p. 813, "F^{μν} = g^{μα} g^{νβ} F_{αβ}" (the print has q^{νβ}), at y: leg 24's `up2`. -/
noncomputable def up62 (g F : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  up2 (g y) (F y)

/-- The left side of (63), p. 813, "∂F^{μν}/∂x_ν", at y, summed over ν, for a contravariant array G. -/
noncomputable def div63 (G : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (μ : Fin 4) : ℝ :=
  ∑ ν, pd (fun z => G z μ ν) ν y

/-- 𝔦 of p. 813, "J¹ = 𝔦_x, J² = 𝔦_y, J³ = 𝔦_z", at y. -/
def i65 (J : Pt → Fin 4 → ℝ) (y : Pt) : Fin 3 → ℝ := ![J y 0, J y 1, J y 2]

/-- ϰ_σ of (65), p. 814, "ϰ_σ = F_{σμ} J^μ", at y, summed over μ. -/
def kap65 (F : Pt → Matrix (Fin 4) (Fin 4) ℝ) (J : Pt → Fin 4 → ℝ) (y : Pt) (σ : Fin 4) : ℝ :=
  ∑ μ, F y σ μ * J y μ

/-- F_{αβ} F^{αβ} of (66a), p. 815, at y, summed over α and β. -/
noncomputable def ff (g F : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) : ℝ :=
  ∑ α, ∑ β, F y α β * up62 g F y α β

/-- T_σ^ν of (66a), p. 815, "T_σ^ν = −F_{σα} F^{να} + ¼ δ_σ^ν F_{αβ} F^{αβ}", at y, summed over α (the upper index
first: `T66 g F ν σ y` = T_σ^ν). -/
noncomputable def T66 (g F : Pt → Matrix (Fin 4) (Fin 4) ℝ) : Fin 4 → Fin 4 → Pt → ℝ :=
  fun ν σ y => -∑ α, F y σ α * up62 g F y ν α + 1 / 4 * delta σ ν * ff g F y

/-- The second term of (66), p. 815, with its sign, "− ½ g^{τμ} ∂g_{μν}/∂x_σ T_τ^ν", at y, summed over τ, μ, ν. -/
noncomputable def t66 (g F : Pt → Matrix (Fin 4) (Fin 4) ℝ) (σ : Fin 4) (y : Pt) : ℝ :=
  -(1 / 2) * ∑ τ, ∑ μ, ∑ ν, gup (g y) τ μ * pd (fun z => g z μ ν) σ y * T66 g F ν τ y

/-- The second term of the unnumbered row of p. 814 that follows "Dafür aber läßt sich setzen",
"¼ F_{αβ} F_{μν} ∂(g^{μα} g^{νβ})/∂x_σ", at y, summed over α, β, μ, ν. -/
noncomputable def X66 (g F : Pt → Matrix (Fin 4) (Fin 4) ℝ) (σ : Fin 4) (y : Pt) : ℝ :=
  1 / 4 * ∑ α, ∑ β, ∑ μ, ∑ ν, F y α β * F y μ ν * pd (fun z => gup (g z) μ α * gup (g z) ν β) σ y

/-- The unnumbered row of p. 815 with ∂g_{ϱτ}/∂x_σ, "− ½ F^{μτ} F_{μν} g^{νϱ} ∂g_{ϱτ}/∂x_σ" (the print has ∂g_{στ}),
at y, summed over μ, τ, ν, ϱ. -/
noncomputable def row815 (g F : Pt → Matrix (Fin 4) (Fin 4) ℝ) (σ : Fin 4) (y : Pt) : ℝ :=
  -(1 / 2) * ∑ μ, ∑ τ, ∑ ν, ∑ ρ,
    up62 g F y μ τ * F y μ ν * gup (g y) ν ρ * pd (fun z => g z ρ τ) σ y

/-- The unnumbered row of p. 815 as printed, "− ½ F^{μτ} F_{μν} g^{νϱ} ∂g_{στ}/∂x_σ", under the summation convention of
p. 781: at y, summed over μ, τ, ν and σ, with ϱ free. -/
noncomputable def row815P (g F : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ρ : Fin 4) (y : Pt) : ℝ :=
  -(1 / 2) * ∑ μ, ∑ τ, ∑ ν, ∑ σ,
    up62 g F y μ τ * F y μ ν * gup (g y) ν ρ * pd (fun z => g z σ τ) σ y

/-- The potential φ_ν = (0, 0, x₁²/2, 0) (Lean's index 2 for Einstein's 3, z 0 for x₁). -/
noncomputable def phiC : Pt → Fin 4 → ℝ := fun z ν => if ν = 2 then z 0 ^ 2 / 2 else 0

/-- The constant field F_{14} = 1 = −F_{41}, all other components 0 (Lean's indices 0 and 3). -/
def F14 : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun _ => !![0, 0, 0, 1; 0, 0, 0, 0; 0, 0, 0, 0; -1, 0, 0, 0]

/-- The constant field F_{14} = F_{24} = 1 = −F_{41} = −F_{42}, all other components 0. -/
def F1424 : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun _ => !![0, 0, 0, 1; 0, 0, 0, 1; 0, 0, 0, 0; -1, -1, 0, 0]

end Einstein1916.Grundlage
