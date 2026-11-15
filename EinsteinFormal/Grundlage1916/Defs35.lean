import EinsteinFormal.Grundlage1916.Defs34

/-!
# Definitions for *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 19

A. Einstein, Annalen der Physik 49 (1916), 769–822; § 19 "Eulersche Gleichungen für reibungslose adiabatische
Flüssigkeiten", pp. 811–812, the displays as printed; § 19 ends on p. 812 with prose only.

The layer is that of legs 21–34. A point is `Pt` (Lean's index 0, 1, 2, 3 for Einstein's 1, 2, 3, 4); a field of
fundamental tensors is `g : Pt → Matrix (Fin 4) (Fin 4) ℝ`; g^{μν} is leg 24's `gup` (`gup g μ ν` = (g⁻¹)_{νμ});
Γ^τ_{μν} is leg 29's `Gam45 g μ ν τ y`; a mixed array T^α_σ is `T α σ y` (the upper index first), with leg 32's `Tlow`,
`Tup`, `laue` and leg 34's `divT`, `rhs57a`.

The fluid: the pressure p and the density ϱ are functions `p ρ : Pt → ℝ`, and dx_α/ds is an array of functions
`u : Fin 4 → Pt → ℝ`, `u α y` = dx_α/ds at y (the four unknowns dx₁/ds, …, dx₄/ds of p. 811 as fields).

* `ulow g u σ y` is g_{σβ} dx_β/ds at y, summed over β.
* `T58 g p ρ u α β y` is T^{αβ} of (58), −g^{αβ} p + ϱ dx_α/ds dx_β/ds, at y.
* `low58 g p ρ u μ ν y` is g_{μα} g_{νβ} T^{αβ} of (58) at y, summed over α and β.
* `T58aFix g p ρ u μ ν y` is −g_{μν} p + g_{μα} dx_α/ds g_{μβ} dx_β/ds ϱ with α, β summed and μ held fixed (not summed),
  an unprinted contrast: under the convention of p. 781 the printed (58a) has no reading as an equation, and holding μ
  fixed is an added instruction (see the header of `Statements35`).
* `Tfl g p ρ u α σ y` is T^α_σ of (58b), −δ^α_σ p + g_{σβ} dx_β/ds dx_α/ds ϱ, at y (the upper index first).
* `norm58 g u y` is g_{αβ} dx_α/ds dx_β/ds of p. 811 at y, summed over α and β.
* `fluidR g p ρ u σ y` is ∂(ϱ dx_α/ds g_{σβ} dx_β/ds)/∂x_α − ∂p/∂x_σ + ϱ Γ^α_{σβ} g_{αγ} dx_γ/ds dx_β/ds at y, summed
  over α, β, γ: the left side minus the right side of (57a) for (58b) where Γ^α_{σα} = 0 and g, p, ϱ and the dx_α/ds are
  differentiable at the point (`EqEuler811`; under Lean's total `pd` it fails without the differentiability of p,
  `euler_needs_diff_p`).
* `fluidC p ρ u y` is ∂(ϱ dx_α/ds)/∂x_α − dx_α/ds ∂p/∂x_α at y, summed over α (unprinted: the energy equation).
* `fluidE g p ρ u σ y` is ϱ (dx_α/ds ∂(g_{σβ} dx_β/ds)/∂x_α + Γ^α_{σβ} g_{αγ} dx_γ/ds dx_β/ds) − ∂p/∂x_σ
  + g_{σβ} dx_β/ds dx_α/ds ∂p/∂x_α at y, summed over α, β, γ (unprinted: the projected equations of motion).
* `uBoost` is the constant array dx/ds = (¾, 0, 0, 5/4), and `uLin` the array dx/ds = (0, 0, 0, 1 + x₄).
* `gF` is the field diag(−e^{2x₄}, −e^{2x₄}, −e^{2x₄}, e^{−6x₄}), `uF` the array dx/ds = (0, 0, 0, e^{3x₄}), and, for a
  constant κ, `pF κ` = −9 e^{6x₄}/κ and `rhoF κ` = −6 e^{6x₄}/κ.

(Lean's x₃ is Einstein's x₄ throughout.)
-/

namespace Einstein1916.Grundlage

open Matrix Finset
open Einstein1915.Nov4 (Pt pd)

/-- g_{σβ} dx_β/ds at y, summed over β. -/
noncomputable def ulow (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 4 → Pt → ℝ) (σ : Fin 4) (y : Pt) : ℝ :=
  ∑ β, g y σ β * u β y

/-- T^{αβ} of (58), p. 811, "T^{αβ} = −g^{αβ} p + ϱ dx_α/ds dx_β/ds", at y. -/
noncomputable def T58 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p ρ : Pt → ℝ) (u : Fin 4 → Pt → ℝ) (α β : Fin 4)
    (y : Pt) : ℝ :=
  -gup (g y) α β * p y + ρ y * u α y * u β y

/-- g_{μα} g_{νβ} T^{αβ} of (58) at y, summed over α and β. -/
noncomputable def low58 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p ρ : Pt → ℝ) (u : Fin 4 → Pt → ℝ) (μ ν : Fin 4)
    (y : Pt) : ℝ :=
  ∑ α, ∑ β, g y μ α * g y ν β * T58 g p ρ u α β y

/-- −g_{μν} p + g_{μα} dx_α/ds g_{μβ} dx_β/ds ϱ at y, with α, β summed and μ held fixed. -/
noncomputable def T58aFix (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p ρ : Pt → ℝ) (u : Fin 4 → Pt → ℝ) (μ ν : Fin 4)
    (y : Pt) : ℝ :=
  -g y μ ν * p y + ulow g u μ y * ulow g u μ y * ρ y

/-- T^α_σ of (58b), p. 811, "T_σ^α = −δ_σ^α p + g_{σβ} dx_β/ds dx_α/ds ϱ", at y (the upper index first). -/
noncomputable def Tfl (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p ρ : Pt → ℝ) (u : Fin 4 → Pt → ℝ) (α σ : Fin 4)
    (y : Pt) : ℝ :=
  -(if α = σ then 1 else 0) * p y + ulow g u σ y * u α y * ρ y

/-- g_{αβ} dx_α/ds dx_β/ds of p. 811 at y, summed over α and β. -/
noncomputable def norm58 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 4 → Pt → ℝ) (y : Pt) : ℝ :=
  ∑ α, ∑ β, g y α β * u α y * u β y

/-- ∂(ϱ dx_α/ds g_{σβ} dx_β/ds)/∂x_α − ∂p/∂x_σ + ϱ Γ^α_{σβ} g_{αγ} dx_γ/ds dx_β/ds at y, summed over α, β, γ. -/
noncomputable def fluidR (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p ρ : Pt → ℝ) (u : Fin 4 → Pt → ℝ) (σ : Fin 4)
    (y : Pt) : ℝ :=
  ∑ α, pd (fun z => ρ z * u α z * ulow g u σ z) α y - pd p σ y
    + ρ y * ∑ α, ∑ β, Gam45 g σ β α y * ulow g u α y * u β y

/-- ∂(ϱ dx_α/ds)/∂x_α − dx_α/ds ∂p/∂x_α at y, summed over α. -/
noncomputable def fluidC (p ρ : Pt → ℝ) (u : Fin 4 → Pt → ℝ) (y : Pt) : ℝ :=
  ∑ α, pd (fun z => ρ z * u α z) α y - ∑ α, u α y * pd p α y

/-- ϱ (dx_α/ds ∂(g_{σβ} dx_β/ds)/∂x_α + Γ^α_{σβ} g_{αγ} dx_γ/ds dx_β/ds) − ∂p/∂x_σ + g_{σβ} dx_β/ds dx_α/ds ∂p/∂x_α
at y, summed over α, β, γ. -/
noncomputable def fluidE (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p ρ : Pt → ℝ) (u : Fin 4 → Pt → ℝ) (σ : Fin 4)
    (y : Pt) : ℝ :=
  ρ y * (∑ α, u α y * pd (ulow g u σ) α y + ∑ α, ∑ β, Gam45 g σ β α y * ulow g u α y * u β y)
    - pd p σ y + ulow g u σ y * ∑ α, u α y * pd p α y

/-- The constant array dx/ds = (¾, 0, 0, 5/4). -/
noncomputable def uBoost : Fin 4 → Pt → ℝ := fun α _ => ![3 / 4, 0, 0, 5 / 4] α

/-- The array dx/ds = (0, 0, 0, 1 + x₄) (Lean's x₃ for Einstein's x₄). -/
noncomputable def uLin : Fin 4 → Pt → ℝ := fun α z => if α = 3 then 1 + z 3 else 0

/-- The field g_{μν} = diag(−e^{2x₄}, −e^{2x₄}, −e^{2x₄}, e^{−6x₄}) (Lean's x₃ for Einstein's x₄), at every point. -/
noncomputable def gF : Pt → Matrix (Fin 4) (Fin 4) ℝ :=
  fun z => Matrix.diagonal ![-Real.exp (2 * z 3), -Real.exp (2 * z 3), -Real.exp (2 * z 3), Real.exp (-6 * z 3)]

/-- The array dx/ds = (0, 0, 0, e^{3x₄}) (Lean's x₃ for Einstein's x₄). -/
noncomputable def uF : Fin 4 → Pt → ℝ := fun α z => if α = 3 then Real.exp (3 * z 3) else 0

/-- p = −9 e^{6x₄}/κ (Lean's x₃ for Einstein's x₄). -/
noncomputable def pF (κ : ℝ) : Pt → ℝ := fun z => -9 * Real.exp (6 * z 3) / κ

/-- ϱ = −6 e^{6x₄}/κ (Lean's x₃ for Einstein's x₄). -/
noncomputable def rhoF (κ : ℝ) : Pt → ℝ := fun z => -6 * Real.exp (6 * z 3) / κ

end Einstein1916.Grundlage
