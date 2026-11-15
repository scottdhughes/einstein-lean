import EinsteinFormal.Grundlage1916.Defs38

/-!
# Definitions for *Über Gravitationswellen* (1918), introduction and § 1

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1918, 154–167; the introduction and
§ 1 "Lösung der Näherungsgleichungen des Gravitationsfeldes durch retardierte Potentiale", pp. 154–156, the displays as
printed.

The layer is that of the 1915 and 1916 legs. A point is `Pt` (Lean's index 0, 1, 2, 3 for Einstein's 1, 2, 3, 4),
x₄ a real coordinate (the Readings of `Statements39.lean`); a field of g_μν is `g : Pt → Matrix (Fin 4) (Fin 4) ℝ`,
g^{μν} the inverse matrix; ∂f/∂x_c is `pd f c`, ∂²f/∂x_a∂x_b is `pd2 f a b` (∂/∂x_b of ∂f/∂x_a); {μν, σ} is
`Einstein1915.Nov4.chr`, R_μν and S_μν of (13a) and (13b) of 4 November are its `R13a` and `S13b`, G_μν of (12) its
`ricci`; the transformation law of the g_μν under x = φ(x′) is `Einstein1915.Nov11.gpull`; δ_μν is leg 24's
`delta`; Δ is leg 37's `lap3`, the closed form of −C ∫ϱ dτ/r for a homogeneous sphere leg 37's `ballPot`.

* `gamFam γ ε` is (1) along a family: g_μν = −δ_μν + ε γ_μν.
* `linMap Λ` is the linear substitution x = Λx′; `shiftMap ξ ε` the substitution x = x′ + ε ξ(x′).
* `lhs2 g μ ν x` is the left side of (2) as printed; `scalarT g T x` is T = Σ_αβ g^{αβ} T_αβ; `rhs2 g κ T μ ν x` is the
  right side of (2), −κ(T_μν − ½ g_μν T).
* `lhs2a γ μ ν y` and `rhs2a κ T μ ν y` are the two sides of (2a); `scalL γ y` and `scalR κ T y` those of the scalar
  row of p. 155.
* `prime3 γ` is γ′ of (3); `lhs4 γ' μ ν y` is the left side of (4); `div5 γ' μ y` the left side of (5); `box6 γ' μ ν y`
  the left side of (6).
* `gshift γ ξ` is γ_ab − ∂ξ_a/∂x_b − ∂ξ_b/∂x_a, the first-order part of (1) after x = x′ + ε ξ(x′).
* `xiX` is ξ = (x₁²/4, 0, 0, 0), `hCtl` the field h_11 = x₁, h_23 = h_32 = x₁², and `hSq` the field with the single
  component h_11 = x₁²: controls.
-/

namespace Einstein1918.Gravitationswellen

open Matrix Finset
open Einstein1915.Nov4 (Pt pd pd2 chr)
open Einstein1916.Grundlage (delta)

/-- (1) along a family, "g_μν = −δ_μν + γ_μν" with ε γ_μν for γ_μν: the field −1 + ε γ. -/
noncomputable def gamFam (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ) : Pt → Matrix (Fin 4) (Fin 4) ℝ :=
  fun z => -1 + ε • γ z

/-- The linear substitution x = Λx′. -/
def linMap (Λ : Matrix (Fin 4) (Fin 4) ℝ) : Pt → Pt := fun z => Λ *ᵥ z

/-- The substitution x = x′ + ε ξ(x′). -/
def shiftMap (ξ : Pt → Pt) (ε : ℝ) : Pt → Pt := fun z => z + ε • ξ z

/-- The left side of (2) as printed, p. 154: −Σ_α ∂{μν, α}/∂x_α + Σ_α ∂{μα, α}/∂x_ν + Σ_αβ {μα, β}{νβ, α}
− Σ_αβ {μν, α}{αβ, β}. -/
noncomputable def lhs2 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) (x : Pt) : ℝ :=
  -(∑ α, pd (chr g μ ν α) α x) + ∑ α, pd (chr g μ α α) ν x
    + ∑ α, ∑ β, chr g μ α β x * chr g ν β α x - ∑ α, ∑ β, chr g μ ν α x * chr g α β β x

/-- p. 155, "T der zugehörige Skalar Σ_αβ g^{αβ} T_αβ". -/
noncomputable def scalarT (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (x : Pt) : ℝ :=
  ∑ α, ∑ β, (g x)⁻¹ α β * T α β x

/-- The right side of (2), −κ(T_μν − ½ g_μν T). -/
noncomputable def rhs2 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (μ ν : Fin 4)
    (x : Pt) : ℝ :=
  -κ * (T μ ν x - 1 / 2 * g x μ ν * scalarT g T x)

/-- The left side of (2a), p. 155: Σ_α (∂²γ_μν/∂x_α² + ∂²γ_αα/∂x_μ∂x_ν − ∂²γ_μα/∂x_ν∂x_α − ∂²γ_να/∂x_μ∂x_α). -/
noncomputable def lhs2a (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) (y : Pt) : ℝ :=
  ∑ α, (pd2 (fun z => γ z μ ν) α α y + pd2 (fun z => γ z α α) μ ν y
    - pd2 (fun z => γ z μ α) ν α y - pd2 (fun z => γ z ν α) μ α y)

/-- The right side of (2a), 2κ(T_μν − ½ δ_μν Σ_α T_αα). -/
noncomputable def rhs2a (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (μ ν : Fin 4) (y : Pt) : ℝ :=
  2 * κ * (T μ ν y - 1 / 2 * delta μ ν * ∑ α, T α α y)

/-- The left side of the scalar row of p. 155, Σ_αβ (−∂²γ_αα/∂x_β² + ∂²γ_αβ/∂x_α∂x_β). -/
noncomputable def scalL (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) : ℝ :=
  ∑ α, ∑ β, (-pd2 (fun z => γ z α α) β β y + pd2 (fun z => γ z α β) α β y)

/-- The right side of the scalar row of p. 155, κ Σ_α T_αα. -/
noncomputable def scalR (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (y : Pt) : ℝ := κ * ∑ α, T α α y

/-- (3), p. 155, γ′_μν = γ_μν − ½ δ_μν Σ_α γ_αα. -/
noncomputable def prime3 (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) : Pt → Matrix (Fin 4) (Fin 4) ℝ :=
  fun z => Matrix.of fun μ ν => γ z μ ν - 1 / 2 * delta μ ν * ∑ α, γ z α α

/-- The left side of (4), p. 155: Σ_α ∂²γ′_μν/∂x_α² − Σ_α ∂²γ′_μα/∂x_ν∂x_α − Σ_α ∂²γ′_να/∂x_μ∂x_α
+ δ_μν Σ_αβ ∂²γ′_αβ/∂x_α∂x_β. -/
noncomputable def lhs4 (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) (y : Pt) : ℝ :=
  ∑ α, pd2 (fun z => γ' z μ ν) α α y - ∑ α, pd2 (fun z => γ' z μ α) ν α y - ∑ α, pd2 (fun z => γ' z ν α) μ α y
    + delta μ ν * ∑ α, ∑ β, pd2 (fun z => γ' z α β) α β y

/-- The left side of (5), p. 155, Σ_α ∂γ′_μα/∂x_α. -/
noncomputable def div5 (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ : Fin 4) (y : Pt) : ℝ :=
  ∑ α, pd (fun z => γ' z μ α) α y

/-- The left side of (6), p. 156, Σ_α ∂²γ′_μν/∂x_α². -/
noncomputable def box6 (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) (y : Pt) : ℝ :=
  ∑ α, pd2 (fun z => γ' z μ ν) α α y

/-- γ_ab − ∂ξ_a/∂x_b − ∂ξ_b/∂x_a: the first-order part of (1) after the substitution x = x′ + ε ξ(x′). -/
noncomputable def gshift (γ : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ξ : Pt → Pt) : Pt → Matrix (Fin 4) (Fin 4) ℝ :=
  fun z => Matrix.of fun a b => γ z a b - pd (fun w => ξ w a) b z - pd (fun w => ξ w b) a z

/-- ξ = (x₁²/4, 0, 0, 0), a control. -/
noncomputable def xiX : Pt → Pt := fun z => ![z 0 ^ 2 / 4, 0, 0, 0]

/-- The field h_11 = x₁, h_23 = h_32 = x₁² (all other components 0), a control. -/
noncomputable def hCtl : Pt → Matrix (Fin 4) (Fin 4) ℝ :=
  fun z => Matrix.of fun a b =>
    if a = 0 ∧ b = 0 then z 0 else if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then z 0 ^ 2 else 0

/-- The field with the single component h_11 = x₁² (all other components 0), a control. -/
noncomputable def hSq : Pt → Matrix (Fin 4) (Fin 4) ℝ :=
  fun z => Matrix.of fun a b => if a = 0 ∧ b = 0 then z 0 ^ 2 else 0

end Einstein1918.Gravitationswellen
