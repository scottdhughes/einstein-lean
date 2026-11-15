import EinsteinFormal.Grundlage1916.Defs36

/-!
# Definitions for *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 21

A. Einstein, Annalen der Physik 49 (1916), 769–822; § 21 "Newtons Theorie als erste Näherung", the first section of part
E, pp. 816–818, the displays as printed.

The layer is that of legs 21–36. A point is `Pt` (Lean's index 0, 1, 2, 3 for Einstein's 1, 2, 3, 4); a field of
fundamental tensors is `g : Pt → Matrix (Fin 4) (Fin 4) ℝ`; the constant values (4) are leg 25's `flatMetric`; the
bracket [μν, α] is `Einstein1915.Nov4.br`; Γ^τ_{μν} of (45) is leg 29's `Gam45`, the right side of (46) leg 29's
`rhs46`, the left side of (53) leg 30's `row47`, its right side leg 32's `rhs53`; T^α_σ of (58b) is leg 35's `Tfl`
(the upper index first), with leg 32's `Tlow` and `laue`; r = √(x₁² + x₂² + x₃²) is leg 8's `Einstein1915.Nov18.rr`.

* `gfam h ε` is the field g = (4) + ε h: the family along which a first approximation is a derivative at ε = 0.
* `u4 w ε` is √(1 + ε²(w₁² + w₂² + w₃²)) and `slowU w ε` the vector (εw₁, εw₂, εw₃, u4 w ε): the components dx_μ/ds of
  a point moving with the space components εw in the constant field (4) (g_{μν} dx_μ/ds dx_ν/ds = 1, dx₄/ds > 0).
* `slowField w ε` is the field of such vectors for a field w of space components.
* `vSpeed dx` is the speed √((dx₁/dx₄)² + (dx₂/dx₄)² + (dx₃/dx₄)²); `vPrinted dx` is the row of p. 816 as printed,
  √(dx₁²/dx₄ + dx₂²/dx₄ + dx₃²/dx₄).
* `lap3 f y` is Δf at y, the Δ of p. 818's Δg_44 for any f, ∂²f/∂x₁² + ∂²f/∂x₂² + ∂²f/∂x₃².
* `Tfam h p ρ w ε` is T^α_σ of (58b) along the family: the field `gfam h ε`, the pressure ε²p, the density ερ, the
  velocities `slowField w ε`.
* `Tdust ρ α σ y` is ρ y for α = σ = 4 (Lean's 3) and 0 otherwise.
* `ballPot C ρ₀ R x` is −C · 2πρ₀(R² − r²/3) for r ≤ R and −C · (4π/3)ρ₀R³/r for r > R: −C ∫ϱ dτ/r for a homogeneous
  sphere of density ρ₀ and radius R about the origin, in its classical closed form (the integral itself is not
  formalized).
* `hX`, `hT` are two perturbations used as controls: h_{11} = x₁ (all other components 0), and h_{14} = h_{41} = x₄
  (all other components 0).
-/

namespace Einstein1916.Grundlage

open Matrix Finset
open Einstein1915.Nov4 (Pt pd pd2 br)
open Einstein1915.Nov18 (rr)

/-- The field (4) + ε h: g_{μν} is the value of (4) plus ε h_{μν}, at every point. -/
noncomputable def gfam (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ) : Pt → Matrix (Fin 4) (Fin 4) ℝ :=
  fun z => flatMetric z + ε • h z

/-- √(1 + ε²(w₁² + w₂² + w₃²)): dx₄/ds for the space components ε w in the field (4). -/
noncomputable def u4 (w : Fin 3 → ℝ) (ε : ℝ) : ℝ := Real.sqrt (1 + ε ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2))

/-- (εw₁, εw₂, εw₃, u4 w ε): the components dx_μ/ds of a point with the space components ε w in the field (4). -/
noncomputable def slowU (w : Fin 3 → ℝ) (ε : ℝ) : Pt := ![ε * w 0, ε * w 1, ε * w 2, u4 w ε]

/-- The field of the vectors `slowU (w z) ε`, as the velocity field u^α(z) of (58). -/
noncomputable def slowField (w : Pt → Fin 3 → ℝ) (ε : ℝ) : Fin 4 → Pt → ℝ := fun α z => slowU (w z) ε α

/-- The speed of p. 816 with the squares of the ratios, √((dx₁/dx₄)² + (dx₂/dx₄)² + (dx₃/dx₄)²). -/
noncomputable def vSpeed (dx : Pt) : ℝ :=
  Real.sqrt ((dx 0 / dx 3) ^ 2 + (dx 1 / dx 3) ^ 2 + (dx 2 / dx 3) ^ 2)

/-- The row of p. 816 as printed, "v = √(dx₁²/dx₄ + dx₂²/dx₄ + dx₃²/dx₄)", each denominator dx₄. -/
noncomputable def vPrinted (dx : Pt) : ℝ :=
  Real.sqrt (dx 0 ^ 2 / dx 3 + dx 1 ^ 2 / dx 3 + dx 2 ^ 2 / dx 3)

/-- Δf at y, ∂²f/∂x₁² + ∂²f/∂x₂² + ∂²f/∂x₃²: the Δ of p. 818's Δg_44 for any f. -/
noncomputable def lap3 (f : Pt → ℝ) (y : Pt) : ℝ := pd2 f 0 0 y + pd2 f 1 1 y + pd2 f 2 2 y

/-- T^α_σ of (58b) along the family: the field `gfam h ε`, the pressure ε²p, the density ερ and the velocities
`slowField w ε`. -/
noncomputable def Tfam (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p ρ : Pt → ℝ) (w : Pt → Fin 3 → ℝ) (ε : ℝ) :
    Fin 4 → Fin 4 → Pt → ℝ :=
  fun α σ y => Tfl (gfam h ε) (fun z => ε ^ 2 * p z) (fun z => ε * ρ z) (slowField w ε) α σ y

/-- T^α_σ with the single component T^4_4 = ρ (Lean's index 3), all others 0. -/
noncomputable def Tdust (ρ : Pt → ℝ) : Fin 4 → Fin 4 → Pt → ℝ :=
  fun α σ y => if α = 3 ∧ σ = 3 then ρ y else 0

/-- −C · 2πρ₀(R² − r²/3) for r ≤ R and −C · (4π/3)ρ₀R³/r for r > R, r = `rr x`: −C ∫ϱ dτ/r for a homogeneous sphere
of density ρ₀ and radius R about the origin, in its classical closed form. -/
noncomputable def ballPot (C ρ₀ R : ℝ) (x : Pt) : ℝ :=
  if rr x ≤ R then -C * (2 * Real.pi * ρ₀ * (R ^ 2 - rr x ^ 2 / 3))
  else -C * (4 * Real.pi / 3 * ρ₀ * R ^ 3 / rr x)

/-- The perturbation h_{11} = x₁, all other components 0. -/
noncomputable def hX : Pt → Matrix (Fin 4) (Fin 4) ℝ :=
  fun z => Matrix.of fun a b => if a = 0 ∧ b = 0 then z 0 else 0

/-- The perturbation h_{14} = h_{41} = x₄, all other components 0. -/
noncomputable def hT : Pt → Matrix (Fin 4) (Fin 4) ℝ :=
  fun z => Matrix.of fun a b => if (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) then z 3 else 0

end Einstein1916.Grundlage
