import EinsteinFormal.Energiesatz1918.Defs53

/-!
# Definitions: *Der Energiesatz in der allgemeinen Relativitätstheorie* (1918), § 5's (23), leg 53

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1918, 448–459. § 5, p. 458, (23),
"∂/∂x_α (∂𝔊*/∂g^{μ4}_α g^{μ4}) = −𝔘⁴₄", as printed.

* 𝔊* as a function of the g^{μν} and the g^{μν}_α (leg 3's jet: G for g^{μν}, D c μ ν for g^{μν}_c): `sG`, `chrG`,
  `PG`, `GsG`, with the paper's normalization of leg 52 (1/ϰ on the bracket, the λ-term 2λ/ϰ √−g).
* `dGg κ G D μ ν α`, the derivative ∂𝔊*/∂g^{μν}_α in closed form: (19a) carried through
  𝔤^{μν}_α = √−g(g^{μν}_α − ½ g^{μν} g_ρτ g^{ρτ}_α), √−g[(1/2ϰ)({μβ, β} δ^α_ν + {νβ, β} δ^α_μ) − (1/ϰ){μν, α} −
  (1/2ϰ) g_μν (g^{ρα}{ρβ, β} − g^{ρτ}{ρτ, α})], symmetric in μ, ν (the coefficient of the ordered pairs).
* `gupd g y c μ ν` = ∂g^{μν}/∂x_c at y; `S23 κ g α ν σ y` = Σ_μ ∂𝔊*/∂g^{μσ}_α g^{μν} at the field, the bracket of (23)
  for the pair (ν, σ) (as printed, ν = σ = 4).
* `F1pol`, `F2pol`: the closed forms of S^{14}_4 and S^{24}_4 in the chart (7).
-/

namespace Einstein1918.Energiesatz

open Matrix Finset
open Einstein1915.Nov4 (Pt pd ΓJ)
open Einstein1916.Grundlage (gup)

/-- √−g at the jet, √(−|g_μν|) with (g_μν) = (g^{μν})⁻¹. -/
noncomputable def sG (G : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := Real.sqrt (-(G⁻¹).det)

/-- {μν, α} at the jet (g^{μν}, g^{μν}_c): leg 3's Γ^α_μν = −{μν, α}. -/
noncomputable def chrG (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (μ ν α : Fin 4) : ℝ :=
  -ΓJ G D μ ν α

/-- The bracket of the 1916 footnote at the jet, g^{μν}({μα, β}{νβ, α} − {μν, α}{αβ, β}), summed. -/
noncomputable def PG (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ μ, ∑ ν, ∑ α, ∑ β, G μ ν * (chrG G D μ α β * chrG G D ν β α - chrG G D μ ν α * chrG G D α β β)

/-- 𝔊* as a function of the g^{μν} and the g^{μν}_α: (1/ϰ)√−g P + (2λ/ϰ)√−g. -/
noncomputable def GsG (κ lam : ℝ) (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  1 / κ * (sG G * PG G D) + 2 * lam / κ * sG G

/-- ∂𝔊*/∂g^{μν}_α at the jet: √−g[(1/2ϰ)({μβ, β} δ^α_ν + {νβ, β} δ^α_μ) − (1/ϰ){μν, α} − (1/2ϰ) g_μν (g^{ρα}{ρβ, β} −
g^{ρτ}{ρτ, α})], summed over β, ρ, τ. -/
noncomputable def dGg (κ : ℝ) (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (μ ν α : Fin 4) : ℝ :=
  sG G * (1 / (2 * κ) * ((∑ β, chrG G D μ β β) * dl α ν + (∑ β, chrG G D ν β β) * dl α μ) - 1 / κ * chrG G D μ ν α
    - 1 / (2 * κ) * G⁻¹ μ ν * ((∑ ρ, G ρ α * ∑ β, chrG G D ρ β β) - ∑ ρ, ∑ τ, G ρ τ * chrG G D ρ τ α))

/-- ∂g^{μν}/∂x_c of the field g at y, `gupd g y c μ ν`. -/
noncomputable def gupd (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) : Fin 4 → Fin 4 → Fin 4 → ℝ :=
  fun c μ ν => pd (fun z => gup (g z) μ ν) c y

/-- The bracket of (23), p. 458, for the pair (ν, σ): Σ_μ ∂𝔊*/∂g^{μσ}_α g^{μν} at the field g at y. As printed,
ν = σ = 4: "∂/∂x_α (∂𝔊*/∂g^{μ4}_α g^{μ4}) = −𝔘⁴₄". -/
noncomputable def S23 (κ : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (α ν σ : Fin 4) (y : Pt) : ℝ :=
  ∑ μ, dGg κ (gup (g y)) (gupd g y) μ σ α * gup (g y) μ ν

/-- S^{14}_4 of the chart (7) in closed form: 2R sin ϑ₁ cos ϑ₁ sin ϑ₂/ϰ. -/
noncomputable def F1pol (κ R : ℝ) (x : Pt) : ℝ := 2 * R * Real.sin (x 0) * Real.cos (x 0) * Real.sin (x 1) / κ

/-- S^{24}_4 of the chart (7) in closed form: R cos ϑ₂/ϰ. -/
noncomputable def F2pol (κ R : ℝ) (x : Pt) : ℝ := R * Real.cos (x 1) / κ

end Einstein1918.Energiesatz
