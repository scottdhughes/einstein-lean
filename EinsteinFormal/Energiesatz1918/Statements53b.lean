import EinsteinFormal.Energiesatz1918.Defs53b

/-!
# Statements: *Der Energiesatz in der allgemeinen Relativitätstheorie* (1918), § 5's (23), leg 53

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1918, 448–459 (session of 16 May
1918). § 5 "Die schwere Masse eines abgeschlossenen Systems", p. 458: "Im ganzen Raume gilt exakt die Feldgleichung
∂/∂x_α (∂𝔊*/∂g^{μ4}_α g^{μ4}) = −𝔘⁴₄" (23), as printed.

* The derivative ∂𝔊*/∂g^{μν}_α at every jet with g^{μν} symmetric and g < 0, along every symmetric variation of the
  g^{μν}_α, with a coefficient symmetric in μ, ν; and at a field, 𝔊* and that coefficient in the field's Christoffel
  symbols (`EqJet23`). The general jet fixes the convention, independently of any chart: the coefficient of the ordered
  pairs (μ, ν), symmetric in μ, ν.
* (23), all sixteen components Σ_α ∂S^{αν}_σ/∂x_α = −𝔘^ν_σ, ν = σ = 4 as printed, in the chart (7) on the open region
  of (8) and in the chart of the Nachtrag everywhere, for the world of § 4 (the row of p. 457) (`Eq23`).
* Where J₄ of the chart (7) sits (not printed): S^{α4}_4 = (F₁, F₂, 0, 0) on the open region, 𝔘⁴₄ = −(∂F₁/∂ϑ₁ + ∂F₂/∂ϑ₂)
  there, F₁ = 0 on ϑ₁ = 0, π, and J₄ = −∫∫ [F₂]_{ϑ₂=0}^{ϑ₂=π} dϑ₁dϑ₃ = ρ₀V: the whole energy is the flux through the
  faces ϑ₂ = 0, π, where the ϑ₃-circles collapse (`EqFlux23`).

(23) is stated for the world of § 4, which has the λ-term (counted in 𝔘 as in (16)); § 5 itself neglects λ. Not in this
leg: (23) for every solution of the field equations (leg 51's `Eq1918`, for C³ fields with (7) of the 1916 Hamilton
paper); (22), (24), (25) and the surface integral "mit Rücksicht auf (22) den Wert −M" (legs 54 and 55).
-/

namespace Einstein1918.Energiesatz

open Matrix Finset
open Einstein1915.Nov4 (Pt pd)
open Einstein1916.Grundlage (gup sqrtg chr23)

/-- ∂𝔊*/∂g^{μν}_α, the derivative in the bracket of (23), p. 458: (A) for ϰ ≠ 0, at every jet with g^{μν} symmetric,
|g^{μν}| < 0 and the g^{μν}_α symmetric in μ, ν, the derivative of 𝔊* along every variation of the g^{μν}_α symmetric in
μ, ν is Σ dGg E, and dGg is symmetric in μ, ν; (B) at a field (C¹ entries, symmetric, g < 0 on an open set), the jet
function is 𝔊* and dGg is √−g[(1/2ϰ)({μβ, β} δ^α_ν + {νβ, β} δ^α_μ) − (1/ϰ){μν, α} − (1/2ϰ) g_μν (g^{ρα}{ρβ, β} −
g^{ρτ}{ρτ, α})] of the field. -/
def EqJet23 : Prop :=
  (∀ (κ lam : ℝ) (G : Matrix (Fin 4) (Fin 4) ℝ) (D E : Fin 4 → Fin 4 → Fin 4 → ℝ), κ ≠ 0 → G.det < 0 →
    (∀ μ ν, G μ ν = G ν μ) → (∀ α μ ν, D α μ ν = D α ν μ) → (∀ α μ ν, E α μ ν = E α ν μ) →
    HasDerivAt (fun ε : ℝ => GsG κ lam G (fun α μ ν => D α μ ν + ε * E α μ ν))
      (∑ α, ∑ μ, ∑ ν, dGg κ G D μ ν α * E α μ ν) 0 ∧
    ∀ μ ν α, dGg κ G D μ ν α = dGg κ G D ν μ α) ∧
  (∀ (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt), IsOpen U → y ∈ U →
    (∀ μ ν, ContDiffOn ℝ 1 (fun z => g z μ ν) U) → (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) →
    (∀ z ∈ U, (g z).det < 0) →
    GsG κ lam (gup (g y)) (gupd g y) = Gstar κ lam g y ∧
    ∀ μ ν α, dGg κ (gup (g y)) (gupd g y) μ ν α
      = sqrtg g y * (1 / (2 * κ) * ((∑ β, chr23 g μ β β y) * dl α ν + (∑ β, chr23 g ν β β y) * dl α μ)
        - 1 / κ * chr23 g μ ν α y
        - 1 / (2 * κ) * g y μ ν * ((∑ ρ, gup (g y) ρ α * ∑ β, chr23 g ρ β β y)
          - ∑ ρ, ∑ τ, gup (g y) ρ τ * chr23 g ρ τ α y)))

/-- (23), p. 458, "Im ganzen Raume gilt exakt die Feldgleichung ∂/∂x_α (∂𝔊*/∂g^{μ4}_α g^{μ4}) = −𝔘⁴₄", for the world
of § 4 (the row of p. 457, λ/ϰ = ρ₀/2 = 1/(R²ϰ)), all sixteen components Σ_α ∂/∂x_α (∂𝔊*/∂g^{μσ}_α g^{μν}) = −𝔘^ν_σ
(ν = σ = 4 the printed one): in the chart (7) at every point of the open region of (8), and in the chart of the Nachtrag
at every point. -/
def Eq23 : Prop :=
  ∀ (κ lam ρ₀ R : ℝ), 0 < R → 0 < κ → lam / κ = ρ₀ / 2 → ρ₀ / 2 = 1 / (R ^ 2 * κ) →
    (∀ x : Pt, 0 < x 0 → x 0 < Real.pi → 0 < x 1 → x 1 < Real.pi → ∀ ν σ : Fin 4,
      ∑ α, pd (fun z => S23 κ (gPol R) α ν σ z) α x = -U16 κ lam ρ₀ (gPol R) uRest ν σ x) ∧
    (∀ (x : Pt) (ν σ : Fin 4),
      ∑ α, pd (fun z => S23 κ (gNach R) α ν σ z) α x = -U16 κ lam ρ₀ (gNach R) uRest ν σ x)

/-- Where J₄ of the chart (7) sits (not printed): on the open region of (8), S^{α4}_4 = (F₁, F₂, 0, 0) with F₁ =
2R sin ϑ₁ cos ϑ₁ sin ϑ₂/ϰ and F₂ = R cos ϑ₂/ϰ, and 𝔘⁴₄ = −(∂F₁/∂ϑ₁ + ∂F₂/∂ϑ₂); F₁, F₂ are continuous, F₁ vanishes on
ϑ₁ = 0, π; and J₄ = −∫₀^π∫₀^{2π} [F₂]_{ϑ₂=0}^{ϑ₂=π} dϑ₃ dϑ₁ = ρ₀V, the flux through the faces ϑ₂ = 0, π. -/
def EqFlux23 : Prop :=
  ∀ (κ lam ρ₀ R : ℝ), 0 < R → 0 < κ → lam / κ = ρ₀ / 2 → ρ₀ / 2 = 1 / (R ^ 2 * κ) →
    (∀ x : Pt, 0 < x 0 → x 0 < Real.pi → 0 < x 1 → x 1 < Real.pi →
      S23 κ (gPol R) 0 3 3 x = F1pol κ R x ∧ S23 κ (gPol R) 1 3 3 x = F2pol κ R x ∧
      S23 κ (gPol R) 2 3 3 x = 0 ∧ S23 κ (gPol R) 3 3 3 x = 0 ∧
      U16 κ lam ρ₀ (gPol R) uRest 3 3 x = -(pd (F1pol κ R) 0 x + pd (F2pol κ R) 1 x)) ∧
    Continuous (F1pol κ R) ∧ Continuous (F2pol κ R) ∧
    (∀ x : Pt, (x 0 = 0 ∨ x 0 = Real.pi) → F1pol κ R x = 0) ∧
    ∀ t : ℝ,
      J4pol κ lam ρ₀ R t = -(∫ a in (0 : ℝ)..Real.pi, ∫ c in (0 : ℝ)..(2 * Real.pi),
        (F2pol κ R ![a, Real.pi, c, t] - F2pol κ R ![a, 0, c, t])) ∧
      J4pol κ lam ρ₀ R t = ρ₀ * (2 * Real.pi ^ 2 * R ^ 3)

end Einstein1918.Energiesatz
