import EinsteinFormal.Nov1915.Defs2

/-!
# Definitions for (17)–(22a) of *Zur allgemeinen Relativitätstheorie* (4 November 1915)

§ 3 treats 𝔏 "als Funktion der g^{μν} und ∂g^{μν}/∂x_σ (= g^{μν}_σ)" (p. 784). At one point these are independent
variables: a matrix `G` for g^{μν} and an array `D` with `D c μ ν` for g^{μν}_c. The lower metric is `G⁻¹`. Its
derivatives come from the g^{μν}_c by the 1914 paper's (35), ∂g_μν/∂x_α = −Σ_στ ∂g^{στ}/∂x_α g_σμ g_τν (SB 1914, p.
1051).

Along a field g (the lower metric, as in `Defs.lean`) the jet at y is g^{μν} = (g y)⁻¹ and
g^{μν}_c = ∂((g y)⁻¹)_{μν}/∂x_c (`gd`). The matter tensor T_μν is covariant here, as in (16)–(18);
leg 2's `mixed` lowered a contravariant T^{μν}, and the two agree when T^{μν} = Σ g^{μα} g^{νβ} T_αβ.
Index λ of the paper is `l` (λ is a Lean keyword).
-/

namespace Einstein1915.Nov4

open Finset

/-- ∂g_mn/∂x_c from g^{μν} (`G`) and g^{μν}_c (`D c`), by the 1914 (35). -/
noncomputable def dlow (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (c m n : Fin 4) : ℝ :=
  -∑ s, ∑ t, D c s t * G⁻¹ s m * G⁻¹ t n

/-- [μν, α] at the jet: `br` of `Defs.lean` with ∂g/∂x from `dlow`. -/
noncomputable def brJ (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (μ ν α : Fin 4) : ℝ :=
  1 / 2 * (dlow G D ν μ α + dlow G D μ ν α - dlow G D α μ ν)

/-- Γ^σ_μν = −Σ_α g^{σα}[μν, α] (the first (15)) at the jet; arguments in the order of `Γ`. -/
noncomputable def ΓJ (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (μ ν σ : Fin 4) : ℝ :=
  -∑ α, G σ α * brJ G D μ ν α

/-- 𝔏 = Σ_στab g^{στ} Γ^α_σβ Γ^β_τα of (17), as a function of g^{μν} and g^{μν}_c. -/
noncomputable def LagJ (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ σ, ∑ τ, ∑ α, ∑ β, G σ τ * ΓJ G D σ β α * ΓJ G D τ α β

variable (g : Pt → Matrix (Fin 4) (Fin 4) ℝ)

/-- g^{μν}_c = ∂g^{μν}/∂x_c at y, where g^{μν} = (g y)⁻¹. -/
noncomputable def gd (c : Fin 4) (y : Pt) (μ ν : Fin 4) : ℝ := pd (fun z => (g z)⁻¹ μ ν) c y

/-- 𝔏 at y: `LagJ` at the jet of the field g at y. -/
noncomputable def Lag (y : Pt) : ℝ := LagJ (g y)⁻¹ (fun c => gd g c y)

/-- The left side of (16a): Σ_α ∂Γ^α_μν/∂x_α + Σ_αβ Γ^α_μβ Γ^β_να. -/
noncomputable def L16a (μ ν : Fin 4) (x : Pt) : ℝ :=
  ∑ α, pd (Γ g μ ν α) α x + ∑ α, ∑ β, Γ g μ β α x * Γ g ν α β x

/-- T^λ_μ = Σ_ν g^{νλ} T_μν for the covariant T_μν, as when (16a) is multiplied by g^{νλ} and summed
over ν (p. 785). -/
noncomputable def Tmix (T : Fin 4 → Fin 4 → Pt → ℝ) (l μ : Fin 4) (x : Pt) : ℝ :=
  ∑ ν, (g x)⁻¹ ν l * T μ ν x

/-- t^λ_σ of (20a), (1/2κ)(𝔏 δ^λ_σ − Σ_μν g^{μν}_σ ∂𝔏/∂g^{μν}_λ), with ∂𝔏/∂g^{μν}_λ = Γ^λ_μν by
(19a) (`Eq19`). -/
noncomputable def t20a (κ : ℝ) (l σ : Fin 4) (x : Pt) : ℝ :=
  1 / (2 * κ) * (Lag g x * (if l = σ then 1 else 0) - ∑ μ, ∑ ν, gd g σ x μ ν * Γ g μ ν l x)

/-- The right side of (20b): ½ δ^λ_σ Σ g^{μν} Γ^α_μβ Γ^β_να − Σ g^{μν} Γ^α_μσ Γ^λ_να. -/
noncomputable def rhs20b (l σ : Fin 4) (x : Pt) : ℝ :=
  1 / 2 * (if l = σ then 1 else 0) * ∑ μ, ∑ ν, ∑ α, ∑ β, (g x)⁻¹ μ ν * Γ g μ β α x * Γ g ν α β x
    - ∑ μ, ∑ ν, ∑ α, (g x)⁻¹ μ ν * Γ g μ σ α x * Γ g ν α l x

/-- The first term of both p. 785 displays: Σ_αν ∂(g^{νλ} Γ^α_μν)/∂x_α. -/
noncomputable def div785 (l μ : Fin 4) (x : Pt) : ℝ :=
  ∑ α, ∑ ν, pd (fun y => (g y)⁻¹ ν l * Γ g μ ν α y) α x

/-- The bracket of (22) and the left side of (22a): Σ_αβ ∂²g^{αβ}/∂x_α∂x_β − Σ g^{στ} Γ^α_σβ Γ^β_τα. -/
noncomputable def lhs22 (x : Pt) : ℝ :=
  ∑ α, ∑ β, pd2 (fun y => (g y)⁻¹ α β) α β x - Lag g x

/-- The left side of (21a), the last term of the left side of (21):
Σ_αβ ∂(g^{αβ} ∂lg√−g/∂x_β)/∂x_α. -/
noncomputable def lhs21a (x : Pt) : ℝ :=
  ∑ α, ∑ β, pd (fun y => (g y)⁻¹ α β * pd (fun z => Real.log (Real.sqrt (-(g z).det))) β y) α x

end Einstein1915.Nov4
