import EinsteinFormal.Nov1915.Defs6

/-!
# Definitions for § 4 of *Zur allgemeinen Relativitätstheorie* (4 November 1915), p. 786

A. Einstein, Sitzungsberichte der Preußischen Akademie der Wissenschaften 1915, 778–786; displays as printed (p. 786).

§ 4 works "in erster Näherung". To state that exactly, the metric is taken at one point as a jet of independent
arrays, in which every expression of the paper is a polynomial:
* `H a b` for g^{ab} (a symmetric matrix, the inverse of g_μν at the point);
* `D c μ ν` for ∂g_μν/∂x_c (derivatives of the covariant g_μν, unlike leg 3's g^{μν}_c of `LagJ`);
* `E a b μ ν` for ∂²g_μν/∂x_a∂x_b, ∂ along x_a first, as in `pd2 (fun y => g y μ ν) a b`.
∂g^{αβ}/∂x_c is then −Σ g^{αρ} ∂g_ρσ/∂x_c g^{σβ} (`jdH`), so no inverse matrix occurs. `EqJet` (Statements7) proves
that each jet expression is the field expression it stands for, at every point of a C² metric.

The coordinates are those of `Pt = Fin 4 → ℝ`, index 0..3 for x_1..x_4. On p. 786 x_4 is the imaginary time in (16b)
and the real time t in the two substitutions; see `Statements7.lean`.
-/

namespace Einstein1915.Nov4

section Jet

variable (H : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ)
  (E : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)

/-- [μν, α] = ½(∂g_μα/∂x_ν + ∂g_να/∂x_μ − ∂g_μν/∂x_α) (`br`) at the jet. -/
noncomputable def jbr (μ ν α : Fin 4) : ℝ := 1 / 2 * (D ν μ α + D μ ν α - D α μ ν)

/-- ∂[μν, α]/∂x_c (`pd (br g μ ν α) c`) at the jet. -/
noncomputable def jdbr (μ ν α c : Fin 4) : ℝ := 1 / 2 * (E ν c μ α + E μ c ν α - E α c μ ν)

/-- Γ^σ_μν = −Σ_α g^{σα}[μν, α] (`Γ`, the first (15)) at the jet; arguments in the order of `Γ`. -/
noncomputable def jΓ (μ ν σ : Fin 4) : ℝ := -∑ α, H σ α * jbr D μ ν α

/-- ∂g^{αβ}/∂x_c = −Σ_ρσ g^{αρ} (∂g_ρσ/∂x_c) g^{σβ} at the jet. -/
noncomputable def jdH (c α β : Fin 4) : ℝ := -∑ ρ, ∑ σ, H α ρ * D c ρ σ * H σ β

/-- ∂²g^{αβ}/∂x_c∂x_d, ∂ along x_c first (`pd2 (fun y => (g y)⁻¹ α β) c d`), at the jet: the derivative of `jdH`
along x_d, by the product rule. -/
noncomputable def jddH (c d α β : Fin 4) : ℝ :=
  -∑ ρ, ∑ σ, (jdH H D d α ρ * D c ρ σ * H σ β + H α ρ * E c d ρ σ * H σ β
    + H α ρ * D c ρ σ * jdH H D d σ β)

/-- The left side of (16a), Σ_α ∂Γ^α_μν/∂x_α + Σ_αβ Γ^α_μβ Γ^β_να (`L16a`), at the jet, with
∂Γ^α_μν/∂x_α = −Σ_β (∂g^{αβ}/∂x_α [μν, β] + g^{αβ} ∂[μν, β]/∂x_α). -/
noncomputable def jL16a (μ ν : Fin 4) : ℝ :=
  -∑ α, ∑ β, (jdH H D α α β * jbr D μ ν β + H α β * jdbr E μ ν β α)
    + ∑ α, ∑ β, jΓ H D μ β α * jΓ H D ν α β

/-- The left side of (22a), Σ_αβ ∂²g^{αβ}/∂x_α∂x_β − Σ_στab g^{στ} Γ^α_σβ Γ^β_τα (`lhs22`), at the jet. -/
noncomputable def jlhs22 : ℝ :=
  ∑ α, ∑ β, jddH H D E α β α β - ∑ σ, ∑ τ, ∑ α, ∑ β, H σ τ * jΓ H D σ β α * jΓ H D τ α β

end Jet

variable (g : Pt → Matrix (Fin 4) (Fin 4) ℝ)

/-- The array `D` of the jet of the field g at x: ∂g_μν/∂x_c. -/
noncomputable def jD (x : Pt) (c μ ν : Fin 4) : ℝ := pd (fun y => g y μ ν) c x

/-- The array `E` of the jet of the field g at x: ∂²g_μν/∂x_a∂x_b, ∂ along x_a first. -/
noncomputable def jE (x : Pt) (a b μ ν : Fin 4) : ℝ := pd2 (fun y => g y μ ν) a b x

/-- The first substitution of p. 786, (x, y, z, t) ↦ (x′, y′, z′, t′): x′ = x cos τ + y sin τ,
y′ = −x sin τ + y cos τ, z′ = z, t′ = t, with τ a function of t. Coordinates `p 0`, …, `p 3` are x, y, z, t. -/
noncomputable def rot786 (τ : ℝ → ℝ) (p : Pt) : Pt :=
  ![p 0 * Real.cos (τ (p 3)) + p 1 * Real.sin (τ (p 3)),
    -(p 0 * Real.sin (τ (p 3))) + p 1 * Real.cos (τ (p 3)), p 2, p 3]

/-- The second substitution of p. 786: x′ = x − τ₁, y′ = y − τ₂, z′ = z − τ₃, t′ = t, with τ₁, τ₂, τ₃ functions
of t. -/
noncomputable def shift786 (τ₁ τ₂ τ₃ : ℝ → ℝ) (p : Pt) : Pt :=
  ![p 0 - τ₁ (p 3), p 1 - τ₂ (p 3), p 2 - τ₃ (p 3), p 3]

end Einstein1915.Nov4
