import EinsteinFormal.Nov1915.Defs7

/-!
# Statements: § 4 of *Zur allgemeinen Relativitätstheorie* (4 November 1915), p. 786

Same layout as `EinsteinFormal.Nov1915.Statements6`: each statement is a `Prop`, proved in
`EinsteinFormal.Nov1915.Proofs7`. Page: p. 786.

**"In erster Näherung."** A first approximation at a point is read as a derivative: the metric's jet there
(g^{αβ}, ∂g_μν, ∂²g_μν) moves along the ray (η + s H₁, s D₁, s E₁) from the jet (η, 0, 0) of a constant metric with
g^{αβ} = η, and the first-order part of an expression is its derivative at s = 0 (`HasDerivAt … 0`). The
directions H₁, D₁, E₁ are arbitrary; where a statement's value does not involve H₁ or D₁, the first-order part does not
depend on them. `EqJet` ties the jet expressions to the field expressions.

**Two numbers used twice.** The (22) of p. 786 is a coordinate condition, Σ_β ∂g^{αβ}/∂x_β = 0, not the (22) of
p. 785 (`Eq22`). The (16b) of p. 786 is the first approximation of (16a), not the (16b) of the 11 November
addendum (G_μν = −κ T_μν).

**The imaginary time.** (16b) is printed with x_4 = it, where the constant metric is g_μν = −δ_μν. `Pt` is real; the
statement is proved for any constant symmetric invertible g^{αβ} = η, real time included, and for η = −1 it gives the
printed form. The substitutions use the real time t as x_4.

Not formalized here: that four equations are needed to fix the coordinates ("4 Gleichungen nötig"); that (16b) "das
NEWTONsche Gesetz als Näherung enthält" (it needs the equation of motion and the energy tensor of matter, neither on
this page); and "erlaubte Transformationen" beyond determinant 1.
-/

namespace Einstein1915.Nov4

/-- The jet expressions of `Defs7.lean` are the field expressions: where g is C², symmetric and invertible on the open
U, at each x ∈ U, with H = g^{αβ}(x), D = ∂g_μν(x), E = ∂²g_μν(x): ∂g^{αβ}/∂x_c, ∂²g^{αβ}/∂x_c∂x_d, Γ^σ_μν, the
left side of (16a) and the left side of (22a). -/
def EqJet : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det ≠ 0) →
    ∀ x ∈ U,
      (∀ c α β, pd (fun y => (g y)⁻¹ α β) c x = jdH (g x)⁻¹ (jD g x) c α β)
      ∧ (∀ c d α β, pd2 (fun y => (g y)⁻¹ α β) c d x = jddH (g x)⁻¹ (jD g x) (jE g x) c d α β)
      ∧ (∀ μ ν σ, Γ g μ ν σ x = jΓ (g x)⁻¹ (jD g x) μ ν σ)
      ∧ (∀ μ ν, L16a g μ ν x = jL16a (g x)⁻¹ (jD g x) (jE g x) μ ν)
      ∧ lhs22 g x = jlhs22 (g x)⁻¹ (jD g x) (jE g x)

/-- p. 786, "Die Gleichungen (22a) geben in erster Näherung Σ_αβ ∂²g^{αβ}/∂x_α∂x_β = 0": along the ray from (η, 0, 0),
the term Σ g^{στ} Γ^α_σβ Γ^β_τα of (22a) has first-order part 0, and the left side of (22a) and Σ_αβ ∂²g^{αβ}/∂x_α∂x_β
have the same first-order part, −Σ_αβρσ η^{αρ} E₁_{αβρσ} η^{σβ}. -/
def Eq22a_first : Prop :=
  ∀ (η H₁ : Matrix (Fin 4) (Fin 4) ℝ) (D₁ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (E₁ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
    HasDerivAt (fun s : ℝ => ∑ σ, ∑ τ, ∑ α, ∑ β, (η + s • H₁) σ τ
        * jΓ (η + s • H₁) (s • D₁) σ β α * jΓ (η + s • H₁) (s • D₁) τ α β) 0 0
    ∧ HasDerivAt (fun s : ℝ => jlhs22 (η + s • H₁) (s • D₁) (s • E₁))
        (-∑ α, ∑ β, ∑ ρ, ∑ σ, η α ρ * E₁ α β ρ σ * η σ β) 0
    ∧ HasDerivAt (fun s : ℝ => ∑ α, ∑ β, jddH (η + s • H₁) (s • D₁) (s • E₁) α β α β)
        (-∑ α, ∑ β, ∑ ρ, ∑ σ, η α ρ * E₁ α β ρ σ * η σ β) 0

/-- p. 786, (22): "Wir dürfen deshalb für die erste Näherung willkürlich festsetzen Σ_β ∂g^{αβ}/∂x_β = 0". The
condition implies the first display exactly: where (22) holds on U for every α, Σ_αβ ∂²g^{αβ}/∂x_α∂x_β = 0 on U. -/
def Eq22_786 : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det ≠ 0) →
    (∀ y ∈ U, ∀ α, ∑ β, pd (fun z => (g z)⁻¹ α β) β y = 0) →
    ∀ x ∈ U, ∑ α, ∑ β, pd2 (fun y => (g y)⁻¹ α β) α β x = 0

/-- p. 786, (16b): "Dann nehmen die Feldgleichungen (16a) in erster Näherung die Form an ½ Σ_α ∂²g_μν/∂x_α² = κ T_μν".
Along the ray from (η, 0, 0), η symmetric and invertible, E₁ symmetric in its two derivatives:
* the first-order part of ∂/∂x_c of (22), Σ_β ∂²g^{αβ}/∂x_β∂x_c, is −Σ_βρσ η^{αρ} E₁_{βcρσ} η^{σβ};
* where that vanishes for every c and α (the condition (22) holds near the point, to first order), the first-order part
  of the left side of (16a) is ½ Σ_αβ η^{αβ} E₁_{αβμν}, for every H₁ and D₁;
* for η = −1 (the imaginary time: g_μν = −δ_μν), (16a) to first order, ½ Σ_αβ η^{αβ} E₁_{αβμν} = −κ T_μν, is
  ½ Σ_α E₁_{ααμν} = κ T_μν, the printed (16b). -/
def Eq16b_786 : Prop :=
  ∀ (η H₁ : Matrix (Fin 4) (Fin 4) ℝ) (D₁ : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (E₁ : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ),
    (∀ a b, η a b = η b a) → η.det ≠ 0 → (∀ a b μ ν, E₁ a b μ ν = E₁ b a μ ν) →
    (∀ c α, HasDerivAt (fun s : ℝ => ∑ β, jddH (η + s • H₁) (s • D₁) (s • E₁) β c α β)
        (-∑ β, ∑ ρ, ∑ σ, η α ρ * E₁ β c ρ σ * η σ β) 0)
    ∧ ((∀ c α, ∑ β, ∑ ρ, ∑ σ, η α ρ * E₁ β c ρ σ * η σ β = 0) →
        ∀ μ ν, HasDerivAt (fun s : ℝ => jL16a (η + s • H₁) (s • D₁) (s • E₁) μ ν)
          (1 / 2 * ∑ α, ∑ β, η α β * E₁ α β μ ν) 0)
    ∧ (η = -1 → ∀ (μ ν : Fin 4) (κ T : ℝ),
        (1 / 2 * ∑ α, ∑ β, η α β * E₁ α β μ ν = -κ * T ↔ 1 / 2 * ∑ α, E₁ α α μ ν = κ * T))

/-- p. 786: the first substitution, a rotation about the z-axis through an angle τ that is an arbitrary function of t
(differentiable, so that the substitution has a Jacobian), is "von der Determinante 1": det ∂x′/∂x = 1 at every point
(`jac` of the 11 November leg). -/
def EqRot : Prop :=
  ∀ (τ : ℝ → ℝ) (p : Pt), DifferentiableAt ℝ τ (p 3) → (Nov11.jac (rot786 τ) p).det = 1

/-- p. 786: the second substitution, a translation by τ₁, τ₂, τ₃, arbitrary (differentiable) functions of t, is
"von der Determinante 1". -/
def EqShift : Prop :=
  ∀ (τ₁ τ₂ τ₃ : ℝ → ℝ) (p : Pt), DifferentiableAt ℝ τ₁ (p 3) → DifferentiableAt ℝ τ₂ (p 3) →
    DifferentiableAt ℝ τ₃ (p 3) → (Nov11.jac (shift786 τ₁ τ₂ τ₃) p).det = 1

end Einstein1915.Nov4
