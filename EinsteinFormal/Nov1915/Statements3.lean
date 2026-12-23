import EinsteinFormal.Nov1915.Defs3

/-!
# Statements: (17)–(22a) of the 4 November 1915 paper (the rest of § 3, pp. 784–785)

(19), (19a); (18) with them gives (16a); the two unnumbered displays of p. 784; (20) with (20a); (20b); (21); the two
unnumbered displays of p. 785; (22); (22a) with (21) gives (21a); and the remark after (21a) that √−g = 1 would make Σ_σ
T^σ_σ vanish. Same layout as `EinsteinFormal.Nov1915.Statements2`: each statement is a `Prop`, proved in
`EinsteinFormal.Nov1915.Proofs3`.

Not formalized: the variational principle (17) and the step from (17) to (18) (that (17), with the
g^{μν} varied and the T_μν held fixed, is equivalent to (18)). (17) enters only through 𝔏 (`LagJ`).
"∂𝔏/∂g^{μν}" and "∂𝔏/∂g^{μν}_α" are read, since g^{μν} and g^{μν}_α are symmetric in μν, as the
symmetric coefficients of the first variation of 𝔏 along symmetric variations (`Eq19`, `Eq18_16a`).
Where a later display has ∂𝔏/∂g^{μν}_α, the statements write Γ^α_μν for it, by (19a).

The field equations (16a) are `L16a g μ ν x = -κ * T μ ν x`, with T_μν covariant. Hypotheses on the
metric are those of `Statements2`: components C¹ (C² where second derivatives occur, C³ for (22)),
symmetric, determinant negative where √−g occurs and nonzero elsewhere.

Also not formalized here: that t^λ_σ is a tensor for linear transformations only, and that (22a) fails after a
transformation that is not permitted (p. 785). (20) from (16a) and (14) in one step, and the impossibility of √−g = 1
(p. 785), are in leg 80.
-/

namespace Einstein1915.Nov4

/-- (19) and (19a), p. 784: at a point, 𝔏 is a function of g^{μν} (`G`) and g^{μν}_α (`D α`), and
its first variation along symmetric δg^{μν} = `H`, δg^{μν}_α = `E α` is
Σ_μν (−Σ_αβ Γ^α_μβ Γ^β_να) H_μν + Σ_αμν Γ^α_μν E_αμν. Both coefficients are symmetric in μν, so they
are ∂𝔏/∂g^{μν} and ∂𝔏/∂g^{μν}_α ("durch eine längere, aber ohne Schwierigkeiten durchzuführende
Rechnung"). -/
def Eq19 : Prop :=
  ∀ (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ), G.det ≠ 0 →
    (∀ μ ν, G μ ν = G ν μ) → (∀ α μ ν, D α μ ν = D α ν μ) →
    ∀ (H : Matrix (Fin 4) (Fin 4) ℝ) (E : Fin 4 → Fin 4 → Fin 4 → ℝ),
    (∀ μ ν, H μ ν = H ν μ) → (∀ α μ ν, E α μ ν = E α ν μ) →
      HasDerivAt (fun ε : ℝ => LagJ (G + ε • H) (fun α μ ν => D α μ ν + ε * E α μ ν))
        (∑ μ, ∑ ν, (-∑ α, ∑ β, ΓJ G D μ β α * ΓJ G D ν α β) * H μ ν
          + ∑ α, ∑ μ, ∑ ν, ΓJ G D μ ν α * E α μ ν) 0
      ∧ (∀ μ ν, ∑ α, ∑ β, ΓJ G D μ β α * ΓJ G D ν α β = ∑ α, ∑ β, ΓJ G D ν β α * ΓJ G D μ α β)
      ∧ (∀ α μ ν, ΓJ G D μ ν α = ΓJ G D ν μ α)

/-- (18) with (19) and (19a), p. 784: if at every point of U the symmetric `A μ ν` and `B α μ ν` are
∂𝔏/∂g^{μν} and ∂𝔏/∂g^{μν}_α (the coefficients of the first variation of 𝔏 along every symmetric
variation of the jet of g), then the left side of (18), Σ_α ∂(∂𝔏/∂g^{μν}_α)/∂x_α − ∂𝔏/∂g^{μν}, is
the left side of (16a); so (18) "ergibt" the field equations (16a), for every κ and T_μν. -/
def Eq18_16a : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det ≠ 0) →
    ∀ (A : Fin 4 → Fin 4 → Pt → ℝ) (B : Fin 4 → Fin 4 → Fin 4 → Pt → ℝ),
    (∀ y ∈ U, ∀ μ ν, A μ ν y = A ν μ y) → (∀ y ∈ U, ∀ α μ ν, B α μ ν y = B α ν μ y) →
    (∀ y ∈ U, ∀ (H : Matrix (Fin 4) (Fin 4) ℝ) (E : Fin 4 → Fin 4 → Fin 4 → ℝ),
      (∀ μ ν, H μ ν = H ν μ) → (∀ α μ ν, E α μ ν = E α ν μ) →
      HasDerivAt (fun ε : ℝ => LagJ ((g y)⁻¹ + ε • H) (fun α μ ν => gd g α y μ ν + ε * E α μ ν))
        (∑ μ, ∑ ν, A μ ν y * H μ ν + ∑ α, ∑ μ, ∑ ν, B α μ ν y * E α μ ν) 0) →
    ∀ x ∈ U, ∀ μ ν : Fin 4,
      ∑ α, pd (B α μ ν) α x - A μ ν x = L16a g μ ν x
      ∧ ∀ (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ),
          (∑ α, pd (B α μ ν) α x - A μ ν x = -κ * T μ ν x) ↔ L16a g μ ν x = -κ * T μ ν x

/-- The first display of p. 784, with Γ^α_μν for ∂𝔏/∂g^{μν}_α by (19a): the identity
Σ_αμν ∂(g^{μν}_σ Γ^α_μν)/∂x_α − ∂𝔏/∂x_σ = Σ_μν g^{μν}_σ · (left side of (16a)), which is (18)
multiplied by g^{μν}_σ and summed; under (16a) at x its right side is −κ Σ_μν T_μν g^{μν}_σ. -/
def Eq784a : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det ≠ 0) →
    ∀ x ∈ U, ∀ σ : Fin 4,
      ∑ α, ∑ μ, ∑ ν, pd (fun y => gd g σ y μ ν * Γ g μ ν α y) α x - pd (Lag g) σ x
        = ∑ μ, ∑ ν, gd g σ x μ ν * L16a g μ ν x

/-- The second display of p. 784: with T^λ_σ = Σ_ν g^{νλ} T_σν (`Tmix`), (14) with K_σ = 0,
Σ_ν ∂T^ν_σ/∂x_ν = ½ Σ_μτν g^{τμ} ∂g_μν/∂x_σ T^ν_τ, holds if and only if
Σ_λ ∂T^λ_σ/∂x_λ = −½ Σ_μν ∂g^{μν}/∂x_σ T_μν. -/
def Eq784b : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det ≠ 0) →
    ∀ (T : Fin 4 → Fin 4 → Pt → ℝ), ∀ x ∈ U, ∀ σ : Fin 4,
      (∑ ν, pd (Tmix g T ν σ) ν x
          = 1 / 2 * ∑ μ, ∑ τ, ∑ ν, (g x)⁻¹ τ μ * pd (fun y => g y μ ν) σ x * Tmix g T ν τ x)
        ↔ ∑ l, pd (Tmix g T l σ) l x = -(1 / 2) * ∑ μ, ∑ ν, gd g σ x μ ν * T μ ν x

/-- (20) and (20a), p. 784: where the field equations (16a) hold at x, the conservation law (20),
Σ_λ ∂(T^λ_σ + t^λ_σ)/∂x_λ = 0, with t^λ_σ of (20a) (`t20a`, with Γ^λ_μν for ∂𝔏/∂g^{μν}_λ by (19a)),
holds if and only if the second display of p. 784 does. -/
def Eq20 : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det ≠ 0) →
    ∀ (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ), κ ≠ 0 → ∀ x ∈ U,
    (∀ μ ν, DifferentiableAt ℝ (T μ ν) x) →
    (∀ a b, L16a g a b x = -κ * T a b x) →
    ∀ σ : Fin 4,
      (∑ l, pd (fun y => Tmix g T l σ y + t20a g κ l σ y) l x = 0)
        ↔ ∑ l, pd (Tmix g T l σ) l x = -(1 / 2) * ∑ μ, ∑ ν, gd g σ x μ ν * T μ ν x

/-- (20b), p. 785: (20a) with (19a) gives κ t^λ_σ = ½ δ^λ_σ Σ g^{μν} Γ^α_μβ Γ^β_να − Σ g^{μν} Γ^α_μσ Γ^λ_να.
(20b) is printed without the κ; as printed it holds only where κ = 1 or its right side vanishes. -/
def Eq20b : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det ≠ 0) →
    ∀ (κ : ℝ), κ ≠ 0 → ∀ x ∈ U, ∀ l σ : Fin 4,
      κ * t20a g κ l σ x = rhs20b g l σ x
      ∧ (t20a g κ l σ x = rhs20b g l σ x ↔ κ = 1 ∨ rhs20b g l σ x = 0)

/-- (21), p. 785: (16a) multiplied by g^{μν} and summed. Σ_μν g^{μν} · (left side of (16a)) is
Σ_αβ ∂²g^{αβ}/∂x_α∂x_β − Σ g^{στ} Γ^α_σβ Γ^β_τα + Σ_αβ ∂(g^{αβ} ∂lg√−g/∂x_β)/∂x_α, and where (16a)
holds at x this is −κ Σ_σ T^σ_σ. -/
def Eq21 : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det < 0) →
    ∀ x ∈ U,
      ∑ μ, ∑ ν, (g x)⁻¹ μ ν * L16a g μ ν x = lhs22 g x + lhs21a g x
      ∧ ∀ (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ), (∀ a b, L16a g a b x = -κ * T a b x) →
          lhs22 g x + lhs21a g x = -κ * ∑ σ, Tmix g T σ σ x

/-- The first display of p. 785: (16a) multiplied by g^{νλ} and summed over ν. Σ_ν g^{νλ} · (left
side of (16a)) is Σ_αν ∂(g^{νλ} Γ^α_μν)/∂x_α − Σ_αβν g^{νβ} Γ^α_νμ Γ^λ_βα, and where (16a) holds at
x this is −κ T^λ_μ. -/
def Eq785a : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det ≠ 0) →
    ∀ x ∈ U, ∀ l μ : Fin 4,
      ∑ ν, (g x)⁻¹ ν l * L16a g μ ν x
          = div785 g l μ x - ∑ α, ∑ β, ∑ ν, (g x)⁻¹ ν β * Γ g ν μ α x * Γ g β α l x
      ∧ ∀ (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ), (∀ a b, L16a g a b x = -κ * T a b x) →
          div785 g l μ x - ∑ α, ∑ β, ∑ ν, (g x)⁻¹ ν β * Γ g ν μ α x * Γ g β α l x
            = -κ * Tmix g T l μ x

/-- The second display of p. 785: by (20b), the first display holds if and only if
Σ_αν ∂(g^{νλ} Γ^α_μν)/∂x_α − ½ δ^λ_μ Σ g^{ρν} Γ^α_ρβ Γ^β_να = −κ (T^λ_μ + t^λ_μ). (The print sums over
μναβ in the second term while μ is also free; the summed index is written ρ here.) -/
def Eq785b : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det ≠ 0) →
    ∀ (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ), κ ≠ 0 → ∀ x ∈ U, ∀ l μ : Fin 4,
      (div785 g l μ x - ∑ α, ∑ β, ∑ ν, (g x)⁻¹ ν β * Γ g ν μ α x * Γ g β α l x
          = -κ * Tmix g T l μ x)
        ↔ (div785 g l μ x
            - 1 / 2 * (if l = μ then 1 else 0)
                * ∑ ρ, ∑ ν, ∑ α, ∑ β, (g x)⁻¹ ρ ν * Γ g ρ β α x * Γ g ν α β x
          = -κ * (Tmix g T l μ x + t20a g κ l μ x))

/-- (22), p. 785 (the number is used again on p. 786): where the field equations (16a) hold on U,
the conservation law (20) at x gives ∂/∂x_μ [Σ_αβ ∂²g^{αβ}/∂x_α∂x_β − Σ g^{στ} Γ^α_σβ Γ^β_τα] = 0
there. (The paper takes ∂/∂x_λ of the second display of p. 785 and sums over λ.) -/
def Eq22 : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 3 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det ≠ 0) →
    ∀ (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ), κ ≠ 0 →
    (∀ y ∈ U, ∀ a b, L16a g a b y = -κ * T a b y) →
    ∀ x ∈ U, ∀ μ : Fin 4,
      ∑ l, pd (fun y => Tmix g T l μ y + t20a g κ l μ y) l x = 0 →
      pd (lhs22 g) μ x = 0

/-- (22a) and (21a), p. 785: the paper requires (22a), Σ_αβ ∂²g^{αβ}/∂x_α∂x_β − Σ g^{στ} Γ^α_σβ Γ^β_τα
= 0 ("Wir aber fordern"); where it and (16a) hold at x, (21) becomes (21a),
Σ_αβ ∂(g^{αβ} ∂lg√−g/∂x_β)/∂x_α = −κ Σ_σ T^σ_σ. -/
def Eq21a : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det < 0) →
    ∀ (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ), ∀ x ∈ U,
    (∀ a b, L16a g a b x = -κ * T a b x) → lhs22 g x = 0 →
      lhs21a g x = -κ * ∑ σ, Tmix g T σ σ x

/-- After (21a), p. 785: (21a) shows that √−g cannot be made 1, for where √−g = 1 on U (det g = −1),
(21a) at x forces Σ_σ T^σ_σ = 0 there. -/
def Eq21a_det : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ y ∈ U, (g y).det = -1) →
    ∀ (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ), κ ≠ 0 → ∀ x ∈ U,
      lhs21a g x = -κ * ∑ σ, Tmix g T σ σ x → ∑ σ, Tmix g T σ σ x = 0

end Einstein1915.Nov4
