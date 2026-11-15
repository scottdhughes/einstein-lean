import EinsteinFormal.Nov1915.Defs5

/-!
# Statements: (8)–(10) of *Die Feldgleichungen der Gravitation* (25 November 1915), p. 846

Same layout as `EinsteinFormal.Nov1915.Statements4`: each statement is a `Prop`, proved in
`EinsteinFormal.Nov1915.Proofs5`.

Pages: (5) is on p. 845; the relation before (8), (8), (8a), (9), (8b), (10) and the sentences about them are on p. 846,
and the last sentence runs onto p. 847.

Hypotheses on the metric are those of the earlier legs: an open U; components C², or C³ where a
derivative of (6)'s left side or of the bracket of (10) occurs; symmetric; det g ≠ 0, or det g < 0 where
√−g occurs, or det g = −1 (the coordinates (3a)). (6) is `L16a g i m x = -κ * (T i m x - 1/2 * g x i m *
scal g T x)`, assumed only where a statement says so.

Not formalized here: the closing paragraph (p. 847), and "Energietensor" for t^λ_σ (tensor character, as
in the earlier legs).
-/

namespace Einstein1915.Nov25

open Einstein1915.Nov4

/-- (8a), p. 846, with its footnote ("Über die Ableitung vgl. Sitzungsber. XLIV, 1915, S. 784/785"): the
t^λ_σ of (8a) is the t^λ_σ of (20a) of 4 November (`t20a`), and κ times its scalar t of (8b) is
𝔏 = Σ g^{στ} Γ^α_σβ Γ^β_τα of (17) there. -/
def Eq8a : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det ≠ 0) →
    ∀ κ : ℝ, κ ≠ 0 → ∀ x ∈ U,
      (∀ l σ : Fin 4, t8a g κ l σ x = t20a g κ l σ x) ∧ κ * t8b g κ x = Lag g x

/-- The middle members of (5), p. 845, and (8b), p. 846: Σ_ρσ g^{ρσ} T_ρσ = Σ_σ T^σ_σ, and, with t_σρ
the covariant form `tlow` (not defined in the paper), Σ_ρσ g^{ρσ} t_ρσ = Σ_σ t^σ_σ = t; raised again,
`tlow` is t^λ_σ. -/
def Eq5_8b : Prop :=
  ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt), (∀ μ ν, g x μ ν = g x ν μ) → (g x).det ≠ 0 →
    (∀ T : Fin 4 → Fin 4 → Pt → ℝ, scal g T x = ∑ σ, Tmix g T σ σ x)
    ∧ ∀ κ : ℝ, scal g (tlow g κ) x = t8b g κ x ∧ ∀ l σ : Fin 4, Tmix g (tlow g κ) l σ x = t8a g κ l σ x

/-- (8) with (8a), p. 846: "Multipliziert man (6) mit ∂g^{im}/∂x_σ und summiert über i und m, so erhält
man mit Rücksicht auf (7) und auf die aus (3a) folgende Relation … den Erhaltungssatz für Materie und
Gravitationsfeld zusammen in der Form (8)". The left side of (6), so multiplied and summed, is
−2κ Σ_λ ∂t^λ_σ/∂x_λ (the derivation of 4 November, pp. 784–785, to which the footnote refers). Where
√−g = 1 on U and (6) holds at x for a T_im differentiable at x, (8) holds at x if and only if (7) does. -/
def Eq8 : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det = -1) →
    ∀ κ : ℝ, κ ≠ 0 → ∀ x ∈ U, ∀ σ : Fin 4,
      ∑ i, ∑ m, pd (fun y => (g y)⁻¹ i m) σ x * L16a g i m x = -(2 * κ) * ∑ l, pd (t8a g κ l σ) l x
      ∧ ∀ T : Fin 4 → Fin 4 → Pt → ℝ, (∀ a b, DifferentiableAt ℝ (T a b) x) →
          (∀ i m, L16a g i m x = -κ * (T i m x - 1 / 2 * g x i m * scal g T x)) →
          ((∑ l, pd (fun y => Tmix g T l σ y + t8a g κ l σ y) l x = 0)
            ↔ ∑ l, pd (Tmix g T l σ) l x
                = -(1 / 2) * ∑ μ, ∑ ν, pd (fun y => (g y)⁻¹ μ ν) σ x * T μ ν x)

/-- (9) with (8b), p. 846: "Multiplizieren wir (6) mit g^{im} und summieren wir über die Indizes i und
m, so erhalten wir nach einfacher Rechnung (9)". Where √−g = 1 on U, the left side of (6), so multiplied
and summed, is Σ_αβ ∂²g^{αβ}/∂x_α∂x_β − κt; where (6) holds at x, (9) holds there. -/
def Eq9 : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det = -1) →
    ∀ κ : ℝ, κ ≠ 0 → ∀ x ∈ U,
      ∑ i, ∑ m, (g x)⁻¹ i m * L16a g i m x
          = ∑ α, ∑ β, pd2 (fun y => (g y)⁻¹ α β) α β x - κ * t8b g κ x
      ∧ ∀ T : Fin 4 → Fin 4 → Pt → ℝ,
          (∀ i m, L16a g i m x = -κ * (T i m x - 1 / 2 * g x i m * scal g T x)) → br9 g κ T x = 0

/-- After (8b), p. 846: "Man beachte, daß es unser Zusatzglied mit sich bringt, daß in (9) der
Energietensor des Gravitationsfeldes neben dem der Materie in gleicher Weise auftritt, was in Gleichung
(21) a.a.O. nicht der Fall ist." With t of (8a), (8b), (21) of 4 November (`Eq21`, where (16a) holds at
x) reads Σ_αβ ∂²g^{αβ}/∂x_α∂x_β − κ(t − T) + Σ_αβ ∂(g^{αβ} ∂lg√−g/∂x_β)/∂x_α = 0, T = Σ g^{ρσ} T_ρσ:
there t and T enter with opposite signs, in (9) as T + t. -/
def Eq9_21 : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det < 0) →
    ∀ (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ), κ ≠ 0 → ∀ x ∈ U,
      (∀ a b, L16a g a b x = -κ * T a b x) →
      ∑ α, ∑ β, pd2 (fun y => (g y)⁻¹ α β) α β x - κ * (t8b g κ x - scal g T x) + lhs21a g x = 0

/-- (10), p. 846: "Ferner leitet man an Stelle der Gleichung (22) a.a.O. auf dem dort angegebenen Wege
mit Hilfe der Energiegleichung die Relationen ab". The way of (22) of 4 November (p. 785): multiply the
field equations by g^{νλ}, sum over ν, differentiate by x_λ and sum over λ. For the left side of (6) this
gives ½ ∂/∂x_μ [Σ_αβ ∂²g^{αβ}/∂x_α∂x_β − κt] + κ Σ_λ ∂t^λ_μ/∂x_λ, where det g ≠ 0. Where (6) holds on
U, for a T_im differentiable at x, the energy equation (8) holds at x if and only if (10) does. -/
def Eq10 : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 3 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det ≠ 0) →
    ∀ κ : ℝ, κ ≠ 0 → ∀ x ∈ U, ∀ μ : Fin 4,
      ∑ l, pd (fun y => ∑ ν, (g y)⁻¹ ν l * L16a g μ ν y) l x
          = 1 / 2 * pd (fun y => ∑ α, ∑ β, pd2 (fun z => (g z)⁻¹ α β) α β y - κ * t8b g κ y) μ x
            + κ * ∑ l, pd (t8a g κ l μ) l x
      ∧ ∀ T : Fin 4 → Fin 4 → Pt → ℝ, (∀ a b, DifferentiableAt ℝ (T a b) x) →
          (∀ y ∈ U, ∀ i m, L16a g i m y = -κ * (T i m y - 1 / 2 * g y i m * scal g T y)) →
          ((∑ l, pd (fun y => Tmix g T l μ y + t8a g κ l μ y) l x = 0) ↔ pd (br9 g κ T) μ x = 0)

/-- After (10), p. 846: "Unser Zusatzglied bringt es mit sich, daß diese Gleichungen gegenüber (9) keine
neue Bedingung enthalten": where (9) holds on U, (10) holds at every point of U. -/
def Eq10_9 : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ), IsOpen U →
    (∀ y ∈ U, br9 g κ T y = 0) → ∀ x ∈ U, ∀ μ : Fin 4, pd (br9 g κ T) μ x = 0

/-- The rest of that sentence, pp. 846–847: "so daß über den Energietensor der Materie keine andere
Voraussetzung gemacht werden muß als die, daß er dem Impulsenergiesatze entspricht." Where √−g = 1 on U
and (6) holds on U, the T_im satisfies (7), (8), (9) and (10) at every point of U. (The paper assumes
(7).) -/
def NoOtherAssumption : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 3 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det = -1) →
    ∀ (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ), κ ≠ 0 →
    (∀ y ∈ U, ∀ i m, L16a g i m y = -κ * (T i m y - 1 / 2 * g y i m * scal g T y)) →
    ∀ x ∈ U,
      (∀ σ : Fin 4, ∑ l, pd (Tmix g T l σ) l x
          = -(1 / 2) * ∑ μ, ∑ ν, pd (fun y => (g y)⁻¹ μ ν) σ x * T μ ν x)
      ∧ (∀ σ : Fin 4, ∑ l, pd (fun y => Tmix g T l σ y + t8a g κ l σ y) l x = 0)
      ∧ br9 g κ T x = 0
      ∧ ∀ μ : Fin 4, pd (br9 g κ T) μ x = 0

end Einstein1915.Nov25
