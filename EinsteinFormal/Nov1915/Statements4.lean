import EinsteinFormal.Nov1915.Defs4

/-!
# Statements: (2a), (5), (6), (7), (7a), the relation before (8), and the energy law of
# *Die Feldgleichungen der Gravitation* (25 November 1915)

Same layout as `EinsteinFormal.Nov1915.Statements3`: each statement is a `Prop`, proved in
`EinsteinFormal.Nov1915.Proofs4`.

Hypotheses on the metric are those of the earlier legs: an open U; components C¹, or C³ where the
divergence of the T_im of (2a) or (6) occurs (that T_im contains second derivatives of the g_μν);
symmetric; det g ≠ 0, or det g < 0 where √−g occurs. The coordinate choice (3a), √−g = 1, is
`(g y).det = -1` on U.

Not formalized here: (1)–(4), which are (12)–(13b) and (15)–(16a) of the 4 November paper (`Eq12_13`
and leg 2), with (1a) printing {il, ρ}{mρ, l} where (13a) has {il, ρ}{ρm, l} (the brackets are symmetric
in their upper pair); (8)–(10) and (8b), which are in leg 5; the covariance of (2) and (2a), the equivalence of (2a)
with (6), and that the vacuum equations are unchanged (pp. 844–845), which are in leg 80c; that coordinates with
√−g = 1 can be chosen (p. 845), which is in leg 80d (near any point, for a metric of class C³).
-/

namespace Einstein1915.Nov25

open Einstein1915.Nov4

/-- (2a) with (5), p. 845: G_im = −κ(T_im − ½ g_im T), where T = Σ_ρσ g^{ρσ} T_ρσ. For κ ≠ 0 it
determines T_im: `T2a` satisfies it at x, and every T_im that satisfies it at x is `T2a` there. -/
def Eq2a_T : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det ≠ 0) →
    ∀ κ : ℝ, κ ≠ 0 → ∀ x ∈ U,
      (∀ i m, ricci g i m x = -κ * (T2a g κ i m x - 1 / 2 * g x i m * scal g (T2a g κ) x))
      ∧ ∀ T : Fin 4 → Fin 4 → Pt → ℝ,
          (∀ i m, ricci g i m x = -κ * (T i m x - 1 / 2 * g x i m * scal g T x)) →
          ∀ i m, T i m x = T2a g κ i m x

/-- (6) with (5), p. 845: R_im = −κ(T_im − ½ g_im T), R_im the left side of (6). As for (2a): `T6`
satisfies it at x, and every T_im that satisfies it at x is `T6` there. -/
def Eq6_T : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det ≠ 0) →
    ∀ κ : ℝ, κ ≠ 0 → ∀ x ∈ U,
      (∀ i m, L16a g i m x = -κ * (T6 g κ i m x - 1 / 2 * g x i m * scal g (T6 g κ) x))
      ∧ ∀ T : Fin 4 → Fin 4 → Pt → ℝ,
          (∀ i m, L16a g i m x = -κ * (T i m x - 1 / 2 * g x i m * scal g T x)) →
          ∀ i m, T i m x = T6 g κ i m x

/-- (7) and (7a), p. 845: "Wie stets nehmen wir an, daß die Divergenz des Energietensors der Materie
im Sinne des allgemeinen Differentialkalkuls verschwinde (Impulsenergiesatz). Bei der Spezialisierung
der Koordinatenwahl gemäß (3a) kommt dies darauf hinaus, daß die T_im die Bedingungen (7) oder (7a)
erfüllen sollen."
For a symmetric T_im, differentiable on U, where √−g = 1: the divergence (5) of T^{μν}, lowered with
g_σμ, is Σ_λ ∂T^λ_σ/∂x_λ + ½ Σ_μν ∂g^{μν}/∂x_σ T_μν, the difference of the two sides of (7); so the
divergence vanishes at x exactly when (7) holds there for every σ; and the right sides of (7) and (7a),
−½ Σ_μν ∂g^{μν}/∂x_σ T_μν and −Σ_μν Γ^μ_σν T^ν_μ, are equal. -/
def Eq7_7a : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det = -1) →
    ∀ T : Fin 4 → Fin 4 → Pt → ℝ, (∀ y ∈ U, ∀ a b, T a b y = T b a y) →
    (∀ y ∈ U, ∀ a b, DifferentiableAt ℝ (T a b) y) →
    ∀ x ∈ U,
      (∀ σ : Fin 4, ∑ μ, g x σ μ * div5 g 1 (up g T) ![μ] x
          = ∑ l, pd (Tmix g T l σ) l x + 1 / 2 * ∑ μ, ∑ ν, pd (fun y => (g y)⁻¹ μ ν) σ x * T μ ν x)
      ∧ ((∀ μ : Fin 4, div5 g 1 (up g T) ![μ] x = 0)
          ↔ ∀ σ : Fin 4, ∑ l, pd (Tmix g T l σ) l x
              = -(1 / 2) * ∑ μ, ∑ ν, pd (fun y => (g y)⁻¹ μ ν) σ x * T μ ν x)
      ∧ ∀ σ : Fin 4, -(1 / 2) * ∑ μ, ∑ ν, pd (fun y => (g y)⁻¹ μ ν) σ x * T μ ν x
          = -∑ μ, ∑ ν, Γ g σ ν μ x * Tmix g T ν μ x

/-- The relation before (8), p. 846: ½ Σ_im g_im ∂g^{im}/∂x_σ = −∂lg√−g/∂x_σ, which is 0 where (3a)
holds on U. `lg` is the natural logarithm. -/
def Eq845 : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det < 0) →
    ∀ x ∈ U, ∀ σ : Fin 4,
      1 / 2 * ∑ i, ∑ m, g x i m * pd (fun y => (g y)⁻¹ i m) σ x
          = -pd (fun y => Real.log (Real.sqrt (-(g y).det))) σ x
      ∧ ((∀ y ∈ U, (g y).det = -1) → pd (fun y => Real.log (Real.sqrt (-(g y).det))) σ x = 0)

/-- Not stated in the paper, but it is why (10) contains "gegenüber (9) keine neue Bedingung", "so daß
über den Energietensor der Materie keine andere Voraussetzung gemacht werden muß als die, daß er dem
Impulsenergiesatze entspricht" (pp. 846–847): in any coordinates, the T_im that (2a) assigns satisfies
the energy law identically. The divergence (5) of its T^{μν} vanishes at every point of U (the
contracted Bianchi identity). -/
def Div2a : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 3 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det ≠ 0) →
    ∀ κ : ℝ, κ ≠ 0 → ∀ x ∈ U, ∀ μ : Fin 4, div5 g 1 (up g (T2a g κ)) ![μ] x = 0

/-- In the coordinates of (3a), the T_im that (6) assigns satisfies (7) identically, at every point of
U and for every σ. -/
def Eq7_of_6 : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 3 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det = -1) →
    ∀ κ : ℝ, κ ≠ 0 → ∀ x ∈ U, ∀ σ : Fin 4,
      ∑ l, pd (Tmix g (T6 g κ) l σ) l x
        = -(1 / 2) * ∑ μ, ∑ ν, pd (fun y => (g y)⁻¹ μ ν) σ x * T6 g κ μ ν x

end Einstein1915.Nov25
