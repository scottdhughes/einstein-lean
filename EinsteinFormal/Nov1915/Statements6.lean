import EinsteinFormal.Nov1915.Defs6

/-!
# Statements: *Zur allgemeinen Relativitätstheorie (Nachtrag)* (11 November 1915), pp. 799–801

Same layout as `EinsteinFormal.Nov1915.Statements5`: each statement is a `Prop`, proved in
`EinsteinFormal.Nov1915.Proofs6`.

Pages: the dust tensor and its scalar are on p. 799; (13), (13a), (13b) and (16b) on p. 800; √−g = 1, (16), (21a), (21b)
and the sentences about them on p. 801.

(13), (13a), (13b) are not restated here: the addendum quotes them from 4 November with the sums written
out, and in that form they are leg 1's `Eq12_13` (with `R13a`, `S13b`).

Hypotheses on the metric are those of the earlier legs: an open U; components C², or C³ where a
derivative of the field equations occurs; symmetric; det g = −1 for √−g = 1. (16b) is
`ricci g μ ν x = -κ * T μ ν x` for a covariant T_μν, assumed only where a statement says so.

The general covariance of G_im and of (16b) (p. 800) is in leg 80b; that coordinates with √−g = 1 can be
introduced (p. 801) is in leg 80d (for a metric of class C³, on a product of intervals). Not formalized here: the
hypothesis Σ T^μ_μ = 0 as a claim about matter (p. 800), and that G_im is the only tensor available (p. 800).
-/

namespace Einstein1915.Nov11

open Einstein1915.Nov4

/-- p. 799: for incoherent dust, T^{μν} = √−g ρ₀ (dx_μ/ds)(dx_ν/ds), the scalar
Σ_μ T^μ_μ = Σ_μν g_μν T^{μν} is ρ₀ √−g, because Σ_μν g_μν (dx_μ/ds)(dx_ν/ds) = 1
(ds² = Σ g_μν dx_μ dx_ν); so it does not vanish where ρ₀ ≠ 0 ("Hier verschwindet also nach dem Ansatz der
Skalar des Energietensors nicht"). T^μ_μ = Σ_α g_μα T^{αμ} is `mixed`. -/
def EqDust : Prop :=
  ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ρ : Pt → ℝ) (u : Pt → Fin 4 → ℝ) (x : Pt),
    ∑ μ, ∑ ν, g x μ ν * u x μ * u x ν = 1 →
      ∑ μ, mixed g (Tdust g ρ u) μ μ x = ∑ μ, ∑ ν, g x μ ν * Tdust g ρ u μ ν x
      ∧ ∑ μ, ∑ ν, g x μ ν * Tdust g ρ u μ ν x = ρ x * Real.sqrt (-(g x).det)
      ∧ ((g x).det < 0 → ρ x ≠ 0 → ρ x * Real.sqrt (-(g x).det) ≠ 0)

/-- p. 801, "Dann verschwindet S_im, so daß man zu dem System der Feldgleichungen (16) … zurückgelangt":
where √−g = 1 (det g = −1) on U, S_im of (13b) vanishes, G_im is R_im of (13a), and (16b),
G_μν = −κ T_μν, holds at x exactly when (16) of 4 November, R_μν = −κ T_μν, does. -/
def Eq16b_16 : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det = -1) →
    ∀ x ∈ U,
      (∀ i m : Fin 4, S13b g i m x = 0)
      ∧ (∀ i m : Fin 4, ricci g i m x = R13a g i m x)
      ∧ ∀ (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ),
          ((∀ μ ν, ricci g μ ν x = -κ * T μ ν x) ↔ ∀ μ ν, R13a g μ ν x = -κ * T μ ν x)

/-- p. 801, "Auch jetzt läßt ferner unsere Koordinatenwahl nur Transformationen von der Determinante 1 zu":
for coordinates x' with x = φ(x'), det g' = (det ∂x/∂x')² det g; so where √−g = 1 at φ(y), also √−g' = 1
at y exactly when the substitution has determinant 1 or −1 there. -/
def EqDet1 : Prop :=
  ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (φ : Pt → Pt) (y : Pt),
    (gpull g φ y).det = (jac φ y).det ^ 2 * (g (φ y)).det
    ∧ ((g (φ y)).det = -1 →
        ((gpull g φ y).det = -1 ↔ (jac φ y).det = 1 ∨ (jac φ y).det = -1))

/-- p. 801, after (21a): "Aus dieser Gleichung sieht man, daß dort √−g nur dann konstant sein kann, wenn der
Skalar des Energietensors verschwindet." Where √−g is constant on U (det g = c < 0), the left side of (21a)
vanishes at every point of U, in the form printed here (∂x_α inside, `lhs21aP`) and in the 4 November form
(∂x_β, `lhs21a`); so (21a) in either form gives Σ_σ T^σ_σ = 0 there. -/
def Eq21a_const : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ), IsOpen U → c < 0 →
    (∀ y ∈ U, (g y).det = c) →
    ∀ (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ), κ ≠ 0 → ∀ x ∈ U,
      lhs21a g x = 0 ∧ lhs21aP g x = 0
      ∧ (lhs21a g x = -κ * ∑ σ, Tmix g T σ σ x → ∑ σ, Tmix g T σ σ x = 0)
      ∧ (lhs21aP g x = -κ * ∑ σ, Tmix g T σ σ x → ∑ σ, Tmix g T σ σ x = 0)

/-- p. 801: "Bei unserer jetzigen Ableitung ist vermöge unserer willkürlich getroffenen Koordinatenwahl
√−g = 1. Statt der Gleichung (21a) folgt daher jetzt aus unsern Feldgleichungen das Verschwinden des Skalars
des Energietensors der »Materie«"; and with that scalar 0, the condition (21b) √−g = 1 may be added to the
4 November equations. In the 4 November paper (21a) follows from (16a) and the requirement (22a), Σ_αβ
∂²g^{αβ}/∂x_α∂x_β − Σ g^{στ} Γ^α_σβ Γ^β_τα = 0 (`lhs22`, leg 3's `Eq21a`). Where √−g = 1 on U and (16b)
holds at x: (21a) at x ⟺ Σ_σ T^σ_σ = 0 at x ⟺ (22a) at x. -/
def EqScalar : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det = -1) →
    ∀ (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ), κ ≠ 0 → ∀ x ∈ U,
      (∀ μ ν, ricci g μ ν x = -κ * T μ ν x) →
      (lhs21a g x = -κ * ∑ σ, Tmix g T σ σ x ↔ ∑ σ, Tmix g T σ σ x = 0)
      ∧ (lhs22 g x = 0 ↔ ∑ σ, Tmix g T σ σ x = 0)

/-- Not printed; what makes (16b) with Σ T^μ_μ = 0 consistent with the energy law. Where √−g = 1 on U, g is
C³ and (16b) holds on U: ∂(Σ_σ T^σ_σ)/∂x_μ = 2 Σ_λ ∂(T^λ_μ + t^λ_μ)/∂x_λ at every x ∈ U, with t^λ_μ of
(20a) of 4 November. So the conservation law (20) of 4 November holds at x exactly when the scalar is
stationary there; and where Σ_σ T^σ_σ = 0 on U, T_μν satisfies (20) of 4 November and (7) of 25 November at
every point of U. -/
def EqScalarLaw : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 3 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det = -1) →
    ∀ (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ), κ ≠ 0 →
    (∀ y ∈ U, ∀ μ ν, ricci g μ ν y = -κ * T μ ν y) →
    ∀ x ∈ U,
      (∀ μ : Fin 4, pd (fun y => ∑ σ, Tmix g T σ σ y) μ x
          = 2 * ∑ l, pd (fun y => Tmix g T l μ y + t20a g κ l μ y) l x)
      ∧ ((∀ y ∈ U, ∑ σ, Tmix g T σ σ y = 0) →
          (∀ μ : Fin 4, ∑ l, pd (fun y => Tmix g T l μ y + t20a g κ l μ y) l x = 0)
          ∧ ∀ σ : Fin 4, ∑ l, pd (Tmix g T l σ) l x
              = -(1 / 2) * ∑ μ, ∑ ν, pd (fun y => (g y)⁻¹ μ ν) σ x * T μ ν x)

end Einstein1915.Nov11
