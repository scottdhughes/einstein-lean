import EinsteinFormal.Nov1915.Defs80

/-!
# Statements: covariance for determinant 1, and two conclusions of § 3 (4 November 1915), leg 80

*Zur allgemeinen Relativitätstheorie*, Sitzungsberichte 1915, 778–786: what pp. 779, 782 and 783 say in words about
substitutions of determinant 1, and two conclusions of pp. 784 and 785 that leg 3 states only step by step. Each statement
is a `Prop`, proved in `EinsteinFormal.Nov1915.Proofs80`.

**Setting of `Cov782` and `Cov783`.** x = φ(x'), with φ : V → U of class C³ between open sets; the g_μν are C² and
symmetric on U with g < 0. The docstrings of the other statements give their hypotheses. That the metric in x' is
g'_ab = Σ (∂x_μ/∂x'_a)(∂x_ν/∂x'_b) g_μν (`gpull`) is the definition of the new components, not a claim.
"Determinante 1" is the determinant of ∂x/∂x' (`jac`); that of ∂x'/∂x is then 1 as well.

Not formalized here: dτ' = dτ, (2), and the invariance of √−g dτ as statements about volumes (p. 779; `EqSqrt779`
gives the factor of √−g at a point); the tensors (4), the vector character of (6) and the tensor character of the last
term of (5), all for determinant 1 (p. 780); the remark on arbitrary divergences (p. 781); that all covariants of the
g_μν come from the tensor (10), and that the contraction (12) is the only one (p. 781); that the energy tensor t^λ_σ
is a tensor for linear transformations only, and that (22a) fails after a transformation that is not permitted (p.
785).
-/

namespace Einstein1915.Nov4

open Einstein1915.Nov11

/-- (3), p. 779: √−g' = √−g for a substitution of determinant 1. For any substitution the factor is
|det ∂x/∂x'| (at one point, for any arrays), which is what makes √−g dτ an invariant ("Gleichung (17) a. a. O."). -/
def EqSqrt779 : Prop :=
  ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (φ : Pt → Pt) (y : Pt),
    Real.sqrt (-(gpull g φ y).det) = |(jac φ y).det| * Real.sqrt (-(g (φ y)).det)
    ∧ ((jac φ y).det = 1 → Real.sqrt (-(gpull g φ y).det) = Real.sqrt (-(g (φ y)).det))

/-- p. 782: "Beschränkt man sich auf Transformationen von der Determinante 1, so ist nicht nur (G_im) ein Tensor,
sondern es besitzen auch (R_im) und (S_im) Tensorcharakter." R_im is (13a), S_im is (13b). That G_im is a tensor, for
arbitrary substitutions, is `CovG800` (leg 80b). -/
def Cov782 : Prop :=
  ∀ (U V : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (φ : Pt → Pt), IsOpen U → IsOpen V →
    (∀ y ∈ V, φ y ∈ U) → (∀ a, ContDiffOn ℝ 3 (fun z => φ z a) V) → (∀ y ∈ V, (jac φ y).det = 1) →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) → (∀ y ∈ U, (g y).det < 0) →
    ∀ y ∈ V, ∀ i m : Fin 4,
      R13a (gpull g φ) i m y = tlaw φ y (fun a b => R13a g a b (φ y)) i m
      ∧ S13b (gpull g φ) i m y = tlaw φ y (fun a b => S13b g a b (φ y)) i m

/-- p. 783, on (16), R_μν = −κ T_μν: "da wir bereits wissen, daß diese Gleichungen gegenüber beliebigen
Transformationen von der Determinante 1 kovariant sind." The equations hold at φ(y) in the coordinates x exactly when
they hold at y in the coordinates x', with T'_μν the transformed components of T_μν. -/
def Cov783 : Prop :=
  ∀ (U V : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (φ : Pt → Pt), IsOpen U → IsOpen V →
    (∀ y ∈ V, φ y ∈ U) → (∀ a, ContDiffOn ℝ 3 (fun z => φ z a) V) → (∀ y ∈ V, (jac φ y).det = 1) →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) → (∀ y ∈ U, (g y).det < 0) →
    ∀ (κ : ℝ) (T T' : Fin 4 → Fin 4 → Pt → ℝ), ∀ y ∈ V,
      (∀ i m, T' i m y = tlaw φ y (fun a b => T a b (φ y)) i m) →
      ((∀ μ ν, R13a g μ ν (φ y) = -κ * T μ ν (φ y)) ↔ ∀ μ ν, R13a (gpull g φ) μ ν y = -κ * T' μ ν y)

/-- p. 784, "Aus den beiden letzten Gleichungen folgt" (20), from the field equations to the conservation law in one
step: where (16a) and the energy law (14) with K_σ = 0 hold at x, Σ_λ ∂(T^λ_σ + t^λ_σ)/∂x_λ = 0 there, with
t^λ_σ of (20a). Hypotheses: the g_μν C² and symmetric
with g ≠ 0 on U, κ ≠ 0, the T_μν differentiable at x. -/
def Cons784 : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) → (∀ y ∈ U, (g y).det ≠ 0) →
    ∀ (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ), κ ≠ 0 → ∀ x ∈ U,
      (∀ μ ν, DifferentiableAt ℝ (T μ ν) x) →
      (∀ μ ν, L16a g μ ν x = -κ * T μ ν x) → ∀ σ : Fin 4,
        ∑ ν, pd (Tmix g T ν σ) ν x
          = 1 / 2 * ∑ μ, ∑ τ, ∑ ν, (g x)⁻¹ τ μ * pd (fun y => g y μ ν) σ x * Tmix g T ν τ x →
        ∑ l, pd (fun y => Tmix g T l σ y + t20a g κ l σ y) l x = 0

/-- p. 785: "Aus Gleichung (21a) geht hervor, daß es unmöglich ist, das Koordinatensystem so zu wählen, daß √−g
gleich 1 wird; denn der Skalar des Energietensors kann nicht zu null gemacht werden." Where (16a) and (22a) hold at x
and Σ_σ T^σ_σ ≠ 0 there, √−g is not 1 on all of U. That the scalar is not zero is the paper's premise and a
hypothesis here; the addendum of 11 November assumes that the scalar vanishes (p. 800). Hypotheses: the g_μν C²
and symmetric on U, κ ≠ 0; the sign of g is not assumed. -/
def Det785 : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    ∀ (κ : ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ), κ ≠ 0 → ∀ x ∈ U,
      (∀ μ ν, L16a g μ ν x = -κ * T μ ν x) → lhs22 g x = 0 → ∑ σ, Tmix g T σ σ x ≠ 0 →
      ¬ ∀ y ∈ U, Real.sqrt (-(g y).det) = 1

end Einstein1915.Nov4
