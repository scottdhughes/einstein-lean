import EinsteinFormal.Nov1915.Defs2

/-!
# Statements: the other pointwise identities of §§ 1–3 of the 4 November 1915 paper

(5), (5a), (7), (8), (9), (11), the p. 783 form of (14), (14a), both (15) and (16a). Same layout as
`EinsteinFormal.Nov1915.Statements`: each statement is a `Prop`, proved in `EinsteinFormal.Nov1915.Proofs2`.

Several displays replace or rewrite formulas of Einstein's 1914 paper (*Die formale Grundlage der allgemeinen
Relativitätstheorie*, SB 1914, 1030–1085): (37), (40), (41a), (23a), (23b). Those 1914 forms agree with the 1914 print
(pp. 1046, 1051 and 1052).

Hypotheses on the metric are those of the paper, on an open coordinate domain `U`: components C¹
(C² where second derivatives occur), symmetric, determinant g negative where √−g occurs and nonzero
elsewhere. Hypotheses on the other tensors are only what each identity needs.

Not formalized here: (1) and (2), and the invariance of √−g dτ as a statement about volumes (p. 779; (3) is in leg 80);
the tensors (4) and the vector character of (6) for determinant 1 (p. 780); that the remark on the divergence of a
symmetric or antisymmetric tensor holds for arbitrary divergences (p. 781); what p. 783 says about §§ 10 and 11 of the
paper of 1914; the energy law (14) as a law of physics (its force K_σ is not formalized).
-/

namespace Einstein1915.Nov4

/-- (5), (6) and (5a), p. 780: by (6) the last term of (5) is Σ_τ ∂(lg √−g)/∂x_τ · A^{α₁⋯α_l τ}, so
(5) is (5a) plus that term, for a tensor of every rank l + 1. (This is the step by which the paper
passes from (5) to (5a); that the term is itself a tensor is a statement about coordinate changes
and is not formalized.) -/
def Eq5_5a : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det < 0) →
    ∀ (l : ℕ) (A : (Fin l → Fin 4) → Fin 4 → Pt → ℝ), ∀ x ∈ U, ∀ α : Fin l → Fin 4,
      div5 g l A α x
        = div5a g l A α x + ∑ τ, pd (fun y => Real.log (Real.sqrt (-(g y).det))) τ x * A α τ x

/-- p. 780, the divergence of a contravariant vector A^μ: (5) with l = 0 is the 1914 definition
Φ = (1/√−g) Σ_μ ∂(√−g A^μ)/∂x_μ (displayed on p. 780; the 1914 paper's (37)), and (5a) with
l = 0 is (7), Φ = Σ_μ ∂A^μ/∂x_μ. (`Fin 0 → Fin 4` has one element, the empty multi-index.) -/
def Eq7 : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det < 0) →
    ∀ A : Fin 4 → Pt → ℝ, (∀ μ, ∀ y ∈ U, DifferentiableAt ℝ (A μ) y) →
    ∀ x ∈ U, ∀ α : Fin 0 → Fin 4,
      div5 g 0 (fun _ μ => A μ) α x
          = 1 / Real.sqrt (-(g x).det) * ∑ μ, pd (fun y => Real.sqrt (-(g y).det) * A μ y) μ x
      ∧ div5a g 0 (fun _ μ => A μ) α x = ∑ μ, pd (A μ) μ x

/-- (8), p. 780: for an antisymmetric A^{μν} (a six-vector), (5a) with l = 1 is
A^μ = Σ_ν ∂A^{μν}/∂x_ν; and (5) with l = 1 is (1/√−g) Σ_ν ∂(A^{μν} √−g)/∂x_ν, the 1914 paper's (40),
which (8) replaces. -/
def Eq8 : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det < 0) →
    ∀ A : Fin 4 → Fin 4 → Pt → ℝ, (∀ μ ν, ∀ y ∈ U, DifferentiableAt ℝ (A μ ν) y) →
    ∀ x ∈ U, (∀ μ ν, A μ ν x = -A ν μ x) →
    ∀ μ : Fin 4,
      div5a g 1 (fun α ν => A (α 0) ν) ![μ] x = ∑ ν, pd (A μ ν) ν x
      ∧ div5 g 1 (fun α ν => A (α 0) ν) ![μ] x
          = 1 / Real.sqrt (-(g x).det) * ∑ ν, pd (fun y => A μ ν y * Real.sqrt (-(g y).det)) ν x

/-- (9), p. 780: for a symmetric A^{μν}, with the mixed tensor A^ν_σ = Σ_μ g_σμ A^{μν},
A_σ = Σ_ν ∂A^ν_σ/∂x_ν − ½ Σ_μντ g^{τμ} ∂g_μν/∂x_σ A^ν_τ is the covariant vector Σ_μ g_μσ A^μ of the
divergence A^μ of A^{μν} by (5a), in the way the 1914 paper's (41), (41a) are Σ_μ g_μσ A^μ of its
divergence (39). -/
def Eq9 : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det ≠ 0) →
    ∀ A : Fin 4 → Fin 4 → Pt → ℝ, (∀ μ ν, ∀ y ∈ U, DifferentiableAt ℝ (A μ ν) y) →
    ∀ x ∈ U, (∀ μ ν, A μ ν x = A ν μ x) →
    ∀ σ : Fin 4,
      ∑ ν, pd (mixed g A ν σ) ν x
          - 1 / 2 * ∑ μ, ∑ ν, ∑ τ, (g x)⁻¹ τ μ * pd (fun y => g y μ ν) σ x * mixed g A ν τ x
        = ∑ μ, g x μ σ * div5a g 1 (fun α ν => A (α 0) ν) ![μ] x

/-- (11), p. 781: the symmetries of (ik, lm) of (10): (ik, lm) = (lm, ik) and (ik, lm) = −(ki, lm). -/
def Eq11 : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det ≠ 0) →
    ∀ x ∈ U, ∀ i k l m : Fin 4,
      riem g i k l m x = riem g l m i k x ∧ riem g i k l m x = -riem g k i l m x

/-- pp. 782–783, the display after (14): for a symmetric T^{μν}, with T^ν_τ = Σ_μ g_τμ T^{μν}, the
first term of the right side of (14), ½ Σ_μτν g^{τμ} ∂g_μν/∂x_σ T^ν_τ, is Σ_ντ {σν, τ} T^ν_τ.
Einstein's T_μν is symmetric (it is equated with the symmetric R_μν in (16)); the identity needs it. -/
def Eq14_783 : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det ≠ 0) →
    ∀ T : Fin 4 → Fin 4 → Pt → ℝ, ∀ x ∈ U, (∀ μ ν, T μ ν x = T ν μ x) →
    ∀ σ : Fin 4,
      1 / 2 * ∑ μ, ∑ τ, ∑ ν, (g x)⁻¹ τ μ * pd (fun y => g y μ ν) σ x * mixed g T ν τ x
        = ∑ ν, ∑ τ, chr g σ ν τ x * mixed g T ν τ x

/-- (14) with K_σ = 0, and (14a), pp. 782–783: for a symmetric T^{μν}, at each σ,
Σ_ν ∂T^ν_σ/∂x_ν = ½ Σ_μτν g^{τμ} ∂g_μν/∂x_σ T^ν_τ holds if and only if
Σ_α ∂T^α_σ/∂x_α = −Σ_αβ Γ^α_σβ T^β_α. (The left side of (14a) is printed T^α_τ; the free index is σ.) -/
def Eq14a : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det ≠ 0) →
    ∀ T : Fin 4 → Fin 4 → Pt → ℝ, ∀ x ∈ U, (∀ μ ν, T μ ν x = T ν μ x) →
    ∀ σ : Fin 4,
      (∑ ν, pd (mixed g T ν σ) ν x
          = 1 / 2 * ∑ μ, ∑ τ, ∑ ν, (g x)⁻¹ τ μ * pd (fun y => g y μ ν) σ x * mixed g T ν τ x)
      ↔ (∑ α, pd (mixed g T α σ) α x = -∑ α, ∑ β, Γ g σ β α x * mixed g T β α x)

/-- The first (15), p. 783: Γ^σ_μν = −{μν, σ} = −Σ_α g^{σα} [μν, α]
= −½ Σ_α g^{σα} (∂g_μα/∂x_ν + ∂g_να/∂x_μ − ∂g_μν/∂x_α). -/
def Eq15 : Prop :=
  ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt) (μ ν σ : Fin 4),
    Γ g μ ν σ x = -chr g μ ν σ x
    ∧ -chr g μ ν σ x = -∑ α, (g x)⁻¹ σ α * br g μ ν α x
    ∧ -∑ α, (g x)⁻¹ σ α * br g μ ν α x
      = -(1 / 2) * ∑ α, (g x)⁻¹ σ α * (pd (fun y => g y μ α) ν x + pd (fun y => g y ν α) μ x
          - pd (fun y => g y μ ν) α x)

/-- The second (15), p. 783: at a point x of a curve, with dx_μ/ds = `u μ` and d²x_τ/ds² = `a τ`,
the equation of the geodesic line in the 1914 paper's forms (23b),
d²x_τ/ds² + Σ_μν {μν, τ} dx_μ/ds dx_ν/ds = 0, and (23a),
Σ_μ g_σμ d²x_μ/ds² + Σ_μν [μν, σ] dx_μ/ds dx_ν/ds = 0, takes the form
d²x_τ/ds² = Σ_μν Γ^τ_μν dx_μ/ds dx_ν/ds. -/
def Eq15b : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det ≠ 0) →
    ∀ x ∈ U, ∀ u a : Fin 4 → ℝ,
      ((∀ τ, a τ + ∑ μ, ∑ ν, chr g μ ν τ x * u μ * u ν = 0)
        ↔ ∀ τ, a τ = ∑ μ, ∑ ν, Γ g μ ν τ x * u μ * u ν)
      ∧ ((∀ σ, ∑ μ, g x σ μ * a μ + ∑ μ, ∑ ν, br g μ ν σ x * u μ * u ν = 0)
        ↔ ∀ τ, a τ = ∑ μ, ∑ ν, Γ g μ ν τ x * u μ * u ν)

/-- (16) and (16a), p. 783: R_μν of (13a), written out with (15), is the left side of (16a),
Σ_α ∂Γ^α_μν/∂x_α + Σ_αβ Γ^α_μβ Γ^β_να. -/
def Eq16a : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det ≠ 0) →
    ∀ x ∈ U, ∀ μ ν : Fin 4,
      R13a g μ ν x = ∑ α, pd (Γ g μ ν α) α x + ∑ α, ∑ β, Γ g μ β α x * Γ g ν α β x

end Einstein1915.Nov4
