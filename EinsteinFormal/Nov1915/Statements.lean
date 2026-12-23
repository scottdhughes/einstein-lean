import EinsteinFormal.Nov1915.Defs

/-!
# Statements: (6) and (13) of *Zur allgemeinen Relativitätstheorie* (4 November 1915)

Each statement is a `Prop`, proved in `EinsteinFormal.Nov1915.Proofs` (`theorem eq6 : Eq6` and so
on), so a proof cannot change what is stated.

The hypotheses are those the paper takes for granted, on an open coordinate domain `U`: the g_μν
are continuously differentiable (twice, where second derivatives occur), symmetric, and their
determinant g is nonzero (negative in (6), where √−g occurs).

Not formalized here: the tensor character of the expressions (p. 782 for determinant 1 and (16) are in leg 80, G_im for
arbitrary substitutions in leg 80b); that all covariants formed from the g_μν and their derivatives come from the tensor
(10), and that its contraction G_im is the only one (p. 781).
-/

namespace Einstein1915.Nov4

/-- (6), p. 780:
Σ_s {sτ, s} = ½ Σ_{αs} g^{sα} (∂g_sα/∂x_τ + ∂g_τα/∂x_s − ∂g_sτ/∂x_α) = ½ Σ g^{sα} ∂g_sα/∂x_τ
= ∂(lg √−g)/∂x_τ.
The first sum is printed Σ_σ; it runs over s. `lg` is the natural logarithm. -/
def Eq6 : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det < 0) →
    ∀ x ∈ U, ∀ τ : Fin 4,
      ∑ s, chr g s τ s x
          = 1 / 2 * ∑ α, ∑ s, (g x)⁻¹ s α * (pd (fun y => g y s α) τ x
              + pd (fun y => g y τ α) s x - pd (fun y => g y s τ) α x)
      ∧ 1 / 2 * ∑ α, ∑ s, (g x)⁻¹ s α * (pd (fun y => g y s α) τ x
              + pd (fun y => g y τ α) s x - pd (fun y => g y s τ) α x)
          = 1 / 2 * ∑ α, ∑ s, (g x)⁻¹ s α * pd (fun y => g y s α) τ x
      ∧ 1 / 2 * ∑ α, ∑ s, (g x)⁻¹ s α * pd (fun y => g y s α) τ x
          = pd (fun y => Real.log (Real.sqrt (-(g y).det))) τ x

/-- The first (13), p. 781: {ik, lm} = Σ_ρ g^{kρ} (iρ, lm)
= ∂{il, k}/∂x_m − ∂{im, k}/∂x_l + Σ_ρ [{il, ρ}{ρm, k} − {im, ρ}{ρl, k}],
with (iρ, lm) from (10). -/
def Eq13 : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det ≠ 0) →
    ∀ x ∈ U, ∀ i k l m : Fin 4,
      curly g i k l m x
        = pd (chr g i l k) m x - pd (chr g i m k) l x
          + ∑ ρ, (chr g i l ρ x * chr g ρ m k x - chr g i m ρ x * chr g ρ l k x)

/-- (12) with the second (13), pp. 781–782: G_im = Σ_kl g^{kl} (ik, lm) = {il, lm} = R_im + S_im,
with the sum over l in {il, lm} (printed without Σ) written out, and R_im, S_im of (13a), (13b). -/
def Eq12_13 : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    (∀ y ∈ U, (g y).det ≠ 0) →
    ∀ x ∈ U, ∀ i m : Fin 4,
      ricci g i m x = ∑ l, curly g i l l m x
      ∧ ∑ l, curly g i l l m x = R13a g i m x + S13b g i m x

end Einstein1915.Nov4
