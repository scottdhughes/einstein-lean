import EinsteinFormal.Core.ArithCongr
import EinsteinFormal.Energiesatz1918.Statements55
import EinsteinFormal.Energiesatz1918.Proofs53
import EinsteinFormal.Energiesatz1918.Proofs54
import EinsteinFormal.Grundlage1916.Proofs24

/-!
# Proofs for *Der Energiesatz in der allgemeinen Relativitätstheorie* (1918), (6) and the four-vector, leg 55

The four Props of `Statements55.lean` and a corollary, `eq25_E0`. Each part keeps its own opens.

* The law of (𝔱^ν_σ)₂ (Part L2): the chain rule through the affine map x ↦ A⁻¹(x − b) with no differentiability
  hypothesis (`l2_pd_affine`), g^{μν} of the new field A g^{..} Aᵀ through the *Grundlage*'s `gup_cov2'`
  (`l2_gup_gLin`), √−g′ = √−g/|det A| (`l2_sqrtg_gLin`), the differentiability of √−g g^{μν} where the components of g
  are differentiable and det g < 0 (`l2_gf_diff`), and the laws of ∂g, [μν, α], {μν, τ}, its trace, P, 𝔤^{μν}, 𝔤^{μν}_σ
  and of the right side of (19a) (`l2_pd_gLin`, `l2_br_gLin`, `l2_chr_gLin`, `l2_trchr_gLin`, `l2_Pbr_gLin`,
  `l2_gf_gLin`, `l2_gfd_gLin`, `l2_dG_gLin`), contracted to `t2_gLin`; no symmetry of g is used.
* The rest of `EqLin` (Part L1): √−g′ (`sqrtg_gLin`), the linearity of `ULin` (`ULin_add`), the λ-term (`sum_gLin_dl`,
  `t1_gLin`), 𝔗 with dx′/ds = A dx/ds (`Tfr_gLin`), and `eqLin` with `t2_gLin`.
* The four-vector (Part V): J_σ constant in time for a C¹ complex with (1) vanishing outside a cone R + c|x₄| (through
  leg 53's `eq4` and `eq3_ii`; `jsig_time_const`); the carried complex C¹, conserved and vanishing outside such a cone
  (`ulin_contDiff`, `ulin_conserved`, `ulin_support`, with |det Λ| = 1, Λ⁻¹ = ηΛᵀη and the fourth row's |n_spatial| <
  n₄, `lor_abs_det`, `lor_inverse`, `lor_time_bound`); with Φ = `Real.smoothTransition`, (Φ(n·x + q) − Φ(x₄ + r)) times
  a field vanishing outside the cone has compact support for c < 1 and |n_spatial| < n₄
  (`transition_difference_compactSupport`), so ∫ Φ′(n·x + q) n·j = ∫ Φ′(x₄ + r) j₄ for every conserved j
  (`integral_transition_flux`), the latter is J (Fubini, `integral_transition_time`); the change of variables x′ = Λx +
  b (`integral_lor_affine`, `ulin_at_affine`) gives `eqVec451`.
* (6) (Part S): Λ⁻¹ = ηΛᵀη, J constant from `eqVec451` at Λ = 1, the three formulas; the witness 𝔘⁴₄ = Φ(1 − r²), every
  other component 0, with the boost v = 3/5; `eq6`.
* (25)'s "= E₀" (Part E): a static field with g_i4 = g_4i = 0 is its own image under the reversal of time and under
  translations in time (`eqE0_gTr_reflection`, `eqE0_gTr_translation`), so leg 53's `eqDiag` gives (𝔱⁴_i)₂ = −(𝔱⁴_i)₂ =
  0 (`eqE0_t2_zero`); `eqE0`.

* Further lemmas (Part R): `EqE0` does not state (25)'s chain M = ∫𝔘⁴₄ = J₄ = E₀; `eq25_E0`, the conjunction of leg 54's
  `eq25_J4` and `eqE0`, states it for the complex of a static field with g_i4 = g_4i = 0: J₄ = M and J₁ = J₂ = J₃ = 0 at
  every time, E₀ being p. 451's J₄ in such a choice.

`#print axioms` of each of the four and of `eq25_E0`: `propext`, `Classical.choice`, `Quot.sound` only.
-/

set_option autoImplicit false

namespace Einstein1918.Energiesatz

/-! ## L2: the law of (𝔱^ν_σ)₂ -/

section PartL2

open Matrix Finset MeasureTheory Filter Topology
open Einstein1915.Nov4 (Pt pd)
open Einstein1916.Grundlage (sqrtg gup chr23)
open Einstein1915.Nov4 (br pd_sum pd_const_mul differentiableAt_det differentiableAt_inv)

private lemma l2_contract (A B : Matrix (Fin 4) (Fin 4) ℝ) (h : B * A = 1)
    (u v : Fin 4 → ℝ) :
    (∑ i, (∑ a, A i a * u a) * (∑ b, B b i * v b)) = ∑ a, u a * v a := by
  change (A *ᵥ u) ⬝ᵥ (Bᵀ *ᵥ v) = u ⬝ᵥ v
  rw [Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  exact dotProduct_comm _ _

private lemma l2_contract₂ (A B : Matrix (Fin 4) (Fin 4) ℝ) (h : B * A = 1)
    (U V : Matrix (Fin 4) (Fin 4) ℝ) :
    (∑ i, ∑ j,
      (∑ a, A i a * ∑ b, A j b * U a b) *
      (∑ c, B c i * ∑ d, B d j * V c d)) = ∑ a, ∑ b, U a b * V a b := by
  calc
    _ = ∑ j, ∑ a, (∑ b, A j b * U a b) * (∑ d, B d j * V a d) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      exact l2_contract A B h _ _
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      exact l2_contract A B h _ _

private lemma l2_pd_affine (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.det ≠ 0)
    (b : Pt) (f : Pt → ℝ) (c : Fin 4) (x : Pt) :
    pd (fun z => f (A⁻¹ *ᵥ (z - b))) c x =
      ∑ d, A⁻¹ d c * pd f d (A⁻¹ *ᵥ (x - b)) := by
  let e : Pt ≃L[ℝ] Pt :=
    (Matrix.toLin'OfInv (Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA))
      (Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA))).toContinuousLinearEquiv
  have he (z : Pt) : e z = A⁻¹ *ᵥ z := rfl
  have hf : (fun z => f (A⁻¹ *ᵥ (z - b))) = fun z => (f ∘ e) (z + -b) := by
    funext z
    simp only [Function.comp_apply, he, sub_eq_add_neg]
  have hv : (e : Pt →L[ℝ] Pt) (Pi.single c 1) = ∑ d, A⁻¹ d c • (Pi.single d (1 : ℝ) : Pt) := by
    ext d
    simp [he, Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [pd, hf, fderiv_comp_add_right, ContinuousLinearEquiv.comp_right_fderiv,
    ContinuousLinearMap.comp_apply, hv, map_sum]
  simp only [map_smul, smul_eq_mul, pd, sub_eq_add_neg, he]

private lemma l2_affine_diff (A : Matrix (Fin 4) (Fin 4) ℝ) (b : Pt) (x : Pt) :
    DifferentiableAt ℝ (fun z => A⁻¹ *ᵥ (z - b)) x := by
  exact (Matrix.toLin' A⁻¹).toContinuousLinearMap.differentiableAt.comp x
    (differentiableAt_id.sub (differentiableAt_const b))

private lemma l2_gLin_apply (A : Matrix (Fin 4) (Fin 4) ℝ) (b : Pt)
    (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt) (μ ν : Fin 4) :
    gLin A b g x μ ν = ∑ a, A⁻¹ a μ * ∑ d, A⁻¹ d ν * g (A⁻¹ *ᵥ (x - b)) a d := by
  simp only [gLin, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro d _
  ring

private lemma l2_gup_gLin (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.det ≠ 0) (b : Pt)
    (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt) (μ ν : Fin 4) :
    gup (gLin A b g x) μ ν = ∑ a, A μ a * ∑ d, A ν d * gup (g (A⁻¹ *ᵥ (x - b))) a d := by
  rw [gLin, Einstein1916.Grundlage.gup_cov2' A _ hA]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro d _
  ring

private lemma l2_sqrtg_gLin (A : Matrix (Fin 4) (Fin 4) ℝ) (b : Pt)
    (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt) :
    sqrtg (gLin A b g) x = |A.det|⁻¹ * sqrtg g (A⁻¹ *ᵥ (x - b)) := by
  unfold sqrtg gLin
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
  rw [show -(A⁻¹.det * (g (A⁻¹ *ᵥ (x - b))).det * A⁻¹.det) =
    A⁻¹.det ^ 2 * -(g (A⁻¹ *ᵥ (x - b))).det by ring]
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs, Matrix.det_nonsing_inv,
    Ring.inverse_eq_inv', abs_inv]

private lemma l2_gf_diff (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt)
    (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y)
    (hdet : (g y).det < 0) (μ ν : Fin 4) :
    DifferentiableAt ℝ (fun z => gf g z μ ν) y := by
  have hs : DifferentiableAt ℝ (sqrtg g) y :=
    (differentiableAt_det hg).neg.sqrt (neg_ne_zero.mpr hdet.ne)
  have hi : DifferentiableAt ℝ (fun z => gup (g z) μ ν) y := by
    simp only [Einstein1916.Grundlage.gup_apply]
    exact differentiableAt_inv hg hdet.ne ν μ
  exact hs.mul hi

private lemma l2_pd_gLin (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.det ≠ 0)
    (b : Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt)
    (hg : ∀ μ ν, DifferentiableAt ℝ (fun y => g y μ ν) (A⁻¹ *ᵥ (x - b)))
    (μ ν c : Fin 4) :
    pd (fun z => gLin A b g z μ ν) c x =
      ∑ a, A⁻¹ a μ * ∑ d, A⁻¹ d ν *
        ∑ k, A⁻¹ k c * pd (fun z => g z a d) k (A⁻¹ *ᵥ (x - b)) := by
  have hd (a d : Fin 4) :
      DifferentiableAt ℝ (fun z => g (A⁻¹ *ᵥ (z - b)) a d) x :=
    by simpa only [Function.comp_def] using (hg a d).comp x (l2_affine_diff A b x)
  simp only [l2_gLin_apply]
  have hd₁ (a : Fin 4) : DifferentiableAt ℝ
      (fun z => ∑ d, A⁻¹ d ν * g (A⁻¹ *ᵥ (z - b)) a d) x :=
    DifferentiableAt.fun_sum (fun d _ => (hd a d).const_mul _)
  rw [pd_sum (fun a => (hd₁ a).const_mul (A⁻¹ a μ))]
  apply Finset.sum_congr rfl
  intro a _
  rw [pd_const_mul (hd₁ a), pd_sum (fun d => (hd a d).const_mul (A⁻¹ d ν))]
  arith_congr
  apply Finset.sum_congr rfl
  intro d _
  rw [pd_const_mul (hd a d), l2_pd_affine A hA b (fun z => g z a d) c x]

private lemma l2_swap (u v : Fin 4 → ℝ) (F : Fin 4 → Fin 4 → ℝ) :
    (∑ a, u a * ∑ b, v b * F a b) = ∑ b, v b * ∑ a, u a * F a b := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

private lemma l2_br_gLin (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.det ≠ 0)
    (b : Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt)
    (hg : ∀ μ ν, DifferentiableAt ℝ (fun y => g y μ ν) (A⁻¹ *ᵥ (x - b)))
    (μ ν α : Fin 4) :
    br (gLin A b g) μ ν α x = ∑ a, A⁻¹ a μ * ∑ d, A⁻¹ d ν *
      ∑ k, A⁻¹ k α * br g a d k (A⁻¹ *ᵥ (x - b)) := by
  have h₁ : pd (fun z => gLin A b g z μ α) ν x =
      ∑ a, A⁻¹ a μ * ∑ d, A⁻¹ d ν * ∑ k, A⁻¹ k α *
        pd (fun z => g z a k) d (A⁻¹ *ᵥ (x - b)) := by
    rw [l2_pd_gLin A hA b g x hg]
    apply Finset.sum_congr rfl
    intro a _
    arith_congr
    exact l2_swap _ _ _
  have h₂ : pd (fun z => gLin A b g z ν α) μ x =
      ∑ a, A⁻¹ a μ * ∑ d, A⁻¹ d ν * ∑ k, A⁻¹ k α *
        pd (fun z => g z d k) a (A⁻¹ *ᵥ (x - b)) := by
    rw [l2_pd_gLin A hA b g x hg]
    calc
      _ = ∑ d, A⁻¹ d ν * ∑ a, A⁻¹ a μ * ∑ k, A⁻¹ k α *
          pd (fun z => g z d k) a (A⁻¹ *ᵥ (x - b)) := by
        apply Finset.sum_congr rfl
        intro d _
        arith_congr
        exact l2_swap _ _ _
      _ = _ := l2_swap _ _ _
  unfold br
  rw [h₁, h₂, l2_pd_gLin A hA b g x hg]
  simp only [Finset.mul_sum, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, mul_left_comm]

private lemma l2_gf_gLin (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.det ≠ 0) (b : Pt)
    (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt) (μ ν : Fin 4) :
    gf (gLin A b g) x μ ν = |A.det|⁻¹ *
      ∑ a, A μ a * ∑ d, A ν d * gf g (A⁻¹ *ᵥ (x - b)) a d := by
  simp only [gf, l2_sqrtg_gLin, l2_gup_gLin A hA, Finset.mul_sum,
    mul_assoc, mul_left_comm, mul_comm]

private lemma l2_pd_sum₂ (u v : Fin 4 → ℝ) (F : Fin 4 → Fin 4 → Pt → ℝ)
    (x : Pt) (hF : ∀ a d, DifferentiableAt ℝ (F a d) x) (c : Fin 4) :
    pd (fun z => ∑ a, u a * ∑ d, v d * F a d z) c x =
      ∑ a, u a * ∑ d, v d * pd (F a d) c x := by
  have hd (a : Fin 4) : DifferentiableAt ℝ (fun z => ∑ d, v d * F a d z) x :=
    DifferentiableAt.fun_sum fun d _ => (hF a d).const_mul (v d)
  rw [pd_sum (fun a => (hd a).const_mul (u a))]
  apply Finset.sum_congr rfl
  intro a _
  rw [pd_const_mul (hd a), pd_sum (fun d => (hF a d).const_mul (v d))]
  arith_congr
  apply Finset.sum_congr rfl
  intro d _
  exact pd_const_mul (hF a d) _ _

private lemma l2_gfd_gLin (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.det ≠ 0)
    (b : Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt)
    (hg : ∀ μ ν, DifferentiableAt ℝ (fun y => g y μ ν) (A⁻¹ *ᵥ (x - b)))
    (hdet : (g (A⁻¹ *ᵥ (x - b))).det < 0) (σ μ ν : Fin 4) :
    gfd (gLin A b g) σ x μ ν = |A.det|⁻¹ *
      ∑ a, A μ a * ∑ d, A ν d * ∑ k, A⁻¹ k σ * gfd g k (A⁻¹ *ᵥ (x - b)) a d := by
  have hd (a d : Fin 4) : DifferentiableAt ℝ
      (fun z => gf g (A⁻¹ *ᵥ (z - b)) a d) x := by
    simpa only [Function.comp_def] using
      (l2_gf_diff g _ hg hdet a d).comp x (l2_affine_diff A b x)
  simp only [gfd, l2_gf_gLin A hA]
  rw [pd_const_mul (DifferentiableAt.fun_sum (fun a _ =>
    (DifferentiableAt.fun_sum (fun d _ => (hd a d).const_mul (A ν d))).const_mul (A μ a)))]
  rw [l2_pd_sum₂ _ _ _ x hd σ]
  arith_congr
  apply Finset.sum_congr rfl
  intro a _
  arith_congr
  apply Finset.sum_congr rfl
  intro d _
  arith_congr
  exact l2_pd_affine A hA b (fun z => gf g z a d) σ x

private lemma l2_chr_gLin (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.det ≠ 0)
    (b : Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt)
    (hg : ∀ μ ν, DifferentiableAt ℝ (fun y => g y μ ν) (A⁻¹ *ᵥ (x - b)))
    (μ ν τ : Fin 4) :
    chr23 (gLin A b g) μ ν τ x = ∑ a, A⁻¹ a μ * ∑ d, A⁻¹ d ν *
      ∑ k, A τ k * chr23 g a d k (A⁻¹ *ᵥ (x - b)) := by
  let V : Pt := ∑ a, A⁻¹ a μ • ∑ d, A⁻¹ d ν •
    (fun k => br g a d k (A⁻¹ *ᵥ (x - b)))
  have hv : (fun k => br (gLin A b g) μ ν k x) = (A⁻¹)ᵀ *ᵥ V := by
    ext k
    simp only [V, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul]
    exact l2_br_gLin A hA b g x hg μ ν k
  have hm : A * gup (g (A⁻¹ *ᵥ (x - b))) * Aᵀ * (A⁻¹)ᵀ =
      A * gup (g (A⁻¹ *ᵥ (x - b))) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.transpose_mul,
      Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA), Matrix.transpose_one, Matrix.mul_one]
  change (gup (gLin A b g x) *ᵥ (fun k => br (gLin A b g) μ ν k x)) τ = _
  rw [show gup (gLin A b g x) = A * gup (g (A⁻¹ *ᵥ (x - b))) * Aᵀ from
    Einstein1916.Grundlage.gup_cov2' A _ hA,
    hv, Matrix.mulVec_mulVec, hm]
  simp only [V, Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, ← Matrix.mulVec_mulVec]
  rfl

private lemma l2_mixed_apply (A B M : Matrix (Fin 4) (Fin 4) ℝ) (i j : Fin 4) :
    (A * M * B) i j = ∑ b, B b j * ∑ c, A i c * M c b := by
  simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro c _
  ring

private lemma l2_chr_matrix (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.det ≠ 0)
    (b : Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt)
    (hg : ∀ μ ν, DifferentiableAt ℝ (fun y => g y μ ν) (A⁻¹ *ᵥ (x - b))) (μ : Fin 4) :
    Matrix.of (fun τ ν => chr23 (gLin A b g) μ ν τ x) =
      A * (∑ a, A⁻¹ a μ • Matrix.of (fun τ ν => chr23 g a ν τ (A⁻¹ *ᵥ (x - b)))) * A⁻¹ := by
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  ext τ ν
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, l2_mixed_apply, Matrix.of_apply]
  exact l2_chr_gLin A hA b g x hg μ ν τ

private lemma l2_trace_conj (A B M : Matrix (Fin 4) (Fin 4) ℝ) (h : B * A = 1) :
    (A * M * B).trace = M.trace := by
  rw [Matrix.trace_mul_cycle, h, Matrix.one_mul]

private lemma l2_trace_product (A B M N : Matrix (Fin 4) (Fin 4) ℝ) (h : B * A = 1) :
    ((A * M * B) * (A * N * B)).trace = (M * N).trace := by
  have hm : (A * M * B) * (A * N * B) = A * (M * N) * B := by
    calc
      _ = A * M * (B * A) * N * B := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [h, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hm, l2_trace_conj A B _ h]

private lemma l2_trchr_gLin (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.det ≠ 0)
    (b : Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt)
    (hg : ∀ μ ν, DifferentiableAt ℝ (fun y => g y μ ν) (A⁻¹ *ᵥ (x - b))) (μ : Fin 4) :
    (∑ β, chr23 (gLin A b g) μ β β x) =
      ∑ a, A⁻¹ a μ * ∑ β, chr23 g a β β (A⁻¹ *ᵥ (x - b)) := by
  change (Matrix.of (fun τ ν => chr23 (gLin A b g) μ ν τ x)).trace = _
  rw [l2_chr_matrix A hA b g x hg μ,
    l2_trace_conj A A⁻¹ _ (Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA))]
  simp only [Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
  rfl

private lemma l2_chr_vector (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.det ≠ 0)
    (b : Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt)
    (hg : ∀ μ ν, DifferentiableAt ℝ (fun y => g y μ ν) (A⁻¹ *ᵥ (x - b))) (μ ν : Fin 4) :
    (fun k => chr23 (gLin A b g) μ ν k x) =
      A *ᵥ (∑ a, A⁻¹ a μ • ∑ d, A⁻¹ d ν •
        (fun k => chr23 g a d k (A⁻¹ *ᵥ (x - b)))) := by
  ext k
  simp only [Matrix.mulVec_sum, Matrix.mulVec_smul, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul]
  exact l2_chr_gLin A hA b g x hg μ ν k

private lemma l2_Pbr_eq (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) :
    Pbr g y = ∑ μ, ∑ ν, gup (g y) μ ν *
      ((Matrix.of (fun τ α => chr23 g μ α τ y) *
        Matrix.of (fun τ α => chr23 g ν α τ y)).trace -
        ∑ α, chr23 g μ ν α y * ∑ β, chr23 g α β β y) := by
  have ht (μ ν : Fin 4) :
      (Matrix.of (fun τ α => chr23 g μ α τ y) *
        Matrix.of (fun τ α => chr23 g ν α τ y)).trace =
        ∑ α, ∑ β, chr23 g μ α β y * chr23 g ν β α y := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
    exact Finset.sum_comm
  simp only [ht, Pbr, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib]

private lemma l2_Pbr_gLin (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.det ≠ 0)
    (b : Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt)
    (hg : ∀ μ ν, DifferentiableAt ℝ (fun y => g y μ ν) (A⁻¹ *ᵥ (x - b))) :
    Pbr (gLin A b g) x = Pbr g (A⁻¹ *ᵥ (x - b)) := by
  let y := A⁻¹ *ᵥ (x - b)
  let C : Fin 4 → Matrix (Fin 4) (Fin 4) ℝ := fun μ τ ν => chr23 g μ ν τ y
  let V : Matrix (Fin 4) (Fin 4) ℝ := fun μ ν =>
    (C μ * C ν).trace - ∑ α, chr23 g μ ν α y * (C α).trace
  have hBA : A⁻¹ * A = 1 := Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA)
  have hQ (μ ν : Fin 4) :
      (Matrix.of (fun τ α => chr23 (gLin A b g) μ α τ x) *
        Matrix.of (fun τ α => chr23 (gLin A b g) ν α τ x)).trace =
        ∑ a, A⁻¹ a μ * ∑ d, A⁻¹ d ν * (C a * C d).trace := by
    rw [l2_chr_matrix A hA b g x hg μ, l2_chr_matrix A hA b g x hg ν,
      l2_trace_product A A⁻¹ _ _ hBA]
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    exact l2_swap _ _ _
  have hR (μ ν : Fin 4) :
      (∑ α, chr23 (gLin A b g) μ ν α x * ∑ β, chr23 (gLin A b g) α β β x) =
        ∑ a, A⁻¹ a μ * ∑ d, A⁻¹ d ν *
          ∑ α, chr23 g a d α y * (C α).trace := by
    have ht : (fun α => ∑ β, chr23 (gLin A b g) α β β x) =
        (A⁻¹)ᵀ *ᵥ (fun a => (C a).trace) := by
      ext α
      exact l2_trchr_gLin A hA b g x hg α
    change (fun α => chr23 (gLin A b g) μ ν α x) ⬝ᵥ
      (fun α => ∑ β, chr23 (gLin A b g) α β β x) = _
    rw [l2_chr_vector A hA b g x hg μ ν, ht,
      Matrix.dotProduct_transpose_mulVec, Matrix.mulVec_mulVec, hBA, Matrix.one_mulVec,
      dotProduct_comm]
    simp only [sum_dotProduct, smul_dotProduct, smul_eq_mul]
    rfl
  rw [l2_Pbr_eq, l2_Pbr_eq]
  simp only [hQ, hR, l2_gup_gLin A hA]
  have hv (μ ν : Fin 4) :
      (∑ a, A⁻¹ a μ * ∑ d, A⁻¹ d ν * (C a * C d).trace) -
      (∑ a, A⁻¹ a μ * ∑ d, A⁻¹ d ν *
        ∑ α, chr23 g a d α y * (C α).trace) =
      ∑ a, A⁻¹ a μ * ∑ d, A⁻¹ d ν * V a d := by
    simp only [V, mul_sub, Finset.sum_sub_distrib]
  simp only [hv]
  exact l2_contract₂ A A⁻¹ hBA (gup (g y)) V

private lemma l2_delta (A B : Matrix (Fin 4) (Fin 4) ℝ) (h : A * B = 1) (i j : Fin 4) :
    (∑ k, A i k * B k j) = dl i j := by
  rw [← Matrix.mul_apply, h, Matrix.one_apply]
  rfl

private lemma l2_tensor_delta (A B : Matrix (Fin 4) (Fin 4) ℝ) (h : A * B = 1)
    (u : Fin 4 → ℝ) (μ ν α : Fin 4) :
    (∑ a, B a μ * ∑ d, B d ν * ∑ k, A α k * (u a * dl k d)) =
      (∑ a, B a μ * u a) * dl α ν := by
  have hs (a d : Fin 4) : (∑ k, A α k * (u a * dl k d)) = u a * A α d := by
    simp [dl, mul_comm]
  simp only [hs, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  calc
    _ = (B a μ * u a) * ∑ d, A α d * B d ν := by
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d _
      ring
    _ = _ := by rw [l2_delta A B h α ν]

private lemma l2_tensor_delta' (A B : Matrix (Fin 4) (Fin 4) ℝ) (h : A * B = 1)
    (u : Fin 4 → ℝ) (μ ν α : Fin 4) :
    (∑ a, B a μ * ∑ d, B d ν * ∑ k, A α k * (u d * dl k a)) =
      (∑ d, B d ν * u d) * dl α μ := by
  rw [l2_swap]
  exact l2_tensor_delta A B h u ν μ α

private lemma l2_tensor_linear (B A : Matrix (Fin 4) (Fin 4) ℝ)
    (F H J : Fin 4 → Fin 4 → Fin 4 → ℝ) (r s : ℝ) (μ ν α : Fin 4) :
    (∑ a, B a μ * ∑ d, B d ν * ∑ k, A α k *
      (r * (F a d k + H a d k) - s * J a d k)) =
    r * ((∑ a, B a μ * ∑ d, B d ν * ∑ k, A α k * F a d k) +
      (∑ a, B a μ * ∑ d, B d ν * ∑ k, A α k * H a d k)) -
      s * (∑ a, B a μ * ∑ d, B d ν * ∑ k, A α k * J a d k) := by
  simp only [Finset.mul_sum, mul_add, mul_sub, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, mul_left_comm]

private lemma l2_dG_gLin (κ : ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.det ≠ 0)
    (b : Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt)
    (hg : ∀ μ ν, DifferentiableAt ℝ (fun y => g y μ ν) (A⁻¹ *ᵥ (x - b))) (μ ν α : Fin 4) :
    dG19a κ (gLin A b g) x μ ν α =
      ∑ a, A⁻¹ a μ * ∑ d, A⁻¹ d ν * ∑ k, A α k *
        dG19a κ g (A⁻¹ *ᵥ (x - b)) a d k := by
  have hAB : A * A⁻¹ = 1 := Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA)
  simp only [dG19a]
  rw [l2_tensor_linear]
  rw [l2_tensor_delta A A⁻¹ hAB, l2_tensor_delta' A A⁻¹ hAB]
  rw [l2_trchr_gLin A hA b g x hg μ, l2_trchr_gLin A hA b g x hg ν,
    l2_chr_gLin A hA b g x hg μ ν α]

private lemma l2_exchange (u : Fin 4 → ℝ) (F : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a, ∑ d, ∑ k, u k * F a d k) = ∑ k, u k * ∑ a, ∑ d, F a d k := by
  calc
    _ = ∑ a, ∑ k, ∑ d, u k * F a d k := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.sum_comm
    _ = ∑ k, ∑ a, ∑ d, u k * F a d k := Finset.sum_comm
    _ = _ := by simp only [Finset.mul_sum]

private lemma l2_pair_sums (u v : Fin 4 → ℝ)
    (U V : Fin 4 → Fin 4 → Fin 4 → ℝ) :
    (∑ a, ∑ d, (∑ k, u k * U k a d) * (∑ l, v l * V l a d)) =
      ∑ l, v l * ∑ k, u k * ∑ a, ∑ d, V l a d * U k a d := by
  have hs (a d : Fin 4) : (∑ k, u k * U k a d) * (∑ l, v l * V l a d) =
      ∑ l, v l * ∑ k, u k * (V l a d * U k a d) := by
    rw [Finset.mul_sum]
    simp only [Finset.mul_sum, mul_left_comm, mul_comm]
  simp only [hs]
  rw [l2_exchange]
  apply Finset.sum_congr rfl
  intro l _
  arith_congr
  exact l2_exchange _ _

private lemma l2_dG_gfd (κ : ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.det ≠ 0)
    (b : Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt)
    (hg : ∀ μ ν, DifferentiableAt ℝ (fun y => g y μ ν) (A⁻¹ *ᵥ (x - b)))
    (hdet : (g (A⁻¹ *ᵥ (x - b))).det < 0) (ν σ : Fin 4) :
    (∑ μ, ∑ ρ, dG19a κ (gLin A b g) x μ ρ ν * gfd (gLin A b g) σ x μ ρ) =
      |A.det|⁻¹ * ∑ a, ∑ d, A ν a * A⁻¹ d σ *
        ∑ μ, ∑ ρ, dG19a κ g (A⁻¹ *ᵥ (x - b)) μ ρ a *
          gfd g d (A⁻¹ *ᵥ (x - b)) μ ρ := by
  let U : Matrix (Fin 4) (Fin 4) ℝ := fun a d =>
    ∑ k, A⁻¹ k σ * gfd g k (A⁻¹ *ᵥ (x - b)) a d
  let V : Matrix (Fin 4) (Fin 4) ℝ := fun a d =>
    ∑ l, A ν l * dG19a κ g (A⁻¹ *ᵥ (x - b)) a d l
  calc
    _ = |A.det|⁻¹ * ∑ μ, ∑ ρ,
        (∑ a, A μ a * ∑ d, A ρ d * U a d) *
        (∑ a, A⁻¹ a μ * ∑ d, A⁻¹ d ρ * V a d) := by
      simp only [l2_dG_gLin κ A hA b g x hg, l2_gfd_gLin A hA b g x hg hdet]
      conv_rhs => rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro μ _
      conv_rhs => rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ρ _
      dsimp only [U, V]
      ring
    _ = |A.det|⁻¹ * ∑ a, ∑ d, U a d * V a d := by
      rw [l2_contract₂ A A⁻¹ (Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA))]
    _ = _ := by
      dsimp only [U, V]
      rw [l2_pair_sums]
      simp only [Finset.mul_sum, mul_assoc]

private lemma l2_density_delta (A B : Matrix (Fin 4) (Fin 4) ℝ) (h : A * B = 1)
    (ν σ : Fin 4) :
    (∑ a, ∑ d, A ν a * B d σ * dl a d) = dl ν σ := by
  simp only [dl, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact l2_delta A B h ν σ

/-- The law of (𝔱^ν_σ)₂ under x′ = Ax + b. -/
theorem t2_gLin (κ : ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ) (b : Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt)
    (hA : A.det ≠ 0) (hg : ∀ μ ν, DifferentiableAt ℝ (fun y => g y μ ν) (A⁻¹ *ᵥ (x - b)))
    (hdet : (g (A⁻¹ *ᵥ (x - b))).det < 0) (ν σ : Fin 4) :
    t2 κ (gLin A b g) ν σ x = ULin A b (t2 κ g) ν σ x := by
  have hP : GstarP κ (gLin A b g) x =
      |A.det|⁻¹ * GstarP κ g (A⁻¹ *ᵥ (x - b)) := by
    simp only [GstarP, l2_sqrtg_gLin, l2_Pbr_gLin A hA b g x hg]
    ring
  have hδ := l2_density_delta A A⁻¹
    (Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA)) ν σ
  unfold t2 ULin
  rw [hP, l2_dG_gfd κ A hA b g x hg hdet ν σ]
  have hs : (∑ a, ∑ d, A ν a * A⁻¹ d σ *
      (1 / 2 * (GstarP κ g (A⁻¹ *ᵥ (x - b)) * dl a d -
        ∑ μ, ∑ ρ, dG19a κ g (A⁻¹ *ᵥ (x - b)) μ ρ a *
          gfd g d (A⁻¹ *ᵥ (x - b)) μ ρ))) =
      1 / 2 * (GstarP κ g (A⁻¹ *ᵥ (x - b)) * dl ν σ -
        ∑ a, ∑ d, A ν a * A⁻¹ d σ *
          ∑ μ, ∑ ρ, dG19a κ g (A⁻¹ *ᵥ (x - b)) μ ρ a *
            gfd g d (A⁻¹ *ᵥ (x - b)) μ ρ) := by
    rw [← hδ]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_sub, Finset.sum_sub_distrib,
      mul_assoc, mul_left_comm, mul_comm]
  rw [hs]
  ring

end PartL2

/-! ## L1: the rest of `EqLin` -/

section PartL1

open Matrix Finset MeasureTheory Filter Topology
open Einstein1915.Nov4 (Pt pd)
open Einstein1916.Grundlage (sqrtg gup chr23)

private theorem sqrtg_gLin (A : Matrix (Fin 4) (Fin 4) ℝ) (b : Pt)
    (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt) :
    sqrtg (gLin A b g) x = sqrtg g (A⁻¹ *ᵥ (x - b)) / |A.det| := by
  simp only [sqrtg, gLin, det_mul, det_transpose]
  rw [show -(A⁻¹.det * (g (A⁻¹ *ᵥ (x - b))).det * A⁻¹.det) =
      A⁻¹.det ^ 2 * -(g (A⁻¹ *ᵥ (x - b))).det by ring,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv', abs_inv, div_eq_mul_inv, mul_comm]

private theorem ULin_add (A : Matrix (Fin 4) (Fin 4) ℝ) (b : Pt)
    (F G : Fin 4 → Fin 4 → Pt → ℝ) (ν σ : Fin 4) (x : Pt) :
    ULin A b (fun α β y => F α β y + G α β y) ν σ x =
      ULin A b F ν σ x + ULin A b G ν σ x := by
  simp only [ULin, mul_add, Finset.sum_add_distrib]

private theorem sum_gLin_dl (A : Matrix (Fin 4) (Fin 4) ℝ) (hA : A.det ≠ 0)
    (ν σ : Fin 4) :
    (∑ α, ∑ β, A ν α * A⁻¹ β σ * dl α β) = dl ν σ := by
  calc
    _ = ∑ α, A ν α * A⁻¹ α σ := by simp [dl]
    _ = (A * A⁻¹) ν σ := by rw [Matrix.mul_apply]
    _ = dl ν σ := by
      rw [Matrix.mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA)]
      simp only [Matrix.one_apply, dl]

private theorem t1_gLin (κ lam : ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ) (b : Pt)
    (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt) (hA : A.det ≠ 0) (ν σ : Fin 4) :
    t1 κ lam (gLin A b g) ν σ x = ULin A b (t1 κ lam g) ν σ x := by
  simp only [ULin, t1, GstarL, sqrtg_gLin]
  calc
    _ = |A.det|⁻¹ * ((1 / 2 * (2 * lam / κ *
        sqrtg g (A⁻¹ *ᵥ (x - b)))) * dl ν σ) := by ring
    _ = _ := by
      rw [← sum_gLin_dl A hA ν σ]
      simp only [Finset.mul_sum]
      exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring

private theorem Tfr_gLin (A : Matrix (Fin 4) (Fin 4) ℝ) (b : Pt)
    (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (u : Fin 4 → ℝ) (ρ₀ : ℝ) (x : Pt)
    (hA : A.det ≠ 0) (ν σ : Fin 4) :
    Tfr (gLin A b g) (A *ᵥ u) ρ₀ ν σ x = ULin A b (Tfr g u ρ₀) ν σ x := by
  have hgu : gLin A b g x *ᵥ (A *ᵥ u) =
      (A⁻¹)ᵀ *ᵥ (g (A⁻¹ *ᵥ (x - b)) *ᵥ u) := by
    simp only [gLin, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul A (isUnit_iff_ne_zero.mpr hA), Matrix.mul_one]
  unfold ULin Tfr
  rw [sqrtg_gLin]
  change sqrtg g (A⁻¹ *ᵥ (x - b)) / |A.det| *
      (gLin A b g x *ᵥ (A *ᵥ u)) σ * (A *ᵥ u) ν * ρ₀ =
    |A.det|⁻¹ * ∑ α, ∑ β, A ν α * A⁻¹ β σ *
      (sqrtg g (A⁻¹ *ᵥ (x - b)) * (g (A⁻¹ *ᵥ (x - b)) *ᵥ u) β * u α * ρ₀)
  rw [hgu]
  change sqrtg g (A⁻¹ *ᵥ (x - b)) / |A.det| *
      (∑ β, A⁻¹ β σ * (g (A⁻¹ *ᵥ (x - b)) *ᵥ u) β) *
      (∑ α, A ν α * u α) * ρ₀ = _
  simp only [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring

/-- "Da die 𝔘^ν_σ für lineare Substitutionen Tensorcharakter haben" (p. 454). -/
theorem eqLin : EqLin := by
  intro κ lam ρ₀ A b g T u x hA hg hdet
  refine ⟨sqrtg_gLin A b g x, ?_⟩
  intro ν σ
  have h1 := t1_gLin κ lam A b g x hA ν σ
  have h2 := t2_gLin κ A b g x hA hg hdet ν σ
  have hT := Tfr_gLin A b g u ρ₀ x hA ν σ
  refine ⟨h1, h2, hT, ?_, ?_⟩
  · change ULin A b T ν σ x + t1 κ lam (gLin A b g) ν σ x +
        t2 κ (gLin A b g) ν σ x =
      ULin A b (fun α β y => T α β y + t1 κ lam g α β y + t2 κ g α β y) ν σ x
    rw [h1, h2, ULin_add, ULin_add]
  · change Tfr (gLin A b g) (A *ᵥ u) ρ₀ ν σ x + t1 κ lam (gLin A b g) ν σ x +
        t2 κ (gLin A b g) ν σ x =
      ULin A b (fun α β y => Tfr g u ρ₀ α β y + t1 κ lam g α β y + t2 κ g α β y) ν σ x
    rw [hT, h1, h2, ULin_add, ULin_add]

end PartL1

/-! ## V: the four-vector -/

section PartV

open Matrix Finset MeasureTheory Filter Topology
open Einstein1915.Nov4 (Pt pd)
open Einstein1916.Grundlage (sqrtg gup chr23)

theorem continuous_rad3 : Continuous rad3 := by
  unfold rad3
  fun_prop

theorem norm_le_rad3_pt3 (ξ : Fin 3 → ℝ) (t : ℝ) : ‖ξ‖ ≤ rad3 (pt3 ξ t) := by
  have h := norm_sq_le_qξ ξ
  have hs : rad3 (pt3 ξ t) ^ 2 = qξ ξ := by
    simpa [rad3, pt3, qξ] using Real.sq_sqrt (qξ_nonneg ξ)
  have hn : 0 ≤ rad3 (pt3 ξ t) := Real.sqrt_nonneg _
  nlinarith [norm_nonneg ξ]

theorem continuous_pd_of_contDiff {f : Pt → ℝ} (hf : ContDiff ℝ 1 f) (j : Fin 4) :
    Continuous (pd f j) :=
  (hf.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem pd_zero_outside_cone (f : Pt → ℝ) (R c : ℝ)
    (hsupp : ∀ x, R + c * |x 3| < rad3 x → f x = 0) (j : Fin 4) (x : Pt)
    (hx : R + c * |x 3| < rad3 x) : pd f j x = 0 := by
  have ho : IsOpen {z : Pt | R + c * |z 3| < rad3 z} :=
    isOpen_lt (by fun_prop) continuous_rad3
  have he : f =ᶠ[𝓝 x] (fun _ => 0) := by
    filter_upwards [ho.mem_nhds hx] with z hz
    exact hsupp z hz
  rw [Einstein1915.Nov4.pd_eq_of_eventuallyEq he]
  exact Einstein1915.Nov4.pd_const 0 j

theorem slice_compactSupport_of_cone (f : Pt → ℝ) (R c : ℝ)
    (hsupp : ∀ x, R + c * |x 3| < rad3 x → f x = 0) (t : ℝ) :
    HasCompactSupport (fun ξ => f (pt3 ξ t)) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Fin 3 → ℝ) (R + c * |t|))
  intro ξ hξ
  have hξ' : R + c * |t| < ‖ξ‖ := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hξ
  apply hsupp
  simpa [pt3] using hξ'.trans_le (norm_le_rad3_pt3 ξ t)

theorem slice_integrable_of_cone (f : Pt → ℝ) (R c : ℝ) (hf : Continuous f)
    (hsupp : ∀ x, R + c * |x 3| < rad3 x → f x = 0) (t : ℝ) :
    Integrable (fun ξ => f (pt3 ξ t)) :=
  (hf.comp (continuous_pt3 t)).integrable_of_hasCompactSupport
    (slice_compactSupport_of_cone f R c hsupp t)

/-- J_σ does not depend on the time, for a C¹ complex with (1) whose cuts with x₄ = t lie in balls of radius R + c|t|. -/
theorem jsig_time_const (U : Fin 4 → Fin 4 → Pt → ℝ) (R c : ℝ) (hU : ∀ ν σ, ContDiff ℝ 1 (U ν σ))
    (h1 : ∀ σ x, ∑ ν, pd (U ν σ) ν x = 0) (hc : 0 ≤ c)
    (hsupp : ∀ ν σ x, R + c * |x 3| < rad3 x → U ν σ x = 0) (σ : Fin 4) (t t' : ℝ) :
    Jsig U Set.univ σ t = Jsig U Set.univ σ t' := by
  let T := |t| + |t'| + 1
  let S := |R| + c * T + 1
  have hT : 0 < T := by dsimp [T]; positivity
  have ht : t ∈ Set.Ioo (-T) T := by
    dsimp [T]
    constructor <;> linarith [le_abs_self t, neg_abs_le t, abs_nonneg t']
  have ht' : t' ∈ Set.Ioo (-T) T := by
    dsimp [T]
    constructor <;> linarith [le_abs_self t', neg_abs_le t', abs_nonneg t]
  have hf (ν : Fin 4) (s : ℝ) : Integrable (fun ξ => U ν σ (pt3 ξ s)) :=
    slice_integrable_of_cone _ R c (hU ν σ).continuous (hsupp ν σ) s
  have hdf (ν j : Fin 4) (s : ℝ) : Integrable (fun ξ => pd (U ν σ) j (pt3 ξ s)) :=
    slice_integrable_of_cone _ R c (continuous_pd_of_contDiff (hU ν σ) j)
      (fun x hx => pd_zero_outside_cone _ R c (hsupp ν σ) j x hx) s
  have hcont : Continuous (fun p : (Fin 3 → ℝ) × ℝ => pd (U 3 σ) 3 (pt3 p.1 p.2)) := by
    apply (continuous_pd_of_contDiff (hU 3 σ) 3).comp
    unfold pt3
    fun_prop
  obtain ⟨M, hM⟩ := ((isCompact_closedBall (0 : Fin 3 → ℝ) S).prod
    (isCompact_Icc : IsCompact (Set.Icc (-T) T))).exists_bound_of_continuousOn hcont.continuousOn
  have hdom : ∀ ξ : Fin 3 → ℝ, ∀ s ∈ Set.Ioo (-T) T,
      |pd (U 3 σ) 3 (pt3 ξ s)| ≤
        (Metric.closedBall (0 : Fin 3 → ℝ) S).indicator (fun _ => M) ξ := by
    intro ξ s hs
    by_cases hξ : ξ ∈ Metric.closedBall (0 : Fin 3 → ℝ) S
    · rw [Set.indicator_of_mem hξ]
      exact (Real.norm_eq_abs _ ▸ hM (ξ, s) ⟨hξ, ⟨hs.1.le, hs.2.le⟩⟩)
    · rw [Set.indicator_of_notMem hξ]
      have hξ' : S < ‖ξ‖ := by
        simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hξ
      have hst : |s| ≤ T := (abs_le).2 ⟨hs.1.le, hs.2.le⟩
      have hb : R + c * |s| < rad3 (pt3 ξ s) := by
        have hc' := mul_le_mul_of_nonneg_left hst hc
        have hn := norm_le_rad3_pt3 ξ s
        dsimp [S] at hξ'
        linarith [le_abs_self R]
      have hz := pd_zero_outside_cone _ R c (hsupp 3 σ) 3 (pt3 ξ s) (by simpa [pt3] using hb)
      rw [hz, abs_zero]
  apply eq4 U Set.univ (Set.Ioo (-T) T) σ MeasurableSet.univ isOpen_Ioo isPreconnected_Ioo
    ?_ t ht t' ht'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro ξ _ s _
    exact ⟨fun ν => (hU ν σ).differentiable one_ne_zero _, h1 σ _⟩
  · intro s _
    exact eq3_ii U σ s (fun i ξ => (hU _ σ).differentiable one_ne_zero _)
      (fun i => hf _ s) (fun i => hdf _ _ s)
  · intro s _
    simpa only [IntegrableOn, Measure.restrict_univ] using hf 3 s
  · intro s _
    exact ((continuous_pd_of_contDiff (hU 3 σ) 3).comp (continuous_pt3 s)).aestronglyMeasurable
  · refine ⟨(Metric.closedBall (0 : Fin 3 → ℝ) S).indicator (fun _ => M), ?_, ?_⟩
    · rw [IntegrableOn, Measure.restrict_univ]
      exact (integrable_indicator_iff measurableSet_closedBall).2
        (integrableOn_const (isCompact_closedBall (0 : Fin 3 → ℝ) S).measure_lt_top.ne)
    · intro ξ _ s hs
      exact hdom ξ s hs

/-- The carried complex is C¹. -/
theorem ulin_contDiff (Λ : Matrix (Fin 4) (Fin 4) ℝ) (b : Pt) (U : Fin 4 → Fin 4 → Pt → ℝ)
    (hU : ∀ ν σ, ContDiff ℝ 1 (U ν σ)) (ν σ : Fin 4) : ContDiff ℝ 1 (ULin Λ b U ν σ) := by
  unfold ULin
  apply contDiff_const.mul
  apply ContDiff.sum
  intro α _
  apply ContDiff.sum
  intro β _
  apply contDiff_const.mul
  apply (hU α β).comp
  apply contDiff_pi.2
  intro i
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

theorem pd_comp_matrix (A : Matrix (Fin 4) (Fin 4) ℝ) (b : Pt) (f : Pt → ℝ)
    (c : Fin 4) (x : Pt) (hf : DifferentiableAt ℝ f (A *ᵥ (x - b))) :
    pd (fun z => f (A *ᵥ (z - b))) c x =
      ∑ d, A d c * pd f d (A *ᵥ (x - b)) := by
  let L : Pt →L[ℝ] Pt := A.mulVecLin.toContinuousLinearMap
  have he : (fun z => f (A *ᵥ (z - b))) = fun z => (f ∘ L) (z + -b) := rfl
  rw [pd, he, fderiv_comp_add_right]
  change fderiv ℝ (f ∘ L) (x - b) (Pi.single c 1) = _
  rw [fderiv_comp (x - b) (show DifferentiableAt ℝ f (L (x - b)) from hf)
      L.differentiableAt, ContinuousLinearMap.comp_apply]
  rw [L.fderiv]
  change fderiv ℝ f (A *ᵥ (x - b)) (A *ᵥ Pi.single c 1) = _
  rw [Matrix.mulVec_single_one, pi_eq_sum_univ' (A.col c), map_sum]
  simp only [map_smul, smul_eq_mul, pd, Matrix.col_apply]

/-- The carried complex satisfies (1). -/
theorem ulin_conserved (Λ : Matrix (Fin 4) (Fin 4) ℝ) (b : Pt) (U : Fin 4 → Fin 4 → Pt → ℝ) (hdet : Λ.det ≠ 0)
    (hU : ∀ ν σ, ContDiff ℝ 1 (U ν σ)) (h1 : ∀ σ x, ∑ ν, pd (U ν σ) ν x = 0) (σ : Fin 4) (x : Pt) :
    ∑ ν, pd (ULin Λ b U ν σ) ν x = 0 := by
  have hd (α β : Fin 4) : DifferentiableAt ℝ (fun z => U α β (Λ⁻¹ *ᵥ (z - b))) x := by
    apply ((hU α β).differentiable one_ne_zero _).comp
    exact (Λ⁻¹.mulVecLin.toContinuousLinearMap.differentiableAt).comp x
      ((differentiableAt_id).sub_const b)
  have hp (ν : Fin 4) : pd (ULin Λ b U ν σ) ν x =
      |Λ.det|⁻¹ * ∑ α, ∑ β, Λ ν α * Λ⁻¹ β σ *
        ∑ d, Λ⁻¹ d ν * pd (U α β) d (Λ⁻¹ *ᵥ (x - b)) := by
    unfold ULin
    rw [pd_cmul, Einstein1915.Nov4.pd_sum (fun α =>
      DifferentiableAt.fun_sum fun β _ => (hd α β).const_mul _)]
    arith_congr
    apply Finset.sum_congr rfl
    intro α _
    rw [Einstein1915.Nov4.pd_sum (fun β => (hd α β).const_mul _)]
    apply Finset.sum_congr rfl
    intro β _
    rw [pd_cmul, pd_comp_matrix _ _ _ _ _ ((hU α β).differentiable one_ne_zero _)]
  simp_rw [hp]
  rw [← Finset.mul_sum]
  suffices h : (∑ ν, ∑ α, ∑ β, Λ ν α * Λ⁻¹ β σ *
      ∑ d, Λ⁻¹ d ν * pd (U α β) d (Λ⁻¹ *ᵥ (x - b))) = 0 by rw [h, mul_zero]
  have hi (d α : Fin 4) : (∑ ν, Λ⁻¹ d ν * Λ ν α) = if d = α then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.one_apply] using
      congrFun (congrFun (Matrix.nonsing_inv_mul Λ (isUnit_iff_ne_zero.mpr hdet)) d) α
  calc
    _ = ∑ α, ∑ β, ∑ d, (∑ ν, Λ⁻¹ d ν * Λ ν α) *
        (Λ⁻¹ β σ * pd (U α β) d (Λ⁻¹ *ᵥ (x - b))) := by
      simp only [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro α _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro β _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d _
      apply Finset.sum_congr rfl
      intro ν _
      ring
    _ = ∑ α, ∑ β, Λ⁻¹ β σ * pd (U α β) α (Λ⁻¹ *ᵥ (x - b)) := by
      simp [hi, eq_comm]
    _ = ∑ β, Λ⁻¹ β σ * ∑ α, pd (U α β) α (Λ⁻¹ *ᵥ (x - b)) := by
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = 0 := by simp only [h1, mul_zero, Finset.sum_const_zero]

theorem etaG_sq : etaG * etaG = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [etaG, Matrix.mul_apply, Fin.sum_univ_four]

theorem lor_det_sq (Λ : Matrix (Fin 4) (Fin 4) ℝ) (hL : Lor Λ) : Λ.det ^ 2 = 1 := by
  have h := congrArg Matrix.det hL.1
  have he : etaG.det = -1 := by
    norm_num [etaG, Matrix.det_diagonal, Fin.prod_univ_four]
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, he] at h
  nlinarith

theorem lor_det_ne_zero (Λ : Matrix (Fin 4) (Fin 4) ℝ) (hL : Lor Λ) : Λ.det ≠ 0 := by
  have h := lor_det_sq Λ hL
  intro hz
  rw [hz] at h
  norm_num at h

theorem lor_abs_det (Λ : Matrix (Fin 4) (Fin 4) ℝ) (hL : Lor Λ) : |Λ.det| = 1 := by
  have h := lor_det_sq Λ hL
  nlinarith [abs_nonneg Λ.det, sq_abs Λ.det]

theorem lor_inverse (Λ : Matrix (Fin 4) (Fin 4) ℝ) (hL : Lor Λ) :
    Λ⁻¹ = etaG * Λᵀ * etaG := by
  apply Matrix.inv_eq_left_inv
  calc
    _ = etaG * (Λᵀ * etaG * Λ) := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hL.1, etaG_sq]

theorem lor_mul_eta_transpose (Λ : Matrix (Fin 4) (Fin 4) ℝ) (hL : Lor Λ) :
    Λ * etaG * Λᵀ = etaG := by
  have h := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℝ => A * etaG)
    (Matrix.mul_nonsing_inv Λ (isUnit_iff_ne_zero.mpr (lor_det_ne_zero Λ hL)))
  rw [lor_inverse Λ hL] at h
  simpa only [Matrix.mul_assoc, etaG_sq, Matrix.mul_one, Matrix.one_mul] using h

theorem lor_time_row (Λ : Matrix (Fin 4) (Fin 4) ℝ) (hL : Lor Λ) :
    Λ 3 3 ^ 2 = 1 + (Λ 3 0 ^ 2 + Λ 3 1 ^ 2 + Λ 3 2 ^ 2) := by
  have h := congrFun (congrFun (lor_mul_eta_transpose Λ hL) 3) 3
  norm_num [etaG, Matrix.mul_apply, Fin.sum_univ_four] at h
  nlinarith

theorem rad3_sq (x : Pt) : rad3 x ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 :=
  Real.sq_sqrt (by positivity)

theorem abs_coord_le_rad3 (x : Pt) (i : Fin 3) : |x (Fin.castSucc i)| ≤ rad3 x := by
  apply Real.abs_le_sqrt
  fin_cases i <;> dsimp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]

theorem abs_spatial_dot_le (v x : Pt) :
    |∑ i : Fin 3, v (Fin.castSucc i) * x (Fin.castSucc i)| ≤ rad3 v * rad3 x := by
  have hn : 0 ≤ rad3 v * rad3 x := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  apply abs_le_of_sq_le_sq _ hn
  rw [mul_pow, rad3_sq, rad3_sq]
  simpa [Fin.sum_univ_three] using
    sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3))
      (fun i => v (Fin.castSucc i)) (fun i => x (Fin.castSucc i))

theorem norm_le_rad3_add_time (x : Pt) : ‖x‖ ≤ rad3 x + |x 3| := by
  have hn : 0 ≤ rad3 x := Real.sqrt_nonneg _
  apply (pi_norm_le_iff_of_nonneg (add_nonneg hn (abs_nonneg _))).2
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · change ‖x 3‖ ≤ rad3 x + |x 3|
    rw [Real.norm_eq_abs]
    linarith
  · rw [Real.norm_eq_abs]
    exact (abs_coord_le_rad3 x j).trans (le_add_of_nonneg_right (abs_nonneg _))

theorem rad3_le_three_norm (x : Pt) : rad3 x ≤ 3 * ‖x‖ := by
  have h0 := norm_le_pi_norm x (0 : Fin 4)
  have h1 := norm_le_pi_norm x (1 : Fin 4)
  have h2 := norm_le_pi_norm x (2 : Fin 4)
  rw [Real.norm_eq_abs] at h0 h1 h2
  have h0' : x 0 ^ 2 ≤ ‖x‖ ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (x 0)) h0 2
  have h1' : x 1 ^ 2 ≤ ‖x‖ ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (x 1)) h1 2
  have h2' : x 2 ^ 2 ≤ ‖x‖ ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg (x 2)) h2 2
  have hs := rad3_sq x
  have hn : 0 ≤ rad3 x := Real.sqrt_nonneg _
  nlinarith [norm_nonneg x]

theorem lor_time_bound (Λ : Matrix (Fin 4) (Fin 4) ℝ) (hL : Lor Λ) :
    rad3 (Λ 3) < Λ 3 3 := by
  have hs := rad3_sq (Λ 3)
  have hr := lor_time_row Λ hL
  have hn : 0 ≤ rad3 (Λ 3) := Real.sqrt_nonneg _
  nlinarith [hL.2]

/-- The carried complex vanishes outside a set whose cuts with x′₄ = t′ lie in balls of radius R′ + c′|t′|. -/
theorem ulin_support (U : Fin 4 → Fin 4 → Pt → ℝ) (Λ : Matrix (Fin 4) (Fin 4) ℝ) (b : Pt) (R c : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hsupp : ∀ ν σ x, R + c * |x 3| < rad3 x → U ν σ x = 0) (hL : Lor Λ) :
    ∃ R' c' : ℝ, 0 ≤ c' ∧ ∀ ν σ x, R' + c' * |x 3| < rad3 x → ULin Λ b U ν σ x = 0 := by
  let s := rad3 (Λ 3)
  let D := Λ 3 3 - s * c
  let B := |b 3| + s * |R|
  let L : Pt →L[ℝ] Pt := Λ.mulVecLin.toContinuousLinearMap
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hD : 0 < D := by
    have hsc : s * c ≤ s := mul_le_of_le_one_right hs hc1.le
    have hsn := lor_time_bound Λ hL
    dsimp [D, s] at *
    linarith
  refine ⟨3 * (‖L‖ * (|R| + (c + 1) * (B / D)) + ‖b‖),
    3 * ‖L‖ * (c + 1) / D, by positivity, ?_⟩
  intro ν σ x hx
  let y := Λ⁻¹ *ᵥ (x - b)
  have hxy : Λ *ᵥ y = x - b := by
    dsimp [y]
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv Λ
      (isUnit_iff_ne_zero.mpr (lor_det_ne_zero Λ hL)), Matrix.one_mulVec]
  have hy : R + c * |y 3| < rad3 y := by
    by_contra h
    have hyr : rad3 y ≤ R + c * |y 3| := le_of_not_gt h
    have hdot := abs_spatial_dot_le (Λ 3) y
    have he : (Λ *ᵥ y) 3 - (∑ i : Fin 3, Λ 3 (Fin.castSucc i) * y (Fin.castSucc i)) =
        Λ 3 3 * y 3 := by
      simp only [Matrix.mulVec, dotProduct, sum_four_split]
      ring
    have ha := abs_sub ((Λ *ᵥ y) 3)
      (∑ i : Fin 3, Λ 3 (Fin.castSucc i) * y (Fin.castSucc i))
    rw [he, abs_mul, abs_of_pos hL.2, hxy] at ha
    have hb : |(x - b) 3| ≤ |x 3| + |b 3| := abs_sub _ _
    have htime : |y 3| ≤ B / D + |x 3| / D := by
      rw [← add_div, le_div_iff₀ hD]
      have hmul := mul_le_mul_of_nonneg_left hyr hs
      have hR := mul_le_mul_of_nonneg_left (le_abs_self R) hs
      dsimp [D, B, s] at *
      nlinarith
    have hnorm : ‖y‖ ≤ |R| + (c + 1) * (B / D + |x 3| / D) := by
      have hn := norm_le_rad3_add_time y
      have ht := mul_le_mul_of_nonneg_left htime (by linarith : 0 ≤ c + 1)
      nlinarith [le_abs_self R]
    have hxnorm : ‖x‖ ≤ ‖L‖ * ‖y‖ + ‖b‖ := by
      have he' : x = L y + b := by
        change x = Λ *ᵥ y + b
        rw [hxy, sub_add_cancel]
      calc
        ‖x‖ = ‖L y + b‖ := congrArg norm he'
        _ ≤ ‖L y‖ + ‖b‖ := norm_add_le _ _
        _ ≤ ‖L‖ * ‖y‖ + ‖b‖ := add_le_add (L.le_opNorm y) le_rfl
    have hr : rad3 x ≤ 3 * (‖L‖ * (|R| + (c + 1) * (B / D)) + ‖b‖) +
        3 * ‖L‖ * (c + 1) / D * |x 3| := by
      calc
        rad3 x ≤ 3 * ‖x‖ := rad3_le_three_norm x
        _ ≤ 3 * (‖L‖ * ‖y‖ + ‖b‖) := mul_le_mul_of_nonneg_left hxnorm (by norm_num)
        _ ≤ 3 * (‖L‖ * (|R| + (c + 1) * (B / D + |x 3| / D)) + ‖b‖) := by
          gcongr
        _ = _ := by ring
    exact (not_le_of_gt hx) hr
  unfold ULin
  change |Λ.det|⁻¹ * (∑ α, ∑ β, Λ ν α * Λ⁻¹ β σ * U α β y) = 0
  simp only [hsupp _ _ y hy, mul_zero, Finset.sum_const_zero]

theorem integral_pd_compactSupport (f : Pt → ℝ) (hf : ContDiff ℝ 1 f)
    (hs : HasCompactSupport f) (j : Fin 4) : ∫ x, pd f j x = 0 := by
  have hi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hs
  have hdi : Integrable (pd f j) := (continuous_pd_of_contDiff hf j).integrable_of_hasCompactSupport
    (hs.fderiv_apply ℝ (Pi.single j 1))
  have h := integral_bilinear_hasLineDerivAt_right_eq_neg_left_of_integrable (μ := volume)
    (f := fun _ : Pt => (1 : ℝ)) (f' := fun _ => (0 : ℝ))
    (g := f) (g' := pd f j) (v := Pi.single j 1) (B := ContinuousLinearMap.mul ℝ ℝ)
    (by simp) (by simpa using hdi) (by simpa using hi)
    (fun x _ => by rw [HasLineDerivAt]; exact hasDerivAt_const _ _)
    (fun x _ => (hf.differentiable one_ne_zero x).hasFDerivAt.hasLineDerivAt _)
  simpa using h

theorem transition_deriv_zero (x : ℝ) (hx : x ∉ Set.Icc (0 : ℝ) 1) :
    deriv Real.smoothTransition x = 0 := by
  by_cases h : x < 0
  · have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => 0) := by
      filter_upwards [isOpen_Iio.mem_nhds h] with y hy
      exact Real.smoothTransition.zero_of_nonpos hy.le
    rw [he.deriv_eq]
    simp
  · have h' : 1 < x := by simp only [Set.mem_Icc, not_and_or, not_le] at hx; rcases hx with hx | hx <;> linarith
    have he : Real.smoothTransition =ᶠ[𝓝 x] (fun _ => 1) := by
      filter_upwards [lt_mem_nhds h'] with y hy
      exact Real.smoothTransition.one_of_one_le hy.le
    rw [he.deriv_eq]
    simp

theorem transition_deriv_compactSupport : HasCompactSupport (deriv Real.smoothTransition) :=
  HasCompactSupport.intro isCompact_Icc transition_deriv_zero

theorem integral_transition_deriv : ∫ s : ℝ, deriv Real.smoothTransition s = 1 := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero transition_deriv_zero,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hd : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ => (hd.differentiable one_ne_zero s).hasDerivAt)
    ((hd.continuous_deriv le_rfl).intervalIntegrable 0 1)]
  simp

theorem cone_mul_compactSupport (f a : Pt → ℝ) (R c T : ℝ) (hc : 0 ≤ c)
    (hf : ∀ x, R + c * |x 3| < rad3 x → f x = 0)
    (ha : ∀ x, rad3 x ≤ R + c * |x 3| → T < |x 3| → a x = 0) :
    HasCompactSupport (fun x => a x * f x) := by
  apply HasCompactSupport.intro (isCompact_closedBall (0 : Pt) (|R| + (c + 1) * |T|))
  intro x hx
  by_cases hs : R + c * |x 3| < rad3 x
  · rw [hf x hs, mul_zero]
  · have hr : rad3 x ≤ R + c * |x 3| := le_of_not_gt hs
    have ht : T < |x 3| := by
      by_contra ht
      have htime : |x 3| ≤ |T| := (le_of_not_gt ht).trans (le_abs_self T)
      have hn := norm_le_rad3_add_time x
      have hm := mul_le_mul_of_nonneg_left htime (by linarith : 0 ≤ c + 1)
      have hx' : |R| + (c + 1) * |T| < ‖x‖ := by
        simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hx
      nlinarith [le_abs_self R]
    rw [ha x hr ht, zero_mul]

theorem pd_affine_scalar (n : Pt) (q : ℝ) (j : Fin 4) (x : Pt) :
    pd (fun z => (∑ a, n a * z a) + q) j x = n j := by
  let L : Pt →L[ℝ] ℝ := ∑ a, n a • ContinuousLinearMap.proj a
  have he : (fun z => (∑ a, n a * z a) + q) = fun z => L z + q := by
    funext z
    simp [L]
  rw [pd, he, fderiv_add_const, L.fderiv]
  simp [L, Pi.single_apply, eq_comm]

set_option maxHeartbeats 1000000 in
theorem pd_transition_affine (n : Pt) (q : ℝ) (j : Fin 4) (x : Pt) :
    pd (fun z => Real.smoothTransition ((∑ a, n a * z a) + q)) j x =
      deriv Real.smoothTransition ((∑ a, n a * x a) + q) * n j := by
  have hf : DifferentiableAt ℝ (fun z : Pt => (∑ a, n a * z a) + q) x := by fun_prop
  have hΦ : DifferentiableAt ℝ Real.smoothTransition ((∑ a, n a * x a) + q) :=
    Real.smoothTransition.contDiffAt.differentiableAt one_ne_zero
  unfold pd
  rw [fderiv_fun_comp x hΦ hf, ContinuousLinearMap.comp_apply, fderiv_eq_deriv_mul]
  change deriv Real.smoothTransition ((∑ a, n a * x a) + q) *
    pd (fun z => (∑ a, n a * z a) + q) j x = _
  rw [pd_affine_scalar]

theorem cone_time_coefficient_pos (n : Pt) (c : ℝ) (hn : rad3 n < n 3) (hc : c < 1) :
    0 < n 3 - rad3 n * c := by
  have hs : 0 ≤ rad3 n := Real.sqrt_nonneg _
  have hsc := mul_le_of_le_one_right hs hc.le
  linarith

theorem dot_time_lower (n x : Pt) (hn : 0 ≤ n 3) :
    n 3 * |x 3| ≤ |∑ a, n a * x a| + rad3 n * rad3 x := by
  have hdot := abs_spatial_dot_le n x
  have he : (∑ a, n a * x a) - (∑ i : Fin 3, n (Fin.castSucc i) * x (Fin.castSucc i)) =
      n 3 * x 3 := by rw [sum_four_split]; ring
  have ha := abs_sub (∑ a, n a * x a)
    (∑ i : Fin 3, n (Fin.castSucc i) * x (Fin.castSucc i))
  rw [he, abs_mul, abs_of_nonneg hn] at ha
  linarith

theorem transition_weight_compactSupport (f : Pt → ℝ) (n : Pt) (R c q : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hn : rad3 n < n 3)
    (hf : ∀ x, R + c * |x 3| < rad3 x → f x = 0) :
    HasCompactSupport (fun x => deriv Real.smoothTransition ((∑ a, n a * x a) + q) * f x) := by
  let T := (1 + |q| + rad3 n * |R|) / (n 3 - rad3 n * c)
  have hD := cone_time_coefficient_pos n c hn hc1
  have hs : 0 ≤ rad3 n := Real.sqrt_nonneg _
  apply cone_mul_compactSupport f _ R c T hc0 hf
  intro x hx ht
  apply transition_deriv_zero
  intro harg
  have hn0 : 0 ≤ n 3 := hs.trans hn.le
  have hl := dot_time_lower n x hn0
  have hb : |∑ a, n a * x a| ≤ 1 + |q| := by
    have ha : |(∑ a, n a * x a) + q| ≤ 1 := abs_le.2 ⟨by linarith [harg.1], harg.2⟩
    have hsub := abs_sub ((∑ a, n a * x a) + q) q
    simp only [add_sub_cancel_right] at hsub
    linarith
  have hm := mul_le_mul_of_nonneg_left hx hs
  have hR := mul_le_mul_of_nonneg_left (le_abs_self R) hs
  have htime : |x 3| ≤ T := by
    dsimp [T]
    rw [le_div_iff₀ hD]
    nlinarith
  exact (not_le_of_gt ht) htime

theorem transition_difference_compactSupport (f : Pt → ℝ) (n : Pt) (R c q r : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hn : rad3 n < n 3)
    (hf : ∀ x, R + c * |x 3| < rad3 x → f x = 0) :
    HasCompactSupport (fun x =>
      (Real.smoothTransition ((∑ a, n a * x a) + q) - Real.smoothTransition (x 3 + r)) * f x) := by
  let A := (1 + |q| + rad3 n * |R|) / (n 3 - rad3 n * c)
  let T := A + (1 + |r|)
  have hs : 0 ≤ rad3 n := Real.sqrt_nonneg _
  have hD := cone_time_coefficient_pos n c hn hc1
  have hA : 0 ≤ A := by dsimp [A]; positivity
  apply cone_mul_compactSupport f _ R c T hc0 hf
  intro x hx ht
  have ha : A < |x 3| := by dsimp [T] at ht; linarith [abs_nonneg r]
  have hr : 1 + |r| < |x 3| := by dsimp [T] at ht; linarith
  have ha' : 1 + |q| + rad3 n * |R| < (n 3 - rad3 n * c) * |x 3| := by
    simpa only [mul_comm] using (div_lt_iff₀ hD).1 ha
  have hdot := abs_spatial_dot_le n x
  have he : (∑ a, n a * x a) =
      (∑ i : Fin 3, n (Fin.castSucc i) * x (Fin.castSucc i)) + n 3 * x 3 := sum_four_split _
  have hm := mul_le_mul_of_nonneg_left hx hs
  have hR := mul_le_mul_of_nonneg_left (le_abs_self R) hs
  have hsp := abs_le.1 hdot
  by_cases htime : 0 ≤ x 3
  · rw [abs_of_nonneg htime] at ha' hr hm
    have h1 : 1 ≤ (∑ a, n a * x a) + q := by
      rw [he]
      nlinarith [neg_abs_le q]
    have h2 : 1 ≤ x 3 + r := by linarith [neg_abs_le r]
    rw [Real.smoothTransition.one_of_one_le h1, Real.smoothTransition.one_of_one_le h2, sub_self]
  · rw [abs_of_neg (lt_of_not_ge htime)] at ha' hr hm
    have h1 : (∑ a, n a * x a) + q ≤ 0 := by
      rw [he]
      nlinarith [le_abs_self q]
    have h2 : x 3 + r ≤ 0 := by linarith [le_abs_self r]
    rw [Real.smoothTransition.zero_of_nonpos h1, Real.smoothTransition.zero_of_nonpos h2, sub_self]

theorem pd_transition_time (r : ℝ) (j : Fin 4) (x : Pt) :
    pd (fun z : Pt => Real.smoothTransition (z 3 + r)) j x =
      deriv Real.smoothTransition (x 3 + r) * (if j = 3 then 1 else 0) := by
  simpa [Pi.single_apply, eq_comm] using pd_transition_affine (Pi.single 3 1) r j x

theorem transition_time_weight_compactSupport (f : Pt → ℝ) (R c r : ℝ)
    (hc0 : 0 ≤ c)
    (hf : ∀ x, R + c * |x 3| < rad3 x → f x = 0) :
    HasCompactSupport (fun x => deriv Real.smoothTransition (x 3 + r) * f x) := by
  apply cone_mul_compactSupport f _ R c (1 + |r|) hc0 hf
  intro x _ ht
  apply transition_deriv_zero
  intro hx
  have ha : |x 3 + r| ≤ 1 := abs_le.2 ⟨by linarith [hx.1], hx.2⟩
  have hb := abs_sub (x 3 + r) r
  simp only [add_sub_cancel_right] at hb
  linarith

theorem integral_transition_flux (U : Fin 4 → Fin 4 → Pt → ℝ) (n : Pt) (R c q r : ℝ)
    (hU : ∀ ν σ, ContDiff ℝ 1 (U ν σ)) (h1 : ∀ σ x, ∑ ν, pd (U ν σ) ν x = 0)
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hn : rad3 n < n 3)
    (hsupp : ∀ ν σ x, R + c * |x 3| < rad3 x → U ν σ x = 0) (β : Fin 4) :
    (∫ x : Pt, deriv Real.smoothTransition ((∑ a, n a * x a) + q) * (∑ ν, n ν * U ν β x)) =
      ∫ x : Pt, deriv Real.smoothTransition (x 3 + r) * U 3 β x := by
  let D := fun x : Pt =>
    Real.smoothTransition ((∑ a, n a * x a) + q) - Real.smoothTransition (x 3 + r)
  have hD : ContDiff ℝ 1 D := by dsimp [D]; fun_prop
  have hs (ν : Fin 4) : HasCompactSupport (fun x => D x * U ν β x) :=
    transition_difference_compactSupport _ n R c q r hc0 hc1 hn (hsupp ν β)
  have hp (ν : Fin 4) : ContDiff ℝ 1 (fun x => D x * U ν β x) := hD.mul (hU ν β)
  have hdiff (x : Pt) : (∑ ν, pd (fun z => D z * U ν β z) ν x) =
      deriv Real.smoothTransition ((∑ a, n a * x a) + q) * (∑ ν, n ν * U ν β x) -
        deriv Real.smoothTransition (x 3 + r) * U 3 β x := by
    have he (ν : Fin 4) : pd (fun z => D z * U ν β z) ν x =
        D x * pd (U ν β) ν x +
          deriv Real.smoothTransition ((∑ a, n a * x a) + q) * (n ν * U ν β x) -
          deriv Real.smoothTransition (x 3 + r) * ((if ν = 3 then 1 else 0) * U ν β x) := by
      rw [Einstein1915.Nov4.pd_mul (hD.differentiable one_ne_zero x)
        ((hU ν β).differentiable one_ne_zero x)]
      have hn' : DifferentiableAt ℝ (fun z : Pt =>
          Real.smoothTransition ((∑ a, n a * z a) + q)) x := by fun_prop
      have ht' : DifferentiableAt ℝ (fun z : Pt => Real.smoothTransition (z 3 + r)) x := by fun_prop
      rw [show pd D ν x = _ from Einstein1915.Nov4.pd_sub hn' ht' ν,
        pd_transition_affine, pd_transition_time]
      ring
    simp_rw [he]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, ← Finset.mul_sum, h1 β x]
    simp
  have hφ : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff : ContDiff ℝ 1 _).continuous_deriv le_rfl
  have hni (ν : Fin 4) : Integrable (fun x : Pt =>
      deriv Real.smoothTransition ((∑ a, n a * x a) + q) * U ν β x) := by
    apply Continuous.integrable_of_hasCompactSupport _
      (transition_weight_compactSupport _ n R c q hc0 hc1 hn (hsupp ν β))
    apply Continuous.mul _ (hU ν β).continuous
    apply hφ.comp
    fun_prop
  have hti : Integrable (fun x : Pt => deriv Real.smoothTransition (x 3 + r) * U 3 β x) := by
    apply Continuous.integrable_of_hasCompactSupport _
      (transition_time_weight_compactSupport _ R c r hc0 (hsupp 3 β))
    exact (hφ.comp (by fun_prop)).mul (hU 3 β).continuous
  have hsum : Integrable (fun x : Pt =>
      deriv Real.smoothTransition ((∑ a, n a * x a) + q) * ∑ ν, n ν * U ν β x) := by
    simp_rw [Finset.mul_sum]
    apply integrable_finsetSum
    intro ν _
    simpa only [mul_left_comm] using (hni ν).const_mul (n ν)
  have hzero : (∫ x : Pt, ∑ ν, pd (fun z => D z * U ν β z) ν x) = 0 := by
    rw [integral_finsetSum _ (fun ν _ =>
      (continuous_pd_of_contDiff (hp ν) ν).integrable_of_hasCompactSupport
        ((hs ν).fderiv_apply ℝ (Pi.single ν 1)))]
    simp only [integral_pd_compactSupport _ (hp _) (hs _), Finset.sum_const_zero]
  simp_rw [hdiff] at hzero
  rw [integral_sub hsum hti] at hzero
  exact sub_eq_zero.mp hzero

theorem insertNth_time (ξ : Fin 3 → ℝ) (s : ℝ) : (3 : Fin 4).insertNth s ξ = pt3 ξ s := by
  rw [show (3 : Fin 4) = Fin.last 3 from rfl, Fin.insertNth_last']
  ext i
  fin_cases i <;> rfl

theorem integral_transition_time (U : Fin 4 → Fin 4 → Pt → ℝ) (R c r : ℝ)
    (hU : ∀ ν σ, ContDiff ℝ 1 (U ν σ)) (h1 : ∀ σ x, ∑ ν, pd (U ν σ) ν x = 0)
    (hc0 : 0 ≤ c)
    (hsupp : ∀ ν σ x, R + c * |x 3| < rad3 x → U ν σ x = 0) (β : Fin 4) (t : ℝ) :
    (∫ x : Pt, deriv Real.smoothTransition (x 3 + r) * U 3 β x) = Jsig U Set.univ β t := by
  let f := fun x : Pt => deriv Real.smoothTransition (x 3 + r) * U 3 β x
  have hφ : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff : ContDiff ℝ 1 _).continuous_deriv le_rfl
  have hi : Integrable f :=
    ((hφ.comp (by fun_prop)).mul (hU 3 β).continuous).integrable_of_hasCompactSupport
      (transition_time_weight_compactSupport _ R c r hc0 (hsupp 3 β))
  let e := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) 3).symm
  have hem : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin 4 => ℝ) 3).symm _
  have he (p : ℝ × (Fin 3 → ℝ)) : e p = pt3 p.2 p.1 := by
    change Fin.insertNth (α := fun _ : Fin 4 => ℝ) 3 p.1 p.2 = _
    exact insertNth_time _ _
  have hip : Integrable (fun p : ℝ × (Fin 3 → ℝ) => f (e p)) (volume.prod volume) := by
    rw [← Measure.volume_eq_prod]
    exact hem.integrable_comp_of_integrable hi
  change (∫ x, f x) = _
  rw [← hem.integral_comp' f, Measure.volume_eq_prod, integral_prod _ hip]
  simp only [he, f]
  have hj (s : ℝ) : (∫ ξ : Fin 3 → ℝ, U 3 β (pt3 ξ s)) = Jsig U Set.univ β t := by
    simpa only [Jsig, JN, Measure.restrict_univ] using
      jsig_time_const U R c hU h1 hc0 hsupp β s t
  have ht (s : ℝ) :
      (∫ ξ : Fin 3 → ℝ, deriv Real.smoothTransition (s + r) * U 3 β (pt3 ξ s)) =
        deriv Real.smoothTransition (s + r) * Jsig U Set.univ β t := by
    rw [integral_const_mul, hj]
  change (∫ s : ℝ, ∫ ξ : Fin 3 → ℝ,
    deriv Real.smoothTransition (s + r) * U 3 β (pt3 ξ s)) = _
  simp_rw [ht]
  rw [integral_mul_const, integral_add_right_eq_self, integral_transition_deriv, one_mul]

theorem integral_lor_affine (Λ : Matrix (Fin 4) (Fin 4) ℝ) (hL : Lor Λ) (b : Pt) (f : Pt → ℝ) :
    (∫ x : Pt, f (Λ *ᵥ x + b)) = ∫ x : Pt, f x := by
  have hd : LinearMap.det Λ.mulVecLin = Λ.det := LinearMap.det_toLin' Λ
  have hdet : LinearMap.det Λ.mulVecLin ≠ 0 := by rw [hd]; exact lor_det_ne_zero Λ hL
  let e := (Λ.mulVecLin.equivOfDetNeZero hdet).toContinuousLinearEquiv.toHomeomorph.toMeasurableEquiv
  have he (x : Pt) : e x = Λ *ᵥ x := rfl
  have hem : MeasurePreserving e := by
    refine ⟨e.measurable, ?_⟩
    change Measure.map Λ.mulVecLin volume = volume
    rw [Measure.map_linearMap_addHaar_eq_smul_addHaar volume hdet, hd,
      abs_inv, lor_abs_det Λ hL]
    simp
  calc
    _ = ∫ x : Pt, f (e x + b) := by simp only [he]
    _ = ∫ x : Pt, f (x + b) := hem.integral_comp' (fun x : Pt => f (x + b))
    _ = _ := integral_add_right_eq_self _ _

theorem ulin_at_affine (Λ : Matrix (Fin 4) (Fin 4) ℝ) (hL : Lor Λ) (b : Pt)
    (U : Fin 4 → Fin 4 → Pt → ℝ) (ν σ : Fin 4) (x : Pt) :
    ULin Λ b U ν σ (Λ *ᵥ x + b) = ∑ α, ∑ β, Λ ν α * Λ⁻¹ β σ * U α β x := by
  unfold ULin
  rw [lor_abs_det Λ hL, inv_one, one_mul, add_sub_cancel_right,
    Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul Λ
      (isUnit_iff_ne_zero.mpr (lor_det_ne_zero Λ hL)), Matrix.one_mulVec]

theorem integrable_transition_flux (U : Fin 4 → Fin 4 → Pt → ℝ) (n : Pt) (R c q : ℝ)
    (hU : ∀ ν σ, ContDiff ℝ 1 (U ν σ)) (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hn : rad3 n < n 3)
    (hsupp : ∀ ν σ x, R + c * |x 3| < rad3 x → U ν σ x = 0) (β : Fin 4) :
    Integrable (fun x : Pt =>
      deriv Real.smoothTransition ((∑ a, n a * x a) + q) * ∑ ν, n ν * U ν β x) := by
  have hφ : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff : ContDiff ℝ 1 _).continuous_deriv le_rfl
  have hi (ν : Fin 4) : Integrable (fun x : Pt =>
      deriv Real.smoothTransition ((∑ a, n a * x a) + q) * U ν β x) := by
    apply Continuous.integrable_of_hasCompactSupport _
      (transition_weight_compactSupport _ n R c q hc0 hc1 hn (hsupp ν β))
    exact (hφ.comp (by fun_prop)).mul (hU ν β).continuous
  simp_rw [Finset.mul_sum]
  apply integrable_finsetSum
  intro ν _
  simpa only [mul_left_comm] using (hi ν).const_mul (n ν)

/-- § 2's four-vector, pp. 451 and 457. -/
theorem eqVec451 : EqVec451 := by
  intro U Λ b R c hU h1 hc0 hc1 hsupp hL σ t t'
  obtain ⟨R', c', hc', hsupp'⟩ := ulin_support U Λ b R c hc0 hc1 hsupp hL
  have hU' : ∀ ν σ, ContDiff ℝ 1 (ULin Λ b U ν σ) := ulin_contDiff Λ b U hU
  have h1' : ∀ σ x, ∑ ν, pd (ULin Λ b U ν σ) ν x = 0 :=
    ulin_conserved Λ b U (lor_det_ne_zero Λ hL) hU h1
  have hn : rad3 (Λ 3) < Λ 3 3 := lor_time_bound Λ hL
  have hi (β : Fin 4) := integrable_transition_flux U (Λ 3) R c (b 3) hU hc0 hc1 hn hsupp β
  calc
    _ = ∫ x : Pt, deriv Real.smoothTransition (x 3 + 0) * ULin Λ b U 3 σ x :=
      (integral_transition_time _ R' c' 0 hU' h1' hc' hsupp' σ t').symm
    _ = ∫ x : Pt, deriv Real.smoothTransition ((Λ *ᵥ x + b) 3 + 0) *
        ULin Λ b U 3 σ (Λ *ᵥ x + b) := (integral_lor_affine Λ hL b _).symm
    _ = ∫ x : Pt, ∑ β, Λ⁻¹ β σ *
        (deriv Real.smoothTransition ((∑ a, Λ 3 a * x a) + b 3) * ∑ α, Λ 3 α * U α β x) := by
      apply integral_congr_ae
      filter_upwards [] with x
      rw [ulin_at_affine Λ hL]
      change deriv Real.smoothTransition ((∑ a, Λ 3 a * x a) + b 3 + 0) *
        (∑ α, ∑ β, Λ 3 α * Λ⁻¹ β σ * U α β x) = _
      rw [add_zero, Finset.sum_comm]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro β _
      apply Finset.sum_congr rfl
      intro α _
      ring
    _ = ∑ β, Λ⁻¹ β σ * (∫ x : Pt,
        deriv Real.smoothTransition ((∑ a, Λ 3 a * x a) + b 3) * ∑ α, Λ 3 α * U α β x) := by
      rw [integral_finsetSum _ (fun β _ => (hi β).const_mul _)]
      simp only [integral_const_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro β _
      rw [integral_transition_flux U (Λ 3) R c (b 3) 0 hU h1 hc0 hc1 hn hsupp β,
        integral_transition_time U R c 0 hU h1 hc0 hsupp β t]

end PartV

/-! ## S: (6) -/

section PartS

open Matrix Finset MeasureTheory Filter Topology
open Einstein1915.Nov4 (Pt pd)
open Einstein1916.Grundlage (sqrtg gup chr23)

private lemma s6_eta_sq : etaG * etaG = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [etaG, Matrix.mul_apply, Fin.sum_univ_four]

private lemma s6_lor_inv {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : Lor Λ) :
    Λ⁻¹ = etaG * Λᵀ * etaG := by
  apply Matrix.inv_eq_left_inv
  calc
    (etaG * Λᵀ * etaG) * Λ = etaG * (Λᵀ * etaG * Λ) := by
      simp only [Matrix.mul_assoc]
    _ = etaG * etaG := by rw [hΛ.1]
    _ = 1 := s6_eta_sq

private lemma s6_velocity (Λ : Matrix (Fin 4) (Fin 4) ℝ) (σ : Fin 4) :
    (Λ *ᵥ uRest) σ = Λ σ 3 := by
  simp [Matrix.mulVec, dotProduct, uRest, Fin.sum_univ_four]

private lemma s6_lowered {Λ : Matrix (Fin 4) (Fin 4) ℝ} (hΛ : Lor Λ) (σ : Fin 4) :
    Λ⁻¹ 3 σ = ∑ α, etaG σ α * (Λ *ᵥ uRest) α := by
  rw [s6_lor_inv hΛ]
  simp only [s6_velocity]
  fin_cases σ <;> simp [etaG, Matrix.mul_apply, Fin.sum_univ_four]

private lemma s6_ULin_one (U : Fin 4 → Fin 4 → Pt → ℝ) : ULin 1 0 U = U := by
  funext ν σ x
  simp [ULin, Matrix.one_apply]

private lemma s6_lor_one : Lor (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  constructor
  · simp
  · norm_num

private lemma s6_formulas
    (U : Fin 4 → Fin 4 → Pt → ℝ) (Λ : Matrix (Fin 4) (Fin 4) ℝ) (b : Pt)
    (R c t₀ : ℝ) (hU : ∀ ν σ, ContDiff ℝ 1 (U ν σ))
    (hdiv : ∀ σ x, ∑ ν, pd (U ν σ) ν x = 0) (hc : 0 ≤ c) (hc1 : c < 1)
    (hsupp : ∀ ν σ x, R + c * |x 3| < rad3 x → U ν σ x = 0) (hΛ : Lor Λ)
    (hrest : ∀ i : Fin 3, Jsig U Set.univ i.castSucc t₀ = 0) (t t' : ℝ) :
    (∀ σ, Jsig (ULin Λ b U) Set.univ σ t' =
      Jsig U Set.univ 3 t * ∑ α, etaG σ α * (Λ *ᵥ uRest) α) ∧
    (∀ i : Fin 3, Jsig (ULin Λ b U) Set.univ i.castSucc t' =
        Jsig U Set.univ 3 t * (Λ *ᵥ uRest) i.castSucc ↔
      Jsig U Set.univ 3 t * (Λ *ᵥ uRest) i.castSucc = 0) ∧
    Jsig (ULin Λ b U) Set.univ 3 t' ^ 2 -
      ∑ i : Fin 3, Jsig (ULin Λ b U) Set.univ i.castSucc t' ^ 2 =
        Jsig U Set.univ 3 t ^ 2 := by
  have htime (σ : Fin 4) (s r : ℝ) : Jsig U Set.univ σ s = Jsig U Set.univ σ r := by
    have h := eqVec451 U 1 0 R c hU hdiv hc hc1 hsupp s6_lor_one σ r s
    simpa [s6_ULin_one, Matrix.one_apply] using h
  have hzero (i : Fin 3) : Jsig U Set.univ i.castSucc t = 0 := by
    rw [htime i.castSucc t t₀, hrest i]
  have hJ (σ : Fin 4) : Jsig (ULin Λ b U) Set.univ σ t' =
      Jsig U Set.univ 3 t * ∑ α, etaG σ α * (Λ *ᵥ uRest) α := by
    have hz0 : Jsig U Set.univ 0 t = 0 := hzero 0
    have hz1 : Jsig U Set.univ 1 t = 0 := hzero 1
    have hz2 : Jsig U Set.univ 2 t = 0 := hzero 2
    rw [eqVec451 U Λ b R c hU hdiv hc hc1 hsupp hΛ σ t t', Fin.sum_univ_four,
      hz0, hz1, hz2]
    simp only [mul_zero, zero_add]
    rw [s6_lowered hΛ, mul_comm]
  refine ⟨hJ, ?_, ?_⟩
  · intro i
    have hsp : (∑ α, etaG i.castSucc α * (Λ *ᵥ uRest) α) =
        -(Λ *ᵥ uRest) i.castSucc := by
      fin_cases i <;> simp [etaG, Fin.sum_univ_four]
    rw [hJ, hsp, mul_neg]
    constructor <;> intro h <;> linarith
  · have hnorm := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℝ => M 3 3) hΛ.1
    simp [Matrix.mul_apply, Fin.sum_univ_four, etaG] at hnorm
    simp [hJ, Fin.sum_univ_three, Fin.sum_univ_four, s6_velocity, etaG]
    linear_combination (Jsig U Set.univ 3 t) ^ 2 * hnorm

private lemma s6_bump_time (x : Pt) :
    pd (fun y => Real.smoothTransition (1 - qN y)) 3 x = 0 := by
  have hq : DifferentiableAt ℝ (fun y : Pt => 1 - qN y) x :=
    (differentiableAt_const _).sub (differentiableAt_qN x)
  have hs : DifferentiableAt ℝ Real.smoothTransition (1 - qN x) :=
    (Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _
  have hq0 : fderiv ℝ (fun y : Pt => 1 - qN y) x (Pi.single 3 1) = 0 := by
    change pd (fun y : Pt => 1 - qN y) 3 x = 0
    rw [Einstein1915.Nov4.pd_sub (differentiableAt_const _) (differentiableAt_qN x),
      Einstein1915.Nov4.pd_const, pd_qN]
    simp [Einstein1915.Nov18.xs]
  change fderiv ℝ (Real.smoothTransition ∘ fun y : Pt => 1 - qN y) x _ = 0
  rw [fderiv_comp x hs hq, ContinuousLinearMap.comp_apply, hq0, map_zero]

private lemma s6_witness :
    ∃ (U : Fin 4 → Fin 4 → Pt → ℝ) (Λ : Matrix (Fin 4) (Fin 4) ℝ) (R c : ℝ),
      (∀ ν σ, ContDiff ℝ 1 (U ν σ)) ∧ (∀ σ x, ∑ ν, pd (U ν σ) ν x = 0) ∧
      0 ≤ c ∧ c < 1 ∧ (∀ ν σ x, R + c * |x 3| < rad3 x → U ν σ x = 0) ∧ Lor Λ ∧
      (∀ (i : Fin 3) (t : ℝ), Jsig U Set.univ i.castSucc t = 0) ∧
      ∀ t : ℝ, Jsig U Set.univ 3 t * (Λ *ᵥ uRest) 0 ≠ 0 := by
  let f : Pt → ℝ := fun x => Real.smoothTransition (1 - qN x)
  let U : Fin 4 → Fin 4 → Pt → ℝ := fun ν σ x =>
    if ν = 3 ∧ σ = 3 then f x else 0
  let Λ : Matrix (Fin 4) (Fin 4) ℝ :=
    !![5/4, 0, 0, 3/4; 0, 1, 0, 0; 0, 0, 1, 0; 3/4, 0, 0, 5/4]
  have hf : ContDiff ℝ 1 f := by
    dsimp [f, qN]
    fun_prop
  have hcompact : HasCompactSupport (fun ξ : Fin 3 → ℝ =>
      Real.smoothTransition (1 - qξ ξ)) := by
    rw [hasCompactSupport_iff_eventuallyEq, coclosedCompact_eq_cocompact]
    filter_upwards [tendsto_qξ_cocompact.eventually (eventually_ge_atTop (1 : ℝ))] with ξ hξ
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  have hpos : 0 < ∫ ξ : Fin 3 → ℝ, Real.smoothTransition (1 - qξ ξ) := by
    have hcont : Continuous (fun ξ : Fin 3 → ℝ => Real.smoothTransition (1 - qξ ξ)) := by
      unfold qξ
      fun_prop
    apply hcont.integral_pos_of_hasCompactSupport_nonneg_nonzero hcompact
      (fun ξ => Real.smoothTransition.nonneg _) (x := 0)
    norm_num [qξ]
  refine ⟨U, Λ, 1, 0, ?_, ?_, le_rfl, zero_lt_one, ?_, ?_, ?_, ?_⟩
  · intro ν σ
    dsimp [U]
    split_ifs
    · exact hf
    · exact contDiff_const
  · intro σ x
    by_cases hσ : σ = 3
    · subst σ
      simp [U, Fin.sum_univ_four, Einstein1915.Nov4.pd_const, f, s6_bump_time]
    · simp [U, hσ, Einstein1915.Nov4.pd_const]
  · intro ν σ x hx
    dsimp [U]
    split_ifs
    · have hr : 1 < rad3 x := by simpa using hx
      have hsq : rad3 x ^ 2 = qN x := by
        exact Real.sq_sqrt (by positivity)
      apply Real.smoothTransition.zero_of_nonpos
      nlinarith
    · rfl
  · constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [Λ, etaG, Matrix.mul_apply, Fin.sum_univ_four]
    · norm_num [Λ]
  · intro i t
    have hi : i.castSucc ≠ (3 : Fin 4) := by fin_cases i <;> decide
    simp [Jsig, JN, U, hi]
  · intro t
    have hJ : Jsig U Set.univ 3 t =
        ∫ ξ : Fin 3 → ℝ, Real.smoothTransition (1 - qξ ξ) := by
      simp [Jsig, JN, U, f, qN_pt3]
    rw [hJ]
    apply mul_ne_zero hpos.ne'
    norm_num [s6_velocity, Λ]

/-- (6), p. 451. -/
theorem eq6 : Eq6 := by
  exact ⟨s6_formulas, s6_witness⟩

end PartS

/-! ## E: (25)'s "= E₀" -/

section PartE

open Matrix Finset MeasureTheory Filter Topology
open Einstein1915.Nov4 (Pt pd)
open Einstein1916.Grundlage (sqrtg gup chr23)

private lemma eqE0_gTr_reflection (g : Pt → Matrix (Fin 4) (Fin 4) ℝ)
    (hstatic : ∀ (x : Pt) (s : ℝ), g (Function.update x 3 s) = g x)
    (hblock : ∀ (x : Pt) (i : Fin 3),
      g x (Fin.castSucc i) 3 = 0 ∧ g x 3 (Fin.castSucc i) = 0) :
    gTr ![1, 1, 1, -1] 0 g = g := by
  have hpoint (x : Pt) : affI ![1, 1, 1, -1] 0 x = Function.update x 3 (-x 3) := by
    funext j
    fin_cases j <;> simp [affI, Function.update]
  funext x μ ν
  rw [gTr_apply, hpoint, hstatic]
  have h0 : g x 0 3 = 0 ∧ g x 3 0 = 0 := hblock x 0
  have h1 : g x 1 3 = 0 ∧ g x 3 1 = 0 := hblock x 1
  have h2 : g x 2 3 = 0 ∧ g x 3 2 = 0 := hblock x 2
  fin_cases μ <;> fin_cases ν <;>
    simp [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

private lemma eqE0_gTr_translation (g : Pt → Matrix (Fin 4) (Fin 4) ℝ)
    (hstatic : ∀ (x : Pt) (s : ℝ), g (Function.update x 3 s) = g x) (s : ℝ) :
    gTr 1 ![0, 0, 0, s] g = g := by
  have hpoint (x : Pt) : affI 1 ![0, 0, 0, s] x = Function.update x 3 (x 3 - s) := by
    funext j
    fin_cases j <;> simp [affI, Function.update]
  funext x μ ν
  simp only [gTr_apply, Pi.one_apply, one_mul]
  rw [hpoint, hstatic]

private lemma eqE0_t2_zero (κ : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ)
    (hstatic : ∀ (x : Pt) (s : ℝ), g (Function.update x 3 s) = g x)
    (hblock : ∀ (x : Pt) (i : Fin 3),
      g x (Fin.castSucc i) 3 = 0 ∧ g x 3 (Fin.castSucc i) = 0)
    (x : Pt) (i : Fin 3) : t2 κ g 3 (Fin.castSucc i) x = 0 := by
  have hsign : SignVec ![1, 1, 1, -1] := by
    intro j
    fin_cases j <;> simp
  have hone : SignVec 1 := fun _ => Or.inl rfl
  have hspatial : (![1, 1, 1, -1] : Fin 4 → ℝ) (Fin.castSucc i) = 1 := by
    fin_cases i <;> rfl
  have href := ((eqDiag κ 0 0 ![1, 1, 1, -1] 0 g 0 0 x hsign).2 3
    (Fin.castSucc i)).2.1
  rw [eqE0_gTr_reflection g hstatic hblock] at href
  simp only [show (![1, 1, 1, -1] : Fin 4 → ℝ) 3 = -1 from rfl,
    hspatial, mul_one, neg_one_mul] at href
  have htrans := ((eqDiag κ 0 0 1 ![0, 0, 0, -(2 * x 3)] g 0 0 x hone).2 3
    (Fin.castSucc i)).2.1
  rw [eqE0_gTr_translation g hstatic] at htrans
  have hpoint : affE 1 ![0, 0, 0, -(2 * x 3)] x = affE ![1, 1, 1, -1] 0 x := by
    funext j
    fin_cases j <;> simp [affE]
    ring
  rw [hpoint] at htrans
  simp only [Pi.one_apply, one_mul] at htrans
  linarith

/-- (25)'s "= E₀" for a system at rest, pp. 451 and 458. -/
theorem eqE0 : EqE0 := by
  intro κ lam g T hstatic hblock hT
  have ht1 (x : Pt) (i : Fin 3) : t1 κ lam g 3 (Fin.castSucc i) x = 0 := by
    fin_cases i <;> simp [t1, dl]
  have ht2 := eqE0_t2_zero κ g hstatic hblock
  have hU (x : Pt) (i : Fin 3) : Ucx κ lam g T 3 (Fin.castSucc i) x = 0 := by
    simp only [Ucx, hT x i, ht1 x i, ht2 x i, add_zero]
  refine ⟨hU, ?_, ?_⟩
  · intro i t
    simp [Jsig, JN, hU]
  · intro ρ₀ u₄ x i
    simp [U16, ht1 x i, ht2 x i, Tfr, Fin.sum_univ_four, (hblock x i).1]

end PartE

/-! ## R: (25)'s chain -/

section PartR

open Matrix Finset MeasureTheory Filter Topology
open Einstein1915.Nov4 (Pt pd)

/-- The whole of (25)'s chain M = ∫𝔘⁴₄ = J₄ = E₀ (`EqE0` does not state it, and E₀ is no variable there) for the complex
𝔘 = `Ucx` of a static field with g_i4 = g_4i = 0 and matter with 𝔗⁴_i = 0, under the hypotheses of leg 54's `eq25_J4`:
at every time J₄ = M and J₁ = J₂ = J₃ = 0, so by p. 451's definition ("E₀ ist gleich der Komponente J₄ bei solcher
Koordinatenwahl, das J₁ = J₂ = J₃ = 0 ist") M = J₄ = E₀. The conjunction of `eq25_J4` and `eqE0`. -/
theorem eq25_E0 (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ)
    (F : Fin 4 → Pt → ℝ) (M J₀ : ℝ) (Φ : ℝ → ℝ)
    (hstatic : ∀ (x : Pt) (s : ℝ), g (Function.update x 3 s) = g x)
    (hblock : ∀ (x : Pt) (i : Fin 3), g x (Fin.castSucc i) 3 = 0 ∧ g x 3 (Fin.castSucc i) = 0)
    (hT : ∀ (x : Pt) (i : Fin 3), T 3 (Fin.castSucc i) x = 0)
    (hF : ∀ α, ContDiff ℝ 1 (F α)) (hlaw : ∀ x, ∑ α, pd (F α) α x = -Ucx κ lam g T 3 3 x)
    (hflux : TendstoUniformly
      (fun L t => faceSum24 (fun i ξ => F (Fin.castSucc i) (pt3 ξ t)) (fun _ => -L) (fun _ => L))
      (fun _ => -M) atTop)
    (hu : TendstoUniformly (fun L t => ∫ ξ in cube3 L, Ucx κ lam g T 3 3 (pt3 ξ t)) (fun _ => J₀) atTop)
    (hΦ : ∀ t, Tendsto (fun L => ∫ ξ in cube3 L, F 3 (pt3 ξ t)) atTop (𝓝 (Φ t)))
    (hb : ∃ B, ∀ t, |Φ t| ≤ B) (hi : ∀ t, Integrable (fun ξ => Ucx κ lam g T 3 3 (pt3 ξ t))) (t : ℝ) :
    Jsig (Ucx κ lam g T) Set.univ 3 t = M ∧
      ∀ i : Fin 3, Jsig (Ucx κ lam g T) Set.univ (Fin.castSucc i) t = 0 :=
  ⟨eq25_J4 (Ucx κ lam g T) F M J₀ Φ hF hlaw hflux hu hΦ hb hi t,
    fun i => (eqE0 κ lam g T hstatic hblock hT).2.1 i t⟩

end PartR

end Einstein1918.Energiesatz
