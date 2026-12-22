import EinsteinFormal.Core.ArithCongr
import EinsteinFormal.Grundlage1916.Proofs26
import EinsteinFormal.Grundlage1916.Statements27

/-!
# Proofs for *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 11, leg 27

The thirty-four Props of `Statements27.lean`.

* The determinant and the inverse: for an array field F differentiable at x, d(det F) = Σ_ij adj(F)_ji dF_ij
  (`hasFDerivAt_det`, through det as a continuous multilinear map of the rows, `detCMM`, and the expansion of a row
  `det_updateRow_adj`), for F on any normed space; this adjugate form of the whole differential is new here
  (`Nov1915/Proofs.lean` has the differential in the permutation form, `Einstein1915.Nov4.hasFDerivAt_det`, and the
  adjugate form along one coordinate axis, `Einstein1915.Nov4.pd_det`, for fields on Pt, in their own namespace).
  Where det F ≠ 0 the inverse is differentiable and d(F⁻¹) = −F⁻¹ dF F⁻¹ (`fderiv_inv_apply`, from F⁻¹ F = 1
  near x).
* With g^{μν} = (g⁻¹)_{νμ} (leg 24): dg^{μν} = −g^{cν} g^{μd} dg_{cd} for every g differentiable at y with g ≠ 0
  there (`dgup`), hence (28), the δ rows, (29) and (30) with no symmetry (`eq28`, `eqDeltaTrace`, `eq29`, `eq30`);
  √−g is differentiable where g < 0 (`hasFDerivAt_sqrtg`) and (1/√−g) ∂√−g/∂x_σ = ½ g^{μν} ∂g_{μν}/∂x_σ
  (`sqrtg_log_deriv`).
* Symmetry of g on an open set containing y makes g_{μν} and g^{μν} symmetric near y and the derivatives of g_{μν}
  symmetric at y (`ev_symm`, `ev_gup_symm`, `fderiv_symm`, `pd_symm`), which gives (31) and (32) along every
  direction (`dgup_symm`, `dg_symm`), (33), (34) and (29a).
* The divergence rows of p. 797, (35), (36), (37) and its antisymmetry, (38) and (39) by the print's route
  (g^{μα} g^{νβ}, resp. g^{να}, times (27), with (34)), (40), (41) and its three forms, by expansion. The tactics
  `sum2_ring`, `sum3_ring`, `sum4_ring` try the reorderings of a double, triple or quadruple sum before `ring1`;
  `sym_rep2`, `sym_rep3` write a symmetric array as its symmetrization, so that `ring` can use the symmetry.
* The tensor laws, through leg 26's laws of (26) and (27) (`eq26`, `eq27`): metric compatibility at y,
  ∂g_{μα}/∂x_σ = g_{ατ} {σμ, τ} + g_{μτ} {σα, τ} (`metric_compat`), gives (27) of the lowered field
  A_{μν} = g_{μa} g_{νb} A^{ab} as g_{μa} g_{νb} times (38) (`ext2_down2`), so (38) is g^{αμ} g^{βν} times (27) of
  the lowered field (`ext38_up`); likewise (39) through the lowered field g_{να} A_μ^α (`ext2_lowM`, `ext39_up`), and
  (35) through g^{μν} times (26) of the lowered vector (`eq35`). The laws of the lowered fields (`down2_law`,
  `lowM_law`, `lower1_law`) and the array algebra of J (`jet38`, `jet39`, `contract_law`, with `cov2_mat`,
  `contra2_mat`, `mixed2_mat`) then give `eqDivScalar`, `eq38Tensor`, `eq39Tensor` and the contracted laws
  (`eqContract38`, `eqContract39`, by Σ_β J⁻¹_{rβ} J_{βb} = δ_{rb}). (36) and (37) contain no g: their laws come from
  (26) and (27) of the constant field (4) (`flatMetric`) and its law g′ (`eqRotTensor`, `eq37Tensor`).
* Controls: `dField` has g = −1 and g^{μν} = diag(−1, −1, −1, 1) at the origin (`det_dField0`, `gup_dField0`); there
  the printed (34) at μ = ν = σ = 1 has −1 on the left and +1 on the right (`eq34Printed`), and for A = (1, 0, 0, 0)
  g^{μν} times (26) is ½ and the printed first row of p. 797 is −½ (`eqDivFormPrinted`).
* Further lemmas, each a Prop with one hypothesis dropped or weakened: symmetry of g at y alone gives neither the
  coordinate rows of (31) and (32), nor (29a), nor the reduction of `Eq41Sym` (`eq31_needs_local_symm`,
  `eq32_needs_local_symm`, `eq29a_needs_local_symm`, `eq41Sym_needs_local_symm`, for g = diag(−1, −1, −1, 1) + x₁ E₁₂,
  `tiltG`, with `tiltG_det`, `tiltG_inv`, `tiltG0`, `gup_tiltG0`, `pd_gup_tiltG01`, `pd_tiltG`, `tiltG_symm0`,
  `tiltG_diff`, `sqrtg_tiltG`); (29a) needs g < 0, not only g ≠ 0 (`eq29a_needs_sign`, with `pd_one_add`); `Eq37Antisym`
  needs A antisymmetric near y (`eq37Antisym_needs_local_antisym`); `Eq37Tensor` needs A antisymmetric at y
  (`eq37Tensor_needs_antisym`); `Eq38Tensor` fails without det g ≠ 0 (`eq38Tensor_needs_det`), without the symmetry of g
  (`eq38Tensor_needs_symm`) and without the differentiability of g at y (`eq38Tensor_needs_diff`), each through `bend`
  and the constant field A^{11} = 1 read in K′ (`jac_bend`, `bend_contra_apply`, `bend_contra_zero`, `pd_bend_contra`).
-/

open Einstein1915.Nov4 (Pt pd pd2 br pd_add pd_sub pd_mul pd_sum pd_const pd_eq_of_eventuallyEq pd_neg
  pd_const_mul pd_log)
open Matrix Finset Filter Topology
open scoped ContDiff

namespace Einstein1916.Grundlage

section Det

open Matrix

noncomputable def detCMM : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => Fin 4 → ℝ) ℝ where
  toMultilinearMap := (Matrix.detRowAlternating : (Fin 4 → ℝ) [⋀^Fin 4]→ₗ[ℝ] ℝ).toMultilinearMap
  cont := by
    have : Continuous fun M : Matrix (Fin 4) (Fin 4) ℝ => M.det := continuous_id.matrix_det
    exact this

theorem detCMM_apply (M : Fin 4 → Fin 4 → ℝ) : detCMM M = Matrix.det (Matrix.of M) := rfl

theorem det_updateRow_adj (A : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 4) (b : Fin 4 → ℝ) :
    (A.updateRow i b).det = ∑ j, b j * adjugate A j i := by
  rw [← cramer_transpose_apply]
  have hb : b = ∑ j, b j • Pi.single j (1 : ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hb]
  rw [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul, Pi.smul_apply, smul_eq_mul, adjugate_def, of_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem hasFDerivAt_det {F : E → Matrix (Fin 4) (Fin 4) ℝ} {x : E}
    (hF : ∀ i j, DifferentiableAt ℝ (fun z => F z i j) x) :
    HasFDerivAt (fun z => (F z).det)
      (∑ i, ∑ j, adjugate (F x) j i • fderiv ℝ (fun z => F z i j) x) x := by
  let Φ : E → (Fin 4 → Fin 4 → ℝ) := fun z i j => F z i j
  have hΦ : HasFDerivAt Φ (ContinuousLinearMap.pi fun i =>
      ContinuousLinearMap.pi fun j => fderiv ℝ (fun z => F z i j) x) x := by
    rw [hasFDerivAt_pi]; intro i
    rw [hasFDerivAt_pi]; intro j
    exact (hF i j).hasFDerivAt
  have h := (detCMM.hasFDerivAt (Φ x)).comp x hΦ
  have hD : (∑ i, ∑ j, adjugate (F x) j i • fderiv ℝ (fun z => F z i j) x : E →L[ℝ] ℝ) =
      detCMM.linearDeriv (Φ x) ∘L (ContinuousLinearMap.pi fun i =>
        ContinuousLinearMap.pi fun j => fderiv ℝ (fun z => F z i j) x) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, ContinuousMultilinearMap.linearDeriv_apply,
      _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.pi_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hu : detCMM (Function.update (Φ x) i
        ((ContinuousLinearMap.pi fun j => fderiv ℝ (fun z => F z i j) x) v)) =
        ((F x).updateRow i (fun j => fderiv ℝ (fun z => F z i j) x v)).det := by
      rw [detCMM_apply]; arith_congr
    rw [hu, det_updateRow_adj]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [smul_eq_mul, mul_comm]
  rw [hD]; exact h

theorem inv_apply_det (A : Matrix (Fin 4) (Fin 4) ℝ) (k i : Fin 4) :
    A⁻¹ k i = (A.det)⁻¹ * adjugate A k i := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', Matrix.smul_apply, smul_eq_mul]

theorem differentiableAt_det {F : E → Matrix (Fin 4) (Fin 4) ℝ} {x : E}
    (hF : ∀ i j, DifferentiableAt ℝ (fun z => F z i j) x) : DifferentiableAt ℝ (fun z => (F z).det) x :=
  (hasFDerivAt_det hF).differentiableAt

theorem differentiableAt_adjugate {F : E → Matrix (Fin 4) (Fin 4) ℝ} {x : E}
    (hF : ∀ i j, DifferentiableAt ℝ (fun z => F z i j) x) (k i : Fin 4) :
    DifferentiableAt ℝ (fun z => adjugate (F z) k i) x := by
  simp_rw [adjugate_apply]
  refine differentiableAt_det fun a b => ?_
  simp only [updateRow_apply]
  split_ifs
  · exact differentiableAt_const _
  · exact hF a b

theorem differentiableAt_inv4 {F : E → Matrix (Fin 4) (Fin 4) ℝ} {x : E}
    (hF : ∀ i j, DifferentiableAt ℝ (fun z => F z i j) x) (hd : (F x).det ≠ 0) (k i : Fin 4) :
    DifferentiableAt ℝ (fun z => (F z)⁻¹ k i) x := by
  simp_rw [inv_apply_det]
  exact ((differentiableAt_det hF).inv hd).mul (differentiableAt_adjugate hF k i)

theorem fderiv_inv_apply {F : E → Matrix (Fin 4) (Fin 4) ℝ} {x : E}
    (hF : ∀ i j, DifferentiableAt ℝ (fun z => F z i j) x) (hd : (F x).det ≠ 0) (v : E) (a b : Fin 4) :
    fderiv ℝ (fun z => (F z)⁻¹ a b) x v =
      -∑ c, ∑ d, (F x)⁻¹ a c * fderiv ℝ (fun z => F z c d) x v * (F x)⁻¹ d b := by
  have hev : ∀ᶠ z in 𝓝 x, (F z).det ≠ 0 := (differentiableAt_det hF).continuousAt.eventually_ne hd
  have hI : ∀ a d, (fun z => ∑ c, (F z)⁻¹ a c * F z c d) =ᶠ[𝓝 x] fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ) a d := by
    intro a d
    filter_upwards [hev] with z hz
    rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hz)]
  have hkey : ∀ a d, ∑ c, fderiv ℝ (fun z => (F z)⁻¹ a c) x v * F x c d
      = -∑ c, (F x)⁻¹ a c * fderiv ℝ (fun z => F z c d) x v := by
    intro a d
    have h1 : HasFDerivAt (fun z => ∑ c, (F z)⁻¹ a c * F z c d) (0 : E →L[ℝ] ℝ) x :=
      (hasFDerivAt_const _ x).congr_of_eventuallyEq (hI a d)
    have h2 : HasFDerivAt (fun z => ∑ c, (F z)⁻¹ a c * F z c d)
        (∑ c, ((F x)⁻¹ a c • fderiv ℝ (fun z => F z c d) x + F x c d • fderiv ℝ (fun z => (F z)⁻¹ a c) x)) x :=
      HasFDerivAt.fun_sum fun c _ =>
        (differentiableAt_inv4 hF hd a c).hasFDerivAt.mul (hF c d).hasFDerivAt
    have h3 := congrArg (fun L : E →L[ℝ] ℝ => L v) (h1.unique h2)
    simp only [_root_.zero_apply, _root_.sum_apply, _root_.add_apply,
      _root_.smul_apply, smul_eq_mul, Finset.sum_add_distrib] at h3
    linarith [h3, show ∑ c, F x c d * fderiv ℝ (fun z => (F z)⁻¹ a c) x v
      = ∑ c, fderiv ℝ (fun z => (F z)⁻¹ a c) x v * F x c d from Finset.sum_congr rfl fun c _ => mul_comm _ _]
  have hinv : F x * (F x)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)
  calc fderiv ℝ (fun z => (F z)⁻¹ a b) x v
      = ∑ c, fderiv ℝ (fun z => (F z)⁻¹ a c) x v * (F x * (F x)⁻¹) c b := by
        rw [hinv, Finset.sum_eq_single b (fun c _ hc => by simp [one_apply_ne hc]) (by simp)]; simp
    _ = ∑ d, (∑ c, fderiv ℝ (fun z => (F z)⁻¹ a c) x v * F x c d) * (F x)⁻¹ d b := by
        simp only [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun c _ => by ring
    _ = -∑ c, ∑ d, (F x)⁻¹ a c * fderiv ℝ (fun z => F z c d) x v * (F x)⁻¹ d b := by
        simp only [hkey, neg_mul, Finset.sum_neg_distrib, Finset.sum_mul]
        rw [Finset.sum_comm]

end Det

/-! ## The array algebra of p. 796 -/

theorem gup_symm (G : Matrix (Fin 4) (Fin 4) ℝ) (hs : ∀ μ ν, G μ ν = G ν μ) (μ ν : Fin 4) : gup G μ ν = gup G ν μ := by
  rw [gup_apply, gup_apply, inv_symm G hs]

/-- g_{μν} g^{μ′ν} = δ_μ^{μ′}. -/
theorem g_gup (G : Matrix (Fin 4) (Fin 4) ℝ) (hd : G.det ≠ 0) (μ c : Fin 4) :
    ∑ ν, G μ ν * gup G c ν = if μ = c then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.mul_nonsing_inv G (isUnit_iff_ne_zero.mpr hd)) μ) c
  simp only [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [gup_apply, h]

/-- g^{νμ} g_{νc} = δ_μ^c. -/
theorem gup_g (G : Matrix (Fin 4) (Fin 4) ℝ) (hd : G.det ≠ 0) (μ c : Fin 4) :
    ∑ ν, gup G ν μ * G ν c = if μ = c then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hd)) μ) c
  simp only [Matrix.mul_apply, Matrix.one_apply] at h
  simp only [gup_apply, h]

/-! ## Sums over four indices -/

theorem sum_rot3 (f : Fin 4 → Fin 4 → Fin 4 → ℝ) : ∑ a, ∑ b, ∑ c, f a b c = ∑ b, ∑ c, ∑ a, f a b c := by
  rw [sum_comm]; exact sum_congr rfl fun b _ => sum_comm

theorem sum_swap_pairs (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d := sum_congr rfl fun a _ => sum_comm
    _ = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d := sum_congr rfl fun a _ => sum_congr rfl fun c _ => sum_comm
    _ = ∑ c, ∑ a, ∑ d, ∑ b, f a b c d := sum_comm
    _ = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := sum_congr rfl fun c _ => sum_comm

theorem sum_rev3 (f : Fin 4 → Fin 4 → Fin 4 → ℝ) : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ b, ∑ a, f a b c := by
  rw [sum_comm]
  rw [sum_congr rfl fun b _ => sum_comm]
  exact sum_comm

theorem sum_inner3 (f : Fin 4 → Fin 4 → Fin 4 → ℝ) : ∑ a, ∑ b, ∑ c, f a b c = ∑ a, ∑ c, ∑ b, f a b c :=
  sum_congr rfl fun _ _ => sum_comm

theorem sum_rot3' (f : Fin 4 → Fin 4 → Fin 4 → ℝ) : ∑ a, ∑ b, ∑ c, f a b c = ∑ c, ∑ a, ∑ b, f a b c := by
  rw [sum_rot3, sum_rot3]

/-- Closes Σ_a Σ_b Σ_c f = Σ Σ Σ f' when, for one of the six orders of the left sums, the terms agree by `ring1`. -/
syntax "sum3_ring" : tactic
macro_rules
  | `(tactic| sum3_ring) => `(tactic| first
    | (refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_; ring1)
    | (rw [sum_comm]; refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_; ring1)
    | (rw [sum_inner3]; refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_; ring1)
    | (rw [sum_rot3]; refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_; ring1)
    | (rw [sum_rot3']; refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_; ring1)
    | (rw [sum_rev3]; refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_; ring1))

/-- The same for two sums. -/
syntax "sum2_ring" : tactic
macro_rules
  | `(tactic| sum2_ring) => `(tactic| first
    | (refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_; ring1)
    | (rw [sum_comm]; refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_; ring1))

/-- The same for four sums, in the given order or with the pairs exchanged. -/
syntax "sum4_ring" : tactic
macro_rules
  | `(tactic| sum4_ring) => `(tactic| first
    | (refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_;
        ring1)
    | (rw [sum_swap_pairs]; refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ =>
        sum_congr rfl fun _ _ => ?_; ring1))

/-- A symmetric array is the symmetrization of an array (for `ring`). -/
theorem sym_rep2 {f : Fin 4 → Fin 4 → ℝ} (hf : ∀ a b, f a b = f b a) :
    ∃ k : Fin 4 → Fin 4 → ℝ, ∀ a b, f a b = (k a b + k b a) / 2 :=
  ⟨f, fun a b => by rw [hf b a]; ring⟩

theorem sym_rep3 {f : Fin 4 → Fin 4 → Fin 4 → ℝ} (hf : ∀ a b c, f a b c = f b a c) :
    ∃ k : Fin 4 → Fin 4 → Fin 4 → ℝ, ∀ a b c, f a b c = (k a b c + k b a c) / 2 :=
  ⟨f, fun a b c => by rw [hf b a c]; ring⟩

/-- An antisymmetric array is the antisymmetrization of an array. -/
theorem anti_rep2 {f : Fin 4 → Fin 4 → ℝ} (hf : ∀ a b, f a b = -f b a) :
    ∃ k : Fin 4 → Fin 4 → ℝ, ∀ a b, f a b = (k a b - k b a) / 2 :=
  ⟨f, fun a b => by rw [hf b a]; ring⟩

theorem sum_delta (μ : Fin 4) (f : Fin 4 → ℝ) : ∑ c, (if μ = c then (1 : ℝ) else 0) * f c = f μ := by simp

theorem sum_delta' (μ : Fin 4) (f : Fin 4 → ℝ) : ∑ c, f c * (if μ = c then (1 : ℝ) else 0) = f μ := by simp

theorem sum_delta2 (μ : Fin 4) (f : Fin 4 → Fin 4 → ℝ) :
    ∑ c, ∑ d, (if μ = c then (1 : ℝ) else 0) * f c d = ∑ d, f μ d := by
  simp only [← mul_sum]; exact sum_delta μ _

/-! ## Differentials of g, g^{μν} and √−g at a point -/

section Calc

variable {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt}

theorem gup_fun (μ ν : Fin 4) : (fun z => gup (g z) μ ν) = fun z => (g z)⁻¹ ν μ :=
  funext fun _ => gup_apply _ _ _

theorem diff_gup (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) (hd : (g y).det ≠ 0) (μ ν : Fin 4) :
    DifferentiableAt ℝ (fun z => gup (g z) μ ν) y := by
  rw [gup_fun]; exact differentiableAt_inv4 hg hd ν μ

/-- dg^{μν} = −g^{cν} g^{μd} dg_{cd}, for every array with g ≠ 0. -/
theorem dgup (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) (hd : (g y).det ≠ 0) (v : Pt) (μ ν : Fin 4) :
    fderiv ℝ (fun z => gup (g z) μ ν) y v
      = -∑ c, ∑ d, gup (g y) c ν * gup (g y) μ d * fderiv ℝ (fun z => g z c d) y v := by
  rw [gup_fun, fderiv_inv_apply hg hd v ν μ]
  simp only [gup_apply]
  arith_congr
  exact sum_congr rfl fun c _ => sum_congr rfl fun d _ => by ring

/-- (28), first member. -/
theorem ddet (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) (hd : (g y).det ≠ 0) (v : Pt) :
    fderiv ℝ (fun z => (g z).det) y v
      = ∑ μ, ∑ ν, gup (g y) μ ν * (g y).det * fderiv ℝ (fun z => g z μ ν) y v := by
  rw [(hasFDerivAt_det hg).fderiv]
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [gup_apply, inv_apply_det]
  field_simp

/-- (30), the d-row: g_{μσ} dg^{νσ} = −g^{νσ} dg_{μσ}. -/
theorem g_dgup_row (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) (hd : (g y).det ≠ 0) (v : Pt)
    (μ ν : Fin 4) : ∑ σ, g y μ σ * fderiv ℝ (fun z => gup (g z) ν σ) y v
      = -∑ σ, gup (g y) ν σ * fderiv ℝ (fun z => g z μ σ) y v := by
  simp only [dgup hg hd, mul_neg, sum_neg_distrib]
  arith_congr
  calc ∑ σ, g y μ σ * ∑ c, ∑ d, gup (g y) c σ * gup (g y) ν d * fderiv ℝ (fun z => g z c d) y v
      = ∑ c, ∑ d, (∑ σ, g y μ σ * gup (g y) c σ) * (gup (g y) ν d * fderiv ℝ (fun z => g z c d) y v) := by
        simp only [mul_sum, sum_mul]
        rw [sum_rot3]
        exact sum_congr rfl fun c _ => sum_congr rfl fun d _ => sum_congr rfl fun σ _ => by ring
    _ = ∑ d, gup (g y) ν d * fderiv ℝ (fun z => g z μ d) y v := by
        simp only [g_gup _ hd, sum_delta2]

/-- Σ g_{μν} dg^{μν} = −Σ g^{μν} dg_{μν}. -/
theorem g_dgup (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) (hd : (g y).det ≠ 0) (v : Pt) :
    ∑ μ, ∑ ν, g y μ ν * fderiv ℝ (fun z => gup (g z) μ ν) y v
      = -∑ μ, ∑ ν, gup (g y) μ ν * fderiv ℝ (fun z => g z μ ν) y v := by
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun μ _ => g_dgup_row hg hd v μ μ

theorem pd_det (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) (hd : (g y).det ≠ 0) (σ : Fin 4) :
    pd (fun z => (g z).det) σ y = (g y).det * ∑ μ, ∑ ν, gup (g y) μ ν * pd (fun z => g z μ ν) σ y := by
  simp only [pd]
  rw [ddet hg hd, mul_sum]
  exact sum_congr rfl fun μ _ => by rw [mul_sum]; exact sum_congr rfl fun ν _ => by ring

theorem sqrtg_mul_self (hneg : (g y).det < 0) : sqrtg g y * sqrtg g y = -(g y).det :=
  Real.mul_self_sqrt (by linarith)

theorem sqrtg_pos (hneg : (g y).det < 0) : 0 < sqrtg g y := Real.sqrt_pos.mpr (by linarith)

theorem hasFDerivAt_sqrtg (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) (hneg : (g y).det < 0) :
    HasFDerivAt (sqrtg g) ((1 / (2 * sqrtg g y)) • -fderiv ℝ (fun z => (g z).det) y) y :=
  (differentiableAt_det hg).hasFDerivAt.fun_neg.sqrt (by linarith)

theorem diff_sqrtg (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) (hneg : (g y).det < 0) :
    DifferentiableAt ℝ (sqrtg g) y := (hasFDerivAt_sqrtg hg hneg).differentiableAt

theorem pd_sqrtg (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) (hneg : (g y).det < 0) (σ : Fin 4) :
    pd (sqrtg g) σ y = 1 / (2 * sqrtg g y) * -pd (fun z => (g z).det) σ y := by
  simp only [pd]
  rw [(hasFDerivAt_sqrtg hg hneg).fderiv]
  simp only [_root_.smul_apply, _root_.neg_apply, smul_eq_mul]

/-- (1/√−g) ∂√−g/∂x_σ = ½ g^{μν} ∂g_{μν}/∂x_σ. -/
theorem sqrtg_log_deriv (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) (hneg : (g y).det < 0) (σ : Fin 4) :
    (sqrtg g y)⁻¹ * pd (sqrtg g) σ y = 1 / 2 * ∑ μ, ∑ ν, gup (g y) μ ν * pd (fun z => g z μ ν) σ y := by
  have hd : (g y).det ≠ 0 := hneg.ne
  have hs := sqrtg_mul_self hneg
  have hp := (sqrtg_pos hneg).ne'
  rw [pd_sqrtg hg hneg, pd_det hg hd]
  field_simp
  linear_combination (-(∑ μ, ∑ ν, gup (g y) μ ν * pd (fun z => g z μ ν) σ y)) * hs

end Calc

/-! ## p. 796 -/

theorem eq28 : Eq28 := by
  intro g y v hg hd
  refine ⟨ddet hg hd v, ?_⟩
  rw [ddet hg hd v]
  have h := g_dgup hg hd v
  calc ∑ μ, ∑ ν, gup (g y) μ ν * (g y).det * fderiv ℝ (fun z => g z μ ν) y v
      = (g y).det * ∑ μ, ∑ ν, gup (g y) μ ν * fderiv ℝ (fun z => g z μ ν) y v := by
        rw [mul_sum]; exact sum_congr rfl fun μ _ => by rw [mul_sum]; exact sum_congr rfl fun ν _ => by ring
    _ = -((g y).det * ∑ μ, ∑ ν, g y μ ν * fderiv ℝ (fun z => gup (g z) μ ν) y v) := by rw [h]; ring
    _ = -∑ μ, ∑ ν, g y μ ν * (g y).det * fderiv ℝ (fun z => gup (g z) μ ν) y v := by
        rw [mul_sum]; arith_congr
        exact sum_congr rfl fun μ _ => by rw [mul_sum]; exact sum_congr rfl fun ν _ => by ring

theorem eqDeltaTrace : EqDeltaTrace := by
  refine ⟨fun G hd => ⟨fun μ μ' => ?_, ?_⟩, fun g y v hg hd => ?_⟩
  · rw [g_gup G hd]; simp [delta]
  · simp only [g_gup G hd]; simp
  · rw [g_dgup hg hd v]; ring

theorem eq29 : Eq29 := by
  intro g y hg hneg σ
  have hd : (g y).det ≠ 0 := hneg.ne
  have hdiff : DifferentiableAt ℝ (fun z => -(g z).det) y := (differentiableAt_det hg).neg
  have hlog : pd (fun z => Real.log (-(g z).det)) σ y = (-(g y).det)⁻¹ * -pd (fun z => (g z).det) σ y := by
    rw [pd_log hdiff (by linarith), pd_neg]
  have h1 := sqrtg_log_deriv hg hneg σ
  have h3 : ∑ μ, ∑ ν, g y μ ν * pd (fun z => gup (g z) μ ν) σ y
      = -∑ μ, ∑ ν, gup (g y) μ ν * pd (fun z => g z μ ν) σ y := g_dgup hg hd (Pi.single σ 1)
  refine ⟨?_, ?_, ?_⟩
  · rw [h1, hlog, pd_det hg hd]; field_simp
  · rw [hlog, pd_det hg hd]; field_simp
  · rw [h3]; ring

theorem eq30 : Eq30 := by
  refine ⟨fun G hd μ ν => by rw [g_gup G hd]; simp [delta], fun g y hg hd μ ν => ⟨fun v => ?_, fun l => ?_⟩⟩
  · exact g_dgup_row hg hd v μ ν
  · exact g_dgup_row hg hd (Pi.single l 1) μ ν


/-! ## Symmetry near y -/

section Symm

variable {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} {y : Pt}

theorem ev_symm (hU : IsOpen U) (hy : y ∈ U) (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) (a b : Fin 4) :
    (fun z => g z a b) =ᶠ[𝓝 y] fun z => g z b a :=
  Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => hs z hz a b

theorem fderiv_symm (hU : IsOpen U) (hy : y ∈ U) (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) (a b : Fin 4) (v : Pt) :
    fderiv ℝ (fun z => g z a b) y v = fderiv ℝ (fun z => g z b a) y v := by
  rw [(ev_symm hU hy hs a b).fderiv_eq]

theorem pd_symm (hU : IsOpen U) (hy : y ∈ U) (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) (a b c : Fin 4) :
    pd (fun z => g z a b) c y = pd (fun z => g z b a) c y :=
  fderiv_symm hU hy hs a b _

theorem ev_gup_symm (hU : IsOpen U) (hy : y ∈ U) (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) (a b : Fin 4) :
    (fun z => gup (g z) a b) =ᶠ[𝓝 y] fun z => gup (g z) b a :=
  Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => gup_symm (g z) (hs z hz) a b

/-- (31), the d-row. -/
theorem dgup_symm (hU : IsOpen U) (hy : y ∈ U) (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ)
    (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) (hd : (g y).det ≠ 0) (v : Pt) (μ ν : Fin 4) :
    fderiv ℝ (fun z => gup (g z) μ ν) y v
      = -∑ α, ∑ β, gup (g y) μ α * gup (g y) ν β * fderiv ℝ (fun z => g z α β) y v := by
  rw [dgup hg hd v, sum_comm]
  arith_congr
  refine sum_congr rfl fun α _ => sum_congr rfl fun β _ => ?_
  rw [gup_symm (g y) (hs y hy) β ν, fderiv_symm hU hy hs β α v]; ring

/-- (32), the d-row. -/
theorem dg_symm (hU : IsOpen U) (hy : y ∈ U) (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ)
    (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) (hd : (g y).det ≠ 0) (v : Pt) (μ ν : Fin 4) :
    fderiv ℝ (fun z => g z μ ν) y v
      = -∑ α, ∑ β, g y μ α * g y ν β * fderiv ℝ (fun z => gup (g z) α β) y v := by
  have key : ∀ μ a, ∑ α, g y μ α * gup (g y) α a = if μ = a then 1 else 0 := fun μ a => by
    rw [← g_gup _ hd μ a]; exact sum_congr rfl fun α _ => by rw [gup_symm (g y) (hs y hy) α a]
  simp only [dgup_symm hU hy hs hg hd v, mul_neg, sum_neg_distrib, neg_neg, mul_sum]
  symm
  calc ∑ α, ∑ β, ∑ a, ∑ b, g y μ α * g y ν β * (gup (g y) α a * gup (g y) β b * fderiv ℝ (fun z => g z a b) y v)
      = ∑ a, ∑ b, ∑ α, ∑ β, g y μ α * g y ν β * (gup (g y) α a * gup (g y) β b * fderiv ℝ (fun z => g z a b) y v) :=
        sum_swap_pairs _
    _ = ∑ a, ∑ b, (∑ α, g y μ α * gup (g y) α a) * ((∑ β, g y ν β * gup (g y) β b) * fderiv ℝ (fun z => g z a b) y v) := by
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        rw [← mul_assoc, sum_mul_sum, sum_mul]
        exact sum_congr rfl fun α _ => by rw [sum_mul]; exact sum_congr rfl fun β _ => by ring
    _ = fderiv ℝ (fun z => g z μ ν) y v := by
        simp only [key, sum_delta2, sum_delta]

end Symm

/-! ## p. 796, the rows that use symmetry -/

theorem eq31 : Eq31 := fun _ _ _ hU hy hs hg hd μ ν =>
  ⟨fun v => dgup_symm hU hy hs hg hd v μ ν, fun σ => dgup_symm hU hy hs hg hd (Pi.single σ 1) μ ν⟩

theorem eq32 : Eq32 := fun _ _ _ hU hy hs hg hd μ ν =>
  ⟨fun v => dg_symm hU hy hs hg hd v μ ν, fun σ => dg_symm hU hy hs hg hd (Pi.single σ 1) μ ν⟩

theorem eq33 : Eq33 := by
  intro g U y hU hy hs α β σ
  simp only [br]
  rw [pd_symm hU hy hs β α σ, pd_symm hU hy hs σ α β, pd_symm hU hy hs β σ α]
  ring

theorem eq34 : Eq34 := by
  intro g U y hU hy hs hg hd μ ν σ
  have h : pd (fun z => gup (g z) μ ν) σ y
      = -∑ α, ∑ β, gup (g y) μ α * gup (g y) ν β * pd (fun z => g z α β) σ y :=
    dgup_symm hU hy hs hg hd (Pi.single σ 1) μ ν
  rw [h]
  simp only [eq33 g U y hU hy hs, mul_add, sum_add_distrib, chr23, mul_sum]
  arith_congr; arith_congr
  · exact sum_congr rfl fun α _ => sum_congr rfl fun β _ => by ring
  · rw [sum_comm]; exact sum_congr rfl fun β _ => sum_congr rfl fun α _ => by ring

theorem eq29a : Eq29a := by
  intro g U y hU hy hs hg hneg σ
  rw [sqrtg_log_deriv hg hneg σ]
  simp only [eq33 g U y hU hy hs, mul_add, sum_add_distrib, chr23]
  have h2 : ∑ μ, ∑ ν, gup (g y) μ ν * br g ν σ μ y = ∑ μ, ∑ ν, gup (g y) μ ν * br g μ σ ν y := by
    rw [sum_comm]; exact sum_congr rfl fun ν _ => sum_congr rfl fun μ _ => by rw [gup_symm (g y) (hs y hy) μ ν]
  rw [h2]; ring

/-! ## The field `dField` -/

theorem dField_apply (z : Pt) (a b : Fin 4) :
    dField z a b = if a = b then (![-1 - z 0, -1, -1, 1] : Fin 4 → ℝ) a else 0 := by
  simp [dField, diagonal_apply]

theorem dField_symm (z : Pt) (μ ν : Fin 4) : dField z μ ν = dField z ν μ := by
  simp only [dField_apply]
  by_cases h : μ = ν
  · subst h; rfl
  · simp [h, Ne.symm h]

theorem dField_diff (a b : Fin 4) (x : Pt) : DifferentiableAt ℝ (fun z => dField z a b) x := by
  simp only [dField_apply]
  split_ifs with h
  · subst h; fin_cases a <;> simp; fun_prop
  · exact differentiableAt_const _

theorem pd_lin (c : Fin 4) (x : Pt) : pd (fun z : Pt => -1 - z 0) c x = -(if (0 : Fin 4) = c then 1 else 0) := by
  rw [pd_sub (differentiableAt_const _) (differentiableAt_apply 0 x), pd_const, pd_coord']; ring

theorem pd_dField (a b c : Fin 4) (x : Pt) :
    pd (fun z => dField z a b) c x = if a = 0 ∧ b = 0 ∧ c = 0 then -1 else 0 := by
  simp only [dField_apply]
  by_cases h : a = b
  · subst h
    fin_cases a <;> fin_cases c <;> simp [pd_lin, pd_const']
  · simp only [h, ite_false, pd_const']
    rw [ite_eq_right]; rintro ⟨rfl, rfl, -⟩; exact h rfl

theorem det_dField0 : (dField 0).det = -1 := by
  simp [dField, det_diagonal, Fin.prod_univ_four]

theorem gup_dField0 : gup (dField 0) = diagonal ![-1, -1, -1, 1] := by
  have h : dField 0 * diagonal ![-1, -1, -1, 1] = 1 := by
    rw [dField, diagonal_mul_diagonal, ← diagonal_one]
    arith_congr; ext i; fin_cases i <;> simp
  rw [gup_eq, inv_eq_right_inv h, diagonal_transpose]

theorem eq34Printed : Eq34Printed := by
  refine ⟨dField_symm, fun μ ν => dField_diff μ ν 0, by rw [det_dField0]; norm_num, ?_, ?_⟩
  · rw [pd_dField]; simp
  · simp only [chr23, br, pd_dField, gup_dField0, Fin.sum_univ_four, diagonal_apply]
    norm_num

/-! ## p. 797 -/

theorem eqDivForm : EqDivForm := by
  intro g A y hg hd hA
  have hgup := diff_gup hg hd
  have h1 : ∑ μ, ∑ ν, gup (g y) μ ν * pd (fun z => A z μ) ν y
      = ∑ ν, pd (fun z => ∑ μ, gup (g z) μ ν * A z μ) ν y
        - ∑ μ, ∑ ν, A y μ * pd (fun z => gup (g z) μ ν) ν y := by
    have hp : ∀ ν, pd (fun z => ∑ μ, gup (g z) μ ν * A z μ) ν y
        = ∑ μ, (gup (g y) μ ν * pd (fun z => A z μ) ν y + A y μ * pd (fun z => gup (g z) μ ν) ν y) := by
      intro ν
      rw [pd_sum (F := fun μ z => gup (g z) μ ν * A z μ) (fun μ => (hgup μ ν).mul (hA μ))]
      exact sum_congr rfl fun μ _ => pd_mul (hgup μ ν) (hA μ) ν
    simp only [hp, sum_add_distrib]
    rw [sum_comm (f := fun ν μ => gup (g y) μ ν * pd (fun z => A z μ) ν y),
      sum_comm (f := fun ν μ => A y μ * pd (fun z => gup (g z) μ ν) ν y)]
    ring
  have h2 : ∑ μ, ∑ ν, gup (g y) μ ν * ∑ τ, chr23 g μ ν τ y * A y τ
      = 1 / 2 * ∑ τ, ∑ α, ∑ μ, ∑ ν, gup (g y) τ α * (pd (fun z => g z μ α) ν y + pd (fun z => g z ν α) μ y
        - pd (fun z => g z μ ν) α y) * gup (g y) μ ν * A y τ := by
    simp only [chr23, br, mul_sum, sum_mul]
    rw [sum_swap_pairs]
    exact sum_congr rfl fun τ _ => sum_congr rfl fun α _ => sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => by ring
  conv_lhs => simp only [ext1, of_apply, mul_sub, sum_sub_distrib]
  rw [h1, h2]

theorem eqDivCancel : EqDivCancel := by
  refine ⟨fun g A y => ?_, fun g A y hg hneg hA => ?_⟩
  · have h : ∀ τ ν, pd (fun z => gup (g z) τ ν) ν y * A τ = A τ * pd (fun z => gup (g z) τ ν) ν y :=
      fun τ ν => mul_comm _ _
    simp only [h]; ring
  · have hd : (g y).det ≠ 0 := hneg.ne
    have hgup := diff_gup hg hd
    have hB : ∀ ν, DifferentiableAt ℝ (fun z => ∑ μ, gup (g z) μ ν * A z μ) y := fun ν =>
      DifferentiableAt.fun_sum fun μ _ => (hgup μ ν).mul (hA μ)
    have hsp := (sqrtg_pos hneg).ne'
    have hp : ∀ ν, pd (fun z => sqrtg g z * ∑ μ, gup (g z) μ ν * A z μ) ν y
        = sqrtg g y * pd (fun z => ∑ μ, gup (g z) μ ν * A z μ) ν y
          + (∑ μ, gup (g y) μ ν * A y μ) * pd (sqrtg g) ν y := fun ν =>
      pd_mul (diff_sqrtg hg hneg) (hB ν) ν
    show _ = (sqrtg g y)⁻¹ * ∑ ν, pd (fun z => sqrtg g z * ∑ μ, gup (g z) μ ν * A z μ) ν y
    rw [sum_congr rfl fun ν _ => hp ν, sum_add_distrib, mul_add, mul_sum, mul_sum]
    arith_congr
    · exact sum_congr rfl fun ν _ => by rw [← mul_assoc, inv_mul_cancel₀ hsp, one_mul]
    · refine sum_congr rfl fun α _ => ?_
      rw [sum_mul, mul_sum]
      exact sum_congr rfl fun τ _ => by ring

theorem eqDivLastTerm : EqDivLastTerm := by
  intro g U y A hU hy hs hg hneg
  have hd : (g y).det ≠ 0 := hneg.ne
  have hsy := hs y hy
  have h31 : ∀ μ ν σ, pd (fun z => gup (g z) μ ν) σ y
      = -∑ α, ∑ β, gup (g y) μ α * gup (g y) ν β * pd (fun z => g z α β) σ y :=
    fun μ ν σ => dgup_symm hU hy hs hg hd (Pi.single σ 1) μ ν
  have ha : ∀ τ, ∑ α, ∑ μ, ∑ ν, gup (g y) τ α * gup (g y) μ ν * pd (fun z => g z μ α) ν y
      = -∑ ν, pd (fun z => gup (g z) τ ν) ν y := by
    intro τ
    simp only [h31, sum_neg_distrib, neg_neg]
    conv_lhs => rw [← sum_rot3]
    exact sum_congr rfl fun ν _ => sum_congr rfl fun α _ => sum_congr rfl fun μ _ => by
      rw [gup_symm (g y) hsy μ ν, pd_symm hU hy hs μ α]
  have hb : ∀ τ, ∑ α, ∑ μ, ∑ ν, gup (g y) τ α * gup (g y) μ ν * pd (fun z => g z ν α) μ y
      = -∑ μ, pd (fun z => gup (g z) τ μ) μ y := by
    intro τ
    simp only [h31, sum_neg_distrib, neg_neg]
    conv_lhs => rw [sum_comm]
    exact sum_congr rfl fun μ _ => sum_congr rfl fun α _ => sum_congr rfl fun ν _ => by
      rw [pd_symm hU hy hs ν α]
  have hc : ∀ τ, ∑ α, ∑ μ, ∑ ν, gup (g y) τ α * gup (g y) μ ν * pd (fun z => g z μ ν) α y
      = 2 * ∑ α, gup (g y) τ α * ((sqrtg g y)⁻¹ * pd (sqrtg g) α y) := by
    intro τ
    have hl : ∀ α, ∑ μ, ∑ ν, gup (g y) μ ν * pd (fun z => g z μ ν) α y
        = 2 * ((sqrtg g y)⁻¹ * pd (sqrtg g) α y) := fun α => by rw [sqrtg_log_deriv hg hneg α]; ring
    rw [mul_sum]
    refine sum_congr rfl fun α _ => ?_
    rw [show 2 * (gup (g y) τ α * ((sqrtg g y)⁻¹ * pd (sqrtg g) α y))
      = gup (g y) τ α * (2 * ((sqrtg g y)⁻¹ * pd (sqrtg g) α y)) by ring, ← hl α, mul_sum]
    exact sum_congr rfl fun μ _ => by rw [mul_sum]; exact sum_congr rfl fun ν _ => by ring
  have hτ : ∀ τ, ∑ α, ∑ μ, ∑ ν, gup (g y) τ α * (pd (fun z => g z μ α) ν y + pd (fun z => g z ν α) μ y
      - pd (fun z => g z μ ν) α y) * gup (g y) μ ν * A τ
      = A τ * ((∑ α, ∑ μ, ∑ ν, gup (g y) τ α * gup (g y) μ ν * pd (fun z => g z μ α) ν y)
        + (∑ α, ∑ μ, ∑ ν, gup (g y) τ α * gup (g y) μ ν * pd (fun z => g z ν α) μ y)
        - (∑ α, ∑ μ, ∑ ν, gup (g y) τ α * gup (g y) μ ν * pd (fun z => g z μ ν) α y)) := by
    intro τ
    simp only [mul_sub, mul_add, ← sum_add_distrib, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun α _ => sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => by ring
  simp only [hτ, ha, hb, hc]
  rw [sum_comm (f := fun α τ => (sqrtg g y)⁻¹ * pd (sqrtg g) α y * gup (g y) τ α * A τ)]
  rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun τ _ => ?_
  have e1 : ∑ ν, pd (fun z => gup (g z) τ ν) ν y * A τ = A τ * ∑ ν, pd (fun z => gup (g z) τ ν) ν y := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_comm _ _
  have e2 : ∑ α, (sqrtg g y)⁻¹ * pd (sqrtg g) α y * gup (g y) τ α * A τ
      = A τ * ∑ α, gup (g y) τ α * ((sqrtg g y)⁻¹ * pd (sqrtg g) α y) := by
    rw [mul_sum]; exact sum_congr rfl fun _ _ => by ring
  rw [e1, e2]; ring

theorem eq36 : Eq36 := by
  intro g U y A hU hy hs μ ν
  have h : ∑ τ, chr23 g μ ν τ y * A y τ = ∑ τ, chr23 g ν μ τ y * A y τ :=
    sum_congr rfl fun τ _ => by rw [chr23_symm hU hy hs μ ν τ]
  refine ⟨h, ?_⟩
  simp only [ext1, rot36, of_apply, h]
  ring

theorem eq37 : Eq37 := by
  intro g U y A hU hy hs hA μ ν σ
  have hc : ∀ a b c : Fin 4, ∑ τ, chr23 g a b τ y * A y τ c + ∑ τ, chr23 g b a τ y * A y c τ = 0 := by
    intro a b c
    rw [← sum_add_distrib]
    exact sum_eq_zero fun τ _ => by rw [chr23_symm hU hy hs b a τ, hA c τ]; ring
  have h1 := hc σ μ ν
  have h2 := hc ν σ μ
  have h3 := hc μ ν σ
  simp only [ext2, B37]
  linarith

theorem pd_anti {A : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} {y : Pt} (hU : IsOpen U) (hy : y ∈ U)
    (hA : ∀ z ∈ U, ∀ μ ν, A z μ ν = -A z ν μ) (a b c : Fin 4) :
    pd (fun z => A z a b) c y = -pd (fun z => A z b a) c y := by
  rw [← pd_neg]
  exact pd_eq_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => hA z hz a b) c

theorem eq37Antisym : Eq37Antisym := by
  intro A U y hU hy hA
  have p := pd_anti hU hy hA
  have s01 : ∀ μ ν σ, B37 A y ν μ σ = -B37 A y μ ν σ := fun μ ν σ => by
    simp only [B37]; rw [p ν μ σ, p μ σ ν, p σ ν μ]; ring
  have s12 : ∀ μ ν σ, B37 A y μ σ ν = -B37 A y μ ν σ := fun μ ν σ => by
    simp only [B37]; rw [p μ σ ν, p σ ν μ, p ν μ σ]; ring
  have s02 : ∀ μ ν σ, B37 A y σ ν μ = -B37 A y μ ν σ := fun μ ν σ => by
    simp only [B37]; rw [p σ ν μ, p ν μ σ, p μ σ ν]; ring
  intro a b hab i
  fin_cases a <;> fin_cases b <;> simp at hab ⊢
  · exact s01 _ _ _
  · exact s02 _ _ _
  · exact s01 _ _ _
  · exact s12 _ _ _
  · exact s02 _ _ _
  · exact s12 _ _ _

/-! ## The control of p. 797 -/

theorem pd_gup_dField (a b c : Fin 4) :
    pd (fun z => gup (dField z) a b) c 0 = if a = 0 ∧ b = 0 ∧ c = 0 then 1 else 0 := by
  have h := dgup_symm (g := dField) (U := Set.univ) isOpen_univ (Set.mem_univ 0) (fun z _ => dField_symm z)
    (fun μ ν => dField_diff μ ν 0) (by rw [det_dField0]; norm_num) (Pi.single c 1) a b
  change pd _ c 0 = -∑ α, ∑ β, gup (dField 0) a α * gup (dField 0) b β * pd (fun z => dField z α β) c 0 at h
  rw [h]
  simp only [gup_dField0, pd_dField, Fin.sum_univ_four, diagonal_apply]
  fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num

theorem eqDivFormPrinted : EqDivFormPrinted := by
  constructor
  · simp only [ext1, of_apply, chr23, br, pd_dField, pd_const', gup_dField0, Fin.sum_univ_four, diagonal_apply]
    norm_num
  · simp only [Fin.sum_univ_four, Pi.single_apply]
    simp only [pd_gup_dField, pd_dField, gup_dField0, diagonal_apply]
    norm_num
    rw [pd_gup_dField, pd_gup_dField, pd_gup_dField, pd_gup_dField]
    norm_num

/-! ## (35) -/

theorem eq35 : Eq35 := by
  have hcov : ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt) (A : Pt → Fin 4 → ℝ), IsOpen U → y ∈ U →
      (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) → (g y).det < 0 →
      (∀ μ, DifferentiableAt ℝ (fun z => A z μ) y) →
      ∑ μ, ∑ ν, gup (g y) μ ν * ext1 g A y μ ν = div35 g (fun z ν => ∑ μ, gup (g z) μ ν * A z μ) y := by
    intro g U y A hU hy hs hg hneg hA
    have e1 := eqDivForm g A y hg hneg.ne hA
    have e2 := eqDivLastTerm g U y (A y) hU hy hs hg hneg
    have e3 := eqDivCancel.1 g (A y) y
    have e4 := eqDivCancel.2 g A y hg hneg hA
    linarith
  refine ⟨hcov, fun g U y A hU hy hs hg hneg hA => ?_⟩
  have hd : (g y).det ≠ 0 := hneg.ne
  have hlow : ∀ μ, DifferentiableAt ℝ (fun z => ∑ l, g z μ l * A z l) y := fun μ =>
    DifferentiableAt.fun_sum fun l _ => (hg μ l).mul (hA l)
  rw [hcov g U y (fun z μ => ∑ l, g z μ l * A z l) hU hy hs hg hneg hlow]
  have hev : ∀ᶠ z in 𝓝 y, (g z).det ≠ 0 := (differentiableAt_det hg).continuousAt.eventually_ne hd
  have hB : ∀ z, (g z).det ≠ 0 → ∀ ν, ∑ μ, gup (g z) μ ν * ∑ l, g z μ l * A z l = A z ν := by
    intro z hz ν
    simp only [mul_sum]
    rw [sum_comm]
    simp only [← mul_assoc, ← sum_mul, gup_g _ hz, sum_delta]
  simp only [div35]
  arith_congr
  exact sum_congr rfl fun ν _ => pd_eq_of_eventuallyEq (by
    filter_upwards [hev] with z hz
    rw [hB z hz ν]) ν

/-! ## (38), (39) and the contractions -/

theorem eq38Form : Eq38Form := by
  intro g A y hg hd hA α β σ
  have hgup := diff_gup hg hd
  have hF : ∀ μ ν, DifferentiableAt ℝ (fun z => gup (g z) μ α * gup (g z) ν β * A z μ ν) y := fun μ ν =>
    ((hgup μ α).mul (hgup ν β)).mul (hA μ ν)
  have hp : pd (fun z => ∑ μ, ∑ ν, gup (g z) μ α * gup (g z) ν β * A z μ ν) σ y
      = ∑ μ, ∑ ν, (gup (g y) μ α * gup (g y) ν β * pd (fun z => A z μ ν) σ y
        + A y μ ν * (gup (g y) μ α * pd (fun z => gup (g z) ν β) σ y
          + gup (g y) ν β * pd (fun z => gup (g z) μ α) σ y)) := by
    rw [pd_sum (F := fun μ z => ∑ ν, gup (g z) μ α * gup (g z) ν β * A z μ ν)
      (fun μ => DifferentiableAt.fun_sum fun ν _ => hF μ ν)]
    refine sum_congr rfl fun μ _ => ?_
    rw [pd_sum (F := fun ν z => gup (g z) μ α * gup (g z) ν β * A z μ ν) (fun ν => hF μ ν)]
    refine sum_congr rfl fun ν _ => ?_
    rw [pd_mul (f := fun z => gup (g z) μ α * gup (g z) ν β) (h := fun z => A z μ ν)
      ((hgup μ α).mul (hgup ν β)) (hA μ ν), pd_mul (hgup μ α) (hgup ν β)]
  rw [hp, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun μ _ => ?_
  rw [← sum_sub_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun ν _ => by ring

theorem eq38 : Eq38 := by
  intro g U y A hU hy hs hg hd hA α β σ
  have hsy := hs y hy
  have G := fun a b => gup_symm (g y) hsy a b
  have C := fun a b c => chr23_symm (g := g) hU hy hs a b c
  have h34 := eq34 g U y hU hy hs hg hd
  -- ∂(up2) is ∂ of the printed contraction
  have hpd : pd (fun z => up2 (g z) (A z) α β) σ y
      = pd (fun z => ∑ μ, ∑ ν, gup (g z) μ α * gup (g z) ν β * A z μ ν) σ y := by
    refine pd_eq_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => ?_) σ
    simp only [up2, of_apply]
    exact sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => by
      rw [gup_symm (g z) (hs z hz) α μ, gup_symm (g z) (hs z hz) β ν]
  have hup : ∀ a b, up2 (g y) (A y) a b = ∑ μ, ∑ ν, gup (g y) μ a * gup (g y) ν b * A y μ ν := fun a b => by
    simp only [up2, of_apply]
    exact sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => by rw [G a μ, G b ν]
  have e0 := eq38Form g A y hg hd hA α β σ
  -- the four terms of ∂g^{νβ}, ∂g^{μα} by (34)
  obtain ⟨Gk, hGk⟩ := sym_rep2 G
  obtain ⟨Kk, hKk⟩ := sym_rep3 (f := fun a b c => chr23 g a b c y) C
  have r1 : ∑ μ, ∑ ν, gup (g y) μ α * pd (fun z => gup (g z) ν β) σ y * A y μ ν
      = -(∑ κ, chr23 g σ κ β y * up2 (g y) (A y) α κ
        + ∑ μ, ∑ ν, gup (g y) μ α * gup (g y) ν β * ∑ τ, chr23 g σ ν τ y * A y μ τ) := by
    simp only [h34, hup]
    simp only [hGk, hKk]
    simp only [neg_add, mul_neg, neg_mul, sum_neg_distrib, mul_add, add_mul, sum_add_distrib, mul_sum, sum_mul]
    arith_congr <;> arith_congr <;> sum3_ring
  have r2 : ∑ μ, ∑ ν, gup (g y) ν β * pd (fun z => gup (g z) μ α) σ y * A y μ ν
      = -(∑ κ, chr23 g σ κ α y * up2 (g y) (A y) κ β
        + ∑ μ, ∑ ν, gup (g y) μ α * gup (g y) ν β * ∑ τ, chr23 g σ μ τ y * A y τ ν) := by
    simp only [h34, hup]
    simp only [hGk, hKk]
    simp only [neg_add, mul_neg, neg_mul, sum_neg_distrib, mul_add, add_mul, sum_add_distrib, mul_sum, sum_mul]
    arith_congr <;> arith_congr <;> sum3_ring
  simp only [ext38, ext2, ← hpd] at e0 ⊢
  simp only [mul_sub, sum_sub_distrib]
  linarith

theorem eq39 : Eq39 := by
  intro g U y A hU hy hs hg hd hA μ α σ
  have hsy := hs y hy
  have G := fun a b => gup_symm (g y) hsy a b
  have C := fun a b c => chr23_symm (g := g) hU hy hs a b c
  have h34 := eq34 g U y hU hy hs hg hd
  have hgup := diff_gup hg hd
  have hp : pd (fun z => ∑ ν, gup (g z) ν α * A z μ ν) σ y
      = ∑ ν, (gup (g y) ν α * pd (fun z => A z μ ν) σ y + A y μ ν * pd (fun z => gup (g z) ν α) σ y) := by
    rw [pd_sum (F := fun ν z => gup (g z) ν α * A z μ ν) (fun ν => (hgup ν α).mul (hA μ ν))]
    exact sum_congr rfl fun ν _ => pd_mul (hgup ν α) (hA μ ν) σ
  obtain ⟨Gk, hGk⟩ := sym_rep2 G
  obtain ⟨Kk, hKk⟩ := sym_rep3 (f := fun a b c => chr23 g a b c y) C
  have r : ∑ ν, A y μ ν * pd (fun z => gup (g z) ν α) σ y
      = -(∑ τ, chr23 g σ τ α y * ∑ ν, gup (g y) ν τ * A y μ ν
        + ∑ ν, gup (g y) ν α * ∑ τ, chr23 g σ ν τ y * A y μ τ) := by
    simp only [h34]
    simp only [hGk, hKk]
    simp only [neg_add, mul_neg, sum_neg_distrib, mul_add, sum_add_distrib, mul_sum]
    arith_congr <;> arith_congr <;> sum2_ring
  have r0 : ∑ ν, gup (g y) ν α * ∑ τ, chr23 g σ μ τ y * A y τ ν
      = ∑ τ, chr23 g σ μ τ y * ∑ ν, gup (g y) ν α * A y τ ν := by
    simp only [mul_sum]; rw [sum_comm]
    exact sum_congr rfl fun τ _ => sum_congr rfl fun ν _ => by ring
  simp only [ext39, ext2, of_apply, hp]
  simp only [mul_sub, sum_sub_distrib, sum_add_distrib, r0]
  linarith

theorem eqContract38_left (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (A : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt)
    (α : Fin 4) : ∑ β, ext38 g A y α β β = ∑ β, pd (fun z => A z α β) β y + ∑ β, ∑ κ, chr23 g β κ β y * A y α κ
      + ∑ β, ∑ κ, chr23 g β κ α y * A y κ β := by
  simp only [ext38, sum_add_distrib]; ring

theorem eq40 : Eq40 := by
  intro g U y A hU hy hs hg hneg hA hanti α
  have C := fun a b c => chr23_symm (g := g) hU hy hs a b c
  have h0 : ∑ β, ∑ κ, chr23 g β κ α y * A y κ β = 0 := by
    have h : ∑ β, ∑ κ, chr23 g β κ α y * A y κ β = -∑ β, ∑ κ, chr23 g β κ α y * A y κ β := by
      conv_lhs => rw [sum_comm]
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun β _ => by
        rw [← sum_neg_distrib]; exact sum_congr rfl fun κ _ => by rw [C κ β α, hanti β κ]; ring
    linarith
  refine ⟨h0, ?_⟩
  have h29a := eq29a g U y hU hy hs hg hneg
  have hsp := (sqrtg_pos hneg).ne'
  have hp : ∀ β, pd (fun z => sqrtg g z * A z α β) β y
      = sqrtg g y * pd (fun z => A z α β) β y + A y α β * pd (sqrtg g) β y := fun β =>
    pd_mul (diff_sqrtg hg hneg) (hA α β) β
  rw [eqContract38_left, h0, add_zero, sum_congr rfl fun β _ => hp β, sum_add_distrib, mul_add, mul_sum,
    mul_sum]
  arith_congr
  · exact sum_congr rfl fun β _ => by rw [← mul_assoc, inv_mul_cancel₀ hsp, one_mul]
  · rw [sum_comm]
    refine sum_congr rfl fun κ _ => ?_
    rw [← sum_mul, ← h29a κ]; ring

/-! ## (41) -/

theorem eq41 : Eq41 := by
  intro g U y M hU hy hs hg hneg hM μ
  have h29a := eq29a g U y hU hy hs hg hneg
  have hsp := (sqrtg_pos hneg).ne'
  have hp : ∀ σ, pd (fun z => sqrtg g z * M z μ σ) σ y
      = sqrtg g y * pd (fun z => M z μ σ) σ y + M y μ σ * pd (sqrtg g) σ y := fun σ =>
    pd_mul (diff_sqrtg hg hneg) (hM μ σ) σ
  have hc : ∑ σ, ∑ τ, chr23 g σ τ σ y * M y μ τ = ∑ τ, (sqrtg g y)⁻¹ * pd (sqrtg g) τ y * M y μ τ := by
    rw [sum_comm]; exact sum_congr rfl fun τ _ => by rw [← sum_mul, h29a τ]
  simp only [ext39, sum_add_distrib, sum_sub_distrib, hc, sum_congr rfl fun σ _ => hp σ, mul_add, mul_sub, mul_sum]
  have e : ∀ τ, sqrtg g y * ((sqrtg g y)⁻¹ * pd (sqrtg g) τ y * M y μ τ) = M y μ τ * pd (sqrtg g) τ y := fun τ => by
    rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hsp, one_mul, mul_comm]
  simp only [e]
  have e2 : ∀ σ τ, sqrtg g y * (chr23 g σ μ τ y * M y τ σ) = chr23 g σ μ τ y * sqrtg g y * M y τ σ :=
    fun σ τ => by ring
  simp only [e2]
  ring

theorem eq41Bracket : Eq41Bracket := by
  intro g y M hsy μ
  arith_congr
  refine sum_congr rfl fun σ _ => ?_
  simp only [chr23, sum_mul, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun ρ _ => sum_congr rfl fun τ _ => by rw [gup_symm (g y) hsy τ ρ]; ring

theorem eq41Sym : Eq41Sym := by
  intro g U y A hU hy hs hA μ
  obtain ⟨D, hD⟩ := sym_rep3 (f := fun a b c => pd (fun z => g z a b) c y) (pd_symm hU hy hs)
  obtain ⟨Ak, hAk⟩ := sym_rep2 hA
  simp only [br, hD, hAk, Fin.sum_univ_four]
  ring

theorem eq41Lower : Eq41Lower := by
  intro g U y A hU hy hs hg hd μ
  have h32 : ∀ a b, pd (fun z => g z a b) μ y
      = -∑ α, ∑ β, g y a α * g y b β * pd (fun z => gup (g z) α β) μ y := fun a b =>
    dg_symm hU hy hs hg hd (Pi.single μ 1) a b
  simp only [h32, down2, of_apply]
  obtain ⟨Gk, hGk⟩ := sym_rep2 (hs y hy)
  simp only [hGk]
  simp only [mul_neg, neg_mul, sum_neg_distrib, neg_neg, mul_sum, sum_mul]
  sum4_ring

theorem down2_symm (G A : Matrix (Fin 4) (Fin 4) ℝ) (hA : ∀ a b, A a b = A b a)
    (ρ σ : Fin 4) : down2 G A ρ σ = down2 G A σ ρ := by
  simp only [down2, of_apply]
  rw [sum_comm]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by rw [hA b a]; ring

theorem eq41ab : Eq41ab := by
  intro g U y M hU hy hs hg hneg hM hsymA μ
  set Aup : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun ρ σ => ∑ τ, gup (g y) ρ τ * M y τ σ with hAup
  have hAs : ∀ ρ σ, Aup ρ σ = Aup σ ρ := fun ρ σ => by simp only [hAup, of_apply]; exact hsymA ρ σ
  have e41 := eq41 g U y M hU hy hs hg hneg hM μ
  have eB := eq41Bracket g y (M y) (hs y hy) μ
  have eS := eq41Sym g U y Aup hU hy hs hAs μ
  have eL := eq41Lower g U y Aup hU hy hs hg hneg.ne μ
  have eBr : ∑ σ, ∑ ρ, br g σ μ ρ y * sqrtg g y * ∑ τ, gup (g y) ρ τ * M y τ σ
      = ∑ σ, ∑ ρ, br g σ μ ρ y * sqrtg g y * Aup ρ σ := by simp only [hAup, of_apply]
  have t1 : ∑ ρ, ∑ σ, pd (fun z => g z ρ σ) μ y * sqrtg g y * ∑ τ, gup (g y) ρ τ * M y τ σ
      = ∑ ρ, ∑ σ, sqrtg g y * pd (fun z => g z ρ σ) μ y * Aup ρ σ :=
    sum_congr rfl fun ρ _ => sum_congr rfl fun σ _ => by simp only [hAup, of_apply]; ring
  have t2 : ∑ ρ, ∑ σ, pd (fun z => gup (g z) ρ σ) μ y * sqrtg g y * down2 (g y) Aup σ ρ
      = ∑ ρ, ∑ σ, sqrtg g y * pd (fun z => gup (g z) ρ σ) μ y * down2 (g y) Aup ρ σ :=
    sum_congr rfl fun ρ _ => sum_congr rfl fun σ _ => by rw [down2_symm (g y) Aup hAs σ ρ]; ring
  rw [t1, t2]
  constructor <;> linarith


/-! ## Changes of coordinates -/

/-! ### Sums over index tuples -/

theorem sum_tuple1 (F : (Fin 1 → Fin 4) → ℝ) : ∑ j, F j = ∑ a, F ![a] := by
  rw [← (Equiv.funUnique (Fin 1) (Fin 4)).symm.sum_comp]
  refine sum_congr rfl fun a _ => congrArg F ?_
  funext i; fin_cases i; rfl

theorem sum_tuple2 (F : (Fin 2 → Fin 4) → ℝ) : ∑ j, F j = ∑ a, ∑ b, F ![a, b] := by
  rw [← (piFinTwoEquiv fun _ => Fin 4).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => congrArg F ?_
  funext i; fin_cases i <;> rfl

theorem sum_tuple3 (F : (Fin 3 → Fin 4) → ℝ) : ∑ j, F j = ∑ a, ∑ b, ∑ c, F ![a, b, c] := by
  rw [← (Fin.consEquiv fun _ => Fin 4).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [← (piFinTwoEquiv fun _ => Fin 4).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun b _ => sum_congr rfl fun c _ => congrArg F ?_
  funext i; fin_cases i <;> rfl

/-- The covariant law of rank 3 as three sums. -/
theorem covN3 (J : Matrix (Fin 4) (Fin 4) ℝ) (T : Tensor 3) (a b c : Fin 4) :
    covN J T ![a, b, c] = ∑ p, ∑ q, ∑ r, J⁻¹ p a * J⁻¹ q b * J⁻¹ r c * T ![p, q, r] := by
  rw [covN, sum_tuple3]
  simp [Fin.prod_univ_three]

/-- The mixed law with one covariant and two contravariant indices as three sums. -/
theorem mixedN12 (J : Matrix (Fin 4) (Fin 4) ℝ) (T : MTensor 1 2) (σ α β : Fin 4) :
    mixedN J T ![σ] ![α, β] = ∑ r, ∑ a, ∑ b, J⁻¹ r σ * (J α a * J β b) * T ![r] ![a, b] := by
  rw [mixedN, sum_tuple1]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_tuple2]
  simp [Fin.prod_univ_two]

/-- The mixed law with two covariant and one contravariant index as three sums. -/
theorem mixedN21 (J : Matrix (Fin 4) (Fin 4) ℝ) (T : MTensor 2 1) (μ σ α : Fin 4) :
    mixedN J T ![μ, σ] ![α] = ∑ p, ∑ r, ∑ a, J⁻¹ p μ * J⁻¹ r σ * J α a * T ![p, r] ![a] := by
  rw [mixedN, sum_tuple2]
  refine sum_congr rfl fun p _ => sum_congr rfl fun r _ => ?_
  rw [sum_tuple1]
  simp [Fin.prod_univ_two]

theorem sum_move4 (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ a, ∑ b, ∑ c, ∑ d, f a b c d = ∑ b, ∑ c, ∑ d, ∑ a, f a b c d := by
  rw [sum_comm]; refine sum_congr rfl fun b _ => ?_
  rw [sum_comm]; refine sum_congr rfl fun c _ => ?_
  exact sum_comm

/-! ### The algebra of the laws -/

theorem inv_mul_J (J : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0) : J⁻¹ * J = 1 :=
  nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hJ)

theorem inv_mul_J_apply (J : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0) (r b : Fin 4) :
    ∑ l, J⁻¹ r l * J l b = if r = b then 1 else 0 := by
  have h := congrFun (congrFun (inv_mul_J J hJ) r) b
  rwa [Matrix.mul_apply, Matrix.one_apply] at h

theorem cov2_mat (J X : Matrix (Fin 4) (Fin 4) ℝ) : Matrix.of (cov2 J X) = J⁻¹ᵀ * X * J⁻¹ := by
  ext σ τ; rw [of_apply, cov2_apply_eq]

theorem contra2_mat (J X : Matrix (Fin 4) (Fin 4) ℝ) : Matrix.of (contra2 J X) = J * X * Jᵀ := by
  ext σ τ; rw [of_apply, contra2_eq]

theorem mixed2_mat (J X : Matrix (Fin 4) (Fin 4) ℝ) : Matrix.of (mixed2 J X) = J⁻¹ᵀ * X * Jᵀ := by
  ext σ τ; rw [of_apply, mixed2_eq']

/-- A_{μν} = g_{μα} g_{νβ} A^{αβ} of the transformed arrays is the transformed A_{μν}. -/
theorem down2_law (J G A : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0) :
    down2 (Matrix.of (cov2 J G)) (Matrix.of (contra2 J A)) = Matrix.of (cov2 J (down2 G A)) := by
  have h1 := inv_mul_J J hJ
  rw [cov2_mat, cov2_mat, contra2_mat, down2_eq, down2_eq]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc J⁻¹ J, h1, Matrix.one_mul, ← Matrix.mul_assoc Jᵀ J⁻¹ᵀ, ← transpose_mul, h1,
    transpose_one, Matrix.one_mul]

/-- A_{μν} = g_{να} A_μ^α of the transformed arrays is the transformed A_{μν}. -/
theorem lowM_law (J G M : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0) :
    (Matrix.of fun μ ν => ∑ α, Matrix.of (cov2 J G) ν α * Matrix.of (mixed2 J M) μ α)
      = Matrix.of (cov2 J (Matrix.of fun μ ν => ∑ α, G ν α * M μ α)) := by
  have h1 := inv_mul_J J hJ
  have e1 : ∀ X Y : Matrix (Fin 4) (Fin 4) ℝ, (Matrix.of fun μ ν => ∑ α, X ν α * Y μ α) = Y * Xᵀ :=
    fun X Y => by
      ext μ ν; simp only [of_apply, Matrix.mul_apply, transpose_apply]
      exact sum_congr rfl fun _ _ => mul_comm _ _
  rw [e1, e1, mixed2_mat, cov2_mat, cov2_mat]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Jᵀ J⁻¹ᵀ, ← transpose_mul, h1, transpose_one, Matrix.one_mul]

/-- A_μ = g_{μλ} A^λ of the transformed arrays is the transformed A_μ. -/
theorem lower1_law (J G : Matrix (Fin 4) (Fin 4) ℝ) (A : Fin 4 → ℝ) (hJ : J.det ≠ 0) (μ : Fin 4) :
    ∑ l, Matrix.of (cov2 J G) μ l * contra1 J A l = cov1 J (fun μ => ∑ l, G μ l * A l) μ := by
  have h1 := inv_mul_J J hJ
  rw [cov2_mat]
  change ((J⁻¹ᵀ * G * J⁻¹) *ᵥ (J *ᵥ A)) μ = (J⁻¹ᵀ *ᵥ (G *ᵥ A)) μ
  rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, h1, Matrix.mul_one]

/-- The contraction g^{μν} A_{μν} of transformed arrays is that of the arrays. -/
theorem contract_law (J P X : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0) :
    ∑ μ, ∑ ν, (J * P * Jᵀ) μ ν * cov2 J X μ ν = ∑ μ, ∑ ν, P μ ν * X μ ν := by
  have h1 := inv_mul_J J hJ
  have hh : ∀ A B : Matrix (Fin 4) (Fin 4) ℝ, ∑ μ, ∑ ν, A μ ν * B μ ν = (A * Bᵀ).trace := fun A B => by
    simp [Matrix.trace, Matrix.mul_apply]
  simp only [cov2_apply_eq]
  rw [hh, hh]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Jᵀ J⁻¹ᵀ, ← transpose_mul, h1, transpose_one, Matrix.one_mul, Matrix.trace_mul_comm,
    Matrix.mul_assoc, Matrix.mul_assoc, h1, Matrix.mul_one]

theorem contra2_cov2_law (J G W : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0) (α β : Fin 4) :
    contra2 (J * G * Jᵀ) (Matrix.of (cov2 J W)) α β = contra2 J (Matrix.of (contra2 G W)) α β := by
  have h1 := inv_mul_J J hJ
  rw [contra2_eq, contra2_eq, cov2_mat, contra2_mat]
  simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc J⁻¹ J, h1, Matrix.one_mul, ← Matrix.mul_assoc Jᵀ J⁻¹ᵀ, ← transpose_mul, h1,
    transpose_one, Matrix.one_mul]

/-- The algebra of `Eq38Tensor`: g′^{αμ} g′^{βν} times the covariant law of rank 3. -/
theorem jet38 (J G : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0) (X : Fin 4 → Fin 4 → Fin 4 → ℝ) (α β σ : Fin 4) :
    ∑ μ, ∑ ν, (J * G * Jᵀ) α μ * (J * G * Jᵀ) β ν * ∑ p, ∑ q, ∑ r, J⁻¹ p μ * J⁻¹ q ν * J⁻¹ r σ * X p q r
      = ∑ r, ∑ a, ∑ b, J⁻¹ r σ * (J α a * J β b) * ∑ p, ∑ q, G a p * G b q * X p q r := by
  have key : ∀ r, ∑ μ, ∑ ν, (J * G * Jᵀ) α μ * (J * G * Jᵀ) β ν
        * ∑ p, ∑ q, J⁻¹ p μ * J⁻¹ q ν * (J⁻¹ r σ * X p q r)
      = ∑ a, ∑ b, J α a * J β b * ∑ p, ∑ q, G a p * G b q * (J⁻¹ r σ * X p q r) := fun r => by
    have h := contra2_cov2_law J G (Matrix.of fun p q => J⁻¹ r σ * X p q r) hJ α β
    simpa only [contra2, cov2, of_apply] using h
  have hL : ∀ μ ν, ∑ p, ∑ q, ∑ r, J⁻¹ p μ * J⁻¹ q ν * J⁻¹ r σ * X p q r
      = ∑ r, ∑ p, ∑ q, J⁻¹ p μ * J⁻¹ q ν * (J⁻¹ r σ * X p q r) := fun μ ν => by
    rw [sum_rot3']
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [hL, mul_sum]
  rw [sum_rot3']
  refine sum_congr rfl fun r _ => ?_
  have k := key r
  simp only [mul_sum] at k
  rw [k]
  exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun p _ => sum_congr rfl fun q _ => by
    ring

theorem gupK (J G : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0) (α q : Fin 4) :
    ∑ ν, (J * G * Jᵀ) α ν * J⁻¹ q ν = ∑ a, J α a * G a q := by
  have h1 := inv_mul_J J hJ
  have h : J * G * Jᵀ * J⁻¹ᵀ = J * G := by
    rw [Matrix.mul_assoc, ← transpose_mul, h1, transpose_one, Matrix.mul_one]
  have := congrFun (congrFun h α) q
  rw [Matrix.mul_apply, Matrix.mul_apply] at this
  simpa only [transpose_apply] using this

/-- The algebra of `Eq39Tensor`: g′^{αν} times the covariant law of rank 3. -/
theorem jet39 (J G : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0) (X : Fin 4 → Fin 4 → Fin 4 → ℝ) (α μ σ : Fin 4) :
    ∑ ν, (J * G * Jᵀ) α ν * ∑ p, ∑ q, ∑ r, J⁻¹ p μ * J⁻¹ q ν * J⁻¹ r σ * X p q r
      = ∑ p, ∑ r, ∑ a, J⁻¹ p μ * J⁻¹ r σ * J α a * ∑ q, G a q * X p q r := by
  have hK := gupK J G hJ α
  simp only [mul_sum]
  rw [sum_move4]
  refine sum_congr rfl fun p _ => ?_
  have h : ∀ q r, ∑ ν, (J * G * Jᵀ) α ν * (J⁻¹ p μ * J⁻¹ q ν * J⁻¹ r σ * X p q r)
      = ∑ a, J⁻¹ p μ * J⁻¹ r σ * J α a * (G a q * X p q r) := fun q r => by
    calc _ = (∑ ν, (J * G * Jᵀ) α ν * J⁻¹ q ν) * (J⁻¹ p μ * J⁻¹ r σ * X p q r) := by
          rw [sum_mul]; exact sum_congr rfl fun ν _ => by ring
      _ = _ := by rw [hK q, sum_mul]; exact sum_congr rfl fun a _ => by ring
  simp only [h]
  rw [sum_rot3]

/-! ### Lowering an index at a point -/

theorem gsum_chr {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt} (hsy : ∀ μ ν, g y μ ν = g y ν μ)
    (hd : (g y).det ≠ 0) (a σ b : Fin 4) : ∑ τ, g y a τ * chr23 g σ b τ y = br g σ b a y := by
  simp only [chr23, mul_sum]
  rw [sum_comm]
  have h : ∀ ρ, ∑ τ, g y a τ * (gup (g y) τ ρ * br g σ b ρ y) = (if a = ρ then 1 else 0) * br g σ b ρ y :=
    fun ρ => by
      rw [← g_gup (g y) hd a ρ, sum_mul]
      exact sum_congr rfl fun τ _ => by rw [gup_symm (g y) hsy τ ρ]; ring
  simp only [h, sum_delta]

/-- ∂g_{μα}/∂x_σ = g_{ατ} {σμ, τ} + g_{μτ} {σα, τ}, at a point near which g is symmetric. -/
theorem metric_compat {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} {y : Pt} (hU : IsOpen U) (hy : y ∈ U)
    (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) (hd : (g y).det ≠ 0) (μ α σ : Fin 4) :
    pd (fun z => g z μ α) σ y = ∑ τ, g y α τ * chr23 g σ μ τ y + ∑ τ, g y μ τ * chr23 g σ α τ y := by
  rw [gsum_chr (hs y hy) hd, gsum_chr (hs y hy) hd]
  simp only [br]
  rw [pd_symm hU hy hs α μ σ]
  ring

/-- (27) of A_{μν} = g_{μa} g_{νb} A^{ab} is g_{μa} g_{νb} times (38) of A^{ab}. -/
theorem ext2_down2 {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} {y : Pt} {A : Pt → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hy : y ∈ U) (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ)
    (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) (hd : (g y).det ≠ 0)
    (hA : ∀ α β, DifferentiableAt ℝ (fun z => A z α β) y) (μ ν σ : Fin 4) :
    ext2 g (fun z => down2 (g z) (A z)) y μ ν σ = ∑ a, ∑ b, g y μ a * g y ν b * ext38 g A y a b σ := by
  have hsy := hs y hy
  have hmc := metric_compat hU hy hs hd
  have hpd : pd (fun z => down2 (g z) (A z) μ ν) σ y
      = ∑ a, ∑ b, ((∑ τ, g y a τ * chr23 g σ μ τ y + ∑ τ, g y μ τ * chr23 g σ a τ y) * g y ν b * A y a b
        + g y μ a * (∑ τ, g y b τ * chr23 g σ ν τ y + ∑ τ, g y ν τ * chr23 g σ b τ y) * A y a b
        + g y μ a * g y ν b * pd (fun z => A z a b) σ y) := by
    simp only [down2, of_apply]
    rw [pd_sum (F := fun a z => ∑ b, g z μ a * g z ν b * A z a b)
      (fun a => DifferentiableAt.fun_sum fun b _ => ((hg μ a).mul (hg ν b)).mul (hA a b))]
    refine sum_congr rfl fun a _ => ?_
    rw [pd_sum (F := fun b z => g z μ a * g z ν b * A z a b) (fun b => ((hg μ a).mul (hg ν b)).mul (hA a b))]
    refine sum_congr rfl fun b _ => ?_
    rw [pd_mul (f := fun z => g z μ a * g z ν b) (h := fun z => A z a b) ((hg μ a).mul (hg ν b)) (hA a b),
      pd_mul (hg μ a) (hg ν b), hmc μ a σ, hmc ν b σ]
    ring
  obtain ⟨Gk, hGk⟩ := sym_rep2 hsy
  have p1 : ∑ a, ∑ b, (∑ τ, g y a τ * chr23 g σ μ τ y) * g y ν b * A y a b
      = ∑ τ, chr23 g σ μ τ y * ∑ a, ∑ b, g y τ a * g y ν b * A y a b := by
    simp only [hGk, mul_sum, sum_mul]; sum3_ring
  have p2 : ∑ a, ∑ b, (∑ τ, g y μ τ * chr23 g σ a τ y) * g y ν b * A y a b
      = ∑ a, ∑ b, g y μ a * g y ν b * ∑ κ, chr23 g σ κ a y * A y κ b := by
    simp only [mul_sum, sum_mul]; sum3_ring
  have p3 : ∑ a, ∑ b, g y μ a * (∑ τ, g y b τ * chr23 g σ ν τ y) * A y a b
      = ∑ τ, chr23 g σ ν τ y * ∑ a, ∑ b, g y μ a * g y τ b * A y a b := by
    simp only [hGk, mul_sum, sum_mul]; sum3_ring
  have p4 : ∑ a, ∑ b, g y μ a * (∑ τ, g y ν τ * chr23 g σ b τ y) * A y a b
      = ∑ a, ∑ b, g y μ a * g y ν b * ∑ κ, chr23 g σ κ b y * A y a κ := by
    simp only [mul_sum, sum_mul]; sum3_ring
  rw [ext2, hpd]
  simp only [ext38, down2, of_apply]
  simp only [add_mul, mul_add, sum_add_distrib]
  linarith [p1, p2, p3, p4]

/-- (38) of A^{αβ} is g^{αμ} g^{βν} times (27) of A_{μν} = g_{μa} g_{νb} A^{ab}, at a point. -/
theorem ext38_up {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} {y : Pt} {A : Pt → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hy : y ∈ U) (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ)
    (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) (hd : (g y).det ≠ 0)
    (hA : ∀ α β, DifferentiableAt ℝ (fun z => A z α β) y) (α β σ : Fin 4) :
    ext38 g A y α β σ
      = ∑ μ, ∑ ν, gup (g y) α μ * gup (g y) β ν * ext2 g (fun z => down2 (g z) (A z)) y μ ν σ := by
  have hsy := hs y hy
  have hδ : ∀ α a, ∑ μ, gup (g y) α μ * g y μ a = if α = a then 1 else 0 := fun α a => by
    rw [← gup_g (g y) hd α a]; exact sum_congr rfl fun μ _ => by rw [gup_symm (g y) hsy α μ]
  simp only [ext2_down2 hU hy hs hg hd hA, mul_sum]
  rw [sum_swap_pairs]
  symm
  calc ∑ a, ∑ b, ∑ μ, ∑ ν, gup (g y) α μ * gup (g y) β ν * (g y μ a * g y ν b * ext38 g A y a b σ)
      = ∑ a, ∑ b, (∑ μ, gup (g y) α μ * g y μ a) * (∑ ν, gup (g y) β ν * g y ν b) * ext38 g A y a b σ := by
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        simp only [sum_mul, mul_sum]
        sum2_ring
    _ = ext38 g A y α β σ := by simp only [hδ]; simp

/-- (27) of A_{μν} = g_{νa} A_μ^a is g_{νa} times (39) of A_μ^a. -/
theorem ext2_lowM {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} {y : Pt} {M : Pt → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hy : y ∈ U) (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ)
    (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) (hd : (g y).det ≠ 0)
    (hM : ∀ μ α, DifferentiableAt ℝ (fun z => M z μ α) y) (μ ν σ : Fin 4) :
    ext2 g (fun z => Matrix.of fun μ ν => ∑ α, g z ν α * M z μ α) y μ ν σ = ∑ a, g y ν a * ext39 g M y μ a σ := by
  have hsy := hs y hy
  have hmc := metric_compat hU hy hs hd
  have hpd : pd (fun z => (Matrix.of fun μ ν => ∑ α, g z ν α * M z μ α) μ ν) σ y
      = ∑ a, (g y ν a * pd (fun z => M z μ a) σ y
        + M y μ a * (∑ τ, g y a τ * chr23 g σ ν τ y + ∑ τ, g y ν τ * chr23 g σ a τ y)) := by
    simp only [of_apply]
    rw [pd_sum (F := fun a z => g z ν a * M z μ a) (fun a => (hg ν a).mul (hM μ a))]
    refine sum_congr rfl fun a _ => ?_
    rw [pd_mul (hg ν a) (hM μ a), hmc ν a σ]
  obtain ⟨Gk, hGk⟩ := sym_rep2 hsy
  have q1 : ∑ a, M y μ a * ∑ τ, g y a τ * chr23 g σ ν τ y
      = ∑ τ, chr23 g σ ν τ y * ∑ α, g y τ α * M y μ α := by
    simp only [hGk, mul_sum]; sum2_ring
  have q2 : ∑ a, M y μ a * ∑ τ, g y ν τ * chr23 g σ a τ y
      = ∑ a, g y ν a * ∑ τ, chr23 g σ τ a y * M y μ τ := by
    simp only [mul_sum]; sum2_ring
  have q3 : ∑ τ, chr23 g σ μ τ y * ∑ α, g y ν α * M y τ α
      = ∑ a, g y ν a * ∑ τ, chr23 g σ μ τ y * M y τ a := by
    simp only [mul_sum]; sum2_ring
  rw [ext2, hpd]
  simp only [ext39, of_apply]
  simp only [mul_add, mul_sub, sum_add_distrib, sum_sub_distrib]
  linarith [q1, q2, q3]

/-- (39) of A_μ^α is g^{αν} times (27) of A_{μν} = g_{νa} A_μ^a, at a point. -/
theorem ext39_up {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} {y : Pt} {M : Pt → Matrix (Fin 4) (Fin 4) ℝ}
    (hU : IsOpen U) (hy : y ∈ U) (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ)
    (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) (hd : (g y).det ≠ 0)
    (hM : ∀ μ α, DifferentiableAt ℝ (fun z => M z μ α) y) (μ α σ : Fin 4) :
    ext39 g M y μ α σ
      = ∑ ν, gup (g y) α ν * ext2 g (fun z => Matrix.of fun μ ν => ∑ α, g z ν α * M z μ α) y μ ν σ := by
  have hsy := hs y hy
  have hδ : ∀ α a, ∑ ν, gup (g y) α ν * g y ν a = if α = a then 1 else 0 := fun α a => by
    rw [← gup_g (g y) hd α a]; exact sum_congr rfl fun μ _ => by rw [gup_symm (g y) hsy α μ]
  simp only [ext2_lowM hU hy hs hg hd hM, mul_sum]
  rw [sum_comm]
  symm
  calc ∑ a, ∑ ν, gup (g y) α ν * (g y ν a * ext39 g M y μ a σ)
      = ∑ a, (∑ ν, gup (g y) α ν * g y ν a) * ext39 g M y μ a σ := by
        refine sum_congr rfl fun a _ => ?_
        rw [sum_mul]; exact sum_congr rfl fun ν _ => by ring
    _ = ext39 g M y μ α σ := by simp only [hδ, sum_delta]

/-! ### The fields of K′ at e(y) -/

section Primed

variable {e : Pt ≃ Pt} (he : ContDiff ℝ 2 e) (he' : ContDiff ℝ 2 e.symm)
include he he'

/-- The entries of ∂x′/∂x at e⁻¹(w) are differentiable in w. -/
theorem jac_e_entry_diff (σ ν : Fin 4) (w : Pt) : DifferentiableAt ℝ (fun w => jac e (e.symm w) σ ν) w := by
  have h1 : ContDiff ℝ 1 (fun z => jac e z σ ν) := jac_entry_contDiff (e := e.symm) he σ ν
  exact (h1.differentiable (by norm_num) _).comp w (he'.differentiable (by norm_num) w)

theorem jac_inv_symm (w : Pt) : (jac e (e.symm w))⁻¹ = jac e.symm w := by
  rw [← jac_symm e he he' (e.symm w), e.apply_symm_apply]

theorem g'_diff {g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ} (hg' : ∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z)))
    {y : Pt} (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) (α σ : Fin 4) :
    DifferentiableAt ℝ (fun w => g' w α σ) (e y) := by
  have hfun : (fun w => g' w α σ) = fun w => ∑ μ, ∑ ν, jac e.symm w μ α * jac e.symm w ν σ * g (e.symm w) μ ν :=
    funext fun w => g'_apply he he' hg' w α σ
  rw [hfun]
  exact DifferentiableAt.fun_sum fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
    ((jac_entry_diff he' μ α _).mul (jac_entry_diff he' ν σ _)).mul
      (diff_comp_symm he' (f := fun z => g z μ ν) (hg μ ν))

theorem g'_det_ne {g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ} (hg' : ∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z)))
    {y : Pt} (hd : (g y).det ≠ 0) : (g' (e y)).det ≠ 0 := by
  rw [hg' y, det_cov2]
  exact mul_ne_zero (pow_ne_zero 2 (det_inv_ne _ (det_jac_ne e he he' y))) hd

set_option maxHeartbeats 1000000 in
theorem g'_det_neg {g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ}
    (hg' : ∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z))) {y : Pt} (hneg : (g y).det < 0) :
    (g' (e y)).det < 0 := by
  have h : (jac e y)⁻¹.det ≠ 0 := det_inv_ne _ (det_jac_ne e he he' y)
  have hc : (g' (e y)).det = (jac e y)⁻¹.det ^ 2 * (g y).det := (congrArg Matrix.det (hg' y)).trans (det_cov2 _ _)
  rw [hc]
  generalize (jac e y)⁻¹.det = a at h
  generalize (g y).det = b at hneg
  exact mul_neg_of_pos_of_neg (even_two.pow_pos h) hneg

theorem gup_g' {g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ} (hg' : ∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z)))
    (y : Pt) : gup (g' (e y)) = jac e y * gup (g y) * (jac e y)ᵀ := by
  rw [hg' y]; exact gup_cov2 _ _ (det_jac_ne e he he' y)

theorem contra1_diff {A A' : Pt → Fin 4 → ℝ} (hA' : ∀ z, A' (e z) = contra1 (jac e z) (A z)) {y : Pt}
    (hA : ∀ ν, DifferentiableAt ℝ (fun z => A z ν) y) (σ : Fin 4) :
    DifferentiableAt ℝ (fun w => A' w σ) (e y) := by
  have hfun : (fun w => A' w σ) = fun w => ∑ ν, jac e (e.symm w) σ ν * A (e.symm w) ν := funext fun w => by
    have h := congrFun (hA' (e.symm w)) σ
    rw [e.apply_symm_apply] at h
    rw [h, contra1]
  rw [hfun]
  exact DifferentiableAt.fun_sum fun ν _ =>
    (jac_e_entry_diff he he' σ ν _).mul (diff_comp_symm he' (f := fun z => A z ν) (hA ν))

theorem contra2_diff {A A' : Pt → Matrix (Fin 4) (Fin 4) ℝ}
    (hA' : ∀ z, A' (e z) = Matrix.of (contra2 (jac e z) (A z))) {y : Pt}
    (hA : ∀ α β, DifferentiableAt ℝ (fun z => A z α β) y) (α β : Fin 4) :
    DifferentiableAt ℝ (fun w => A' w α β) (e y) := by
  have hfun : (fun w => A' w α β)
      = fun w => ∑ μ, ∑ ν, jac e (e.symm w) α μ * jac e (e.symm w) β ν * A (e.symm w) μ ν := funext fun w => by
    have h := congrFun (congrFun (hA' (e.symm w)) α) β
    rw [e.apply_symm_apply] at h
    rw [h, of_apply, contra2]
  rw [hfun]
  exact DifferentiableAt.fun_sum fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
    ((jac_e_entry_diff he he' α μ _).mul (jac_e_entry_diff he he' β ν _)).mul
      (diff_comp_symm he' (f := fun z => A z μ ν) (hA μ ν))

theorem mixed2_diff {M M' : Pt → Matrix (Fin 4) (Fin 4) ℝ}
    (hM' : ∀ z, M' (e z) = Matrix.of (mixed2 (jac e z) (M z))) {y : Pt}
    (hM : ∀ μ α, DifferentiableAt ℝ (fun z => M z μ α) y) (σ τ : Fin 4) :
    DifferentiableAt ℝ (fun w => M' w σ τ) (e y) := by
  have hfun : (fun w => M' w σ τ)
      = fun w => ∑ α, ∑ β, jac e (e.symm w) τ β * jac e.symm w α σ * M (e.symm w) α β := funext fun w => by
    have h := congrFun (congrFun (hM' (e.symm w)) σ) τ
    rw [e.apply_symm_apply] at h
    rw [h, of_apply, mixed2, jac_inv_symm he he' w]
  rw [hfun]
  exact DifferentiableAt.fun_sum fun α _ => DifferentiableAt.fun_sum fun β _ =>
    ((jac_e_entry_diff he he' τ β _).mul (jac_entry_diff he' α σ _)).mul
      (diff_comp_symm he' (f := fun z => M z α β) (hM α β))

omit he in
theorem primed_open {U : Set Pt} (hU : IsOpen U) : IsOpen (e.symm ⁻¹' U) := hU.preimage he'.continuous

omit he he' in
theorem primed_mem {U : Set Pt} {y : Pt} (hy : y ∈ U) : e y ∈ e.symm ⁻¹' U := by
  show e.symm (e y) ∈ U; rw [e.symm_apply_apply]; exact hy

end Primed

/-! ### The constant field (4) as the metric of the metric-free laws -/

theorem flat_diff (μ ν : Fin 4) (y : Pt) : DifferentiableAt ℝ (fun z => flatMetric z μ ν) y := by
  simp only [flatMetric]; exact differentiableAt_const _

theorem flat_symm (z : Pt) (μ ν : Fin 4) : flatMetric z μ ν = flatMetric z ν μ := by
  rcases eq_or_ne μ ν with h | h
  · rw [h]
  · simp only [flatMetric]; rw [diagonal_apply_ne _ h, diagonal_apply_ne _ (Ne.symm h)]

theorem flat_det (z : Pt) : (flatMetric z).det ≠ 0 := by
  simp [flatMetric, det_diagonal, Fin.prod_univ_four]

/-! ### The laws of § 11 -/

set_option maxHeartbeats 1000000 in
theorem eqRotTensor : EqRotTensor := by
  intro e A A' y he he' hA' hA σ τ
  let g' : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun w => Matrix.of (cov2 (jac e (e.symm w)) (flatMetric (e.symm w)))
  have hg' : ∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (flatMetric z)) := fun z => by
    simp only [g', e.symm_apply_apply]
  have hfs : ∀ z ∈ (Set.univ : Set Pt), ∀ μ ν, flatMetric z μ ν = flatMetric z ν μ := fun z _ => flat_symm z
  have hs' := g'_symm_on hg' hfs
  have h26 := fun a b => (eq26 flatMetric g' e A A' y he he' hg' hA' hA (fun μ ν => flat_diff μ ν y)
    (flat_symm y) (flat_det y) a b).1
  have r1 := (eq36 g' (e.symm ⁻¹' Set.univ) (e y) A' (primed_open he' isOpen_univ)
    (primed_mem (Set.mem_univ y)) hs' σ τ).2
  have r0 : ∀ μ ν, rot36 A y μ ν = ext1 flatMetric A y μ ν - ext1 flatMetric A y ν μ := fun μ ν =>
    ((eq36 flatMetric Set.univ y A isOpen_univ (Set.mem_univ y) hfs μ ν).2).symm
  refine ⟨?_, ?_⟩
  · rw [← r1, h26, h26]
    simp only [cov2, r0, mul_sub, sum_sub_distrib]
    arith_congr
    refine congrArg Neg.neg ?_
    rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
  · simp only [rot36, of_apply]; ring

theorem eq37Tensor : Eq37Tensor := by
  intro e A A' y he he' hA' hA hanti μ ν σ
  let g' : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun w => Matrix.of (cov2 (jac e (e.symm w)) (flatMetric (e.symm w)))
  have hg' : ∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (flatMetric z)) := fun z => by
    simp only [g', e.symm_apply_apply]
  have hfs : ∀ z ∈ (Set.univ : Set Pt), ∀ μ ν, flatMetric z μ ν = flatMetric z ν μ := fun z _ => flat_symm z
  have hs' := g'_symm_on hg' hfs
  have h27 := eq27 flatMetric g' e A A' y he he' hg' hA' hA (fun μ ν => flat_diff μ ν y) (flat_symm y)
    (flat_det y)
  have hanti' : ∀ a b, A' (e y) a b = -A' (e y) b a := fun a b => by
    rw [hA' y]
    simp only [of_apply, cov2, ← sum_neg_distrib]
    rw [sum_comm]
    exact sum_congr rfl fun c _ => sum_congr rfl fun d _ => by rw [hanti d c]; ring
  have r1 := eq37 g' (e.symm ⁻¹' Set.univ) (e y) A' (primed_open he' isOpen_univ)
    (primed_mem (Set.mem_univ y)) hs' hanti' μ ν σ
  have r0 : ∀ a b c, B37 A y a b c
      = ext2 flatMetric A y a b c + ext2 flatMetric A y b c a + ext2 flatMetric A y c a b := fun a b c =>
    (eq37 flatMetric Set.univ y A isOpen_univ (Set.mem_univ y) hfs hanti a b c).symm
  rw [← r1, h27, h27, h27, covN3, covN3, covN3, covN3]
  simp only [r0, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  simp only [mul_add, sum_add_distrib]
  refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_ <;> sum3_ring

theorem eqDivScalar : EqDivScalar := by
  intro g g' e A A' U y he he' hg' hA' hU hy hs hg hneg hA
  have hJ := det_jac_ne e he he' y
  have e1 := eq35.2 g U y A hU hy hs hg hneg hA
  have e2 := eq35.2 g' (e.symm ⁻¹' U) (e y) A' (primed_open he' hU) (primed_mem hy) (g'_symm_on hg' hs)
    (g'_diff he he' hg' hg) (g'_det_neg he he' hg' hneg) (contra1_diff he he' hA' hA)
  have hlow : ∀ z, (fun w μ => ∑ l, g' w μ l * A' w l) (e z)
      = cov1 (jac e z) ((fun z μ => ∑ l, g z μ l * A z l) z) := fun z => by
    funext μ; simp only [hg' z, hA' z]; exact lower1_law _ _ _ (det_jac_ne e he he' z) μ
  have hlowd : ∀ μ, DifferentiableAt ℝ (fun z => (fun z μ => ∑ l, g z μ l * A z l) z μ) y := fun μ =>
    DifferentiableAt.fun_sum fun l _ => (hg μ l).mul (hA l)
  have h26 := fun σ τ => (eq26 g g' e (fun z μ => ∑ l, g z μ l * A z l) (fun w μ => ∑ l, g' w μ l * A' w l) y
    he he' hg' hlow hlowd hg (hs y hy) hneg.ne σ τ).1
  rw [← e2, ← e1, gup_g' he he' hg' y]
  simp only [h26]
  exact contract_law _ _ _ hJ

theorem eq38Tensor : Eq38Tensor := by
  intro g g' e A A' U y he he' hg' hA' hU hy hs hg hd hA α β σ
  have hJ := det_jac_ne e he he' y
  have hL' : ∀ z, (fun w => down2 (g' w) (A' w)) (e z)
      = Matrix.of (cov2 (jac e z) ((fun z => down2 (g z) (A z)) z)) := fun z => by
    simp only [hg' z, hA' z]; exact down2_law _ _ _ (det_jac_ne e he he' z)
  have hLd : ∀ μ ν, DifferentiableAt ℝ (fun z => (fun z => down2 (g z) (A z)) z μ ν) y := fun μ ν => by
    simp only [down2, of_apply]
    exact DifferentiableAt.fun_sum fun a _ => DifferentiableAt.fun_sum fun b _ =>
      ((hg μ a).mul (hg ν b)).mul (hA a b)
  have h27 := eq27 g g' e (fun z => down2 (g z) (A z)) (fun w => down2 (g' w) (A' w)) y he he' hg' hL' hLd hg
    (hs y hy) hd
  rw [ext38_up (primed_open he' hU) (primed_mem hy) (g'_symm_on hg' hs) (g'_diff he he' hg' hg)
    (g'_det_ne he he' hg' hd) (contra2_diff he he' hA' hA) α β σ]
  simp only [h27, covN3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [gup_g' he he' hg' y, jet38 _ _ hJ, mixedN12]
  refine sum_congr rfl fun r _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [ext38_up hU hy hs hg hd hA a b r]

theorem eq39Tensor : Eq39Tensor := by
  intro g g' e M M' U y he he' hg' hM' hU hy hs hg hd hM μ α σ
  have hJ := det_jac_ne e he he' y
  have hL' : ∀ z, (fun w => Matrix.of fun μ ν => ∑ α, g' w ν α * M' w μ α) (e z)
      = Matrix.of (cov2 (jac e z) ((fun z => Matrix.of fun μ ν => ∑ α, g z ν α * M z μ α) z)) := fun z => by
    simp only [hg' z, hM' z]; exact lowM_law _ _ _ (det_jac_ne e he he' z)
  have hLd : ∀ μ ν, DifferentiableAt ℝ (fun z => (fun z => Matrix.of fun μ ν => ∑ α, g z ν α * M z μ α) z μ ν)
      y := fun μ ν => by
    simp only [of_apply]
    exact DifferentiableAt.fun_sum fun a _ => (hg ν a).mul (hM μ a)
  have h27 := eq27 g g' e (fun z => Matrix.of fun μ ν => ∑ α, g z ν α * M z μ α)
    (fun w => Matrix.of fun μ ν => ∑ α, g' w ν α * M' w μ α) y he he' hg' hL' hLd hg (hs y hy) hd
  rw [ext39_up (primed_open he' hU) (primed_mem hy) (g'_symm_on hg' hs) (g'_diff he he' hg' hg)
    (g'_det_ne he he' hg' hd) (mixed2_diff he he' hM' hM) μ α σ]
  simp only [h27, covN3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [gup_g' he he' hg' y, jet39 _ _ hJ, mixedN21]
  refine sum_congr rfl fun p _ => sum_congr rfl fun r _ => sum_congr rfl fun a _ => ?_
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [ext39_up hU hy hs hg hd hM p a r]

theorem eqContract38 : EqContract38 := by
  refine ⟨eqContract38_left, ?_⟩
  intro g g' e A A' U y he he' hg' hA' hU hy hs hg hd hA α
  have hJ := det_jac_ne e he he' y
  have h := fun β σ => eq38Tensor g g' e A A' U y he he' hg' hA' hU hy hs hg hd hA α β σ
  simp only [h, mixedN12, Matrix.cons_val_zero, Matrix.cons_val_one, contra1]
  rw [sum_move4]
  have hc : ∀ r a b, ∑ β, (jac e y)⁻¹ r β * (jac e y α a * jac e y β b) * ext38 g A y a b r
      = (if r = b then 1 else 0) * (jac e y α a * ext38 g A y a b r) := fun r a b => by
    rw [← inv_mul_J_apply _ hJ r b, sum_mul]; exact sum_congr rfl fun β _ => by ring
  simp only [hc]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp

theorem eqContract39 : EqContract39 := by
  intro g g' e M M' U y he he' hg' hM' hU hy hs hg hd hM μ
  have hJ := det_jac_ne e he he' y
  have h := fun α σ => eq39Tensor g g' e M M' U y he he' hg' hM' hU hy hs hg hd hM μ α σ
  simp only [h, mixedN21, Matrix.cons_val_zero, Matrix.cons_val_one, cov1]
  rw [sum_move4]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun r _ => ?_
  have hc : ∀ a, ∑ σ, (jac e y)⁻¹ p μ * (jac e y)⁻¹ r σ * jac e y σ a * ext39 g M y p a r
      = (if r = a then 1 else 0) * ((jac e y)⁻¹ p μ * ext39 g M y p a r) := fun a => by
    rw [← inv_mul_J_apply _ hJ r a, sum_mul]; exact sum_congr rfl fun σ _ => by ring
  simp only [hc, sum_delta]

/-! ## Further lemmas -/

/-- The field g_{μν} = diag(−1, −1, −1, 1) + x₁ E₁₂ (g₁₂ = x₁; Lean's indices 0, 1), symmetric at the origin only. -/
noncomputable def tiltG : Pt → Matrix (Fin 4) (Fin 4) ℝ :=
  fun z => !![-1, z 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1]

theorem tiltG_det (z : Pt) : (tiltG z).det = -1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · simp [tiltG, Fin.prod_univ_four]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [tiltG]

/-- Its inverse, diag(−1, −1, −1, 1) − x₁ E₁₂. -/
theorem tiltG_inv (z : Pt) : (tiltG z)⁻¹ = !![-1, -z 0, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1] := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [tiltG, Matrix.mul_apply, Fin.sum_univ_four]

theorem gup_tiltG0 : gup (tiltG 0) = Matrix.diagonal ![-1, -1, -1, 1] := by
  ext μ ν
  rw [gup_apply, tiltG_inv]
  fin_cases μ <;> fin_cases ν <;> simp

/-- g^{12} = 0 at every point (g^{21} = −x₁). -/
theorem pd_gup_tiltG01 (c : Fin 4) (x : Pt) : pd (fun z => gup (tiltG z) 0 1) c x = 0 := by
  have he : (fun z => gup (tiltG z) 0 1) = fun _ => 0 := by
    funext z; rw [gup_apply, tiltG_inv]; simp
  rw [he, pd_const']

theorem pd_tiltG (μ ν c : Fin 4) : pd (fun z => tiltG z μ ν) c 0 = if μ = 0 ∧ ν = 1 ∧ c = 0 then 1 else 0 := by
  by_cases h : μ = 0 ∧ ν = 1
  · obtain ⟨rfl, rfl⟩ := h
    have he : (fun z => tiltG z 0 1) = fun z : Pt => z 0 := by funext z; simp [tiltG]
    rw [he, pd_coord']
    by_cases hc : c = 0 <;> simp [hc, eq_comm]
  · have he : (fun z => tiltG z μ ν) = fun _ => tiltG 0 μ ν := by
      funext z
      fin_cases μ <;> fin_cases ν <;> simp_all [tiltG]
    have h' : ¬(μ = 0 ∧ ν = 1 ∧ c = 0) := fun h' => h ⟨h'.1, h'.2.1⟩
    rw [he, pd_const']
    simp [h']

theorem tiltG0 : tiltG 0 = Matrix.diagonal ![-1, -1, -1, 1] := by
  ext μ ν; fin_cases μ <;> fin_cases ν <;> simp [tiltG]

theorem tiltG_symm0 (μ ν : Fin 4) : tiltG 0 μ ν = tiltG 0 ν μ := by
  fin_cases μ <;> fin_cases ν <;> simp [tiltG]

theorem tiltG_diff (μ ν : Fin 4) : DifferentiableAt ℝ (fun z => tiltG z μ ν) 0 := by
  fin_cases μ <;> fin_cases ν <;> simp [tiltG, differentiableAt_apply]

theorem sqrtg_tiltG (z : Pt) : sqrtg tiltG z = 1 := by
  simp [sqrtg, tiltG_det]

/-- For `Eq31`: symmetry of g at y alone is not enough for the coordinate row of (31). For `tiltG` at the origin
∂g^{12}/∂x₁ = 0, while −g^{1α} g^{2β} ∂g_{αβ}/∂x₁ = −∂g₁₂/∂x₁ = −1. -/
theorem eq31_needs_local_symm : ¬ ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt), (∀ μ ν, g y μ ν = g y ν μ) →
    (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) → (g y).det ≠ 0 → ∀ μ ν σ,
    pd (fun z => gup (g z) μ ν) σ y = -∑ α, ∑ β, gup (g y) μ α * gup (g y) ν β * pd (fun z => g z α β) σ y := by
  intro h
  have := h tiltG 0 tiltG_symm0 tiltG_diff (by rw [tiltG_det]; norm_num) 0 1 0
  rw [pd_gup_tiltG01, gup_tiltG0] at this
  simp [pd_tiltG, Fin.sum_univ_four, diagonal_apply] at this

/-- For `Eq32`: likewise for (32). For `tiltG` at the origin ∂g₁₂/∂x₁ = 1, while −g_{1α} g_{2β} ∂g^{αβ}/∂x₁ =
−∂g^{12}/∂x₁ = 0. -/
theorem eq32_needs_local_symm : ¬ ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt), (∀ μ ν, g y μ ν = g y ν μ) →
    (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) → (g y).det ≠ 0 → ∀ μ ν σ,
    pd (fun z => g z μ ν) σ y = -∑ α, ∑ β, g y μ α * g y ν β * pd (fun z => gup (g z) α β) σ y := by
  intro h
  have := h tiltG 0 tiltG_symm0 tiltG_diff (by rw [tiltG_det]; norm_num) 0 1 0
  rw [pd_tiltG, tiltG0] at this
  simp [diagonal_apply, pd_gup_tiltG01] at this

/-- For `Eq29a`: symmetry of g at y alone is not enough. For `tiltG` (g = −1 everywhere, so √−g = 1 and the left side is
0), Σ_μ {μ2, μ} = −[12, 1] = ½ at the origin. -/
theorem eq29a_needs_local_symm : ¬ ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt), (∀ μ ν, g y μ ν = g y ν μ) →
    (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) → (g y).det < 0 →
    ∀ σ, (sqrtg g y)⁻¹ * pd (sqrtg g) σ y = ∑ μ, chr23 g μ σ μ y := by
  intro h
  have := h tiltG 0 tiltG_symm0 tiltG_diff (by rw [tiltG_det]; norm_num) 1
  have hs : sqrtg tiltG = fun _ => 1 := funext sqrtg_tiltG
  rw [hs, pd_const'] at this
  simp [chr23, br, gup_tiltG0, pd_tiltG, Fin.sum_univ_four, diagonal_apply] at this

/-- For `Eq41Sym`: symmetry of g at y alone is not enough. For `tiltG`, the symmetric array A^{11} = 1 (the others 0)
and μ = 2 at the origin, −[12, 1] √−g A^{11} = ½, while −½ √−g ∂g₁₁/∂x₂ A^{11} = 0. -/
theorem eq41Sym_needs_local_symm : ¬ ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (A : Matrix (Fin 4) (Fin 4) ℝ),
    (∀ μ ν, g y μ ν = g y ν μ) → (∀ ρ σ, A ρ σ = A σ ρ) → ∀ μ,
    -∑ σ, ∑ ρ, br g σ μ ρ y * sqrtg g y * A ρ σ
      = -(1 / 2) * ∑ ρ, ∑ σ, sqrtg g y * pd (fun z => g z ρ σ) μ y * A ρ σ := by
  intro h
  have hA : ∀ ρ σ, (Matrix.diagonal ![1, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ) ρ σ
      = (Matrix.diagonal ![1, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ) σ ρ := fun ρ σ => by
    fin_cases ρ <;> fin_cases σ <;> simp
  have := h tiltG 0 (Matrix.diagonal ![1, 0, 0, 0]) tiltG_symm0 hA 1
  simp [br, sqrtg_tiltG, pd_tiltG, diagonal_apply] at this

theorem pd_one_add (c : Fin 4) (x : Pt) : pd (fun z : Pt => 1 + z 0) c x = if (0 : Fin 4) = c then 1 else 0 := by
  rw [pd_add (differentiableAt_const _) (differentiableAt_apply 0 x), pd_const, pd_coord']; ring

/-- For `Eq29a`: g < 0 is needed, not only g ≠ 0. For g = diag(1 + x₁, 1, 1, 1), symmetric everywhere and the unit
matrix at the origin, √−g = 0 there (the real root of −1), so the left side of (29a) is 0, while Σ_μ {μ1, μ} = [11, 1] =
½. -/
theorem eq29a_needs_sign : ¬ ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt), IsOpen U → y ∈ U →
    (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) → (g y).det ≠ 0 →
    ∀ σ, (sqrtg g y)⁻¹ * pd (sqrtg g) σ y = ∑ μ, chr23 g μ σ μ y := by
  set g : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun z => Matrix.diagonal ![1 + z 0, 1, 1, 1] with hg
  have hg0 : g 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hg]
  have hpd : ∀ μ ν c, pd (fun z => g z μ ν) c 0 = if μ = 0 ∧ ν = 0 ∧ c = 0 then 1 else 0 := by
    intro μ ν c
    by_cases h00 : μ = 0 ∧ ν = 0
    · obtain ⟨rfl, rfl⟩ := h00
      have he : (fun z => g z 0 0) = fun z : Pt => 1 + z 0 := by funext z; simp [hg]
      rw [he, pd_one_add]
      by_cases hc : c = 0 <;> simp [hc, eq_comm]
    · have he : (fun z => g z μ ν) = fun _ => g 0 μ ν := by
        funext z
        fin_cases μ <;> fin_cases ν <;> simp_all
      have h' : ¬(μ = 0 ∧ ν = 0 ∧ c = 0) := fun h' => h00 ⟨h'.1, h'.2.1⟩
      rw [he, pd_const']
      simp [h']
  have hsymm : ∀ z ∈ (Set.univ : Set Pt), ∀ μ ν, g z μ ν = g z ν μ := fun z _ μ ν => by
    by_cases hμν : μ = ν
    · subst hμν; rfl
    · simp [hg, hμν, Ne.symm hμν]
  have hdiff : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) 0 := fun μ ν => by
    fin_cases μ <;> fin_cases ν <;> simp [hg, differentiableAt_apply]
  intro h
  have := h g Set.univ 0 isOpen_univ trivial hsymm hdiff (by rw [hg0]; simp) 0
  have hs : sqrtg g 0 = 0 := by
    rw [sqrtg, hg0, det_one]; exact Real.sqrt_eq_zero'.mpr (by norm_num)
  rw [hs, _root_.inv_zero, zero_mul] at this
  simp [chr23, hg0, gup_apply, br, hpd, Fin.sum_univ_four, Matrix.one_apply] at this

/-- For `Eq37Antisym`: antisymmetry of A at y alone is not enough. For A₁₁ = x₂ (the other components 0), A = 0 at the
origin, while B₁₁₂ = ∂A₁₁/∂x₂ = 1 there; an antisymmetric array of rank 3 vanishes where two of its indices agree. -/
theorem eq37Antisym_needs_local_antisym : ¬ ∀ (A : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt),
    (∀ μ ν, A y μ ν = -A y ν μ) → Antisym (fun i : Fin 3 → Fin 4 => B37 A y (i 0) (i 1) (i 2)) := by
  intro h
  set A : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun z => Matrix.of fun μ ν => if μ = 0 ∧ ν = 0 then z 1 else 0 with hA
  have hA0 : ∀ μ ν, A 0 μ ν = -A 0 ν μ := fun μ ν => by simp [hA]
  have h1 := h A 0 hA0 0 1 (by decide) ![0, 0, 1]
  have hsw : (![0, 0, 1] : Fin 3 → Fin 4) ∘ Equiv.swap 0 1 = ![0, 0, 1] := by
    funext k; fin_cases k <;> rfl
  rw [hsw] at h1
  have hB : B37 A 0 0 0 1 = 1 := by
    have e1 : (fun z => A z 0 0) = fun z : Pt => z 1 := funext fun z => by simp [hA]
    have e2 : (fun z => A z 0 1) = fun _ : Pt => (0 : ℝ) := funext fun z => by simp [hA]
    have e3 : (fun z => A z 1 0) = fun _ : Pt => (0 : ℝ) := funext fun z => by simp [hA]
    simp only [B37, e1, e2, e3, pd_coord', pd_const']
    norm_num
  have h2 : B37 A 0 0 0 1 = -B37 A 0 0 0 1 := h1
  rw [hB] at h2
  norm_num at h2

/-- For `Eq37Tensor`: the antisymmetry of A at y is needed. For the constant field A₂₂ = 1 (the others
0) and `bend`, (37) is 0 in K, while A′ = Kᵀ A K has ∂′₁A′₁₂ = ∂′₁A′₂₁ = −2 at bend(0) = 0, so B′₁₂₁ = −4. -/
theorem eq37Tensor_needs_antisym : ¬ ∀ (e : Pt ≃ Pt) (A A' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt), ContDiff ℝ 2 e →
    ContDiff ℝ 2 e.symm → (∀ z, A' (e z) = Matrix.of (cov2 (jac e z) (A z))) →
    (∀ μ ν, DifferentiableAt ℝ (fun z => A z μ ν) y) →
    ∀ μ ν σ, B37 A' (e y) μ ν σ = covN (jac e y) (fun i => B37 A y (i 0) (i 1) (i 2)) ![μ, ν, σ] := by
  intro h
  obtain ⟨hb, hb', -, -⟩ := eqHessNotTensor
  set E : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![0, 1, 0, 0] with hE
  set A' : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun w => Matrix.of (cov2 (jac bend (bend.symm w)) E) with hA'def
  have hA' : ∀ z, A' (bend z) = Matrix.of (cov2 (jac bend z) ((fun _ => E) z)) := fun z => by
    simp only [hA'def, Equiv.symm_apply_apply]
  have hK0 : ∀ μ a, jac bend.symm (bend 0) μ a = if μ = a then 1 else 0 := by
    intro μ a; rw [jac_bend_symm, bend_zero]; simp
  have hgc : ∀ μ ν, DifferentiableAt ℝ (fun z => (fun _ => E) z μ ν) (0 : Pt) :=
    fun _ _ => differentiableAt_const _
  have h01 : pd (fun w => A' w 0 1) 0 (bend 0) = -2 := by
    rw [pd_g' hb hb' hA' hgc]
    simp [hK0, pd_jac_bend_symm, pd_const', hE]
  have h10 : pd (fun w => A' w 1 0) 0 (bend 0) = -2 := by
    rw [pd_g' hb hb' hA' hgc]
    simp [hK0, pd_jac_bend_symm, pd_const', hE]
  have h00 : pd (fun w => A' w 0 0) 1 (bend 0) = 0 := by
    rw [pd_g' hb hb' hA' hgc]
    simp [hK0, pd_jac_bend_symm, pd_const', hE]
  have hL : B37 A' (bend 0) 0 1 0 = -4 := by
    simp only [B37, h01, h10, h00]; norm_num
  have hR : (fun i : Fin 3 → Fin 4 => B37 (fun _ => E) 0 (i 0) (i 1) (i 2)) = fun _ => 0 := by
    funext i; simp [B37, pd_const']
  have := h bend (fun _ => E) A' 0 hb hb' hA' hgc 0 1 0
  rw [hL, hR] at this
  simp [covN] at this

/-- The Jacobian of x′ = bend(x): the unit matrix with ∂x′₂/∂x₁ = 2x₁. -/
theorem jac_bend (z : Pt) (μ a : Fin 4) :
    jac bend z μ a = (if μ = a then 1 else 0) + (if μ = 1 ∧ a = 0 then 2 * z 0 else 0) := by
  simp only [jac, of_apply]
  by_cases hμ : μ = 1
  · subst hμ
    have hfun : (fun y : Pt => bend y 1) = fun y => y 1 + y 0 * y 0 :=
      funext fun y => by simp [bend_apply, sq]
    rw [hfun, pd_add (f := fun y : Pt => y 1) (h := fun y : Pt => y 0 * y 0) (differentiableAt_apply _ _)
        (by fun_prop),
      pd_mul (f := fun y : Pt => y 0) (h := fun y : Pt => y 0) (differentiableAt_apply _ _)
        (differentiableAt_apply _ _), pd_coord', pd_coord']
    fin_cases a <;> simp
    ring
  · have hfun : (fun y : Pt => bend y μ) = fun y => y μ := funext fun y => by simp [bend_apply, hμ]
    rw [hfun, pd_coord']
    simp [hμ]

/-- The constant contravariant field A^{11} = 1 (the others 0) read in K′ = bend(K) by (9): A′^{αβ} = v_α v_β with
v = (1, 2x′₁, 0, 0). -/
theorem bend_contra_apply (w : Pt) (α β : Fin 4) :
    contra2 (jac bend (bend.symm w)) (Matrix.diagonal ![1, 0, 0, 0]) α β
      = ((if α = 0 then 1 else 0) + (if α = 1 then 2 * w 0 else 0))
        * ((if β = 0 then 1 else 0) + (if β = 1 then 2 * w 0 else 0)) := by
  have h0 : (bend.symm w) 0 = w 0 := by simp [bend_symm_apply]
  simp only [contra2, jac_bend, Fin.sum_univ_four, diagonal_apply, h0]
  fin_cases α <;> fin_cases β <;> simp

/-- At bend(0) = 0 it is A again, and ∂A′^{12}/∂x′₁ = 2 there. -/
theorem bend_contra_zero (α β : Fin 4) :
    contra2 (jac bend (bend.symm (bend 0))) (Matrix.diagonal ![1, 0, 0, 0]) α β
      = (Matrix.diagonal ![1, 0, 0, 0] : Matrix (Fin 4) (Fin 4) ℝ) α β := by
  rw [bend_contra_apply, bend_zero]
  fin_cases α <;> fin_cases β <;> simp

theorem pd_bend_contra :
    pd (fun w => contra2 (jac bend (bend.symm w)) (Matrix.diagonal ![1, 0, 0, 0]) 0 1) 0 (bend 0) = 2 := by
  have he : (fun w => contra2 (jac bend (bend.symm w)) (Matrix.diagonal ![1, 0, 0, 0]) 0 1)
      = fun w : Pt => 2 * w 0 := by
    funext w; rw [bend_contra_apply]; simp
  rw [he, pd_const_mul (differentiableAt_apply _ _), pd_coord']
  simp

/-- For `Eq38Tensor`: det g ≠ 0 at y is needed. For the constant field G = diag(0, −1, −1, 1), `bend` and the constant
field A^{11} = 1, g^{μν} is 0 on both sides (Lean's convention), so both Christoffel symbols vanish, (38) is 0 in K, and
(38)′ is ∂′₁A′^{12} = 2 at (1, 2, 1). -/
theorem eq38Tensor_needs_det : ¬ ∀ (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (e : Pt ≃ Pt)
    (A A' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt), ContDiff ℝ 2 e → ContDiff ℝ 2 e.symm →
    (∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z))) → (∀ z, A' (e z) = Matrix.of (contra2 (jac e z) (A z))) →
    IsOpen U → y ∈ U → (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) →
    (∀ α β, DifferentiableAt ℝ (fun z => A z α β) y) →
    ∀ α β σ, ext38 g' A' (e y) α β σ = mixedN (jac e y) (fun i i' => ext38 g A y (i' 0) (i' 1) (i 0)) ![σ] ![α, β] := by
  intro h
  obtain ⟨hb, hb', -, -⟩ := eqHessNotTensor
  set G : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![0, -1, -1, 1] with hG
  have hGd : G.det = 0 := by simp [hG, det_diagonal, Fin.prod_univ_four]
  set E : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 0, 0, 0] with hE
  set g' : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun w => Matrix.of (cov2 (jac bend (bend.symm w)) G) with hg'def
  have hg' : ∀ z, g' (bend z) = Matrix.of (cov2 (jac bend z) ((fun _ => G) z)) := fun z => by
    simp only [hg'def, Equiv.symm_apply_apply]
  set A' : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun w => Matrix.of (contra2 (jac bend (bend.symm w)) E) with hA'def
  have hA' : ∀ z, A' (bend z) = Matrix.of (contra2 (jac bend z) ((fun _ => E) z)) := fun z => by
    simp only [hA'def, Equiv.symm_apply_apply]
  have hchr' : ∀ μ ν τ, chr23 g' μ ν τ (bend 0) = 0 := by
    intro μ ν τ
    have : (g' (bend 0)).det = 0 := by rw [hg', det_cov2, hGd, mul_zero]
    simp [chr23, gup_det_zero _ this]
  have hchr : ∀ μ ν τ, chr23 (fun _ => G) μ ν τ 0 = 0 := by
    intro μ ν τ; simp [chr23, gup_det_zero _ hGd]
  have hsymm : ∀ z ∈ (Set.univ : Set Pt), ∀ μ ν, (fun _ => G) z μ ν = (fun _ => G) z ν μ := fun _ _ μ ν => by
    by_cases hμν : μ = ν
    · subst hμν; rfl
    · simp [hG, hμν, Ne.symm hμν]
  have := h (fun _ => G) g' bend (fun _ => E) A' Set.univ 0 hb hb' hg' hA' isOpen_univ trivial hsymm
    (fun _ _ => differentiableAt_const _) (fun _ _ => differentiableAt_const _) 0 1 0
  have hL : ext38 g' A' (bend 0) 0 1 0 = 2 := by
    simp only [ext38, hchr', zero_mul, Finset.sum_const_zero, add_zero]
    exact pd_bend_contra
  have hR : (fun (i : Fin 1 → Fin 4) (i' : Fin 2 → Fin 4) => ext38 (fun _ => G) (fun _ => E) 0 (i' 0) (i' 1) (i 0))
      = fun _ _ => 0 := by
    funext i i'; simp [ext38, hchr, pd_const']
  rw [hL, hR] at this
  simp [mixedN] at this

/-- For `Eq38Tensor`: the symmetry of g is needed. For the constant field G = [[1, 1], [0, 1]] ⊕ 1 ⊕ 1 (det 1), `bend`
and the constant field A^{11} = 1, (38) is 0 in K, while at bend(0) = 0 {11, 2}′ = −[11, 1]′ + [11, 2]′ = 1 − 2 = −1 and
(38)′ at (1, 2, 1) is 2 − 1 = 1. -/
theorem eq38Tensor_needs_symm : ¬ ∀ (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (e : Pt ≃ Pt)
    (A A' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt), ContDiff ℝ 2 e → ContDiff ℝ 2 e.symm →
    (∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z))) → (∀ z, A' (e z) = Matrix.of (contra2 (jac e z) (A z))) →
    (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) → (g y).det ≠ 0 →
    (∀ α β, DifferentiableAt ℝ (fun z => A z α β) y) →
    ∀ α β σ, ext38 g' A' (e y) α β σ = mixedN (jac e y) (fun i i' => ext38 g A y (i' 0) (i' 1) (i 0)) ![σ] ![α, β] := by
  intro h
  obtain ⟨hb, hb', -, -⟩ := eqHessNotTensor
  set G : Matrix (Fin 4) (Fin 4) ℝ := !![1, 1, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] with hG
  set Gi : Matrix (Fin 4) (Fin 4) ℝ := !![1, -1, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] with hGi
  have hmul : G * Gi = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hG, hGi, Matrix.mul_apply, Fin.sum_univ_four]
  have hinv : G⁻¹ = Gi := Matrix.inv_eq_right_inv hmul
  have hdet : G.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hmul
    rw [det_mul, h0, zero_mul, det_one] at this
    norm_num at this
  set E : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 0, 0, 0] with hE
  set g' : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun w => Matrix.of (cov2 (jac bend (bend.symm w)) G) with hg'def
  have hg' : ∀ z, g' (bend z) = Matrix.of (cov2 (jac bend z) ((fun _ => G) z)) := fun z => by
    simp only [hg'def, Equiv.symm_apply_apply]
  set A' : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun w => Matrix.of (contra2 (jac bend (bend.symm w)) E) with hA'def
  have hA' : ∀ z, A' (bend z) = Matrix.of (contra2 (jac bend z) ((fun _ => E) z)) := fun z => by
    simp only [hA'def, Equiv.symm_apply_apply]
  have hK0 : ∀ μ a, jac bend.symm (bend 0) μ a = if μ = a then 1 else 0 := by
    intro μ a; rw [jac_bend_symm, bend_zero]; simp
  have hgc : ∀ μ ν, DifferentiableAt ℝ (fun z => (fun _ => G) z μ ν) (0 : Pt) :=
    fun _ _ => differentiableAt_const _
  have hg'0 : g' (bend 0) = G := by
    ext σ τ
    rw [hg', of_apply, cov2_symm_apply hb hb' 0 G σ τ]
    simp [hK0]
  have hp000 : pd (fun w => g' w 0 0) 0 (bend 0) = -2 := by
    rw [pd_g' hb hb' hg' hgc]
    simp [hK0, pd_jac_bend_symm, pd_const', hG, Fin.sum_univ_four]
  have hp001 : pd (fun w => g' w 0 1) 0 (bend 0) = -2 := by
    rw [pd_g' hb hb' hg' hgc]
    simp [hK0, pd_jac_bend_symm, pd_const', hG]
  have hp100 : pd (fun w => g' w 0 0) 1 (bend 0) = 0 := by
    rw [pd_g' hb hb' hg' hgc]
    simp [hK0, pd_jac_bend_symm, pd_const', hG]
  have hchr : chr23 g' 0 0 1 (bend 0) = -1 := by
    simp only [chr23, br, hg'0, gup_apply, hinv]
    simp [hGi, Fin.sum_univ_four, hp000, hp001, hp100]
    norm_num
  have hA'0 : ∀ κ β, A' (bend 0) κ β = E κ β := fun κ β => bend_contra_zero κ β
  have hL : ext38 g' A' (bend 0) 0 1 0 = 1 := by
    simp only [ext38, hA'0]
    rw [show pd (fun z => A' z 0 1) 0 (bend 0) = 2 from pd_bend_contra]
    simp [hE, Fin.sum_univ_four, hchr]
    norm_num
  have hchr0 : ∀ μ ν τ, chr23 (fun _ => G) μ ν τ 0 = 0 := by
    intro μ ν τ; simp [chr23, br, pd_const']
  have hR : (fun (i : Fin 1 → Fin 4) (i' : Fin 2 → Fin 4) => ext38 (fun _ => G) (fun _ => E) 0 (i' 0) (i' 1) (i 0))
      = fun _ _ => 0 := by
    funext i i'; simp [ext38, hchr0, pd_const']
  have := h (fun _ => G) g' bend (fun _ => E) A' 0 hb hb' hg' hA' hgc hdet
    (fun _ _ => differentiableAt_const _) 0 1 0
  rw [hL, hR] at this
  simp [mixedN] at this

/-- For `Eq38Tensor`: the differentiability of g at y is needed. For g = (1 + |x₁|) G with G = ½(1 + 𝟙𝟙ᵀ) (symmetric,
det G ≠ 0), `bend` and the constant field A^{11} = 1, Lean's derivatives of every entry of g at 0 and of g′ at bend(0) =
0 are 0, both Christoffel symbols vanish, (38) is 0 in K and (38)′ is ∂′₁A′^{12} = 2 at (1, 2, 1). -/
theorem eq38Tensor_needs_diff : ¬ ∀ (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (e : Pt ≃ Pt)
    (A A' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt), ContDiff ℝ 2 e → ContDiff ℝ 2 e.symm →
    (∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z))) → (∀ z, A' (e z) = Matrix.of (contra2 (jac e z) (A z))) →
    IsOpen U → y ∈ U → (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (g y).det ≠ 0 →
    (∀ α β, DifferentiableAt ℝ (fun z => A z α β) y) →
    ∀ α β σ, ext38 g' A' (e y) α β σ = mixedN (jac e y) (fun i i' => ext38 g A y (i' 0) (i' 1) (i 0)) ![σ] ![α, β] := by
  intro h
  obtain ⟨hb, hb', -, -⟩ := eqHessNotTensor
  set G : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun μ ν => if μ = ν then 1 else 1 / 2 with hG
  set Gi : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun μ ν => if μ = ν then 8 / 5 else -2 / 5 with hGi
  have hmul : G * Gi = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hG, hGi, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hdet : G.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hmul
    rw [det_mul, h0, zero_mul, det_one] at this
    norm_num at this
  have hG0 : ∀ μ ν, G μ ν ≠ 0 := fun μ ν => by
    simp only [hG, of_apply]; split_ifs <;> norm_num
  set g : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun z => (1 + |z 0|) • G with hg
  set g' : Pt → Matrix (Fin 4) (Fin 4) ℝ :=
    fun w => Matrix.of (cov2 (jac bend (bend.symm w)) (g (bend.symm w))) with hg'def
  have hg' : ∀ z, g' (bend z) = Matrix.of (cov2 (jac bend z) (g z)) := fun z => by
    simp only [hg'def, Equiv.symm_apply_apply]
  set E : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 0, 0, 0] with hE
  set A' : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun w => Matrix.of (contra2 (jac bend (bend.symm w)) E) with hA'def
  have hA' : ∀ z, A' (bend z) = Matrix.of (contra2 (jac bend z) ((fun _ => E) z)) := fun z => by
    simp only [hA'def, Equiv.symm_apply_apply]
  have hK0 : ∀ μ a, jac bend.symm (bend 0) μ a = if μ = a then 1 else 0 := by
    intro μ a; rw [jac_bend_symm, bend_zero]; simp
  have hpdg : ∀ μ ν ρ, pd (fun z => g z μ ν) ρ 0 = 0 := by
    intro μ ν ρ
    have hf : (fun z => g z μ ν) = fun w => (1 + |w 0|) * (fun _ => G μ ν) w := funext fun z => by simp [hg]
    rw [hf]
    exact pd_cusp_mul rfl (differentiableAt_const _) (hG0 μ ν) ρ
  have hpdg' : ∀ α σ ρ, pd (fun w => g' w α σ) ρ (bend 0) = 0 := by
    intro α σ ρ
    have hf : (fun w => g' w α σ)
        = fun w => (1 + |w 0|) * ∑ μ, ∑ ν, jac bend.symm w μ α * jac bend.symm w ν σ * G μ ν := by
      funext w
      have h1 := cov2_symm_apply hb hb' (bend.symm w) (g (bend.symm w)) α σ
      rw [Equiv.apply_symm_apply] at h1
      have h0 : (bend.symm w) 0 = w 0 := by simp [bend_symm_apply]
      rw [show g' w α σ = cov2 (jac bend (bend.symm w)) (g (bend.symm w)) α σ from rfl, h1]
      simp only [hg, Matrix.smul_apply, smul_eq_mul, h0, Finset.mul_sum]
      exact sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => by ring
    have hK := jac_entry_diff hb'
    have hcd : DifferentiableAt ℝ (fun w => ∑ μ, ∑ ν, jac bend.symm w μ α * jac bend.symm w ν σ * G μ ν)
        (bend 0) :=
      DifferentiableAt.fun_sum fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
        ((hK μ α _).mul (hK ν σ _)).mul_const _
    have hc0 : ∑ μ, ∑ ν, jac bend.symm (bend 0) μ α * jac bend.symm (bend 0) ν σ * G μ ν ≠ 0 := by
      simpa [hK0] using hG0 α σ
    rw [hf]
    exact pd_cusp_mul (by rw [bend_zero]; rfl) hcd hc0 ρ
  have hchr' : ∀ μ ν τ, chr23 g' μ ν τ (bend 0) = 0 := by
    intro μ ν τ; simp [chr23, br, hpdg']
  have hchr : ∀ μ ν τ, chr23 g μ ν τ 0 = 0 := by
    intro μ ν τ; simp [chr23, br, hpdg]
  have hsymm : ∀ z ∈ (Set.univ : Set Pt), ∀ μ ν, g z μ ν = g z ν μ := fun z _ μ ν => by
    by_cases hμν : μ = ν
    · subst hμν; rfl
    · simp [hg, hG, hμν, Ne.symm hμν]
  have hd0 : (g 0).det ≠ 0 := by
    have : g 0 = G := by simp [hg]
    rw [this]; exact hdet
  have := h g g' bend (fun _ => E) A' Set.univ 0 hb hb' hg' hA' isOpen_univ trivial hsymm hd0
    (fun _ _ => differentiableAt_const _) 0 1 0
  have hL : ext38 g' A' (bend 0) 0 1 0 = 2 := by
    simp only [ext38, hchr', zero_mul, Finset.sum_const_zero, add_zero]
    exact pd_bend_contra
  have hR : (fun (i : Fin 1 → Fin 4) (i' : Fin 2 → Fin 4) => ext38 g (fun _ => E) 0 (i' 0) (i' 1) (i 0))
      = fun _ _ => 0 := by
    funext i i'; simp [ext38, hchr, pd_const']
  rw [hL, hR] at this
  simp [mixedN] at this

end Einstein1916.Grundlage
