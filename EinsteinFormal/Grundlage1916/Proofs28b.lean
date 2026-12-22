import EinsteinFormal.Core.ArithCongr
import EinsteinFormal.Grundlage1916.Statements28b
import EinsteinFormal.Grundlage1916.Proofs29
import EinsteinFormal.Core.PaperBridge

/-!
# Proofs: Riemann flatness sufficiency (p. 801 fn. 1), leg 28b

Proves `EqFlatParallelFrame` and `EqFlatSufficient` of `EinsteinFormal.Grundlage1916.Statements28b`.

Proof outline:
1. `C²` regularity of `chr23` from `C³` regularity of `g` (`contDiffOn_chr23_two`).
2. Fixed-interval `[0, 1]` differentiation under the integral sign (`hasFDerivAt_int01`, `continuousOn_int01`) and
   a `C²` Neumann-series solver for linear 1D matrix ODEs along a single coordinate axis `k : Fin 4` with smooth
   parameters (`exists_smooth_linear_ode_axis`).
3. Coordinate-by-coordinate Frobenius integrability using `B43 = 0` and Grönwall uniqueness
   (`ODE_solution_unique_of_mem_Ioo`), yielding `eqFlatParallelFrame`.
4. Radial Poincaré lemma (`e^a(z) = ∫_0^1 ∑_μ A^a_μ(y₀ + t(z - y₀))(z_μ - y₀_μ) dt`), contravariant metric
   constancy along the parallel frame, and Mathlib's inverse function theorem (`ContDiffAt.toOpenPartialHomeomorph`),
   yielding `eqFlatSufficient`.
-/

set_option autoImplicit false

namespace Einstein1916.Grundlage

open Matrix Finset Filter Topology MeasureTheory Set
open Einstein1915.Nov4 (Pt pd pd2 br)
open scoped ContDiff

abbrev Mat4 := Fin 4 → Fin 4 → ℝ
abbrev Vec4 := Fin 4 → ℝ

/-! ## 1. Regularity of Christoffel symbols and basic helpers -/

section Regularity

private lemma contDiffAt_pd2 {f : Pt → ℝ} {y : Pt} (hf : ContDiffAt ℝ 3 f y) (c : Fin 4) :
    ContDiffAt ℝ 2 (pd f c) y := by
  show ContDiffAt ℝ 2 (fun z => fderiv ℝ f z (Pi.single c 1)) y
  exact (hf.fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const

private lemma contDiffAt_br2 {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt}
    (hg : ∀ μ ν, ContDiffAt ℝ 3 (fun z => g z μ ν) y) (μ ν α : Fin 4) :
    ContDiffAt ℝ 2 (br g μ ν α) y := by
  show ContDiffAt ℝ 2 (fun x => 1 / 2 * (pd (fun y => g y μ α) ν x + pd (fun y => g y ν α) μ x
    - pd (fun y => g y μ ν) α x)) y
  exact contDiffAt_const.mul (((contDiffAt_pd2 (hg μ α) ν).add (contDiffAt_pd2 (hg ν α) μ)).sub
    (contDiffAt_pd2 (hg μ ν) α))

private lemma contDiffAt_chr23_two {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt}
    (hg : ∀ μ ν, ContDiffAt ℝ 3 (fun z => g z μ ν) y) (hd : (g y).det ≠ 0) (μ ν τ : Fin 4) :
    ContDiffAt ℝ 2 (chr23 g μ ν τ) y := by
  have hinv := contDiffAt_inv4 (n := 2) (fun i j => (hg i j).of_le (by norm_num)) hd
  have h : chr23 g μ ν τ = fun z => ∑ α, (g z)⁻¹ α τ * br g μ ν α z := funext fun z => by
    simp only [chr23, gup_apply]
  rw [h]
  exact ContDiffAt.sum fun α _ => (hinv α τ).mul (contDiffAt_br2 hg μ ν α)

private lemma contDiffOn_chr23_two {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt}
    (hU : IsOpen U) (hg : ∀ μ ν, ContDiffOn ℝ 3 (fun z => g z μ ν) U)
    (hd : ∀ z ∈ U, (g z).det ≠ 0) (μ ν τ : Fin 4) :
    ContDiffOn ℝ 2 (chr23 g μ ν τ) U := fun z hz =>
  (contDiffAt_chr23_two (fun a b => (hg a b).contDiffAt (hU.mem_nhds hz)) (hd z hz) μ ν τ).contDiffWithinAt

private lemma mem_ball_iff_abs {y₀ z : Pt} {δ : ℝ} (hδ : 0 < δ) :
    z ∈ Metric.ball y₀ δ ↔ ∀ i : Fin 4, |z i - y₀ i| < δ := by
  rw [Metric.mem_ball, dist_pi_lt_iff hδ]
  simp only [Real.dist_eq]

private lemma pd_eq_of_hasFDerivAt_vec {v : Pt → Vec4} {dv : Pt →L[ℝ] Vec4} {z : Pt}
    (hv : HasFDerivAt v dv z) (k μ : Fin 4) :
    pd (fun w => v w μ) k z = dv (Pi.single k 1) μ := by
  have hcomp : HasFDerivAt (fun w => v w μ) ((ContinuousLinearMap.proj μ).comp dv) z :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).hasFDerivAt.comp z hv
  simp only [pd, hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply]

private lemma hasDerivAt_update_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Pt → E} {df : Pt →L[ℝ] E} {z : Pt} {k : Fin 4} {s : ℝ}
    (hf : HasFDerivAt f df (Function.update z k s)) :
    HasDerivAt (fun r : ℝ => f (Function.update z k r)) (df (Pi.single k 1)) s := by
  have hupd : HasDerivAt (fun r : ℝ => Function.update z k r) (Pi.single k (1 : ℝ)) s := by
    rw [hasDerivAt_pi]
    intro i
    by_cases hi : i = k
    · rcases hi with rfl
      simpa only [Function.update_self, Pi.single_eq_same] using hasDerivAt_id' s
    · simpa only [Function.update_of_ne hi, Pi.single_eq_of_ne hi] using hasDerivAt_const s (z i)
  simpa only [Function.comp_def] using hf.comp_hasDerivAt s hupd

private lemma contDiffOn_two_of_hasFDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set Pt} (hQ : IsOpen Q) {f : Pt → E} {f' : Pt → Pt →L[ℝ] E}
    {f'' : Pt → Pt →L[ℝ] Pt →L[ℝ] E}
    (h1 : ∀ z ∈ Q, HasFDerivAt f (f' z) z)
    (h2 : ∀ z ∈ Q, HasFDerivAt f' (f'' z) z)
    (h3 : ContinuousOn f'' Q) :
    ContDiffOn ℝ 2 f Q := by
  have hf'_eq : EqOn (fderiv ℝ f) f' Q := fun z hz => (h1 z hz).fderiv
  have hf''_eq : EqOn (fderiv ℝ f') f'' Q := fun z hz => (h2 z hz).fderiv
  have hcd_f' : ContDiffOn ℝ 1 f' Q := by
    rw [show (1 : WithTop ℕ∞) = (0 : ℕ) + 1 by norm_num,
        contDiffOn_succ_iff_fderiv_of_isOpen hQ]
    refine ⟨fun z hz => (h2 z hz).differentiableAt.differentiableWithinAt,
      fun h => by norm_num at h, ?_⟩
    rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 by rfl, contDiffOn_zero]
    exact h3.congr hf''_eq
  rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num,
      contDiffOn_succ_iff_fderiv_of_isOpen hQ]
  refine ⟨fun z hz => (h1 z hz).differentiableAt.differentiableWithinAt,
    fun h => by norm_num at h, ?_⟩
  exact hcd_f'.congr hf'_eq

private lemma chr23_symm_on {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt}
    (hU : IsOpen U) (hsym : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ)
    {z : Pt} (hz : z ∈ U) (μ ν τ : Fin 4) :
    chr23 g μ ν τ z = chr23 g ν μ τ z := by
  simp only [chr23, br]
  refine Finset.sum_congr rfl fun α _ => ?_
  have hev : (fun y => g y μ ν) =ᶠ[𝓝 z] (fun y => g y ν μ) := by
    filter_upwards [hU.mem_nhds hz] with y hy
    exact hsym y hy μ ν
  have hpd : pd (fun y => g y μ ν) α z = pd (fun y => g y ν μ) α z := by
    simp only [pd, hev.fderiv_eq]
  rw [hpd]; ring

private lemma pd_comm_of_contDiffOn_two {f : Pt → ℝ} {Q : Set Pt} (hQ : IsOpen Q)
    (hf : ContDiffOn ℝ 2 f Q) {z : Pt} (hz : z ∈ Q) (i j : Fin 4) :
    pd (pd f i) j z = pd (pd f j) i z := by
  have h2 : ContDiffAt ℝ 2 f z := hf.contDiffAt (hQ.mem_nhds hz)
  have hsym := h2.isSymmSndFDerivAt (by simp)
  have hL : pd (pd f i) j z = fderiv ℝ (fderiv ℝ f) z (Pi.single j 1) (Pi.single i 1) := by
    show fderiv ℝ (fun w => fderiv ℝ f w (Pi.single i 1)) z (Pi.single j 1) = _
    have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
      (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).hasFDerivAt.comp z hd.hasFDerivAt
    simp only [Function.comp_def, ContinuousLinearMap.apply_apply] at hcomp
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  have hR : pd (pd f j) i z = fderiv ℝ (fderiv ℝ f) z (Pi.single i 1) (Pi.single j 1) := by
    show fderiv ℝ (fun w => fderiv ℝ f w (Pi.single j 1)) z (Pi.single i 1) = _
    have hd : DifferentiableAt ℝ (fderiv ℝ f) z :=
      (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
    have hcomp := (ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).hasFDerivAt.comp z hd.hasFDerivAt
    simp only [Function.comp_def, ContinuousLinearMap.apply_apply] at hcomp
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  rw [hL, hR]
  exact hsym.eq (Pi.single j 1) (Pi.single i 1)

private lemma pd_sum {ι : Type*} (s : Finset ι) (f : ι → Pt → ℝ) (k : Fin 4) (z : Pt)
    (hf : ∀ i ∈ s, DifferentiableAt ℝ (f i) z) :
    pd (fun w => ∑ i ∈ s, f i w) k z = ∑ i ∈ s, pd (f i) k z := by
  have hd : HasFDerivAt (fun w => ∑ i ∈ s, f i w) (∑ i ∈ s, fderiv ℝ (f i) z) z :=
    HasFDerivAt.fun_sum fun i hi => (hf i hi).hasFDerivAt
  simp only [pd, hd.fderiv, _root_.sum_apply]

private lemma pd_mul {f h : Pt → ℝ} {k : Fin 4} {z : Pt}
    (hf : DifferentiableAt ℝ f z) (hh : DifferentiableAt ℝ h z) :
    pd (fun w => f w * h w) k z = pd f k z * h z + f z * pd h k z := by
  have hd := hf.hasFDerivAt.fun_mul hh.hasFDerivAt
  simp only [pd, hd.fderiv, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

private lemma pd_sub {f h : Pt → ℝ} {k : Fin 4} {z : Pt}
    (hf : DifferentiableAt ℝ f z) (hh : DifferentiableAt ℝ h z) :
    pd (fun w => f w - h w) k z = pd f k z - pd h k z := by
  have hd := hf.hasFDerivAt.fun_sub hh.hasFDerivAt
  simp only [pd, hd.fderiv, _root_.sub_apply]

end Regularity

/-! ## 2. Fixed-interval `[0, 1]` differentiation and smooth bilinear operators -/

section FixedIntervalDiff

private lemma continuousOn_int01 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Q : Set Pt} (hQ : IsOpen Q) {H : Pt → ℝ → E}
    (hH : ContinuousOn (fun p : Pt × ℝ => H p.1 p.2) (Q ×ˢ Icc (0 : ℝ) 1)) :
    ContinuousOn (fun z => ∫ t in (0 : ℝ)..1, H z t) Q := by
  intro x₀ hx₀
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hQ x₀ hx₀
  have hcb_sub : Metric.closedBall x₀ (r / 2) ⊆ Q :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  have hcomp : IsCompact (Metric.closedBall x₀ (r / 2) ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall x₀ (r / 2)).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn
    ((hH.mono (Set.prod_mono hcb_sub Subset.rfl)).norm)
  have huIoc_sub : uIoc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have hcont_at : ContinuousAt (fun z => ∫ t in (0 : ℝ)..1, H z t) x₀ := by
    refine intervalIntegral.continuousAt_of_dominated_interval
      (bound := fun _ => C) ?_ ?_ intervalIntegrable_const ?_
    · filter_upwards [Metric.closedBall_mem_nhds x₀ (half_pos hr)] with z hz
      have hc : ContinuousOn (H z) (Icc 0 1) :=
        hH.comp (continuous_const.prodMk continuous_id).continuousOn
          (fun t ht => ⟨hcb_sub hz, ht⟩)
      exact (hc.mono huIoc_sub).aestronglyMeasurable measurableSet_uIoc
    · filter_upwards [Metric.closedBall_mem_nhds x₀ (half_pos hr)] with z hz
      refine Filter.Eventually.of_forall fun t ht => ?_
      have h1 := hC (z, t) ⟨hz, huIoc_sub ht⟩
      rwa [Real.norm_of_nonneg (norm_nonneg _)] at h1
    · refine Filter.Eventually.of_forall fun t ht => ?_
      have hslice : ContinuousOn (fun z => H z t) Q :=
        hH.comp (continuous_id.prodMk continuous_const).continuousOn
          fun z hz => ⟨hz, huIoc_sub ht⟩
      exact hslice.continuousAt (hQ.mem_nhds hx₀)
  exact hcont_at.continuousWithinAt

private lemma hasFDerivAt_int01 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {Q : Set Pt} (hQ : IsOpen Q) {H : Pt → ℝ → E} {H' : Pt → ℝ → Pt →L[ℝ] E}
    (hH_cont : ContinuousOn (fun p : Pt × ℝ => H p.1 p.2) (Q ×ˢ Icc (0 : ℝ) 1))
    (hH'_cont : ContinuousOn (fun p : Pt × ℝ => H' p.1 p.2) (Q ×ˢ Icc (0 : ℝ) 1))
    (hdiff : ∀ z ∈ Q, ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt (fun w => H w t) (H' z t) z)
    {x₀ : Pt} (hx₀ : x₀ ∈ Q) :
    HasFDerivAt (fun z => ∫ t in (0 : ℝ)..1, H z t) (∫ t in (0 : ℝ)..1, H' x₀ t) x₀ := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hQ x₀ hx₀
  have hcb_sub : Metric.closedBall x₀ (r / 2) ⊆ Q :=
    (Metric.closedBall_subset_ball (half_lt_self hr)).trans hball
  have hcomp : IsCompact (Metric.closedBall x₀ (r / 2) ×ˢ Icc (0 : ℝ) 1) :=
    (isCompact_closedBall x₀ (r / 2)).prod isCompact_Icc
  obtain ⟨C, hC⟩ := hcomp.exists_bound_of_continuousOn
    ((hH'_cont.mono (Set.prod_mono hcb_sub Subset.rfl)).norm)
  have hcb_nhds : Metric.closedBall x₀ (r / 2) ∈ 𝓝 x₀ :=
    Metric.closedBall_mem_nhds x₀ (half_pos hr)
  have huIoc_sub : uIoc (0 : ℝ) 1 ⊆ Icc (0 : ℝ) 1 := by
    rw [uIoc_of_le zero_le_one]; exact Ioc_subset_Icc_self
  have hF_meas : ∀ᶠ z in 𝓝 x₀, AEStronglyMeasurable (H z) (volume.restrict (uIoc (0 : ℝ) 1)) := by
    filter_upwards [hcb_nhds] with z hz
    have hc : ContinuousOn (H z) (Icc 0 1) :=
      hH_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => ⟨hcb_sub hz, ht⟩)
    exact (hc.mono huIoc_sub).aestronglyMeasurable measurableSet_uIoc
  have hF_int : IntervalIntegrable (H x₀) volume 0 1 := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [Set.uIcc_of_le zero_le_one]
    exact hH_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun t ht => ⟨hx₀, ht⟩)
  have hF'_meas : AEStronglyMeasurable (H' x₀) (volume.restrict (uIoc (0 : ℝ) 1)) := by
    have hc : ContinuousOn (H' x₀) (Icc 0 1) :=
      hH'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        (fun t ht => ⟨hx₀, ht⟩)
    exact (hc.mono huIoc_sub).aestronglyMeasurable measurableSet_uIoc
  have h_bound : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 →
      ∀ z ∈ Metric.closedBall x₀ (r / 2), ‖H' z t‖ ≤ C :=
    Filter.Eventually.of_forall fun t ht z hz => by
      have h1 := hC (z, t) ⟨hz, huIoc_sub ht⟩
      rwa [Real.norm_of_nonneg (norm_nonneg _)] at h1
  have h_diff' : ∀ᵐ t ∂volume, t ∈ uIoc (0 : ℝ) 1 →
      ∀ z ∈ Metric.closedBall x₀ (r / 2), HasFDerivAt (fun w => H w t) (H' z t) z :=
    Filter.Eventually.of_forall fun t ht z hz => hdiff z (hcb_sub hz) t (huIoc_sub ht)
  exact intervalIntegral.hasFDerivAt_integral_of_dominated_of_fderiv_le
    hcb_nhds hF_meas hF_int hF'_meas h_bound intervalIntegrable_const h_diff'

/-- Affine segment along coordinate `k`: `z ↦ update z k (y₀ k + t * (z k - y₀ k))`. -/
private def axisSeg (y₀ : Pt) (k : Fin 4) (t : ℝ) (z : Pt) : Pt :=
  Function.update z k (y₀ k + t * (z k - y₀ k))

/-- Linear part of `axisSeg y₀ k t`: `v ↦ update v k (t * v k)`. -/
private noncomputable def axisLin (k : Fin 4) (t : ℝ) : Pt →L[ℝ] Pt :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => Function.update v k (t * v k)
      map_add' := fun u v => by
        ext i; by_cases hi : i = k
        · subst hi; simp [mul_add]
        · simp [hi]
      map_smul' := fun c v => by
        ext i; by_cases hi : i = k
        · subst hi; simp; ring
        · simp [hi] }

private lemma axisLin_apply (k : Fin 4) (t : ℝ) (v : Pt) (i : Fin 4) :
    axisLin k t v i = if i = k then t * v k else v i := by
  change Function.update v k (t * v k) i = _
  by_cases hi : i = k
  · subst hi; simp
  · simp [hi]

private lemma norm_axisLin_le (k : Fin 4) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖axisLin k t‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg v)]
  intro i
  rw [axisLin_apply]
  split_ifs with hi
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ht.1]
    calc t * |v k| ≤ 1 * |v k| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
      _ = ‖v k‖ := by rw [one_mul, Real.norm_eq_abs]
      _ ≤ ‖v‖ := norm_le_pi_norm v k
  · exact norm_le_pi_norm v i

private lemma continuous_axisLin (k : Fin 4) : Continuous (axisLin k) := by
  have h : axisLin k = fun t =>
      ContinuousLinearMap.id ℝ Pt + (t - 1) • ((ContinuousLinearMap.single ℝ (fun _ : Fin 4 => ℝ) k).comp
        (ContinuousLinearMap.proj k)) := by
    funext t; ext v i
    rw [axisLin_apply]
    simp only [_root_.add_apply, ContinuousLinearMap.id_apply,
      _root_.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.single_apply, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    by_cases hi : i = k
    · rcases hi with rfl; simp [Pi.single_eq_same]; ring
    · simp [hi]
  rw [h]
  exact continuous_const.add ((continuous_id.sub continuous_const).smul continuous_const)

private lemma hasFDerivAt_axisSeg (y₀ : Pt) (k : Fin 4) (t : ℝ) (z : Pt) :
    HasFDerivAt (axisSeg y₀ k t) (axisLin k t) z := by
  have heq : axisSeg y₀ k t = fun w => Function.update (0 : Pt) k ((1 - t) * y₀ k) + axisLin k t w := by
    funext w; ext i
    simp only [axisSeg, Pi.add_apply, axisLin_apply]
    by_cases hi : i = k
    · subst hi; simp; ring
    · simp [hi]
  rw [heq]
  exact (axisLin k t).hasFDerivAt.const_add _

private lemma continuous_axisSeg (y₀ : Pt) (k : Fin 4) :
    Continuous (fun p : Pt × ℝ => axisSeg y₀ k p.2 p.1) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i = k
  · rcases hi with rfl
    simp only [axisSeg, Function.update_self]
    exact continuous_const.add (continuous_snd.mul ((continuous_apply i).comp continuous_fst |>.sub continuous_const))
  · simp only [axisSeg, Function.update_of_ne hi]
    exact (continuous_apply i).comp continuous_fst

private lemma axisSeg_mem_ball {y₀ z : Pt} {k : Fin 4} {δ t : ℝ} (hδ : 0 < δ)
    (hz : z ∈ Metric.ball y₀ δ) (ht : t ∈ Icc (0 : ℝ) 1) :
    axisSeg y₀ k t z ∈ Metric.ball y₀ δ := by
  rw [mem_ball_iff_abs hδ] at hz ⊢
  intro i
  by_cases hi : i = k
  · rcases hi with rfl
    simp only [axisSeg, Function.update_self, add_sub_cancel_left, abs_mul, abs_of_nonneg ht.1]
    calc t * |z i - y₀ i| ≤ 1 * |z i - y₀ i| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
      _ < δ := by rw [one_mul]; exact hz i
  · simp only [axisSeg, Function.update_of_ne hi]
    exact hz i

private lemma axisSeg_coord_dist {y₀ z : Pt} {k : Fin 4} {t : ℝ} (ht : 0 ≤ t) :
    |axisSeg y₀ k t z k - y₀ k| = t * |z k - y₀ k| := by
  simp only [axisSeg, Function.update_self, add_sub_cancel_left, abs_mul, abs_of_nonneg ht]

/-- Continuous bilinear matrix-vector product `mulMVBilin M v μ = ∑ ρ, M μ ρ * v ρ`. -/
private noncomputable def mulMVBilin : Mat4 →L[ℝ] Vec4 →L[ℝ] Vec4 :=
  LinearMap.mkContinuous₂
    { toFun := fun M =>
        { toFun := fun v μ => ∑ ρ, M μ ρ * v ρ
          map_add' := fun u v => by ext μ; simp [mul_add, Finset.sum_add_distrib]
          map_smul' := fun c v => by
            ext μ; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => by ring }
      map_add' := fun M N => by
        ext v μ; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := fun c M => by
        ext v μ; simp [Finset.mul_sum]; refine Finset.sum_congr rfl fun ρ _ => by ring }
    4 fun M v => by
      rw [pi_norm_le_iff_of_nonneg (by positivity)]
      intro μ
      calc ‖∑ ρ, M μ ρ * v ρ‖ ≤ ∑ ρ : Fin 4, ‖M μ ρ * v ρ‖ := norm_sum_le _ _
        _ ≤ ∑ _ρ : Fin 4, ‖M‖ * ‖v‖ := Finset.sum_le_sum fun ρ _ => by
            rw [norm_mul]
            exact mul_le_mul ((norm_le_pi_norm (M μ) ρ).trans (norm_le_pi_norm M μ))
              (norm_le_pi_norm v ρ) (norm_nonneg _) (norm_nonneg _)
        _ = 4 * ‖M‖ * ‖v‖ := by simp [Finset.sum_const, mul_assoc]

private lemma norm_mulMVBilin_apply (M : Mat4) (v : Vec4) :
    ‖mulMVBilin M v‖ ≤ 4 * ‖M‖ * ‖v‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro μ
  change ‖∑ ρ, M μ ρ * v ρ‖ ≤ 4 * ‖M‖ * ‖v‖
  calc ‖∑ ρ, M μ ρ * v ρ‖ ≤ ∑ ρ : Fin 4, ‖M μ ρ * v ρ‖ := norm_sum_le _ _
    _ ≤ ∑ _ρ : Fin 4, ‖M‖ * ‖v‖ := Finset.sum_le_sum fun ρ _ => by
        rw [norm_mul]
        exact mul_le_mul ((norm_le_pi_norm (M μ) ρ).trans (norm_le_pi_norm M μ))
          (norm_le_pi_norm v ρ) (norm_nonneg _) (norm_nonneg _)
    _ = 4 * ‖M‖ * ‖v‖ := by simp [Finset.sum_const, mul_assoc]

private noncomputable def bilinL : (Pt →L[ℝ] Mat4) →L[ℝ] Vec4 →L[ℝ] (Pt →L[ℝ] Vec4) :=
  ((ContinuousLinearMap.compL ℝ Pt Mat4 Vec4).comp mulMVBilin.flip).flip

private noncomputable def bilinR : Mat4 →L[ℝ] (Pt →L[ℝ] Vec4) →L[ℝ] (Pt →L[ℝ] Vec4) :=
  (ContinuousLinearMap.compL ℝ Pt Vec4 Vec4).comp mulMVBilin

private lemma bilinL_apply (dM : Pt →L[ℝ] Mat4) (v : Vec4) (h : Pt) :
    bilinL dM v h = mulMVBilin (dM h) v := rfl

private lemma bilinR_apply (M : Mat4) (dv : Pt →L[ℝ] Vec4) (h : Pt) :
    bilinR M dv h = mulMVBilin M (dv h) := rfl

private lemma norm_bilinL_apply (dM : Pt →L[ℝ] Mat4) (v : Vec4) :
    ‖bilinL dM v‖ ≤ 4 * ‖dM‖ * ‖v‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [bilinL_apply]
  calc ‖mulMVBilin (dM h) v‖ ≤ 4 * ‖dM h‖ * ‖v‖ := norm_mulMVBilin_apply _ _
    _ ≤ 4 * (‖dM‖ * ‖h‖) * ‖v‖ := by gcongr; exact dM.le_opNorm h
    _ = 4 * ‖dM‖ * ‖v‖ * ‖h‖ := by ring

private lemma norm_bilinR_apply (M : Mat4) (dv : Pt →L[ℝ] Vec4) :
    ‖bilinR M dv‖ ≤ 4 * ‖M‖ * ‖dv‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [bilinR_apply]
  calc ‖mulMVBilin M (dv h)‖ ≤ 4 * ‖M‖ * ‖dv h‖ := norm_mulMVBilin_apply _ _
    _ ≤ 4 * ‖M‖ * (‖dv‖ * ‖h‖) := by gcongr; exact dv.le_opNorm h
    _ = 4 * ‖M‖ * ‖dv‖ * ‖h‖ := by ring

private lemma hasFDerivAt_bilin {E₁ E₂ F : Type*}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E₁ →L[ℝ] E₂ →L[ℝ] F) {f₁ : Pt → E₁} {df₁ : Pt →L[ℝ] E₁}
    {f₂ : Pt → E₂} {df₂ : Pt →L[ℝ] E₂} {z : Pt}
    (hf₁ : HasFDerivAt f₁ df₁ z) (hf₂ : HasFDerivAt f₂ df₂ z) :
    HasFDerivAt (fun w => B (f₁ w) (f₂ w))
      ((B.flip (f₂ z)).comp df₁ + (B (f₁ z)).comp df₂) z := by
  have hprod : HasFDerivAt (fun w => (f₁ w, f₂ w)) (df₁.prod df₂) z := hf₁.prodMk hf₂
  have hB : HasFDerivAt (fun p : E₁ × E₂ => B p.1 p.2)
      (B.isBoundedBilinearMap.deriv (f₁ z, f₂ z)) (f₁ z, f₂ z) :=
    B.isBoundedBilinearMap.hasFDerivAt (f₁ z, f₂ z)
  have hcomp := hB.comp z hprod
  have hlin : (B.isBoundedBilinearMap.deriv (f₁ z, f₂ z)).comp (df₁.prod df₂) =
      (B.flip (f₂ z)).comp df₁ + (B (f₁ z)).comp df₂ := by
    ext h
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      IsBoundedBilinearMap.deriv_apply, _root_.add_apply, ContinuousLinearMap.flip_apply]
    abel
  rwa [hlin] at hcomp

end FixedIntervalDiff

/-! ## 3. Smooth linear 1D ODE solver along a single axis via Neumann series -/

section SmoothAxisODE

private noncomputable def precompCLM {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : Pt →L[ℝ] Pt) :
    (Pt →L[ℝ] F) →L[ℝ] (Pt →L[ℝ] F) :=
  (ContinuousLinearMap.compL ℝ Pt Pt F).flip L

private lemma norm_precompCLM_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : Pt →L[ℝ] Pt) (A : Pt →L[ℝ] F) : ‖precompCLM L A‖ ≤ ‖A‖ * ‖L‖ :=
  ContinuousLinearMap.opNorm_comp_le A L

private noncomputable def smulBilin (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ℝ →L[ℝ] F →L[ℝ] F :=
  ContinuousLinearMap.lsmul ℝ ℝ

private lemma hasFDerivAt_coordDiff (y₀ : Pt) (k : Fin 4) (z : Pt) :
    HasFDerivAt (fun w : Pt => w k - y₀ k) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k) z :=
  ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k).hasFDerivAt).sub_const (y₀ k)

private lemma norm_proj_le (k : Fin 4) :
    ‖(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
  rw [one_mul]
  exact norm_le_pi_norm v k

private noncomputable def neumannH0 (y₀ : Pt) (k : Fin 4) (M : Pt → Mat4) (u : Pt → Vec4)
    (z : Pt) (t : ℝ) : Vec4 :=
  mulMVBilin (M (axisSeg y₀ k t z)) (u (axisSeg y₀ k t z))

private noncomputable def neumannA1 (M : Pt → Mat4) (M' : Pt → Pt →L[ℝ] Mat4)
    (u : Pt → Vec4) (u' : Pt → Pt →L[ℝ] Vec4) (w : Pt) : Pt →L[ℝ] Vec4 :=
  bilinL (M' w) (u w) + bilinR (M w) (u' w)

private noncomputable def neumannH1 (y₀ : Pt) (k : Fin 4) (M : Pt → Mat4) (M' : Pt → Pt →L[ℝ] Mat4)
    (u : Pt → Vec4) (u' : Pt → Pt →L[ℝ] Vec4) (z : Pt) (t : ℝ) : Pt →L[ℝ] Vec4 :=
  precompCLM (axisLin k t) (neumannA1 M M' u u' (axisSeg y₀ k t z))

private noncomputable def neumannDA1 (M : Pt → Mat4) (M' : Pt → Pt →L[ℝ] Mat4)
    (M'' : Pt → Pt →L[ℝ] Pt →L[ℝ] Mat4) (u : Pt → Vec4) (u' : Pt → Pt →L[ℝ] Vec4)
    (u'' : Pt → Pt →L[ℝ] Pt →L[ℝ] Vec4) (w : Pt) : Pt →L[ℝ] Pt →L[ℝ] Vec4 :=
  ((bilinL.flip (u w)).comp (M'' w) + (bilinL (M' w)).comp (u' w)) +
  ((bilinR.flip (u' w)).comp (M' w) + (bilinR (M w)).comp (u'' w))

private noncomputable def neumannH2 (y₀ : Pt) (k : Fin 4) (M : Pt → Mat4) (M' : Pt → Pt →L[ℝ] Mat4)
    (M'' : Pt → Pt →L[ℝ] Pt →L[ℝ] Mat4) (u : Pt → Vec4) (u' : Pt → Pt →L[ℝ] Vec4)
    (u'' : Pt → Pt →L[ℝ] Pt →L[ℝ] Vec4) (z : Pt) (t : ℝ) : Pt →L[ℝ] Pt →L[ℝ] Vec4 :=
  ((precompCLM (axisLin k t)).comp (neumannDA1 M M' M'' u u' u'' (axisSeg y₀ k t z))).comp (axisLin k t)

private noncomputable def neumannJ0 (y₀ : Pt) (k : Fin 4) (M : Pt → Mat4) (u : Pt → Vec4) (z : Pt) : Vec4 :=
  ∫ t in (0 : ℝ)..1, neumannH0 y₀ k M u z t

private noncomputable def neumannJ1 (y₀ : Pt) (k : Fin 4) (M : Pt → Mat4) (M' : Pt → Pt →L[ℝ] Mat4)
    (u : Pt → Vec4) (u' : Pt → Pt →L[ℝ] Vec4) (z : Pt) : Pt →L[ℝ] Vec4 :=
  ∫ t in (0 : ℝ)..1, neumannH1 y₀ k M M' u u' z t

private noncomputable def neumannJ2 (y₀ : Pt) (k : Fin 4) (M : Pt → Mat4) (M' : Pt → Pt →L[ℝ] Mat4)
    (M'' : Pt → Pt →L[ℝ] Pt →L[ℝ] Mat4) (u : Pt → Vec4) (u' : Pt → Pt →L[ℝ] Vec4)
    (u'' : Pt → Pt →L[ℝ] Pt →L[ℝ] Vec4) (z : Pt) : Pt →L[ℝ] Pt →L[ℝ] Vec4 :=
  ∫ t in (0 : ℝ)..1, neumannH2 y₀ k M M' M'' u u' u'' z t

private noncomputable def neumannPrk (k : Fin 4) : Pt →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) k

private noncomputable def neumannBsmulL (k : Fin 4) : Vec4 →L[ℝ] (Pt →L[ℝ] Vec4) :=
  (ContinuousLinearMap.compL ℝ Pt ℝ Vec4).flip (neumannPrk k) |>.comp (smulBilin Vec4).flip

private noncomputable def neumannBsmulR : ℝ →L[ℝ] (Pt →L[ℝ] Vec4) →L[ℝ] (Pt →L[ℝ] Vec4) :=
  (ContinuousLinearMap.compL ℝ Pt Vec4 Vec4).comp (smulBilin Vec4)

private noncomputable def neumannTu (y₀ : Pt) (k : Fin 4) (M : Pt → Mat4) (u : Pt → Vec4) (z : Pt) : Vec4 :=
  (z k - y₀ k) • neumannJ0 y₀ k M u z

private noncomputable def neumannTu' (y₀ : Pt) (k : Fin 4) (M : Pt → Mat4) (M' : Pt → Pt →L[ℝ] Mat4)
    (u : Pt → Vec4) (u' : Pt → Pt →L[ℝ] Vec4) (z : Pt) : Pt →L[ℝ] Vec4 :=
  ((smulBilin Vec4).flip (neumannJ0 y₀ k M u z)).comp (neumannPrk k) +
    (smulBilin Vec4 (z k - y₀ k)).comp (neumannJ1 y₀ k M M' u u' z)

private noncomputable def neumannTu'' (y₀ : Pt) (k : Fin 4) (M : Pt → Mat4) (M' : Pt → Pt →L[ℝ] Mat4)
    (M'' : Pt → Pt →L[ℝ] Pt →L[ℝ] Mat4) (u : Pt → Vec4) (u' : Pt → Pt →L[ℝ] Vec4)
    (u'' : Pt → Pt →L[ℝ] Pt →L[ℝ] Vec4) (z : Pt) : Pt →L[ℝ] Pt →L[ℝ] Vec4 :=
  (neumannBsmulL k).comp (neumannJ1 y₀ k M M' u u' z) +
    ((neumannBsmulR.flip (neumannJ1 y₀ k M M' u u' z)).comp (neumannPrk k) +
      (neumannBsmulR (z k - y₀ k)).comp (neumannJ2 y₀ k M M' M'' u u' u'' z))

local instance continuousAdd_clm2 (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] :
    ContinuousAdd (Pt →L[ℝ] Pt →L[ℝ] F) :=
  ⟨(@uniformContinuous_add (Pt →L[ℝ] Pt →L[ℝ] F) _ _ ContinuousLinearMap.isUniformAddGroup).continuous⟩

set_option maxHeartbeats 1000000 in
private lemma neumann_step_H0_cont {y₀ : Pt} {k : Fin 4} {δ : ℝ} (hδ : 0 < δ)
    {M : Pt → Mat4} (hM0 : ContinuousOn M (Metric.ball y₀ δ))
    {u : Pt → Vec4} (hu0 : ContinuousOn u (Metric.ball y₀ δ)) :
    ContinuousOn (fun p : Pt × ℝ => neumannH0 y₀ k M u p.1 p.2) (Metric.ball y₀ δ ×ˢ Icc (0 : ℝ) 1) := by
  have hseg_maps : MapsTo (fun p : Pt × ℝ => axisSeg y₀ k p.2 p.1) (Metric.ball y₀ δ ×ˢ Icc (0 : ℝ) 1) (Metric.ball y₀ δ) :=
    fun p hp => axisSeg_mem_ball (k := k) hδ hp.1 hp.2
  have hseg_cont : ContinuousOn (fun p : Pt × ℝ => axisSeg y₀ k p.2 p.1) (Metric.ball y₀ δ ×ˢ Icc (0 : ℝ) 1) :=
    (continuous_axisSeg y₀ k).continuousOn
  exact (mulMVBilin.continuous.comp_continuousOn (hM0.comp hseg_cont hseg_maps)).clm_apply
    (hu0.comp hseg_cont hseg_maps)

private lemma neumann_step_H1_cont {y₀ : Pt} {k : Fin 4} {δ : ℝ} (hδ : 0 < δ)
    {M : Pt → Mat4} {M' : Pt → Pt →L[ℝ] Mat4}
    (hM0 : ContinuousOn M (Metric.ball y₀ δ)) (hM1 : ContinuousOn M' (Metric.ball y₀ δ))
    {u : Pt → Vec4} {u' : Pt → Pt →L[ℝ] Vec4}
    (hu0 : ContinuousOn u (Metric.ball y₀ δ)) (hu1 : ContinuousOn u' (Metric.ball y₀ δ)) :
    ContinuousOn (fun p : Pt × ℝ => neumannH1 y₀ k M M' u u' p.1 p.2) (Metric.ball y₀ δ ×ˢ Icc (0 : ℝ) 1) := by
  have hseg_maps : MapsTo (fun p : Pt × ℝ => axisSeg y₀ k p.2 p.1) (Metric.ball y₀ δ ×ˢ Icc (0 : ℝ) 1) (Metric.ball y₀ δ) :=
    fun p hp => axisSeg_mem_ball (k := k) hδ hp.1 hp.2
  have hseg_cont : ContinuousOn (fun p : Pt × ℝ => axisSeg y₀ k p.2 p.1) (Metric.ball y₀ δ ×ˢ Icc (0 : ℝ) 1) :=
    (continuous_axisSeg y₀ k).continuousOn
  have hA1_cont : ContinuousOn (neumannA1 M M' u u') (Metric.ball y₀ δ) :=
    ((bilinL.continuous.comp_continuousOn hM1).clm_apply hu0).add
      ((bilinR.continuous.comp_continuousOn hM0).clm_apply hu1)
  have hpre_cont : Continuous (fun t : ℝ => precompCLM (F := Vec4) (axisLin k t)) :=
    (ContinuousLinearMap.compL ℝ Pt Pt Vec4).flip.continuous.comp (continuous_axisLin k)
  exact ((hpre_cont.comp continuous_snd).continuousOn).clm_apply (hA1_cont.comp hseg_cont hseg_maps)

private lemma neumann_step_DA1_cont {y₀ : Pt} {δ : ℝ}
    {M : Pt → Mat4} {M' : Pt → Pt →L[ℝ] Mat4} {M'' : Pt → Pt →L[ℝ] Pt →L[ℝ] Mat4}
    (hM0 : ContinuousOn M (Metric.ball y₀ δ))
    (hM1 : ContinuousOn M' (Metric.ball y₀ δ))
    (hM2 : ContinuousOn M'' (Metric.ball y₀ δ))
    {u : Pt → Vec4} {u' : Pt → Pt →L[ℝ] Vec4} {u'' : Pt → Pt →L[ℝ] Pt →L[ℝ] Vec4}
    (hu0 : ContinuousOn u (Metric.ball y₀ δ))
    (hu1 : ContinuousOn u' (Metric.ball y₀ δ))
    (hu2 : ContinuousOn u'' (Metric.ball y₀ δ)) :
    ContinuousOn (neumannDA1 M M' M'' u u' u'') (Metric.ball y₀ δ) := by
  set Q := Metric.ball y₀ δ
  have hp1 : ContinuousOn (fun w => (bilinL.flip (u w)).comp (M'' w)) Q :=
    (bilinL.flip.continuous.comp_continuousOn hu0).clm_comp hM2
  have hp2 : ContinuousOn (fun w => (bilinL (M' w)).comp (u' w)) Q :=
    (bilinL.continuous.comp_continuousOn hM1).clm_comp hu1
  have hp3 : ContinuousOn (fun w => (bilinR.flip (u' w)).comp (M' w)) Q :=
    (bilinR.flip.continuous.comp_continuousOn hu1).clm_comp hM1
  have hp4 : ContinuousOn (fun w => (bilinR (M w)).comp (u'' w)) Q :=
    (bilinR.continuous.comp_continuousOn hM0).clm_comp hu2
  exact (hp1.add hp2).add (hp3.add hp4)

private lemma neumann_step_H2_cont {y₀ : Pt} {k : Fin 4} {δ : ℝ} (hδ : 0 < δ)
    {M : Pt → Mat4} {M' : Pt → Pt →L[ℝ] Mat4} {M'' : Pt → Pt →L[ℝ] Pt →L[ℝ] Mat4}
    (hM0 : ContinuousOn M (Metric.ball y₀ δ))
    (hM1 : ContinuousOn M' (Metric.ball y₀ δ))
    (hM2 : ContinuousOn M'' (Metric.ball y₀ δ))
    {u : Pt → Vec4} {u' : Pt → Pt →L[ℝ] Vec4} {u'' : Pt → Pt →L[ℝ] Pt →L[ℝ] Vec4}
    (hu0 : ContinuousOn u (Metric.ball y₀ δ))
    (hu1 : ContinuousOn u' (Metric.ball y₀ δ))
    (hu2 : ContinuousOn u'' (Metric.ball y₀ δ)) :
    ContinuousOn (fun p : Pt × ℝ => neumannH2 y₀ k M M' M'' u u' u'' p.1 p.2) (Metric.ball y₀ δ ×ˢ Icc (0 : ℝ) 1) := by
  set Q := Metric.ball y₀ δ
  have hseg_maps : MapsTo (fun p : Pt × ℝ => axisSeg y₀ k p.2 p.1) (Q ×ˢ Icc (0 : ℝ) 1) Q :=
    fun p hp => axisSeg_mem_ball (k := k) hδ hp.1 hp.2
  have hseg_cont : ContinuousOn (fun p : Pt × ℝ => axisSeg y₀ k p.2 p.1) (Q ×ˢ Icc (0 : ℝ) 1) :=
    (continuous_axisSeg y₀ k).continuousOn
  have hdA1_cont := neumann_step_DA1_cont hM0 hM1 hM2 hu0 hu1 hu2
  have hpre_cont : Continuous (fun t : ℝ => precompCLM (F := Vec4) (axisLin k t)) :=
    (ContinuousLinearMap.compL ℝ Pt Pt Vec4).flip.continuous.comp (continuous_axisLin k)
  have hmid : ContinuousOn (fun p : Pt × ℝ =>
      (precompCLM (axisLin k p.2)).comp (neumannDA1 M M' M'' u u' u'' (axisSeg y₀ k p.2 p.1))) (Q ×ˢ Icc (0 : ℝ) 1) :=
    (hpre_cont.comp continuous_snd).continuousOn.clm_comp (hdA1_cont.comp hseg_cont hseg_maps)
  exact hmid.clm_comp ((continuous_axisLin k).comp continuous_snd).continuousOn

private lemma neumann_step_J_diff {y₀ : Pt} {k : Fin 4} {δ : ℝ} (hδ : 0 < δ)
    {M : Pt → Mat4} {M' : Pt → Pt →L[ℝ] Mat4} {M'' : Pt → Pt →L[ℝ] Pt →L[ℝ] Mat4}
    (hM0 : ContinuousOn M (Metric.ball y₀ δ))
    (hM1 : ContinuousOn M' (Metric.ball y₀ δ))
    (hM2 : ContinuousOn M'' (Metric.ball y₀ δ))
    (hMd1 : ∀ z ∈ Metric.ball y₀ δ, HasFDerivAt M (M' z) z)
    (hMd2 : ∀ z ∈ Metric.ball y₀ δ, HasFDerivAt M' (M'' z) z)
    {u : Pt → Vec4} {u' : Pt → Pt →L[ℝ] Vec4} {u'' : Pt → Pt →L[ℝ] Pt →L[ℝ] Vec4}
    (hu0 : ContinuousOn u (Metric.ball y₀ δ))
    (hu1 : ContinuousOn u' (Metric.ball y₀ δ))
    (hu2 : ContinuousOn u'' (Metric.ball y₀ δ))
    (hud1 : ∀ z ∈ Metric.ball y₀ δ, HasFDerivAt u (u' z) z)
    (hud2 : ∀ z ∈ Metric.ball y₀ δ, HasFDerivAt u' (u'' z) z) :
    ContinuousOn (neumannJ0 y₀ k M u) (Metric.ball y₀ δ) ∧
    ContinuousOn (neumannJ1 y₀ k M M' u u') (Metric.ball y₀ δ) ∧
    ContinuousOn (neumannJ2 y₀ k M M' M'' u u' u'') (Metric.ball y₀ δ) ∧
    (∀ z ∈ Metric.ball y₀ δ, HasFDerivAt (neumannJ0 y₀ k M u) (neumannJ1 y₀ k M M' u u' z) z) ∧
    (∀ z ∈ Metric.ball y₀ δ, HasFDerivAt (neumannJ1 y₀ k M M' u u') (neumannJ2 y₀ k M M' M'' u u' u'' z) z) := by
  set Q := Metric.ball y₀ δ
  have hQ_open : IsOpen Q := Metric.isOpen_ball
  have hH0_cont := neumann_step_H0_cont (k := k) hδ hM0 hu0
  have hH1_cont := neumann_step_H1_cont (k := k) hδ hM0 hM1 hu0 hu1
  have hH2_cont := neumann_step_H2_cont (k := k) hδ hM0 hM1 hM2 hu0 hu1 hu2
  have hH0_diff : ∀ z ∈ Q, ∀ t ∈ Icc (0 : ℝ) 1,
      HasFDerivAt (fun w => neumannH0 y₀ k M u w t) (neumannH1 y₀ k M M' u u' z t) z := by
    intro z hz t ht
    have hw := axisSeg_mem_ball (k := k) hδ hz ht
    have hA : HasFDerivAt (fun w => mulMVBilin (M w) (u w))
        (neumannA1 M M' u u' (axisSeg y₀ k t z)) (axisSeg y₀ k t z) :=
      hasFDerivAt_bilin mulMVBilin (hMd1 _ hw) (hud1 _ hw)
    exact hA.comp z (hasFDerivAt_axisSeg y₀ k t z)
  have hH1_diff : ∀ z ∈ Q, ∀ t ∈ Icc (0 : ℝ) 1,
      HasFDerivAt (fun w => neumannH1 y₀ k M M' u u' w t) (neumannH2 y₀ k M M' M'' u u' u'' z t) z := by
    intro z hz t ht
    have hw := axisSeg_mem_ball (k := k) hδ hz ht
    have hd1 : HasFDerivAt (fun w => bilinL (M' w) (u w))
        ((bilinL.flip (u (axisSeg y₀ k t z))).comp (M'' (axisSeg y₀ k t z)) +
          (bilinL (M' (axisSeg y₀ k t z))).comp (u' (axisSeg y₀ k t z))) (axisSeg y₀ k t z) :=
      hasFDerivAt_bilin bilinL (hMd2 _ hw) (hud1 _ hw)
    have hd2 : HasFDerivAt (fun w => bilinR (M w) (u' w))
        ((bilinR.flip (u' (axisSeg y₀ k t z))).comp (M' (axisSeg y₀ k t z)) +
          (bilinR (M (axisSeg y₀ k t z))).comp (u'' (axisSeg y₀ k t z))) (axisSeg y₀ k t z) :=
      hasFDerivAt_bilin bilinR (hMd1 _ hw) (hud2 _ hw)
    have hdA : HasFDerivAt (neumannA1 M M' u u') (neumannDA1 M M' M'' u u' u'' (axisSeg y₀ k t z))
        (axisSeg y₀ k t z) := hd1.add hd2
    have hcomp := (precompCLM (axisLin k t)).hasFDerivAt.comp (axisSeg y₀ k t z) hdA
    exact hcomp.comp z (hasFDerivAt_axisSeg y₀ k t z)
  exact ⟨continuousOn_int01 hQ_open hH0_cont,
    continuousOn_int01 hQ_open hH1_cont,
    continuousOn_int01 hQ_open hH2_cont,
    fun z hz => hasFDerivAt_int01 hQ_open hH0_cont hH1_cont hH0_diff hz,
    fun z hz => hasFDerivAt_int01 hQ_open hH1_cont hH2_cont hH1_diff hz⟩

set_option maxHeartbeats 1000000 in
private lemma neumann_step_Tu_diff {y₀ : Pt} {k : Fin 4} {δ : ℝ} (hδ : 0 < δ)
    {M : Pt → Mat4} {M' : Pt → Pt →L[ℝ] Mat4} {M'' : Pt → Pt →L[ℝ] Pt →L[ℝ] Mat4}
    (hM0 : ContinuousOn M (Metric.ball y₀ δ))
    (hM1 : ContinuousOn M' (Metric.ball y₀ δ))
    (hM2 : ContinuousOn M'' (Metric.ball y₀ δ))
    (hMd1 : ∀ z ∈ Metric.ball y₀ δ, HasFDerivAt M (M' z) z)
    (hMd2 : ∀ z ∈ Metric.ball y₀ δ, HasFDerivAt M' (M'' z) z)
    {u : Pt → Vec4} {u' : Pt → Pt →L[ℝ] Vec4} {u'' : Pt → Pt →L[ℝ] Pt →L[ℝ] Vec4}
    (hu0 : ContinuousOn u (Metric.ball y₀ δ))
    (hu1 : ContinuousOn u' (Metric.ball y₀ δ))
    (hu2 : ContinuousOn u'' (Metric.ball y₀ δ))
    (hud1 : ∀ z ∈ Metric.ball y₀ δ, HasFDerivAt u (u' z) z)
    (hud2 : ∀ z ∈ Metric.ball y₀ δ, HasFDerivAt u' (u'' z) z) :
    ContinuousOn (neumannTu y₀ k M u) (Metric.ball y₀ δ) ∧
    ContinuousOn (neumannTu' y₀ k M M' u u') (Metric.ball y₀ δ) ∧
    ContinuousOn (neumannTu'' y₀ k M M' M'' u u' u'') (Metric.ball y₀ δ) ∧
    (∀ z ∈ Metric.ball y₀ δ, HasFDerivAt (neumannTu y₀ k M u) (neumannTu' y₀ k M M' u u' z) z) ∧
    (∀ z ∈ Metric.ball y₀ δ, HasFDerivAt (neumannTu' y₀ k M M' u u') (neumannTu'' y₀ k M M' M'' u u' u'' z) z) ∧
    (∀ z ∈ Metric.ball y₀ δ, neumannTu y₀ k M u z = ∫ s in (y₀ k)..(z k),
      mulMVBilin (M (Function.update z k s)) (u (Function.update z k s))) ∧
    (∀ z ∈ Metric.ball y₀ δ, neumannTu' y₀ k M M' u u' z (Pi.single k 1) = mulMVBilin (M z) (u z)) := by
  set Q := Metric.ball y₀ δ
  obtain ⟨hJ0_cont, hJ1_cont, hJ2_cont, hJ0_diff, hJ1_diff⟩ :=
    neumann_step_J_diff hδ hM0 hM1 hM2 hMd1 hMd2 hu0 hu1 hu2 hud1 hud2
  have hTu_diff : ∀ z ∈ Q, HasFDerivAt (neumannTu y₀ k M u) (neumannTu' y₀ k M M' u u' z) z :=
    fun z hz => hasFDerivAt_bilin (smulBilin Vec4) (hasFDerivAt_coordDiff y₀ k z) (hJ0_diff z hz)
  have hTu'_diff : ∀ z ∈ Q,
      HasFDerivAt (neumannTu' y₀ k M M' u u') (neumannTu'' y₀ k M M' M'' u u' u'' z) z := fun z hz => by
    have h1 : HasFDerivAt (fun w => neumannBsmulL k (neumannJ0 y₀ k M u w))
        ((neumannBsmulL k).comp (neumannJ1 y₀ k M M' u u' z)) z :=
      (neumannBsmulL k).hasFDerivAt.comp z (hJ0_diff z hz)
    have h2 : HasFDerivAt (fun w => neumannBsmulR (w k - y₀ k) (neumannJ1 y₀ k M M' u u' w))
        ((neumannBsmulR.flip (neumannJ1 y₀ k M M' u u' z)).comp (neumannPrk k) +
          (neumannBsmulR (z k - y₀ k)).comp (neumannJ2 y₀ k M M' M'' u u' u'' z)) z :=
      hasFDerivAt_bilin neumannBsmulR (hasFDerivAt_coordDiff y₀ k z) (hJ1_diff z hz)
    exact h1.add h2
  have hTu_cont : ContinuousOn (neumannTu y₀ k M u) Q :=
    fun z hz => (hTu_diff z hz).continuousAt.continuousWithinAt
  have hTu'_cont : ContinuousOn (neumannTu' y₀ k M M' u u') Q :=
    fun z hz => (hTu'_diff z hz).continuousAt.continuousWithinAt
  have hTu''_cont : ContinuousOn (neumannTu'' y₀ k M M' M'' u u' u'') Q := by
    have hd_cont : ContinuousOn (fun w : Pt => w k - y₀ k) Q :=
      ((continuous_apply k).sub continuous_const).continuousOn
    refine (continuousOn_const.clm_comp hJ1_cont).add ?_
    exact ((neumannBsmulR.flip.continuous.comp_continuousOn hJ1_cont).clm_comp continuousOn_const).add
      ((neumannBsmulR.continuous.comp_continuousOn hd_cont).clm_comp hJ2_cont)
  have hTu_eq_int : ∀ z ∈ Q, neumannTu y₀ k M u z = ∫ s in (y₀ k)..(z k),
      mulMVBilin (M (Function.update z k s)) (u (Function.update z k s)) := by
    intro z _
    set f : ℝ → Vec4 := fun s => mulMVBilin (M (Function.update z k s)) (u (Function.update z k s))
    have hch := intervalIntegral.smul_integral_comp_mul_add f (z k - y₀ k) (y₀ k) (a := (0 : ℝ)) (b := 1)
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel] at hch
    have harg : (fun t : ℝ => f ((z k - y₀ k) * t + y₀ k)) = fun t => neumannH0 y₀ k M u z t := by
      funext t
      simp only [f, neumannH0, axisSeg]
      have : (z k - y₀ k) * t + y₀ k = y₀ k + t * (z k - y₀ k) := by ring
      rw [this]
    rw [harg] at hch
    exact hch
  have hTu'_k : ∀ z ∈ Q, neumannTu' y₀ k M M' u u' z (Pi.single k 1) = mulMVBilin (M z) (u z) := by
    intro z hz
    have h1 := hasDerivAt_update_of_hasFDerivAt (z := z) (k := k) (s := z k)
      (by simpa only [Function.update_eq_self] using hTu_diff z hz)
    have h2 : HasDerivAt (fun r : ℝ => ∫ s in (y₀ k)..r,
        mulMVBilin (M (Function.update z k s)) (u (Function.update z k s)))
        (mulMVBilin (M z) (u z)) (z k) := by
      have hball_r : ∀ r ∈ Ioo (y₀ k - δ) (y₀ k + δ), Function.update z k r ∈ Q := by
        intro r hr
        rw [mem_ball_iff_abs hδ] at hz ⊢
        intro i
        by_cases hi : i = k
        · rcases hi with rfl; simp only [Function.update_self]; rw [abs_lt]; constructor <;> linarith [hr.1, hr.2]
        · simp only [Function.update_of_ne hi]; exact hz i
      have hzk_mem : z k ∈ Ioo (y₀ k - δ) (y₀ k + δ) := by
        have hzk := (mem_ball_iff_abs hδ).mp hz k
        rw [abs_lt] at hzk; exact ⟨by linarith, by linarith⟩
      have hcont_line : ContinuousOn
          (fun s : ℝ => mulMVBilin (M (Function.update z k s)) (u (Function.update z k s)))
          (Ioo (y₀ k - δ) (y₀ k + δ)) := by
        have hupd_cont : Continuous (fun s : ℝ => Function.update z k s) := by
          refine continuous_pi fun i => ?_
          by_cases hi : i = k
          · rcases hi with rfl
            have : (fun s : ℝ => Function.update z i s i) = id := funext fun s => Function.update_self i s z
            rw [this]; exact continuous_id
          · have : (fun s : ℝ => Function.update z k s i) = fun _ => z i :=
              funext fun s => Function.update_of_ne hi s z
            rw [this]; exact continuous_const
        exact (mulMVBilin.continuous.comp_continuousOn (hM0.comp hupd_cont.continuousOn hball_r)).clm_apply
          (hu0.comp hupd_cont.continuousOn hball_r)
      have hint : ∀ r ∈ Ioo (y₀ k - δ) (y₀ k + δ),
          IntervalIntegrable (fun s => mulMVBilin (M (Function.update z k s)) (u (Function.update z k s)))
            volume (y₀ k) r := by
        intro r hr
        refine ContinuousOn.intervalIntegrable (hcont_line.mono ?_)
        intro s hs
        rw [Set.mem_uIcc] at hs
        rcases hs with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [hr.1, hr.2, hδ]
      have hmeas : StronglyMeasurableAtFilter
          (fun s : ℝ => mulMVBilin (M (Function.update z k s)) (u (Function.update z k s)))
          (𝓝 (z k)) volume :=
        ⟨Ioo (y₀ k - δ) (y₀ k + δ), isOpen_Ioo.mem_nhds hzk_mem,
          hcont_line.aestronglyMeasurable isOpen_Ioo.measurableSet⟩
      have hftc := intervalIntegral.integral_hasDerivAt_right
        (hint (z k) hzk_mem) hmeas (hcont_line.continuousAt (isOpen_Ioo.mem_nhds hzk_mem))
      simpa only [Function.update_eq_self] using hftc
    have hev : (fun r => neumannTu y₀ k M u (Function.update z k r)) =ᶠ[𝓝 (z k)]
        (fun r => ∫ s in (y₀ k)..r, mulMVBilin (M (Function.update z k s)) (u (Function.update z k s))) := by
      have hzk := (mem_ball_iff_abs hδ).mp hz k
      rw [abs_lt] at hzk
      filter_upwards [isOpen_Ioo.mem_nhds (⟨by linarith, by linarith⟩ : z k ∈ Ioo (y₀ k - δ) (y₀ k + δ))] with r hr
      have hrQ : Function.update z k r ∈ Q := by
        rw [mem_ball_iff_abs hδ] at hz ⊢
        intro i; by_cases hi : i = k
        · rcases hi with rfl; simp only [Function.update_self]; rw [abs_lt]; constructor <;> linarith [hr.1, hr.2]
        · simp only [Function.update_of_ne hi]; exact hz i
      rw [hTu_eq_int _ hrQ]
      simp only [Function.update_self, Function.update_idem]
    exact (h1.congr_of_eventuallyEq hev.symm).unique h2
  exact ⟨hTu_cont, hTu'_cont, hTu''_cont, hTu_diff, hTu'_diff, hTu_eq_int, hTu'_k⟩

private lemma neumann_step_J0_bound {y₀ : Pt} {k : Fin 4} {δ : ℝ} (hδ : 0 < δ)
    {M : Pt → Mat4} (hM0 : ContinuousOn M (Metric.ball y₀ δ))
    {u : Pt → Vec4} (hu0 : ContinuousOn u (Metric.ball y₀ δ))
    {K_M : ℝ} (hKM : 0 ≤ K_M)
    (hM_bd : ∀ z ∈ Metric.ball y₀ δ, ‖M z‖ ≤ K_M)
    {b0 I0 : ℝ → ℝ}
    (hb0 : ∀ z ∈ Metric.ball y₀ δ, ‖u z‖ ≤ b0 |z k - y₀ k|)
    (hI0 : ∀ r ≥ 0, (∫ t in (0 : ℝ)..1, b0 (t * r)) ≤ I0 r)
    (hb0_cont : ∀ r ≥ 0, ContinuousOn (fun t => b0 (t * r)) (Icc 0 1))
    {z : Pt} (hz : z ∈ Metric.ball y₀ δ) :
    ‖neumannJ0 y₀ k M u z‖ ≤ 4 * K_M * I0 |z k - y₀ k| := by
  set r := |z k - y₀ k|
  have hr0 : 0 ≤ r := abs_nonneg _
  have hH0_cont := neumann_step_H0_cont (k := k) hδ hM0 hu0
  calc ‖∫ t in (0 : ℝ)..1, neumannH0 y₀ k M u z t‖
      ≤ ∫ t in (0 : ℝ)..1, ‖neumannH0 y₀ k M u z t‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, 4 * K_M * b0 (t * r) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          ((hH0_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            fun t ht => ⟨hz, ht⟩).norm.intervalIntegrable_of_Icc zero_le_one)
          ((continuousOn_const.mul (hb0_cont r hr0)).intervalIntegrable_of_Icc zero_le_one)
          fun t ht => ?_
        have hw := axisSeg_mem_ball (k := k) hδ hz ht
        have h1 := norm_mulMVBilin_apply (M (axisSeg y₀ k t z)) (u (axisSeg y₀ k t z))
        have h2 := hM_bd _ hw
        have h3 := hb0 _ hw
        rw [axisSeg_coord_dist ht.1] at h3
        calc ‖neumannH0 y₀ k M u z t‖ ≤ 4 * ‖M (axisSeg y₀ k t z)‖ * ‖u (axisSeg y₀ k t z)‖ := h1
          _ ≤ 4 * K_M * b0 (t * r) := by gcongr
    _ = 4 * K_M * ∫ t in (0 : ℝ)..1, b0 (t * r) := intervalIntegral.integral_const_mul _ _
    _ ≤ 4 * K_M * I0 r := by gcongr; exact hI0 r hr0

private lemma neumann_step_J1_bound {y₀ : Pt} {k : Fin 4} {δ : ℝ} (hδ : 0 < δ)
    {M : Pt → Mat4} {M' : Pt → Pt →L[ℝ] Mat4}
    (hM0 : ContinuousOn M (Metric.ball y₀ δ)) (hM1 : ContinuousOn M' (Metric.ball y₀ δ))
    {u : Pt → Vec4} {u' : Pt → Pt →L[ℝ] Vec4}
    (hu0 : ContinuousOn u (Metric.ball y₀ δ)) (hu1 : ContinuousOn u' (Metric.ball y₀ δ))
    {K_M : ℝ} (hKM : 0 ≤ K_M)
    (hM_bd : ∀ z ∈ Metric.ball y₀ δ, ‖M z‖ ≤ K_M ∧ ‖M' z‖ ≤ K_M)
    {b0 b1 I0 I1 : ℝ → ℝ}
    (hb0 : ∀ z ∈ Metric.ball y₀ δ, ‖u z‖ ≤ b0 |z k - y₀ k|)
    (hb1 : ∀ z ∈ Metric.ball y₀ δ, ‖u' z‖ ≤ b1 |z k - y₀ k|)
    (hI0 : ∀ r ≥ 0, (∫ t in (0 : ℝ)..1, b0 (t * r)) ≤ I0 r)
    (hI1 : ∀ r ≥ 0, (∫ t in (0 : ℝ)..1, b1 (t * r)) ≤ I1 r)
    (hb0_cont : ∀ r ≥ 0, ContinuousOn (fun t => b0 (t * r)) (Icc 0 1))
    (hb1_cont : ∀ r ≥ 0, ContinuousOn (fun t => b1 (t * r)) (Icc 0 1))
    {z : Pt} (hz : z ∈ Metric.ball y₀ δ) :
    ‖neumannJ1 y₀ k M M' u u' z‖ ≤ 4 * K_M * I0 |z k - y₀ k| + 4 * K_M * I1 |z k - y₀ k| := by
  set r := |z k - y₀ k|
  have hr0 : 0 ≤ r := abs_nonneg _
  have hH1_cont := neumann_step_H1_cont (k := k) hδ hM0 hM1 hu0 hu1
  calc ‖∫ t in (0 : ℝ)..1, neumannH1 y₀ k M M' u u' z t‖
      ≤ ∫ t in (0 : ℝ)..1, ‖neumannH1 y₀ k M M' u u' z t‖ := intervalIntegral.norm_integral_le_integral_norm zero_le_one
    _ ≤ ∫ t in (0 : ℝ)..1, (4 * K_M * b0 (t * r) + 4 * K_M * b1 (t * r)) := by
        refine intervalIntegral.integral_mono_on zero_le_one
          ((hH1_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            fun t ht => ⟨hz, ht⟩).norm.intervalIntegrable_of_Icc zero_le_one)
          (((continuousOn_const.mul (hb0_cont r hr0)).add
            (continuousOn_const.mul (hb1_cont r hr0))).intervalIntegrable_of_Icc zero_le_one)
          fun t ht => ?_
        have hw := axisSeg_mem_ball (k := k) hδ hz ht
        have hL := norm_axisLin_le k ht
        have h30 := hb0 _ hw; rw [axisSeg_coord_dist ht.1] at h30
        have h31 := hb1 _ hw; rw [axisSeg_coord_dist ht.1] at h31
        have hA : ‖neumannA1 M M' u u' (axisSeg y₀ k t z)‖ ≤ 4 * K_M * b0 (t * r) + 4 * K_M * b1 (t * r) := by
          calc ‖bilinL (M' _) (u _) + bilinR (M _) (u' _)‖
              ≤ ‖bilinL (M' _) (u _)‖ + ‖bilinR (M _) (u' _)‖ := norm_add_le _ _
            _ ≤ 4 * ‖M' _‖ * ‖u _‖ + 4 * ‖M _‖ * ‖u' _‖ :=
                add_le_add (norm_bilinL_apply _ _) (norm_bilinR_apply _ _)
            _ ≤ 4 * K_M * b0 (t * r) + 4 * K_M * b1 (t * r) := by
                gcongr
                · exact (hM_bd _ hw).2
                · exact (hM_bd _ hw).1
        calc ‖neumannH1 y₀ k M M' u u' z t‖
            ≤ ‖neumannA1 M M' u u' (axisSeg y₀ k t z)‖ * ‖axisLin k t‖ := norm_precompCLM_apply _ _
          _ ≤ ‖neumannA1 M M' u u' (axisSeg y₀ k t z)‖ * 1 := mul_le_mul_of_nonneg_left hL (norm_nonneg _)
          _ = ‖neumannA1 M M' u u' (axisSeg y₀ k t z)‖ := mul_one _
          _ ≤ 4 * K_M * b0 (t * r) + 4 * K_M * b1 (t * r) := hA
    _ = (∫ t in (0 : ℝ)..1, 4 * K_M * b0 (t * r)) + (∫ t in (0 : ℝ)..1, 4 * K_M * b1 (t * r)) :=
        intervalIntegral.integral_add
          ((continuousOn_const.mul (hb0_cont r hr0)).intervalIntegrable_of_Icc zero_le_one)
          ((continuousOn_const.mul (hb1_cont r hr0)).intervalIntegrable_of_Icc zero_le_one)
    _ = 4 * K_M * (∫ t in (0 : ℝ)..1, b0 (t * r)) + 4 * K_M * (∫ t in (0 : ℝ)..1, b1 (t * r)) := by
        rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    _ ≤ 4 * K_M * I0 r + 4 * K_M * I1 r := by
        gcongr
        · exact hI0 r hr0
        · exact hI1 r hr0

private lemma neumannH2_norm_le {y₀ : Pt} {k : Fin 4} {δ : ℝ} (hδ : 0 < δ)
    {M : Pt → Mat4} {M' : Pt → Pt →L[ℝ] Mat4} {M'' : Pt → Pt →L[ℝ] Pt →L[ℝ] Mat4}
    {u : Pt → Vec4} {u' : Pt → Pt →L[ℝ] Vec4} {u'' : Pt → Pt →L[ℝ] Pt →L[ℝ] Vec4}
    {K_M : ℝ} (hKM : 0 ≤ K_M)
    (hM_bd : ∀ z ∈ Metric.ball y₀ δ, ‖M z‖ ≤ K_M ∧ ‖M' z‖ ≤ K_M ∧ ‖M'' z‖ ≤ K_M)
    {b0 b1 b2 : ℝ → ℝ}
    (hb0 : ∀ z ∈ Metric.ball y₀ δ, ‖u z‖ ≤ b0 |z k - y₀ k|)
    (hb1 : ∀ z ∈ Metric.ball y₀ δ, ‖u' z‖ ≤ b1 |z k - y₀ k|)
    (hb2 : ∀ z ∈ Metric.ball y₀ δ, ‖u'' z‖ ≤ b2 |z k - y₀ k|)
    {z : Pt} (hz : z ∈ Metric.ball y₀ δ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖neumannH2 y₀ k M M' M'' u u' u'' z t‖ ≤
      4 * K_M * b0 (t * |z k - y₀ k|) + 8 * K_M * b1 (t * |z k - y₀ k|) + 4 * K_M * b2 (t * |z k - y₀ k|) := by
  set r := |z k - y₀ k|
  have hw := axisSeg_mem_ball (k := k) hδ hz ht
  have hL := norm_axisLin_le k ht
  have h30 := hb0 _ hw; rw [axisSeg_coord_dist ht.1] at h30
  have h31 := hb1 _ hw; rw [axisSeg_coord_dist ht.1] at h31
  have h32 := hb2 _ hw; rw [axisSeg_coord_dist ht.1] at h32
  have hM0w := (hM_bd _ hw).1
  have hM1w := (hM_bd _ hw).2.1
  have hM2w := (hM_bd _ hw).2.2
  have hpre_norm : ‖precompCLM (F := Vec4) (axisLin k t)‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun A => ?_
    rw [one_mul]
    exact (norm_precompCLM_apply _ A).trans (by
      calc ‖A‖ * ‖axisLin k t‖ ≤ ‖A‖ * 1 := mul_le_mul_of_nonneg_left hL (norm_nonneg _)
        _ = ‖A‖ := mul_one _)
  have hbilinL_op : ∀ v : Vec4, ‖bilinL.flip v‖ ≤ 4 * ‖v‖ := fun v =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun dM => by
      simpa only [ContinuousLinearMap.flip_apply, mul_right_comm] using norm_bilinL_apply dM v
  have hbilinL_op2 : ∀ dM : Pt →L[ℝ] Mat4, ‖bilinL dM‖ ≤ 4 * ‖dM‖ := fun dM =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => norm_bilinL_apply dM v
  have hbilinR_op : ∀ dv : Pt →L[ℝ] Vec4, ‖bilinR.flip dv‖ ≤ 4 * ‖dv‖ := fun dv =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun M0 => by
      simpa only [ContinuousLinearMap.flip_apply, mul_right_comm] using norm_bilinR_apply M0 dv
  have hbilinR_op2 : ∀ M0 : Mat4, ‖bilinR M0‖ ≤ 4 * ‖M0‖ := fun M0 =>
    ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun dv => norm_bilinR_apply M0 dv
  set w := axisSeg y₀ k t z
  have hb1_nn : 0 ≤ b1 (t * r) := (norm_nonneg (u' w)).trans h31
  have hb2_nn : 0 ≤ b2 (t * r) := (norm_nonneg (u'' w)).trans h32
  have ht1 : ‖(bilinL.flip (u w)).comp (M'' w)‖ ≤ 4 * K_M * b0 (t * r) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
      calc ‖bilinL.flip (u w)‖ * ‖M'' w‖ ≤ (4 * ‖u w‖) * K_M :=
            mul_le_mul (hbilinL_op _) hM2w (norm_nonneg (M'' w)) (by positivity)
        _ ≤ (4 * b0 (t * r)) * K_M := by gcongr
        _ = 4 * K_M * b0 (t * r) := by ring
  have ht2 : ‖(bilinL (M' w)).comp (u' w)‖ ≤ 4 * K_M * b1 (t * r) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
      calc ‖bilinL (M' w)‖ * ‖u' w‖ ≤ (4 * ‖M' w‖) * b1 (t * r) :=
            mul_le_mul (hbilinL_op2 _) h31 (norm_nonneg (u' w)) (by positivity)
        _ ≤ (4 * K_M) * b1 (t * r) := by gcongr
  have ht3 : ‖(bilinR.flip (u' w)).comp (M' w)‖ ≤ 4 * K_M * b1 (t * r) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
      calc ‖bilinR.flip (u' w)‖ * ‖M' w‖ ≤ (4 * ‖u' w‖) * K_M :=
            mul_le_mul (hbilinR_op _) hM1w (norm_nonneg (M' w)) (by positivity)
        _ ≤ (4 * b1 (t * r)) * K_M := by gcongr
        _ = 4 * K_M * b1 (t * r) := by ring
  have ht4 : ‖(bilinR (M w)).comp (u'' w)‖ ≤ 4 * K_M * b2 (t * r) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans <| by
      calc ‖bilinR (M w)‖ * ‖u'' w‖ ≤ (4 * ‖M w‖) * b2 (t * r) :=
            mul_le_mul (hbilinR_op2 _) h32 (norm_nonneg (u'' w)) (by positivity)
        _ ≤ (4 * K_M) * b2 (t * r) := by gcongr
  have hdA_norm : ‖neumannDA1 M M' M'' u u' u'' w‖ ≤
      4 * K_M * b0 (t * r) + 8 * K_M * b1 (t * r) + 4 * K_M * b2 (t * r) := by
    unfold neumannDA1
    set t1 := (bilinL.flip (u w)).comp (M'' w)
    set t2 := (bilinL (M' w)).comp (u' w)
    set t3 := (bilinR.flip (u' w)).comp (M' w)
    set t4 := (bilinR (M w)).comp (u'' w)
    calc ‖(t1 + t2) + (t3 + t4)‖
        ≤ (‖t1‖ + ‖t2‖) + (‖t3‖ + ‖t4‖) :=
            (norm_add_le (t1 + t2) (t3 + t4)).trans (add_le_add (norm_add_le t1 t2) (norm_add_le t3 t4))
      _ ≤ (4 * K_M * b0 (t * r) + 4 * K_M * b1 (t * r)) +
          (4 * K_M * b1 (t * r) + 4 * K_M * b2 (t * r)) :=
            add_le_add (add_le_add ht1 ht2) (add_le_add ht3 ht4)
      _ = 4 * K_M * b0 (t * r) + 8 * K_M * b1 (t * r) + 4 * K_M * b2 (t * r) := by ring
  unfold neumannH2
  calc ‖((precompCLM (axisLin k t)).comp (neumannDA1 M M' M'' u u' u'' w)).comp (axisLin k t)‖
      ≤ ‖(precompCLM (axisLin k t)).comp (neumannDA1 M M' M'' u u' u'' w)‖ * ‖axisLin k t‖ :=
        ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (‖precompCLM (F := Vec4) (axisLin k t)‖ * ‖neumannDA1 M M' M'' u u' u'' w‖) * 1 :=
        mul_le_mul (ContinuousLinearMap.opNorm_comp_le _ _) hL (norm_nonneg _) (by positivity)
    _ ≤ (1 * ‖neumannDA1 M M' M'' u u' u'' w‖) * 1 := by gcongr
    _ = ‖neumannDA1 M M' M'' u u' u'' w‖ := by ring
    _ ≤ 4 * K_M * b0 (t * r) + 8 * K_M * b1 (t * r) + 4 * K_M * b2 (t * r) := hdA_norm

private lemma neumann_step_J2_bound {y₀ : Pt} {k : Fin 4} {δ : ℝ} (hδ : 0 < δ)
    {M : Pt → Mat4} {M' : Pt → Pt →L[ℝ] Mat4} {M'' : Pt → Pt →L[ℝ] Pt →L[ℝ] Mat4}
    {u : Pt → Vec4} {u' : Pt → Pt →L[ℝ] Vec4} {u'' : Pt → Pt →L[ℝ] Pt →L[ℝ] Vec4}
    {K_M : ℝ} (hKM : 0 ≤ K_M)
    (hM_bd : ∀ z ∈ Metric.ball y₀ δ, ‖M z‖ ≤ K_M ∧ ‖M' z‖ ≤ K_M ∧ ‖M'' z‖ ≤ K_M)
    {b0 b1 b2 I0 I1 I2 : ℝ → ℝ}
    (hb0 : ∀ z ∈ Metric.ball y₀ δ, ‖u z‖ ≤ b0 |z k - y₀ k|)
    (hb1 : ∀ z ∈ Metric.ball y₀ δ, ‖u' z‖ ≤ b1 |z k - y₀ k|)
    (hb2 : ∀ z ∈ Metric.ball y₀ δ, ‖u'' z‖ ≤ b2 |z k - y₀ k|)
    (hI0 : ∀ r ≥ 0, (∫ t in (0 : ℝ)..1, b0 (t * r)) ≤ I0 r)
    (hI1 : ∀ r ≥ 0, (∫ t in (0 : ℝ)..1, b1 (t * r)) ≤ I1 r)
    (hI2 : ∀ r ≥ 0, (∫ t in (0 : ℝ)..1, b2 (t * r)) ≤ I2 r)
    (hb_cont : ∀ r ≥ 0, ContinuousOn (fun t => b0 (t * r)) (Icc 0 1) ∧
      ContinuousOn (fun t => b1 (t * r)) (Icc 0 1) ∧
      ContinuousOn (fun t => b2 (t * r)) (Icc 0 1))
    {z : Pt} (hz : z ∈ Metric.ball y₀ δ) :
    ‖neumannJ2 y₀ k M M' M'' u u' u'' z‖ ≤
      4 * K_M * I0 |z k - y₀ k| + 8 * K_M * I1 |z k - y₀ k| + 4 * K_M * I2 |z k - y₀ k| := by
  set r := |z k - y₀ k|
  have hr0 : 0 ≤ r := abs_nonneg _
  have hi0 : IntervalIntegrable (fun t : ℝ => 4 * K_M * b0 (t * r)) volume 0 1 :=
    (continuousOn_const.mul (hb_cont r hr0).1).intervalIntegrable_of_Icc zero_le_one
  have hi1 : IntervalIntegrable (fun t : ℝ => 8 * K_M * b1 (t * r)) volume 0 1 :=
    (continuousOn_const.mul (hb_cont r hr0).2.1).intervalIntegrable_of_Icc zero_le_one
  have hi2 : IntervalIntegrable (fun t : ℝ => 4 * K_M * b2 (t * r)) volume 0 1 :=
    (continuousOn_const.mul (hb_cont r hr0).2.2).intervalIntegrable_of_Icc zero_le_one
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖neumannH2 y₀ k M M' M'' u u' u'' z t‖ ≤ 4 * K_M * b0 (t * r) + 8 * K_M * b1 (t * r) + 4 * K_M * b2 (t * r) :=
    fun t ht => neumannH2_norm_le hδ hKM hM_bd hb0 hb1 hb2 hz ht
  have hle1 : ‖neumannJ2 y₀ k M M' M'' u u' u'' z‖ ≤
      ∫ t in (0 : ℝ)..1, (4 * K_M * b0 (t * r) + 8 * K_M * b1 (t * r) + 4 * K_M * b2 (t * r)) :=
    intervalIntegral.norm_integral_le_of_norm_le zero_le_one
      (Filter.Eventually.of_forall fun t ht => hpt t ⟨ht.1.le, ht.2⟩) ((hi0.add hi1).add hi2)
  calc ‖neumannJ2 y₀ k M M' M'' u u' u'' z‖
      ≤ ∫ t in (0 : ℝ)..1, (4 * K_M * b0 (t * r) + 8 * K_M * b1 (t * r) + 4 * K_M * b2 (t * r)) := hle1
    _ = 4 * K_M * (∫ t in (0 : ℝ)..1, b0 (t * r)) + 8 * K_M * (∫ t in (0 : ℝ)..1, b1 (t * r)) +
          4 * K_M * (∫ t in (0 : ℝ)..1, b2 (t * r)) := by
        rw [intervalIntegral.integral_add (hi0.add hi1) hi2,
          intervalIntegral.integral_add hi0 hi1,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul]
    _ ≤ 4 * K_M * I0 r + 8 * K_M * I1 r + 4 * K_M * I2 r := by
        gcongr
        · exact hI0 r hr0
        · exact hI1 r hr0
        · exact hI2 r hr0

private lemma neumann_step_Tu_bounds {y₀ : Pt} {k : Fin 4} {δ : ℝ} (hδ : 0 < δ)
    {M : Pt → Mat4} {M' : Pt → Pt →L[ℝ] Mat4} {M'' : Pt → Pt →L[ℝ] Pt →L[ℝ] Mat4}
    (hM0 : ContinuousOn M (Metric.ball y₀ δ))
    (hM1 : ContinuousOn M' (Metric.ball y₀ δ))
    (_hM2 : ContinuousOn M'' (Metric.ball y₀ δ))
    {u : Pt → Vec4} {u' : Pt → Pt →L[ℝ] Vec4} {u'' : Pt → Pt →L[ℝ] Pt →L[ℝ] Vec4}
    (hu0 : ContinuousOn u (Metric.ball y₀ δ))
    (hu1 : ContinuousOn u' (Metric.ball y₀ δ))
    (_hu2 : ContinuousOn u'' (Metric.ball y₀ δ))
    {K_M : ℝ} (hKM : 0 ≤ K_M)
    (hM_bd : ∀ z ∈ Metric.ball y₀ δ, ‖M z‖ ≤ K_M ∧ ‖M' z‖ ≤ K_M ∧ ‖M'' z‖ ≤ K_M)
    {b0 b1 b2 : ℝ → ℝ}
    (hb0 : ∀ z ∈ Metric.ball y₀ δ, ‖u z‖ ≤ b0 |z k - y₀ k|)
    (hb1 : ∀ z ∈ Metric.ball y₀ δ, ‖u' z‖ ≤ b1 |z k - y₀ k|)
    (hb2 : ∀ z ∈ Metric.ball y₀ δ, ‖u'' z‖ ≤ b2 |z k - y₀ k|)
    {I0 I1 I2 : ℝ → ℝ}
    (hI0 : ∀ r ≥ 0, (∫ t in (0 : ℝ)..1, b0 (t * r)) ≤ I0 r)
    (hI1 : ∀ r ≥ 0, (∫ t in (0 : ℝ)..1, b1 (t * r)) ≤ I1 r)
    (hI2 : ∀ r ≥ 0, (∫ t in (0 : ℝ)..1, b2 (t * r)) ≤ I2 r)
    (hb_cont : ∀ r ≥ 0, ContinuousOn (fun t => b0 (t * r)) (Icc 0 1) ∧
      ContinuousOn (fun t => b1 (t * r)) (Icc 0 1) ∧
      ContinuousOn (fun t => b2 (t * r)) (Icc 0 1))
    {z : Pt} (hz : z ∈ Metric.ball y₀ δ) :
    ‖neumannTu y₀ k M u z‖ ≤ 4 * K_M * |z k - y₀ k| * I0 |z k - y₀ k| ∧
    ‖neumannTu' y₀ k M M' u u' z‖ ≤ 4 * K_M * I0 |z k - y₀ k| +
      |z k - y₀ k| * (4 * K_M * I0 |z k - y₀ k| + 4 * K_M * I1 |z k - y₀ k|) ∧
    ‖neumannTu'' y₀ k M M' M'' u u' u'' z‖ ≤ 2 * (4 * K_M * I0 |z k - y₀ k| + 4 * K_M * I1 |z k - y₀ k|) +
      |z k - y₀ k| * (4 * K_M * I0 |z k - y₀ k| + 8 * K_M * I1 |z k - y₀ k| +
        4 * K_M * I2 |z k - y₀ k|) := by
  set r := |z k - y₀ k|
  have hr0 : 0 ≤ r := abs_nonneg _
  have hnorm_J0 := neumann_step_J0_bound (k := k) hδ hM0 hu0 hKM (fun w hw => (hM_bd w hw).1)
    hb0 hI0 (fun s hs => (hb_cont s hs).1) hz
  have hnorm_J1 := neumann_step_J1_bound (k := k) hδ hM0 hM1 hu0 hu1 hKM
    (fun w hw => ⟨(hM_bd w hw).1, (hM_bd w hw).2.1⟩) hb0 hb1 hI0 hI1
    (fun s hs => (hb_cont s hs).1) (fun s hs => (hb_cont s hs).2.1) hz
  have hnorm_J2 := neumann_step_J2_bound (k := k) hδ hKM hM_bd
    hb0 hb1 hb2 hI0 hI1 hI2 hb_cont hz
  have hprk_norm : ‖neumannPrk k‖ ≤ 1 := norm_proj_le k
  set J0z : Vec4 := neumannJ0 y₀ k M u z
  set J1z : Pt →L[ℝ] Vec4 := neumannJ1 y₀ k M M' u u' z
  set J2z : Pt →L[ℝ] Pt →L[ℝ] Vec4 := neumannJ2 y₀ k M M' M'' u u' u'' z
  refine ⟨?_, ?_, ?_⟩
  · change ‖(z k - y₀ k) • J0z‖ ≤ _
    rw [norm_smul, Real.norm_eq_abs]
    calc r * ‖J0z‖ ≤ r * (4 * K_M * I0 r) := mul_le_mul_of_nonneg_left hnorm_J0 hr0
      _ = 4 * K_M * r * I0 r := by ring
  · have h1 : ‖((smulBilin Vec4).flip J0z).comp (neumannPrk k)‖ ≤ ‖J0z‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h => ?_
      change ‖(neumannPrk k h) • J0z‖ ≤ ‖J0z‖ * ‖h‖
      rw [norm_smul]
      calc ‖neumannPrk k h‖ * ‖J0z‖ ≤ (1 * ‖h‖) * ‖J0z‖ := by
            gcongr; exact ((neumannPrk k).le_opNorm h).trans (mul_le_mul_of_nonneg_right hprk_norm (norm_nonneg _))
        _ = ‖J0z‖ * ‖h‖ := by ring
    have h2 : ‖(smulBilin Vec4 (z k - y₀ k)).comp J1z‖ ≤ r * ‖J1z‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
      change ‖(z k - y₀ k) • (J1z h)‖ ≤ r * ‖J1z‖ * ‖h‖
      rw [norm_smul, Real.norm_eq_abs]
      calc r * ‖J1z h‖ ≤ r * (‖J1z‖ * ‖h‖) := by gcongr; exact J1z.le_opNorm h
        _ = r * ‖J1z‖ * ‖h‖ := by ring
    calc ‖neumannTu' y₀ k M M' u u' z‖
        ≤ ‖((smulBilin Vec4).flip J0z).comp (neumannPrk k)‖ +
          ‖(smulBilin Vec4 (z k - y₀ k)).comp J1z‖ := norm_add_le _ _
      _ ≤ ‖J0z‖ + r * ‖J1z‖ := add_le_add h1 h2
      _ ≤ 4 * K_M * I0 r + r * (4 * K_M * I0 r + 4 * K_M * I1 r) := by gcongr
  · have h1 : ‖(neumannBsmulL k).comp J1z‖ ≤ ‖J1z‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h' => ?_
      change ‖(neumannPrk k h') • (J1z h)‖ ≤ ‖J1z‖ * ‖h‖ * ‖h'‖
      rw [norm_smul]
      calc ‖neumannPrk k h'‖ * ‖J1z h‖ ≤ (1 * ‖h'‖) * (‖J1z‖ * ‖h‖) := by
            refine mul_le_mul ?_ (J1z.le_opNorm h) (norm_nonneg _) (by positivity)
            exact ((neumannPrk k).le_opNorm h').trans (mul_le_mul_of_nonneg_right hprk_norm (norm_nonneg _))
        _ = ‖J1z‖ * ‖h‖ * ‖h'‖ := by ring
    have h2 : ‖(neumannBsmulR.flip J1z).comp (neumannPrk k)‖ ≤ ‖J1z‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun h => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h' => ?_
      change ‖(neumannPrk k h) • (J1z h')‖ ≤ ‖J1z‖ * ‖h‖ * ‖h'‖
      rw [norm_smul]
      calc ‖neumannPrk k h‖ * ‖J1z h'‖ ≤ (1 * ‖h‖) * (‖J1z‖ * ‖h'‖) := by
            refine mul_le_mul ?_ (J1z.le_opNorm h') (norm_nonneg _) (by positivity)
            exact ((neumannPrk k).le_opNorm h).trans (mul_le_mul_of_nonneg_right hprk_norm (norm_nonneg _))
        _ = ‖J1z‖ * ‖h‖ * ‖h'‖ := by ring
    have h3 : ‖(neumannBsmulR (z k - y₀ k)).comp J2z‖ ≤ r * ‖J2z‖ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h' => ?_
      change ‖(z k - y₀ k) • (J2z h h')‖ ≤ r * ‖J2z‖ * ‖h‖ * ‖h'‖
      rw [norm_smul, Real.norm_eq_abs]
      have hJ2h : ‖J2z h‖ ≤ ‖J2z‖ * ‖h‖ := J2z.le_opNorm h
      have hJ2hh : ‖J2z h h'‖ ≤ ‖J2z h‖ * ‖h'‖ := (J2z h).le_opNorm h'
      calc r * ‖J2z h h'‖ ≤ r * (‖J2z h‖ * ‖h'‖) := mul_le_mul_of_nonneg_left hJ2hh hr0
        _ ≤ r * ((‖J2z‖ * ‖h‖) * ‖h'‖) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hJ2h (norm_nonneg h')) hr0
        _ = r * ‖J2z‖ * ‖h‖ * ‖h'‖ := by ring
    calc ‖neumannTu'' y₀ k M M' M'' u u' u'' z‖
        ≤ ‖(neumannBsmulL k).comp J1z‖ +
          (‖(neumannBsmulR.flip J1z).comp (neumannPrk k)‖ + ‖(neumannBsmulR (z k - y₀ k)).comp J2z‖) := by
            unfold neumannTu''
            refine (norm_add_le ((neumannBsmulL k).comp J1z)
              ((neumannBsmulR.flip J1z).comp (neumannPrk k) + (neumannBsmulR (z k - y₀ k)).comp J2z)).trans ?_
            exact add_le_add le_rfl (norm_add_le ((neumannBsmulR.flip J1z).comp (neumannPrk k))
              ((neumannBsmulR (z k - y₀ k)).comp J2z))
      _ ≤ ‖J1z‖ + (‖J1z‖ + r * ‖J2z‖) := add_le_add h1 (add_le_add h2 h3)
      _ = 2 * ‖J1z‖ + r * ‖J2z‖ := by ring
      _ ≤ 2 * (4 * K_M * I0 r + 4 * K_M * I1 r) +
          r * (4 * K_M * I0 r + 8 * K_M * I1 r + 4 * K_M * I2 r) := by gcongr

private noncomputable def neumannSeq (y₀ : Pt) (k : Fin 4)
    (M : Pt → Mat4) (M' : Pt → Pt →L[ℝ] Mat4) (M'' : Pt → Pt →L[ℝ] Pt →L[ℝ] Mat4)
    (v₀ : Pt → Vec4) (v₀' : Pt → Pt →L[ℝ] Vec4) (v₀'' : Pt → Pt →L[ℝ] Pt →L[ℝ] Vec4) :
    ℕ → (Pt → Vec4) × (Pt → Pt →L[ℝ] Vec4) × (Pt → Pt →L[ℝ] Pt →L[ℝ] Vec4)
  | 0 => (v₀, v₀', v₀'')
  | n + 1 =>
    let p := neumannSeq y₀ k M M' M'' v₀ v₀' v₀'' n
    (neumannTu y₀ k M p.1, neumannTu' y₀ k M M' p.1 p.2.1, neumannTu'' y₀ k M M' M'' p.1 p.2.1 p.2.2)

private lemma integral_pow_01 (m : ℕ) :
    ∫ t in (0 : ℝ)..1, t ^ m = 1 / ((m : ℝ) + 1) := by
  rw [integral_pow]
  norm_num

private lemma integral_expTerm_01 (A C r : ℝ) (m : ℕ) :
    ∫ t in (0 : ℝ)..1, A * ((C * (t * r)) ^ m / (m.factorial : ℝ))
      = A * ((C * r) ^ m / ((m + 1).factorial : ℝ)) := by
  have heq : (fun t : ℝ => A * ((C * (t * r)) ^ m / (m.factorial : ℝ))) =
      fun t => (A * ((C * r) ^ m / (m.factorial : ℝ))) * t ^ m := by
    funext t
    rw [show C * (t * r) = (C * r) * t by ring, mul_pow]
    ring
  rw [heq, intervalIntegral.integral_const_mul, integral_pow_01]
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hfp : (m.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos m).ne'
  have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
  field_simp

set_option maxHeartbeats 4000000 in
/-- Main smooth linear 1D ODE solver along coordinate axis `k`. -/
private lemma exists_smooth_linear_ode_axis {y₀ : Pt} {k : Fin 4} {δ δ_big : ℝ}
    (hδ : 0 < δ) (hδlt : δ < δ_big)
    {M : Pt → Mat4} (hM : ∀ μ ρ, ContDiffOn ℝ 2 (fun z => M z μ ρ) (Metric.ball y₀ δ_big))
    {v₀ : Pt → Vec4} (hv₀ : ∀ μ, ContDiffOn ℝ 2 (fun z => v₀ z μ) (Metric.ball y₀ δ_big))
    (hv₀_indep : ∀ z s, v₀ (Function.update z k s) = v₀ z) :
    ∃ v : Pt → Vec4,
      (∀ μ, ContDiffOn ℝ 2 (fun z => v z μ) (Metric.ball y₀ δ)) ∧
      (∀ z ∈ Metric.ball y₀ δ, z k = y₀ k → v z = v₀ z) ∧
      (∀ z ∈ Metric.ball y₀ δ, ∀ μ, pd (fun w => v w μ) k z = ∑ ρ, M z μ ρ * v z ρ) := by
  set Q := Metric.ball y₀ δ
  set Q_big := Metric.ball y₀ δ_big
  have hQ_open : IsOpen Q := Metric.isOpen_ball
  have hQ_pre : IsPreconnected Q := (convex_ball y₀ δ).isPreconnected
  have hy₀_mem : y₀ ∈ Q := Metric.mem_ball_self hδ
  have hQ_sub : Q ⊆ Q_big := Metric.ball_subset_ball hδlt.le
  have hQbar_sub : Metric.closedBall y₀ δ ⊆ Q_big := Metric.closedBall_subset_ball hδlt
  have hQbig_open : IsOpen Q_big := Metric.isOpen_ball
  have hM_cd : ContDiffOn ℝ 2 M Q_big :=
    contDiffOn_pi.mpr fun μ => contDiffOn_pi.mpr fun ρ => hM μ ρ
  have hv₀_cd : ContDiffOn ℝ 2 v₀ Q_big := contDiffOn_pi.mpr hv₀
  have hM0 : ContinuousOn M Q_big := hM_cd.continuousOn
  have hM_cd1 : ContDiffOn ℝ 1 (fderiv ℝ M) Q_big :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen hQbig_open (n := 1)).mp hM_cd).2.2
  have hM1 : ContinuousOn (fderiv ℝ M) Q_big := hM_cd1.continuousOn
  have hM2 : ContinuousOn (fderiv ℝ (fderiv ℝ M)) Q_big :=
    (((contDiffOn_succ_iff_fderiv_of_isOpen hQbig_open (n := 0)).mp hM_cd1).2.2).continuousOn
  have hMd1 : ∀ z ∈ Q, HasFDerivAt M (fderiv ℝ M z) z := fun z hz =>
    (hM_cd.differentiableOn (by norm_num) z (hQ_sub hz)).differentiableAt (hQbig_open.mem_nhds (hQ_sub hz)) |>.hasFDerivAt
  have hMd2 : ∀ z ∈ Q, HasFDerivAt (fderiv ℝ M) (fderiv ℝ (fderiv ℝ M) z) z := fun z hz =>
    (hM_cd1.differentiableOn (by norm_num) z (hQ_sub hz)).differentiableAt (hQbig_open.mem_nhds (hQ_sub hz)) |>.hasFDerivAt
  have hv0_0 : ContinuousOn v₀ Q_big := hv₀_cd.continuousOn
  have hv0_cd1 : ContDiffOn ℝ 1 (fderiv ℝ v₀) Q_big :=
    ((contDiffOn_succ_iff_fderiv_of_isOpen hQbig_open (n := 1)).mp hv₀_cd).2.2
  have hv0_1 : ContinuousOn (fderiv ℝ v₀) Q_big := hv0_cd1.continuousOn
  have hv0_2 : ContinuousOn (fderiv ℝ (fderiv ℝ v₀)) Q_big :=
    (((contDiffOn_succ_iff_fderiv_of_isOpen hQbig_open (n := 0)).mp hv0_cd1).2.2).continuousOn
  have hv0_d1 : ∀ z ∈ Q, HasFDerivAt v₀ (fderiv ℝ v₀ z) z := fun z hz =>
    (hv₀_cd.differentiableOn (by norm_num) z (hQ_sub hz)).differentiableAt (hQbig_open.mem_nhds (hQ_sub hz)) |>.hasFDerivAt
  have hv0_d2 : ∀ z ∈ Q, HasFDerivAt (fderiv ℝ v₀) (fderiv ℝ (fderiv ℝ v₀) z) z := fun z hz =>
    (hv0_cd1.differentiableOn (by norm_num) z (hQ_sub hz)).differentiableAt (hQbig_open.mem_nhds (hQ_sub hz)) |>.hasFDerivAt
  -- Uniform bounds K_M ≥ 1 and B₀ ≥ 1 on compact closedBall y₀ δ
  have hcomp : IsCompact (Metric.closedBall y₀ δ) := isCompact_closedBall y₀ δ
  obtain ⟨K0, hK0⟩ := hcomp.exists_bound_of_continuousOn (hM0.mono hQbar_sub)
  obtain ⟨K1, hK1⟩ := hcomp.exists_bound_of_continuousOn (hM1.mono hQbar_sub)
  obtain ⟨K2, hK2⟩ := @IsCompact.exists_bound_of_continuousOn Pt (Pt →L[ℝ] Pt →L[ℝ] Mat4) _ _ _ hcomp _ (hM2.mono hQbar_sub)
  obtain ⟨B0a, hB0a⟩ := hcomp.exists_bound_of_continuousOn (hv0_0.mono hQbar_sub)
  obtain ⟨B0b, hB0b⟩ := hcomp.exists_bound_of_continuousOn (hv0_1.mono hQbar_sub)
  obtain ⟨B0c, hB0c⟩ := @IsCompact.exists_bound_of_continuousOn Pt (Pt →L[ℝ] Pt →L[ℝ] Vec4) _ _ _ hcomp _ (hv0_2.mono hQbar_sub)
  set K_M : ℝ := max 1 (max K0 (max K1 K2))
  set B₀ : ℝ := max 1 (max B0a (max B0b B0c))
  have hKM_pos : 0 < K_M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hB0_pos : 0 < B₀ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hM_bd : ∀ z ∈ Q, ‖M z‖ ≤ K_M ∧ ‖fderiv ℝ M z‖ ≤ K_M ∧ ‖fderiv ℝ (fderiv ℝ M) z‖ ≤ K_M := by
    intro z hz
    have hzc : z ∈ Metric.closedBall y₀ δ := Metric.ball_subset_closedBall hz
    refine ⟨(hK0 z hzc).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hK1 z hzc).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)),
      (hK2 z hzc).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))⟩
  have hv0_bd : ∀ z ∈ Q, ‖v₀ z‖ ≤ B₀ ∧ ‖fderiv ℝ v₀ z‖ ≤ B₀ ∧ ‖fderiv ℝ (fderiv ℝ v₀) z‖ ≤ B₀ := by
    intro z hz
    have hzc : z ∈ Metric.closedBall y₀ δ := Metric.ball_subset_closedBall hz
    refine ⟨(hB0a z hzc).trans ((le_max_left _ _).trans (le_max_right _ _)),
      (hB0b z hzc).trans (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _)),
      (hB0c z hzc).trans (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))⟩
  set C : ℝ := 4 * K_M
  have hC_pos : 0 < C := by positivity
  set A₁ : ℝ := max B₀ (2 * C * (1 + δ) * B₀ + 2 * C * B₀ * δ)
  have hA1_pos : 0 < A₁ := lt_of_lt_of_le hB0_pos (le_max_left _ _)
  have hA1_ge_B0 : B₀ ≤ A₁ := le_max_left _ _
  have hA1_cond : C * (1 + δ) * B₀ + (1 / 2 : ℝ) * A₁ ≤ A₁ := by
    have : 2 * C * (1 + δ) * B₀ ≤ A₁ := by
      calc 2 * C * (1 + δ) * B₀ ≤ 2 * C * (1 + δ) * B₀ + 2 * C * B₀ * δ := by
            linarith [mul_pos (mul_pos hC_pos hB0_pos) hδ]
        _ ≤ A₁ := le_max_right _ _
    linarith
  set B₁₂ : ℝ := 2 * (C * B₀ + C * A₁) + δ * (C * B₀ + 2 * C * A₁ + C * B₀)
  have hB12_pos : 0 < B₁₂ := by positivity
  set A₂ : ℝ := max B₀
    (max (2 * (C * (B₀ * (C * δ)) + C * A₁) + δ * (C * (B₀ * (C * δ)) + 2 * C * A₁ + C * B₁₂))
      (2 * ((2 + δ) * C * (B₀ * (C * δ)) + (2 + 2 * δ) * C * A₁)))
  have hA2_pos : 0 < A₂ := lt_of_lt_of_le hB0_pos (le_max_left _ _)
  -- Explicit Neumann sequence (no Classical.choose overhead!)
  let seq := neumannSeq y₀ k M (fderiv ℝ M) (fderiv ℝ (fderiv ℝ M)) v₀ (fderiv ℝ v₀) (fderiv ℝ (fderiv ℝ v₀))
  let u : ℕ → Pt → Vec4 := fun n => (seq n).1
  let u' : ℕ → Pt → Pt →L[ℝ] Vec4 := fun n => (seq n).2.1
  let u'' : ℕ → Pt → Pt →L[ℝ] Pt →L[ℝ] Vec4 := fun n => (seq n).2.2
  have hreg : ∀ n : ℕ,
      ContinuousOn (u n) Q ∧ ContinuousOn (u' n) Q ∧ ContinuousOn (u'' n) Q ∧
      (∀ z ∈ Q, HasFDerivAt (u n) (u' n z) z) ∧ (∀ z ∈ Q, HasFDerivAt (u' n) (u'' n z) z) := by
    intro n
    induction n with
    | zero => exact ⟨hv0_0.mono hQ_sub, hv0_1.mono hQ_sub, hv0_2.mono hQ_sub, hv0_d1, hv0_d2⟩
    | succ m ih =>
      obtain ⟨h0, h1, h2, hd1, hd2, _, _⟩ :=
        neumann_step_Tu_diff (k := k) hδ (hM0.mono hQ_sub) (hM1.mono hQ_sub) (hM2.mono hQ_sub)
          hMd1 hMd2 ih.1 ih.2.1 ih.2.2.1 ih.2.2.2.1 ih.2.2.2.2
      exact ⟨h0, h1, h2, hd1, hd2⟩
  have hu_diff : ∀ n z, z ∈ Q → HasFDerivAt (u n) (u' n z) z := fun n => (hreg n).2.2.2.1
  have hu'_diff : ∀ n z, z ∈ Q → HasFDerivAt (u' n) (u'' n z) z := fun n => (hreg n).2.2.2.2
  have hu''_cont : ∀ n, ContinuousOn (u'' n) Q := fun n => (hreg n).2.2.1
  have hu_step_prop : ∀ n,
      (∀ z ∈ Q, u (n + 1) z = (z k - y₀ k) • ∫ t in (0 : ℝ)..1,
        mulMVBilin (M (axisSeg y₀ k t z)) (u n (axisSeg y₀ k t z))) ∧
      (∀ z ∈ Q, u' (n + 1) z (Pi.single k 1) = mulMVBilin (M z) (u n z)) := by
    intro n
    have hr := hreg n
    obtain ⟨_, _, _, _, _, _, hTu'_k⟩ :=
      neumann_step_Tu_diff (k := k) hδ (hM0.mono hQ_sub) (hM1.mono hQ_sub) (hM2.mono hQ_sub)
        hMd1 hMd2 hr.1 hr.2.1 hr.2.2.1 hr.2.2.2.1 hr.2.2.2.2
    exact ⟨fun z _ => rfl, hTu'_k⟩
  have hstep_bd : ∀ n (b0 b1 b2 : ℝ → ℝ),
      (∀ z ∈ Q, ‖u n z‖ ≤ b0 |z k - y₀ k|) →
      (∀ z ∈ Q, ‖u' n z‖ ≤ b1 |z k - y₀ k|) →
      (∀ z ∈ Q, ‖u'' n z‖ ≤ b2 |z k - y₀ k|) →
      ∀ (I0 I1 I2 : ℝ → ℝ),
        (∀ r ≥ 0, (∫ t in (0 : ℝ)..1, b0 (t * r)) ≤ I0 r) →
        (∀ r ≥ 0, (∫ t in (0 : ℝ)..1, b1 (t * r)) ≤ I1 r) →
        (∀ r ≥ 0, (∫ t in (0 : ℝ)..1, b2 (t * r)) ≤ I2 r) →
        (∀ r ≥ 0, ContinuousOn (fun t => b0 (t * r)) (Icc 0 1) ∧
          ContinuousOn (fun t => b1 (t * r)) (Icc 0 1) ∧
          ContinuousOn (fun t => b2 (t * r)) (Icc 0 1)) →
        ∀ z ∈ Q,
          ‖u (n + 1) z‖ ≤ C * |z k - y₀ k| * I0 |z k - y₀ k| ∧
          ‖u' (n + 1) z‖ ≤ C * I0 |z k - y₀ k| +
            |z k - y₀ k| * (C * I0 |z k - y₀ k| + C * I1 |z k - y₀ k|) ∧
          ‖u'' (n + 1) z‖ ≤ 2 * (C * I0 |z k - y₀ k| + C * I1 |z k - y₀ k|) +
            |z k - y₀ k| * (C * I0 |z k - y₀ k| + 2 * C * I1 |z k - y₀ k| + C * I2 |z k - y₀ k|) := by
    intro n b0 b1 b2 hb0 hb1 hb2 I0 I1 I2 hI0 hI1 hI2 hb_cont z hz
    have hr := hreg n
    have hbd := neumann_step_Tu_bounds (k := k) hδ (hM0.mono hQ_sub) (hM1.mono hQ_sub) (hM2.mono hQ_sub)
      hr.1 hr.2.1 hr.2.2.1 hKM_pos.le hM_bd hb0 hb1 hb2 hI0 hI1 hI2 hb_cont hz
    refine ⟨hbd.1, hbd.2.1, ?_⟩
    change ‖neumannTu'' y₀ k M (fderiv ℝ M) (fderiv ℝ (fderiv ℝ M)) (u n) (u' n) (u'' n) z‖ ≤ _
    simpa only [C, show 2 * (4 * K_M) = 8 * K_M by ring] using hbd.2.2
  -- Inductive norm bounds
  have hbound : ∀ n : ℕ, ∀ z ∈ Q,
      ‖u n z‖ ≤ B₀ * ((C * |z k - y₀ k|) ^ n / (n.factorial : ℝ)) ∧
      (n = 0 → ‖u' n z‖ ≤ B₀) ∧
      (1 ≤ n → ‖u' n z‖ ≤ A₁ * ((2 * C * |z k - y₀ k|) ^ (n - 1) / ((n - 1).factorial : ℝ))) ∧
      (n = 0 → ‖u'' n z‖ ≤ B₀) ∧
      (n = 1 → ‖u'' n z‖ ≤ B₁₂) ∧
      (2 ≤ n → ‖u'' n z‖ ≤ A₂ * ((4 * C * |z k - y₀ k|) ^ (n - 2) / ((n - 2).factorial : ℝ))) := by
    intro n
    induction n with
    | zero =>
      intro z hz
      have h0 := hv0_bd z hz
      refine ⟨by simpa [u, seq, neumannSeq] using h0.1, fun _ => h0.2.1, fun h => by omega,
        fun _ => h0.2.2, fun h => by omega, fun h => by omega⟩
    | succ m ih =>
      have hnxt := hstep_bd m
      rcases m with _ | m'
      · -- m = 0 → n = 1
        have hbd := hnxt
          (fun _ => B₀) (fun _ => B₀) (fun _ => B₀)
          (fun z hz => by simpa using (ih z hz).1)
          (fun z hz => (ih z hz).2.1 rfl)
          (fun z hz => (ih z hz).2.2.2.1 rfl)
          (fun _ => B₀) (fun _ => B₀) (fun _ => B₀)
          (fun _ _ => by simp) (fun _ _ => by simp) (fun _ _ => by simp)
          (fun _ _ => ⟨continuousOn_const, continuousOn_const, continuousOn_const⟩)
        intro z hz
        have hz_lt : |z k - y₀ k| < δ := (mem_ball_iff_abs hδ).mp hz k
        have hstep := hbd z hz
        refine ⟨?_, fun h => by omega, fun _ => ?_, fun h => by omega, fun _ => ?_, fun h => by omega⟩
        · simpa only [zero_add, pow_one, Nat.factorial_one, Nat.cast_one, div_one] using
            (hstep.1.trans (by rw [show C * |z k - y₀ k| * B₀ = B₀ * (C * |z k - y₀ k|) by ring]))
        · simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
          calc ‖u' 1 z‖ ≤ C * B₀ + |z k - y₀ k| * (C * B₀ + C * B₀) := hstep.2.1
            _ ≤ C * B₀ + δ * (C * B₀ + C * B₀) := by gcongr
            _ ≤ 2 * C * (1 + δ) * B₀ + 2 * C * B₀ * δ := by nlinarith [mul_pos hC_pos hB0_pos, hδ]
            _ ≤ A₁ := le_max_right _ _
        · calc ‖u'' 1 z‖ ≤ 2 * (C * B₀ + C * B₀) + |z k - y₀ k| * (C * B₀ + 2 * C * B₀ + C * B₀) := hstep.2.2
            _ ≤ 2 * (C * B₀ + C * A₁) + δ * (C * B₀ + 2 * C * A₁ + C * B₀) := by gcongr
      · rcases m' with _ | m''
        · -- m = 1 → n = 2
          have hbd := hnxt
            (fun r => B₀ * ((C * r) ^ 1 / ((1 : ℕ).factorial : ℝ)))
            (fun _ => A₁)
            (fun _ => B₁₂)
            (fun z hz => (ih z hz).1)
            (fun z hz => by simpa using (ih z hz).2.2.1 (by omega))
            (fun z hz => (ih z hz).2.2.2.2.1 rfl)
            (fun r => B₀ * ((C * r) ^ 1 / ((2 : ℕ).factorial : ℝ)))
            (fun _ => A₁)
            (fun _ => B₁₂)
            (fun r _ => (integral_expTerm_01 B₀ C r 1).le)
            (fun _ _ => by simp)
            (fun _ _ => by simp)
            (fun r _ => ⟨by fun_prop, continuousOn_const, continuousOn_const⟩)
          intro z hz
          set r := |z k - y₀ k|
          have hr_lt : r < δ := (mem_ball_iff_abs hδ).mp hz k
          have hr0 : 0 ≤ r := abs_nonneg _
          have hstep := hbd z hz
          refine ⟨?_, fun h => by omega, fun _ => ?_, fun h => by omega, fun h => by omega, fun _ => ?_⟩
          · calc ‖u 2 z‖ ≤ C * r * (B₀ * ((C * r) ^ 1 / ((2 : ℕ).factorial : ℝ))) := hstep.1
              _ = B₀ * ((C * r) ^ 2 / ((2 : ℕ).factorial : ℝ)) := by ring
          · simp only [show 2 - 1 = 1 by rfl, pow_one, Nat.factorial_one, Nat.cast_one, div_one]
            have hI0_le : B₀ * ((C * r) ^ 1 / ((2 : ℕ).factorial : ℝ)) ≤ B₀ * (C * r) := by
              simp only [pow_one, Nat.factorial_two, Nat.cast_ofNat]
              have hhalf : C * r / 2 ≤ C * r := by linarith [mul_nonneg hC_pos.le hr0]
              exact mul_le_mul_of_nonneg_left hhalf hB0_pos.le
            have hI0_le_d : B₀ * ((C * r) ^ 1 / ((2 : ℕ).factorial : ℝ)) ≤ B₀ * (C * δ) :=
              hI0_le.trans (by gcongr)
            calc ‖u' 2 z‖ ≤ C * (B₀ * ((C * r) ^ 1 / ((2 : ℕ).factorial : ℝ))) +
                  r * (C * (B₀ * ((C * r) ^ 1 / ((2 : ℕ).factorial : ℝ))) + C * A₁) := hstep.2.1
              _ ≤ C * (B₀ * (C * r)) + r * (C * (B₀ * (C * δ)) + C * A₁) := by gcongr
              _ = (C * (1 + δ) * B₀ + A₁) * (C * r) := by ring
              _ ≤ (2 * A₁) * (C * r) := by
                  have hhalf : C * (1 + δ) * B₀ + A₁ ≤ 2 * A₁ := by linarith [hA1_cond]
                  gcongr
              _ = A₁ * (2 * C * r) := by ring
          · simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
            have hI0_le : B₀ * ((C * r) ^ 1 / ((2 : ℕ).factorial : ℝ)) ≤ B₀ * (C * δ) := by
              simp only [pow_one, Nat.factorial_two, Nat.cast_ofNat]
              have hle : C * r ≤ C * δ := by gcongr
              have hhalf : C * r / 2 ≤ C * δ := by linarith [mul_nonneg hC_pos.le hr0]
              exact mul_le_mul_of_nonneg_left hhalf hB0_pos.le
            calc ‖u'' 2 z‖ ≤ 2 * (C * (B₀ * ((C * r) ^ 1 / ((2 : ℕ).factorial : ℝ))) + C * A₁) +
                  r * (C * (B₀ * ((C * r) ^ 1 / ((2 : ℕ).factorial : ℝ))) + 2 * C * A₁ + C * B₁₂) := hstep.2.2
              _ ≤ 2 * (C * (B₀ * (C * δ)) + C * A₁) +
                  δ * (C * (B₀ * (C * δ)) + 2 * C * A₁ + C * B₁₂) := by gcongr
              _ ≤ A₂ := (le_max_left _ _).trans (le_max_right _ _)
        · -- m = m'' + 2 ≥ 2 → n = m'' + 3 ≥ 3
          set k0 := m'' + 2
          have hbd := hnxt
            (fun r => B₀ * ((C * r) ^ k0 / (k0.factorial : ℝ)))
            (fun r => A₁ * ((2 * C * r) ^ (k0 - 1) / ((k0 - 1).factorial : ℝ)))
            (fun r => A₂ * ((4 * C * r) ^ (k0 - 2) / ((k0 - 2).factorial : ℝ)))
            (fun z hz => (ih z hz).1)
            (fun z hz => (ih z hz).2.2.1 (by omega))
            (fun z hz => (ih z hz).2.2.2.2.2 (by omega))
            (fun r => B₀ * ((C * r) ^ k0 / ((k0 + 1).factorial : ℝ)))
            (fun r => A₁ * ((2 * C * r) ^ (k0 - 1) / (k0.factorial : ℝ)))
            (fun r => A₂ * ((4 * C * r) ^ (k0 - 2) / ((k0 - 1).factorial : ℝ)))
            (fun r _ => (integral_expTerm_01 B₀ C r k0).le)
            (fun r _ => by
              have := (integral_expTerm_01 A₁ (2 * C) r (k0 - 1)).le
              rwa [show k0 - 1 + 1 = k0 by omega] at this)
            (fun r _ => by
              have := (integral_expTerm_01 A₂ (4 * C) r (k0 - 2)).le
              rwa [show k0 - 2 + 1 = k0 - 1 by omega] at this)
            (fun r _ => ⟨by fun_prop, by fun_prop, by fun_prop⟩)
          intro z hz
          set r := |z k - y₀ k|
          have hr_lt : r < δ := (mem_ball_iff_abs hδ).mp hz k
          have hr0 : 0 ≤ r := abs_nonneg _
          have hstep := hbd z hz
          have hk0_eq1 : k0 + 1 - 1 = k0 := by omega
          have hk0_eq2 : k0 + 1 - 2 = k0 - 1 := by omega
          have hCr_le_2 : (C * r) ^ k0 ≤ (2 * C * r) ^ k0 := by
            gcongr; linarith [mul_nonneg hC_pos.le hr0]
          have h2Cr_le_4 : (2 * C * r) ^ (k0 - 1) ≤ (4 * C * r) ^ (k0 - 1) := by
            gcongr; linarith [mul_nonneg hC_pos.le hr0]
          have hCr_le_4 : (C * r) ^ (k0 - 1) ≤ (4 * C * r) ^ (k0 - 1) := by
            gcongr; linarith [mul_nonneg hC_pos.le hr0]
          have hfac_le1 : (k0.factorial : ℝ) ≤ ((k0 + 1).factorial : ℝ) := by
            exact_mod_cast Nat.factorial_le (Nat.le_succ k0)
          have hfac_le2 : ((k0 - 1).factorial : ℝ) ≤ (k0.factorial : ℝ) := by
            exact_mod_cast Nat.factorial_le (Nat.sub_le k0 1)
          have hfac_le3 : ((k0 - 1).factorial : ℝ) ≤ ((k0 + 1).factorial : ℝ) :=
            hfac_le2.trans hfac_le1
          refine ⟨?_, fun h => by omega, fun _ => ?_, fun h => by omega, fun h => by omega, fun _ => ?_⟩
          · calc ‖u (k0 + 1) z‖ ≤ C * r * (B₀ * ((C * r) ^ k0 / ((k0 + 1).factorial : ℝ))) := hstep.1
              _ = B₀ * ((C * r) ^ (k0 + 1) / ((k0 + 1).factorial : ℝ)) := by
                  rw [pow_succ]; ring
          · rw [hk0_eq1]
            have hI0_to_k0 : B₀ * ((C * r) ^ k0 / ((k0 + 1).factorial : ℝ)) ≤
                B₀ * ((2 * C * r) ^ k0 / (k0.factorial : ℝ)) := by
              have hfp : (0 : ℝ) < (k0.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos k0
              have : (C * r) ^ k0 / ((k0 + 1).factorial : ℝ) ≤ (2 * C * r) ^ k0 / (k0.factorial : ℝ) :=
                div_le_div₀ (by positivity) hCr_le_2 hfp hfac_le1
              gcongr
            have hI1_to_k0 : r * (C * (A₁ * ((2 * C * r) ^ (k0 - 1) / (k0.factorial : ℝ)))) =
                (1 / 2 : ℝ) * A₁ * ((2 * C * r) ^ k0 / (k0.factorial : ℝ)) := by
              have hp : (2 * C * r) ^ k0 = (2 * C * r) ^ (k0 - 1) * (2 * C * r) := by
                rw [← pow_succ, show k0 - 1 + 1 = k0 by omega]
              rw [hp]; ring
            calc ‖u' (k0 + 1) z‖
                ≤ C * (B₀ * ((C * r) ^ k0 / ((k0 + 1).factorial : ℝ))) +
                  r * (C * (B₀ * ((C * r) ^ k0 / ((k0 + 1).factorial : ℝ))) +
                    C * (A₁ * ((2 * C * r) ^ (k0 - 1) / (k0.factorial : ℝ)))) := hstep.2.1
              _ = (1 + r) * C * (B₀ * ((C * r) ^ k0 / ((k0 + 1).factorial : ℝ))) +
                  r * (C * (A₁ * ((2 * C * r) ^ (k0 - 1) / (k0.factorial : ℝ)))) := by ring
              _ ≤ (1 + δ) * C * (B₀ * ((2 * C * r) ^ k0 / (k0.factorial : ℝ))) +
                  (1 / 2 : ℝ) * A₁ * ((2 * C * r) ^ k0 / (k0.factorial : ℝ)) := by
                  rw [hI1_to_k0]
                  have : 1 + r ≤ 1 + δ := by linarith
                  have hpos : 0 ≤ C * (B₀ * ((C * r) ^ k0 / ((k0 + 1).factorial : ℝ))) := by positivity
                  nlinarith [mul_le_mul_of_nonneg_left hI0_to_k0 (show 0 ≤ (1 + δ) * C by positivity),
                    mul_le_mul_of_nonneg_right this hpos]
              _ = (C * (1 + δ) * B₀ + (1 / 2 : ℝ) * A₁) * ((2 * C * r) ^ k0 / (k0.factorial : ℝ)) := by ring
              _ ≤ A₁ * ((2 * C * r) ^ k0 / (k0.factorial : ℝ)) := by gcongr
          · rw [hk0_eq2]
            have hI0_to_km1 : B₀ * ((C * r) ^ k0 / ((k0 + 1).factorial : ℝ)) ≤
                B₀ * (C * δ) * ((4 * C * r) ^ (k0 - 1) / ((k0 - 1).factorial : ℝ)) := by
              have hp : (C * r) ^ k0 = (C * r) ^ (k0 - 1) * (C * r) := by
                rw [← pow_succ, show k0 - 1 + 1 = k0 by omega]
              rw [hp]
              have hfp : (0 : ℝ) < ((k0 - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k0 - 1)
              have hdiv : (C * r) ^ (k0 - 1) / ((k0 + 1).factorial : ℝ) ≤
                  (4 * C * r) ^ (k0 - 1) / ((k0 - 1).factorial : ℝ) :=
                div_le_div₀ (by positivity) hCr_le_4 hfp hfac_le3
              have hmul : C * r ≤ C * δ := by gcongr
              calc B₀ * ((C * r) ^ (k0 - 1) * (C * r) / ((k0 + 1).factorial : ℝ))
                  = B₀ * (C * r) * ((C * r) ^ (k0 - 1) / ((k0 + 1).factorial : ℝ)) := by ring
                _ ≤ B₀ * (C * δ) * ((4 * C * r) ^ (k0 - 1) / ((k0 - 1).factorial : ℝ)) := by gcongr
            have hI1_to_km1 : A₁ * ((2 * C * r) ^ (k0 - 1) / (k0.factorial : ℝ)) ≤
                A₁ * ((4 * C * r) ^ (k0 - 1) / ((k0 - 1).factorial : ℝ)) := by
              have hfp : (0 : ℝ) < ((k0 - 1).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (k0 - 1)
              have hdiv : (2 * C * r) ^ (k0 - 1) / (k0.factorial : ℝ) ≤
                  (4 * C * r) ^ (k0 - 1) / ((k0 - 1).factorial : ℝ) :=
                div_le_div₀ (by positivity) h2Cr_le_4 hfp hfac_le2
              gcongr
            have hI2_to_km1 : r * (C * (A₂ * ((4 * C * r) ^ (k0 - 2) / ((k0 - 1).factorial : ℝ)))) =
                (1 / 4 : ℝ) * A₂ * ((4 * C * r) ^ (k0 - 1) / ((k0 - 1).factorial : ℝ)) := by
              have hp : (4 * C * r) ^ (k0 - 1) = (4 * C * r) ^ (k0 - 2) * (4 * C * r) := by
                rw [← pow_succ, show k0 - 2 + 1 = k0 - 1 by omega]
              rw [hp]; ring
            have hA2_cond : (2 + δ) * C * (B₀ * (C * δ)) + (2 + 2 * δ) * C * A₁ + (1 / 4 : ℝ) * A₂ ≤ A₂ := by
              have h2 : 2 * ((2 + δ) * C * (B₀ * (C * δ)) + (2 + 2 * δ) * C * A₁) ≤ A₂ :=
                (le_max_right _ _).trans (le_max_right _ _)
              linarith
            set E := (4 * C * r) ^ (k0 - 1) / ((k0 - 1).factorial : ℝ)
            have hE0 : 0 ≤ E := by positivity
            calc ‖u'' (k0 + 1) z‖
                ≤ 2 * (C * (B₀ * ((C * r) ^ k0 / ((k0 + 1).factorial : ℝ))) +
                    C * (A₁ * ((2 * C * r) ^ (k0 - 1) / (k0.factorial : ℝ)))) +
                  r * (C * (B₀ * ((C * r) ^ k0 / ((k0 + 1).factorial : ℝ))) +
                    2 * C * (A₁ * ((2 * C * r) ^ (k0 - 1) / (k0.factorial : ℝ))) +
                    C * (A₂ * ((4 * C * r) ^ (k0 - 2) / ((k0 - 1).factorial : ℝ)))) := hstep.2.2
              _ = (2 + r) * C * (B₀ * ((C * r) ^ k0 / ((k0 + 1).factorial : ℝ))) +
                  (2 + 2 * r) * C * (A₁ * ((2 * C * r) ^ (k0 - 1) / (k0.factorial : ℝ))) +
                  r * (C * (A₂ * ((4 * C * r) ^ (k0 - 2) / ((k0 - 1).factorial : ℝ)))) := by ring
              _ ≤ (2 + δ) * C * (B₀ * (C * δ) * E) +
                  (2 + 2 * δ) * C * (A₁ * E) +
                  (1 / 4 : ℝ) * A₂ * E := by
                  rw [hI2_to_km1]
                  have h1 : 2 + r ≤ 2 + δ := by linarith
                  have h2 : 2 + 2 * r ≤ 2 + 2 * δ := by linarith
                  gcongr
              _ = ((2 + δ) * C * (B₀ * (C * δ)) + (2 + 2 * δ) * C * A₁ + (1 / 4 : ℝ) * A₂) * E := by ring
              _ ≤ A₂ * E := by gcongr
  -- Uniform summable bounds on Q
  let w0 : ℕ → ℝ := fun n => B₀ * ((C * δ) ^ n / (n.factorial : ℝ))
  let w1 : ℕ → ℝ := fun n => if n = 0 then B₀ else A₁ * ((2 * C * δ) ^ (n - 1) / ((n - 1).factorial : ℝ))
  let w2 : ℕ → ℝ := fun n => if n = 0 then B₀ else if n = 1 then B₁₂
      else A₂ * ((4 * C * δ) ^ (n - 2) / ((n - 2).factorial : ℝ))
  have hw0_sum : Summable w0 := (Real.summable_pow_div_factorial (C * δ)).mul_left B₀
  have hw1_sum : Summable w1 := by
    rw [← summable_nat_add_iff 1]
    simpa [w1] using (Real.summable_pow_div_factorial (2 * C * δ)).mul_left A₁
  have hw2_sum : Summable w2 := by
    rw [← summable_nat_add_iff 2]
    simpa [w2] using (Real.summable_pow_div_factorial (4 * C * δ)).mul_left A₂
  have hu_unif : ∀ n z, z ∈ Q → ‖u n z‖ ≤ w0 n := by
    intro n z hz
    have hlt : |z k - y₀ k| ≤ δ := ((mem_ball_iff_abs hδ).mp hz k).le
    exact (hbound n z hz).1.trans (by dsimp [w0]; gcongr)
  have hu'_unif : ∀ n z, z ∈ Q → ‖u' n z‖ ≤ w1 n := by
    intro n z hz
    rcases n with _ | m
    · simpa [w1] using (hbound 0 z hz).2.1 rfl
    · have hlt : |z k - y₀ k| ≤ δ := ((mem_ball_iff_abs hδ).mp hz k).le
      have hb := (hbound (m + 1) z hz).2.2.1 (Nat.succ_pos m)
      simp only [Nat.add_sub_cancel] at hb
      simpa [w1] using hb.trans (by gcongr)
  have hu''_unif : ∀ n z, z ∈ Q → ‖u'' n z‖ ≤ w2 n := by
    intro n z hz
    rcases n with _ | _ | m
    · simpa [w2] using (hbound 0 z hz).2.2.2.1 rfl
    · simpa [w2] using (hbound 1 z hz).2.2.2.2.1 rfl
    · have hlt : |z k - y₀ k| ≤ δ := ((mem_ball_iff_abs hδ).mp hz k).le
      have hb := (hbound (m + 2) z hz).2.2.2.2.2 (by omega)
      simp only [Nat.add_sub_cancel] at hb
      simpa [w2] using hb.trans (by gcongr)
  -- Define v := ∑' n, u n and differentiate termwise twice!
  let v : Pt → Vec4 := fun z => ∑' n, u n z
  let v' : Pt → Pt →L[ℝ] Vec4 := fun z => ∑' n, u' n z
  let v'' : Pt → Pt →L[ℝ] Pt →L[ℝ] Vec4 := fun z => ∑' n, u'' n z
  have hu_sum : ∀ z ∈ Q, Summable (fun n => u n z) :=
    fun z hz => Summable.of_norm_bounded hw0_sum (fun n => hu_unif n z hz)
  have hu'_sum : ∀ z ∈ Q, Summable (fun n => u' n z) :=
    fun z hz => Summable.of_norm_bounded hw1_sum (fun n => hu'_unif n z hz)
  have hv_diff : ∀ z ∈ Q, HasFDerivAt v (v' z) z := fun z hz =>
    hasFDerivAt_tsum_of_isPreconnected hw1_sum hQ_open hQ_pre hu_diff hu'_unif hy₀_mem (hu_sum y₀ hy₀_mem) hz
  have hv'_diff : ∀ z ∈ Q, HasFDerivAt v' (v'' z) z := fun z hz =>
    hasFDerivAt_tsum_of_isPreconnected hw2_sum hQ_open hQ_pre hu'_diff hu''_unif hy₀_mem (hu'_sum y₀ hy₀_mem) hz
  have hv''_cont : ContinuousOn v'' Q := by
    have ht : TendstoUniformlyOn (fun s : Finset ℕ => fun z : Pt => ∑ n ∈ s, u'' n z) v'' atTop Q :=
      tendstoUniformlyOn_tsum (f := u'') hw2_sum hu''_unif
    exact ht.continuousOn (Filter.Frequently.of_forall fun s =>
      continuousOn_finsetSum s fun n _ => hu''_cont n)
  have hv_cd : ContDiffOn ℝ 2 v Q := contDiffOn_two_of_hasFDerivAt hQ_open hv_diff hv'_diff hv''_cont
  refine ⟨v, fun μ => (contDiffOn_pi.mp hv_cd) μ, ?_, ?_⟩
  · -- Initial condition on z k = y₀ k
    intro z hz hzk
    have hzero : ∀ n : ℕ, u (n + 1) z = 0 := by
      intro n
      rw [(hu_step_prop n).1 z hz, hzk, sub_self, zero_smul]
    show ∑' n, u n z = v₀ z
    rw [tsum_eq_single 0 (fun n hn => by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
      exact hzero m)]
    rfl
  · -- ODE: ∂_k v_μ z = ∑ ρ, M z μ ρ * v z ρ
    intro z hz μ
    rw [pd_eq_of_hasFDerivAt_vec (hv_diff z hz) k μ]
    let ek : Pt := Pi.single k (1 : ℝ)
    -- Evaluate v' z ek = ∑' n, u' n z ek
    have heval : v' z ek = ∑' n, u' n z ek :=
      (ContinuousLinearMap.apply ℝ Vec4 ek).map_tsum (hu'_sum z hz)
    have h0k : u' 0 z ek = 0 := by
      have hupd := hasDerivAt_update_of_hasFDerivAt (z := z) (k := k) (s := z k)
        (by simpa only [Function.update_eq_self] using hu_diff 0 z hz)
      have hconst : (fun r : ℝ => u 0 (Function.update z k r)) = fun _ => u 0 z :=
        funext fun r => hv₀_indep z r
      rw [hconst] at hupd
      exact hupd.unique (hasDerivAt_const (z k) (u 0 z))
    have hshift : ∑' n, u' n z ek = ∑' n, u' (n + 1) z ek := by
      have hsum_app : Summable (fun n => u' n z ek) :=
        (ContinuousLinearMap.apply ℝ Vec4 ek).summable (hu'_sum z hz)
      rw [hsum_app.tsum_eq_zero_add, h0k, zero_add]
    have hmul_sum : ∑' n, u' (n + 1) z ek = mulMVBilin (M z) (v z) := by
      have hterm : ∀ n, u' (n + 1) z ek = mulMVBilin (M z) (u n z) := fun n =>
        (hu_step_prop n).2 z hz
      simp_rw [hterm]
      exact ((mulMVBilin (M z)).map_tsum (hu_sum z hz)).symm
    change (v' z ek) μ = _
    rw [heval, hshift, hmul_sum]
    rfl

end SmoothAxisODE

/-! ## 4. Coordinate-by-coordinate Frobenius integrability (`EqFlatParallelFrame`) -/

section Frobenius

/-- If `v` is `C²` on `Q = ball y₀ δ ⊆ U`, satisfies `∂_k v = Γ_k v` on `Q`, satisfies `∂_j v = Γ_j v`
on the slice `z k = y₀ k`, and `B43 = 0` on `U`, then `∂_j v = Γ_j v` everywhere on `Q`. -/
private lemma preserve_parallel_axis {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} {y₀ : Pt}
    {δ : ℝ} (hU : IsOpen U) (hδ : 0 < δ) (hQbar_sub : Metric.closedBall y₀ δ ⊆ U)
    (hg : ∀ μ ν, ContDiffOn ℝ 3 (fun z => g z μ ν) U)
    (hd : ∀ z ∈ U, (g z).det ≠ 0)
    (hflat : ∀ z ∈ U, ∀ ρ μ σ τ, B43 g z ρ μ σ τ = 0)
    {v : Pt → Vec4} (hv : ∀ μ, ContDiffOn ℝ 2 (fun z => v z μ) (Metric.ball y₀ δ))
    {k j : Fin 4}
    (hk : ∀ z ∈ Metric.ball y₀ δ, ∀ μ, pd (fun w => v w μ) k z = ∑ ρ, chr23 g μ k ρ z * v z ρ)
    (hj_init : ∀ z ∈ Metric.ball y₀ δ, z k = y₀ k →
      ∀ μ, pd (fun w => v w μ) j z = ∑ ρ, chr23 g μ j ρ z * v z ρ) :
    ∀ z ∈ Metric.ball y₀ δ, ∀ μ, pd (fun w => v w μ) j z = ∑ ρ, chr23 g μ j ρ z * v z ρ := by
  set Q := Metric.ball y₀ δ
  have hQ_open : IsOpen Q := Metric.isOpen_ball
  have hQ_sub : Q ⊆ U := Metric.ball_subset_closedBall.trans hQbar_sub
  have hchr_cd : ∀ μ σ ρ, ContDiffOn ℝ 2 (chr23 g μ σ ρ) U :=
    fun μ σ ρ => contDiffOn_chr23_two hU hg hd μ σ ρ
  -- Bound |chr23| on compact closedBall y₀ δ for Gronwall Lipschitz constant
  have hcomp : IsCompact (Metric.closedBall y₀ δ) := isCompact_closedBall y₀ δ
  have hchr_cont : ContinuousOn (fun z => fun μ ρ : Fin 4 => chr23 g μ k ρ z) (Metric.closedBall y₀ δ) :=
    continuousOn_pi.mpr fun μ => continuousOn_pi.mpr fun ρ => (hchr_cd μ k ρ).continuousOn.mono hQbar_sub
  obtain ⟨K_G, hKG⟩ := hcomp.exists_bound_of_continuousOn hchr_cont
  set K : NNReal := ⟨4 * max 1 K_G, by positivity⟩
  -- Defect D z μ = ∂_j v_μ z - ∑ ρ, {μj, ρ} v_ρ z
  let D : Pt → Vec4 := fun z μ => pd (fun w => v w μ) j z - ∑ ρ, chr23 g μ j ρ z * v z ρ
  have hD_diff : ∀ z ∈ Q, ∀ μ, DifferentiableAt ℝ (fun w => D w μ) z := by
    intro z hz μ
    have hv1 : DifferentiableAt ℝ (pd (fun w => v w μ) j) z := by
      have h2 := (hv μ).contDiffAt (hQ_open.mem_nhds hz)
      exact (contDiffAt_pd1 h2 j).differentiableAt (by norm_num)
    have hsum : DifferentiableAt ℝ (fun w => ∑ ρ, chr23 g μ j ρ w * v w ρ) z :=
      DifferentiableAt.fun_sum fun ρ _ =>
        ((hchr_cd μ j ρ).contDiffAt (hU.mem_nhds (hQ_sub hz)) |>.differentiableAt (by norm_num)).mul
          ((hv ρ).contDiffAt (hQ_open.mem_nhds hz) |>.differentiableAt (by norm_num))
    exact hv1.sub hsum
  -- PDE for D along axis k: ∂_k D_μ = ∑ ρ, {μk, ρ} D_ρ
  have hD_pde : ∀ z ∈ Q, ∀ μ, pd (fun w => D w μ) k z = ∑ ρ, chr23 g μ k ρ z * D z ρ := by
    intro z hz μ
    have hv_d : ∀ ρ, DifferentiableAt ℝ (fun w => v w ρ) z :=
      fun ρ => ((hv ρ).contDiffAt (hQ_open.mem_nhds hz)).differentiableAt (by norm_num)
    have hchr_d : ∀ a b c, DifferentiableAt ℝ (chr23 g a b c) z :=
      fun a b c => ((hchr_cd a b c).contDiffAt (hU.mem_nhds (hQ_sub hz))).differentiableAt (by norm_num)
    have hpvj_d : DifferentiableAt ℝ (pd (fun w => v w μ) j) z :=
      (contDiffAt_pd1 ((hv μ).contDiffAt (hQ_open.mem_nhds hz)) j).differentiableAt (by norm_num)
    have hsum_d : DifferentiableAt ℝ (fun w => ∑ ρ, chr23 g μ j ρ w * v w ρ) z :=
      DifferentiableAt.fun_sum fun ρ _ => (hchr_d μ j ρ).mul (hv_d ρ)
    have h1 : pd (fun w => D w μ) k z =
        pd (pd (fun w => v w μ) j) k z - ∑ ρ, (pd (chr23 g μ j ρ) k z * v z ρ + chr23 g μ j ρ z * pd (fun w => v w ρ) k z) := by
      rw [pd_sub hpvj_d hsum_d,
        pd_sum Finset.univ (fun ρ w => chr23 g μ j ρ w * v w ρ) k z (fun ρ _ => (hchr_d μ j ρ).fun_mul (hv_d ρ))]
      arith_congr; refine Finset.sum_congr rfl fun ρ _ => pd_mul (hchr_d μ j ρ) (hv_d ρ)
    have hcomm : pd (pd (fun w => v w μ) j) k z = pd (pd (fun w => v w μ) k) j z :=
      pd_comm_of_contDiffOn_two hQ_open (hv μ) hz j k
    have hev_k : pd (fun w => v w μ) k =ᶠ[𝓝 z] (fun w => ∑ ρ, chr23 g μ k ρ w * v w ρ) := by
      filter_upwards [hQ_open.mem_nhds hz] with w hw
      exact hk w hw μ
    have h2 : pd (pd (fun w => v w μ) k) j z =
        ∑ ρ, (pd (chr23 g μ k ρ) j z * v z ρ + chr23 g μ k ρ z * pd (fun w => v w ρ) j z) := by
      simp only [pd, hev_k.fderiv_eq]
      change pd (fun w => ∑ ρ, chr23 g μ k ρ w * v w ρ) j z = _
      rw [pd_sum Finset.univ (fun ρ w => chr23 g μ k ρ w * v w ρ) j z (fun ρ _ => (hchr_d μ k ρ).fun_mul (hv_d ρ))]
      refine Finset.sum_congr rfl fun ρ _ => pd_mul (hchr_d μ k ρ) (hv_d ρ)
    rw [h1, hcomm, h2]
    -- Substitute ∂_k v_ρ = ∑ α, {ρk, α} v_α and expand D_ρ
    simp_rw [hk z hz]
    have hB : ∀ ρ, -pd (chr23 g μ j ρ) k z + pd (chr23 g μ k ρ) j z
        - ∑ α, chr23 g μ j α z * chr23 g α k ρ z + ∑ α, chr23 g μ k α z * chr23 g α j ρ z = 0 :=
      fun ρ => hflat z (hQ_sub hz) ρ μ j k
    have hzero_sum : ∑ ρ, (-pd (chr23 g μ j ρ) k z + pd (chr23 g μ k ρ) j z
        - ∑ α, chr23 g μ j α z * chr23 g α k ρ z + ∑ α, chr23 g μ k α z * chr23 g α j ρ z) * v z ρ = 0 :=
      Finset.sum_eq_zero fun ρ _ => by rw [hB ρ, zero_mul]
    have hswap1 : ∑ ρ, chr23 g μ j ρ z * (∑ α, chr23 g ρ k α z * v z α) =
        ∑ ρ, (∑ α, chr23 g μ j α z * chr23 g α k ρ z) * v z ρ := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun α _ => by ring
    have hswap2 : ∑ ρ, chr23 g μ k ρ z * (∑ α, chr23 g ρ j α z * v z α) =
        ∑ ρ, (∑ α, chr23 g μ k α z * chr23 g α j ρ z) * v z ρ := by
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun α _ => by ring
    -- Compare LHS and RHS using hzero_sum, hswap1, hswap2
    have hlhs : (∑ ρ, (pd (chr23 g μ k ρ) j z * v z ρ + chr23 g μ k ρ z * pd (fun w => v w ρ) j z)) -
        ∑ ρ, (pd (chr23 g μ j ρ) k z * v z ρ + chr23 g μ j ρ z * ∑ α, chr23 g ρ k α z * v z α) =
        (∑ ρ, chr23 g μ k ρ z * (pd (fun w => v w ρ) j z - ∑ α, chr23 g ρ j α z * v z α)) +
        ∑ ρ, (-pd (chr23 g μ j ρ) k z + pd (chr23 g μ k ρ) j z
          - ∑ α, chr23 g μ j α z * chr23 g α k ρ z + ∑ α, chr23 g μ k α z * chr23 g α j ρ z) * v z ρ := by
      simp only [Finset.sum_add_distrib, mul_sub, Finset.sum_sub_distrib, sub_mul, add_mul, neg_mul]
      rw [hswap1, hswap2]
      simp only [Finset.sum_neg_distrib]
      ring
    rw [hlhs, hzero_sum, add_zero]
  -- Apply ODE_solution_unique_of_mem_Ioo along the line s ↦ update z k s
  intro z hz μ
  set a := y₀ k - δ
  set b := y₀ k + δ
  have hline_mem : ∀ s ∈ Ioo a b, Function.update z k s ∈ Q := by
    intro s hs
    rw [mem_ball_iff_abs hδ] at hz ⊢
    intro i; by_cases hi : i = k
    · subst hi; simp only [Function.update_self]; rw [abs_lt]; constructor <;> linarith [hs.1, hs.2]
    · simp only [Function.update_of_ne hi]; exact hz i
  let rhs : ℝ → Vec4 → Vec4 := fun s u μ' => ∑ ρ, chr23 g μ' k ρ (Function.update z k s) * u ρ
  have hlip : ∀ s ∈ Ioo a b, LipschitzOnWith K (rhs s) Set.univ := by
    intro s hs
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro u₁ _ u₂ _
    have hsQ : Function.update z k s ∈ Metric.closedBall y₀ δ := Metric.ball_subset_closedBall (hline_mem s hs)
    have hbd_s : ‖(fun μ' ρ : Fin 4 => chr23 g μ' k ρ (Function.update z k s))‖ ≤ max 1 K_G :=
      (hKG _ hsQ).trans (le_max_right _ _)
    rw [dist_eq_norm, dist_eq_norm]
    have hdiff_eq : rhs s u₁ - rhs s u₂ = mulMVBilin (fun μ' ρ => chr23 g μ' k ρ (Function.update z k s)) (u₁ - u₂) := by
      ext μ'; simp only [Pi.sub_apply, rhs, mulMVBilin, LinearMap.mkContinuous₂_apply,
        LinearMap.coe_mk, AddHom.coe_mk, mul_sub, Finset.sum_sub_distrib]
    rw [hdiff_eq]
    calc ‖mulMVBilin (fun μ' ρ => chr23 g μ' k ρ (Function.update z k s)) (u₁ - u₂)‖
        ≤ 4 * ‖(fun μ' ρ : Fin 4 => chr23 g μ' k ρ (Function.update z k s))‖ * ‖u₁ - u₂‖ :=
          norm_mulMVBilin_apply _ _
      _ ≤ 4 * max 1 K_G * ‖u₁ - u₂‖ := by gcongr
      _ = (K : ℝ) * ‖u₁ - u₂‖ := rfl
  have hD_ode : ∀ s ∈ Ioo a b, HasDerivAt (fun r => D (Function.update z k r)) (rhs s (D (Function.update z k s))) s ∧
      D (Function.update z k s) ∈ Set.univ := by
    intro s hs
    refine ⟨?_, trivial⟩
    rw [hasDerivAt_pi]
    intro μ'
    have hfd := (hD_diff _ (hline_mem s hs) μ').hasFDerivAt
    have hd := hasDerivAt_update_of_hasFDerivAt (k := k) (s := s) hfd
    have hval : fderiv ℝ (fun w => D w μ') (Function.update z k s) (Pi.single k 1) =
        rhs s (D (Function.update z k s)) μ' := hD_pde _ (hline_mem s hs) μ'
    rwa [hval] at hd
  have h0_ode : ∀ s ∈ Ioo a b, HasDerivAt (fun _ : ℝ => (0 : Vec4)) (rhs s 0) s ∧ (0 : Vec4) ∈ Set.univ := by
    intro s _
    refine ⟨?_, trivial⟩
    have hr0 : rhs s 0 = 0 := by ext μ'; simp [rhs]
    rw [hr0]
    exact hasDerivAt_const s (0 : Vec4)
  have ht₀ : y₀ k ∈ Ioo a b := ⟨by linarith, by linarith⟩
  have hinit : D (Function.update z k (y₀ k)) = 0 := by
    ext μ'
    have hmem0 : Function.update z k (y₀ k) ∈ Q := hline_mem (y₀ k) ht₀
    have h1 := hj_init _ hmem0 (Function.update_self k (y₀ k) z) μ'
    simp only [D, Pi.zero_apply, h1, sub_self]
  have heq := ODE_solution_unique_of_mem_Ioo hlip ht₀ hD_ode h0_ode hinit
  have hzk_mem : z k ∈ Ioo a b := by
    have := (mem_ball_iff_abs hδ).mp hz k
    rw [abs_lt] at this
    exact ⟨by linarith, by linarith⟩
  have hDz0 : D z = 0 := by
    simpa only [Function.update_eq_self] using heq hzk_mem
  have hDzμ : D z μ = 0 := congrFun hDz0 μ
  exact sub_eq_zero.mp hDzμ

/-- Construct one `C²` parallel covector field with prescribed value `v_init` at `y₀`. -/
private lemma exists_parallel_covector {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} {y₀ : Pt}
    {δ : ℝ} (hU : IsOpen U) (hδ : 0 < δ) (hQ_sub : Metric.ball y₀ (2 * δ) ⊆ U)
    (hg : ∀ μ ν, ContDiffOn ℝ 3 (fun z => g z μ ν) U)
    (hd : ∀ z ∈ U, (g z).det ≠ 0)
    (hflat : ∀ z ∈ U, ∀ ρ μ σ τ, B43 g z ρ μ σ τ = 0)
    (v_init : Vec4) :
    ∃ v : Pt → Vec4,
      (∀ μ, ContDiffOn ℝ 2 (fun z => v z μ) (Metric.ball y₀ δ)) ∧
      v y₀ = v_init ∧
      ∀ z ∈ Metric.ball y₀ δ, ∀ μ σ, pd (fun w => v w μ) σ z = ∑ ρ, chr23 g μ σ ρ z * v z ρ := by
  have hchr : ∀ k μ ρ, ContDiffOn ℝ 2 (chr23 g μ k ρ) U :=
    fun k μ ρ => contDiffOn_chr23_two hU hg hd μ k ρ
  -- Step 0: integrate along k = 0 from constant v_init on ball(2δ) → ball(7/4 δ)
  have hM0 : ∀ μ ρ, ContDiffOn ℝ 2 (chr23 g μ 0 ρ) (Metric.ball y₀ (2 * δ)) :=
    fun μ ρ => (hchr 0 μ ρ).mono hQ_sub
  obtain ⟨v1, hv1_cd, hv1_0, hv1_p0⟩ := exists_smooth_linear_ode_axis
    (y₀ := y₀) (k := 0) (δ := 7 / 4 * δ) (δ_big := 2 * δ) (by linarith) (by linarith)
    hM0 (v₀ := fun _ => v_init) (fun _ => contDiffOn_const) (fun _ _ => rfl)
  -- Step 1: integrate along k = 1 from v1(update z 1 (y₀ 1)) on ball(7/4 δ) → ball(3/2 δ)
  have hupd_cd : ∀ (r : ℝ) (k : Fin 4) (f : Pt → Vec4), 0 < r →
      (∀ μ, ContDiffOn ℝ 2 (fun z => f z μ) (Metric.ball y₀ r)) →
      ∀ μ, ContDiffOn ℝ 2 (fun z => f (Function.update z k (y₀ k)) μ) (Metric.ball y₀ r) := by
    intro r k f hr hf μ
    have hmap : MapsTo (fun z : Pt => Function.update z k (y₀ k)) (Metric.ball y₀ r) (Metric.ball y₀ r) := by
      intro z hz
      rw [mem_ball_iff_abs hr] at hz ⊢
      intro i; by_cases hi : i = k
      · subst hi; simp [hr]
      · simp [hi, hz i]
    have hcd_upd : ContDiffOn ℝ 2 (fun z : Pt => Function.update z k (y₀ k)) (Metric.ball y₀ r) := by
      refine contDiffOn_pi.mpr fun i => ?_
      by_cases hi : i = k
      · rcases hi with rfl; simpa only [Function.update_self] using contDiffOn_const
      · have hproj : ContDiffOn ℝ 2 (fun z : Pt => z i) (Metric.ball y₀ r) :=
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).contDiff.contDiffOn
        exact hproj.congr fun z _ => Function.update_of_ne hi _ _
    exact (hf μ).comp hcd_upd hmap
  have hslice_pd : ∀ (r : ℝ) (k j : Fin 4) (f₁ f₂ : Pt → Vec4), 0 < r → j ≠ k →
      (∀ z ∈ Metric.ball y₀ r, z k = y₀ k → f₁ z = f₂ z) →
      (∀ z ∈ Metric.ball y₀ r, ∀ μ, DifferentiableAt ℝ (fun w => f₁ w μ) z) →
      (∀ z ∈ Metric.ball y₀ r, ∀ μ, DifferentiableAt ℝ (fun w => f₂ w μ) z) →
      ∀ z ∈ Metric.ball y₀ r, z k = y₀ k → ∀ μ,
        pd (fun w => f₁ w μ) j z = pd (fun w => f₂ w μ) j z := by
    intro r k j f₁ f₂ hr hjk heq hf₁ hf₂ z hz hzk μ
    have hrj : 0 < r - |z j - y₀ j| := sub_pos.mpr ((mem_ball_iff_abs hr).mp hz j)
    let ej : Pt := Pi.single j (1 : ℝ)
    have hpd_dir : ∀ (F : Pt → ℝ), DifferentiableAt ℝ F z →
        pd F j z = deriv (fun s : ℝ => F (z + s • ej)) 0 := by
      intro F hF
      have hl : HasDerivAt (fun s : ℝ => z + s • ej) ej 0 := by
        simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const ej).const_add z
      have hc := hF.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
      exact hc.deriv.symm
    rw [hpd_dir _ (hf₁ z hz μ), hpd_dir _ (hf₂ z hz μ)]
    refine Filter.EventuallyEq.deriv_eq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hrj] with s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    have hmem : z + s • ej ∈ Metric.ball y₀ r := by
      rw [mem_ball_iff_abs hr] at hz ⊢
      intro i
      simp only [ej, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases hi : i = j
      · rcases hi with rfl
        simp only [Pi.single_eq_same, mul_one]
        have : z i + s - y₀ i = (z i - y₀ i) + s := by ring
        rw [this]
        calc |(z i - y₀ i) + s| ≤ |z i - y₀ i| + |s| := abs_add_le _ _
          _ < r := by linarith
      · simp only [Pi.single_eq_of_ne hi, mul_zero, add_zero]
        exact hz i
    have htk : (z + s • ej) k = y₀ k := by
      simp [ej, Pi.add_apply, Pi.smul_apply, Pi.single_eq_of_ne hjk.symm, hzk]
    exact congrFun (heq _ hmem htk) μ
  -- Step 1: axis k = 1, ball(7/4 δ) → ball(3/2 δ)
  have hM1 : ∀ μ ρ, ContDiffOn ℝ 2 (chr23 g μ 1 ρ) (Metric.ball y₀ (7 / 4 * δ)) :=
    fun μ ρ => (hchr 1 μ ρ).mono ((Metric.ball_subset_ball (by linarith)).trans hQ_sub)
  obtain ⟨v2, hv2_cd, hv2_init, hv2_p1⟩ := exists_smooth_linear_ode_axis
    (y₀ := y₀) (k := 1) (δ := 3 / 2 * δ) (δ_big := 7 / 4 * δ) (by linarith) (by linarith)
    hM1 (v₀ := fun z => v1 (Function.update z 1 (y₀ 1)))
    (hupd_cd (7 / 4 * δ) 1 v1 (by linarith) hv1_cd)
    (fun z s => by simp [Function.update_idem])
  have hv2_eq_v1 : ∀ z ∈ Metric.ball y₀ (3 / 2 * δ), z 1 = y₀ 1 → v2 z = v1 z := by
    intro z hz h1; rw [hv2_init z hz h1, ← h1, Function.update_eq_self]
  have hv2_p0 : ∀ z ∈ Metric.ball y₀ (3 / 2 * δ), ∀ μ,
      pd (fun w => v2 w μ) 0 z = ∑ ρ, chr23 g μ 0 ρ z * v2 z ρ := by
    refine preserve_parallel_axis hU (by linarith)
      ((Metric.closedBall_subset_ball (by linarith)).trans hQ_sub) hg hd hflat hv2_cd hv2_p1 ?_
    intro z hz hz1 μ
    have hz_big : z ∈ Metric.ball y₀ (7 / 4 * δ) := Metric.ball_subset_ball (by linarith) hz
    have hpd_eq := hslice_pd (3 / 2 * δ) 1 0 v2 v1 (by linarith) (by decide) hv2_eq_v1
      (fun w hw m => ((hv2_cd m).contDiffAt (Metric.isOpen_ball.mem_nhds hw)).differentiableAt (by norm_num))
      (fun w hw m => ((hv1_cd m).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hw))).differentiableAt (by norm_num))
      z hz hz1 μ
    rw [hpd_eq, hv1_p0 z hz_big μ, hv2_eq_v1 z hz hz1]
  -- Step 2: axis k = 2, ball(3/2 δ) → ball(5/4 δ)
  have hM2 : ∀ μ ρ, ContDiffOn ℝ 2 (chr23 g μ 2 ρ) (Metric.ball y₀ (3 / 2 * δ)) :=
    fun μ ρ => (hchr 2 μ ρ).mono ((Metric.ball_subset_ball (by linarith)).trans hQ_sub)
  obtain ⟨v3, hv3_cd, hv3_init, hv3_p2⟩ := exists_smooth_linear_ode_axis
    (y₀ := y₀) (k := 2) (δ := 5 / 4 * δ) (δ_big := 3 / 2 * δ) (by linarith) (by linarith)
    hM2 (v₀ := fun z => v2 (Function.update z 2 (y₀ 2)))
    (hupd_cd (3 / 2 * δ) 2 v2 (by linarith) hv2_cd)
    (fun z s => by simp [Function.update_idem])
  have hv3_eq_v2 : ∀ z ∈ Metric.ball y₀ (5 / 4 * δ), z 2 = y₀ 2 → v3 z = v2 z := by
    intro z hz h2; rw [hv3_init z hz h2, ← h2, Function.update_eq_self]
  have hv3_p0 : ∀ z ∈ Metric.ball y₀ (5 / 4 * δ), ∀ μ,
      pd (fun w => v3 w μ) 0 z = ∑ ρ, chr23 g μ 0 ρ z * v3 z ρ := by
    refine preserve_parallel_axis hU (by linarith)
      ((Metric.closedBall_subset_ball (by linarith)).trans hQ_sub) hg hd hflat hv3_cd hv3_p2 ?_
    intro z hz hz2 μ
    have hz_big : z ∈ Metric.ball y₀ (3 / 2 * δ) := Metric.ball_subset_ball (by linarith) hz
    have hpd_eq := hslice_pd (5 / 4 * δ) 2 0 v3 v2 (by linarith) (by decide) hv3_eq_v2
      (fun w hw m => ((hv3_cd m).contDiffAt (Metric.isOpen_ball.mem_nhds hw)).differentiableAt (by norm_num))
      (fun w hw m => ((hv2_cd m).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hw))).differentiableAt (by norm_num))
      z hz hz2 μ
    rw [hpd_eq, hv2_p0 z hz_big μ, hv3_eq_v2 z hz hz2]
  have hv3_p1 : ∀ z ∈ Metric.ball y₀ (5 / 4 * δ), ∀ μ,
      pd (fun w => v3 w μ) 1 z = ∑ ρ, chr23 g μ 1 ρ z * v3 z ρ := by
    refine preserve_parallel_axis hU (by linarith)
      ((Metric.closedBall_subset_ball (by linarith)).trans hQ_sub) hg hd hflat hv3_cd hv3_p2 ?_
    intro z hz hz2 μ
    have hz_big : z ∈ Metric.ball y₀ (3 / 2 * δ) := Metric.ball_subset_ball (by linarith) hz
    have hpd_eq := hslice_pd (5 / 4 * δ) 2 1 v3 v2 (by linarith) (by decide) hv3_eq_v2
      (fun w hw m => ((hv3_cd m).contDiffAt (Metric.isOpen_ball.mem_nhds hw)).differentiableAt (by norm_num))
      (fun w hw m => ((hv2_cd m).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hw))).differentiableAt (by norm_num))
      z hz hz2 μ
    rw [hpd_eq, hv2_p1 z hz_big μ, hv3_eq_v2 z hz hz2]
  -- Step 3: axis k = 3, ball(5/4 δ) → ball(δ)
  have hM3 : ∀ μ ρ, ContDiffOn ℝ 2 (chr23 g μ 3 ρ) (Metric.ball y₀ (5 / 4 * δ)) :=
    fun μ ρ => (hchr 3 μ ρ).mono ((Metric.ball_subset_ball (by linarith)).trans hQ_sub)
  obtain ⟨v4, hv4_cd, hv4_init, hv4_p3⟩ := exists_smooth_linear_ode_axis
    (y₀ := y₀) (k := 3) (δ := δ) (δ_big := 5 / 4 * δ) hδ (by linarith)
    hM3 (v₀ := fun z => v3 (Function.update z 3 (y₀ 3)))
    (hupd_cd (5 / 4 * δ) 3 v3 (by linarith) hv3_cd)
    (fun z s => by simp [Function.update_idem])
  have hv4_eq_v3 : ∀ z ∈ Metric.ball y₀ δ, z 3 = y₀ 3 → v4 z = v3 z := by
    intro z hz h3; rw [hv4_init z hz h3, ← h3, Function.update_eq_self]
  have hv4_p0 : ∀ z ∈ Metric.ball y₀ δ, ∀ μ,
      pd (fun w => v4 w μ) 0 z = ∑ ρ, chr23 g μ 0 ρ z * v4 z ρ := by
    refine preserve_parallel_axis hU hδ
      ((Metric.closedBall_subset_ball (by linarith)).trans hQ_sub) hg hd hflat hv4_cd hv4_p3 ?_
    intro z hz hz3 μ
    have hz_big : z ∈ Metric.ball y₀ (5 / 4 * δ) := Metric.ball_subset_ball (by linarith) hz
    have hpd_eq := hslice_pd δ 3 0 v4 v3 hδ (by decide) hv4_eq_v3
      (fun w hw m => ((hv4_cd m).contDiffAt (Metric.isOpen_ball.mem_nhds hw)).differentiableAt (by norm_num))
      (fun w hw m => ((hv3_cd m).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hw))).differentiableAt (by norm_num))
      z hz hz3 μ
    rw [hpd_eq, hv3_p0 z hz_big μ, hv4_eq_v3 z hz hz3]
  have hv4_p1 : ∀ z ∈ Metric.ball y₀ δ, ∀ μ,
      pd (fun w => v4 w μ) 1 z = ∑ ρ, chr23 g μ 1 ρ z * v4 z ρ := by
    refine preserve_parallel_axis hU hδ
      ((Metric.closedBall_subset_ball (by linarith)).trans hQ_sub) hg hd hflat hv4_cd hv4_p3 ?_
    intro z hz hz3 μ
    have hz_big : z ∈ Metric.ball y₀ (5 / 4 * δ) := Metric.ball_subset_ball (by linarith) hz
    have hpd_eq := hslice_pd δ 3 1 v4 v3 hδ (by decide) hv4_eq_v3
      (fun w hw m => ((hv4_cd m).contDiffAt (Metric.isOpen_ball.mem_nhds hw)).differentiableAt (by norm_num))
      (fun w hw m => ((hv3_cd m).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hw))).differentiableAt (by norm_num))
      z hz hz3 μ
    rw [hpd_eq, hv3_p1 z hz_big μ, hv4_eq_v3 z hz hz3]
  have hv4_p2 : ∀ z ∈ Metric.ball y₀ δ, ∀ μ,
      pd (fun w => v4 w μ) 2 z = ∑ ρ, chr23 g μ 2 ρ z * v4 z ρ := by
    refine preserve_parallel_axis hU hδ
      ((Metric.closedBall_subset_ball (by linarith)).trans hQ_sub) hg hd hflat hv4_cd hv4_p3 ?_
    intro z hz hz3 μ
    have hz_big : z ∈ Metric.ball y₀ (5 / 4 * δ) := Metric.ball_subset_ball (by linarith) hz
    have hpd_eq := hslice_pd δ 3 2 v4 v3 hδ (by decide) hv4_eq_v3
      (fun w hw m => ((hv4_cd m).contDiffAt (Metric.isOpen_ball.mem_nhds hw)).differentiableAt (by norm_num))
      (fun w hw m => ((hv3_cd m).contDiffAt (Metric.isOpen_ball.mem_nhds (Metric.ball_subset_ball (by linarith) hw))).differentiableAt (by norm_num))
      z hz hz3 μ
    rw [hpd_eq, hv3_p2 z hz_big μ, hv4_eq_v3 z hz hz3]
  refine ⟨v4, hv4_cd, ?_, ?_⟩
  · have hy4 : y₀ ∈ Metric.ball y₀ δ := Metric.mem_ball_self hδ
    have hy3 : y₀ ∈ Metric.ball y₀ (5 / 4 * δ) := Metric.mem_ball_self (by linarith)
    have hy2 : y₀ ∈ Metric.ball y₀ (3 / 2 * δ) := Metric.mem_ball_self (by linarith)
    have hy1 : y₀ ∈ Metric.ball y₀ (7 / 4 * δ) := Metric.mem_ball_self (by linarith)
    rw [hv4_eq_v3 y₀ hy4 rfl, hv3_eq_v2 y₀ hy3 rfl, hv2_eq_v1 y₀ hy2 rfl, hv1_0 y₀ hy1 rfl]
  · intro z hz μ σ
    fin_cases σ
    · exact hv4_p0 z hz μ
    · exact hv4_p1 z hz μ
    · exact hv4_p2 z hz μ
    · exact hv4_p3 z hz μ

theorem eqFlatParallelFrame : EqFlatParallelFrame := by
  intro g U y₀ hU hy₀ hg hsym hd hflat
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU y₀ hy₀
  set δ := r / 3 with hδ_def
  have hδ : 0 < δ := by positivity
  have h2δ : Metric.ball y₀ (2 * δ) ⊆ U := (Metric.ball_subset_ball (by linarith [hδ_def])).trans hball
  have hQ_eq : ({z : Pt | ∀ i, |z i - y₀ i| < δ} : Set Pt) = Metric.ball y₀ δ := by
    ext z; exact (mem_ball_iff_abs hδ).symm
  have hQ_sub : ({z : Pt | ∀ i, |z i - y₀ i| < δ} : Set Pt) ⊆ U := by
    rw [hQ_eq]; exact (Metric.ball_subset_ball (by linarith)).trans h2δ
  -- Construct 4 parallel covector fields with initial values e_a at y₀
  have hex : ∀ a : Fin 4, ∃ v : Pt → Vec4,
      (∀ μ, ContDiffOn ℝ 2 (fun z => v z μ) (Metric.ball y₀ δ)) ∧
      v y₀ = Pi.single a (1 : ℝ) ∧
      ∀ z ∈ Metric.ball y₀ δ, ∀ μ σ, pd (fun w => v w μ) σ z = ∑ ρ, chr23 g μ σ ρ z * v z ρ :=
    fun a => exists_parallel_covector hU hδ h2δ hg hd hflat (Pi.single a 1)
  choose V hV_cd hV_0 hV_pde using hex
  refine ⟨δ, hδ, hQ_sub, fun z => Matrix.of fun a μ => V a z μ, ?_, ?_, ?_⟩
  · intro a μ
    rw [hQ_eq]
    simpa only [Matrix.of_apply] using hV_cd a μ
  · ext a μ
    simp only [Matrix.of_apply, Matrix.one_apply]
    have h1 := congrFun (hV_0 a) μ
    rw [h1]
    by_cases h : a = μ
    · subst h; simp [Pi.single_eq_same]
    · simp [h]
  · intro z hz a μ σ
    rw [hQ_eq] at hz
    simpa only [Matrix.of_apply] using hV_pde a z hz μ σ

end Frobenius

/-! ## 5. Radial Poincaré lemma, metric constancy, and local diffeomorphism (`EqFlatSufficient`) -/

section PoincareAndDiffeo

/-- Radial segment `radSeg y₀ t z = y₀ + t • (z - y₀)`. -/
private def radSeg (y₀ : Pt) (t : ℝ) (z : Pt) : Pt := y₀ + t • (z - y₀)

private lemma radSeg_mem_ball {y₀ z : Pt} {δ t : ℝ} (hδ : 0 < δ)
    (hz : z ∈ Metric.ball y₀ δ) (ht : t ∈ Icc (0 : ℝ) 1) :
    radSeg y₀ t z ∈ Metric.ball y₀ δ := by
  rw [mem_ball_iff_abs hδ] at hz ⊢
  intro i
  simp only [radSeg, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, add_sub_cancel_left,
    abs_mul, abs_of_nonneg ht.1]
  calc t * |z i - y₀ i| ≤ 1 * |z i - y₀ i| := mul_le_mul_of_nonneg_right ht.2 (abs_nonneg _)
    _ < δ := by rw [one_mul]; exact hz i

/-- Radial Poincaré lemma on a ball: if `A : Pt → Vec4` is `C¹` on `Q = ball y₀ δ` and closed
(`∂_σ A_μ = ∂_μ A_σ`), then `φ(z) = ∫_0^1 ∑_μ A_μ(y₀ + t(z - y₀))(z_μ - y₀_μ) dt` has partial
derivatives `∂_σ φ(z) = A_σ(z)` on `Q`. -/
private lemma poincare_ball {y₀ : Pt} {δ : ℝ} (hδ : 0 < δ) {A : Pt → Vec4}
    (hA : ∀ μ, ContDiffOn ℝ 2 (fun z => A z μ) (Metric.ball y₀ δ))
    (hclosed : ∀ z ∈ Metric.ball y₀ δ, ∀ μ σ, pd (fun w => A w μ) σ z = pd (fun w => A w σ) μ z) :
    let φ : Pt → ℝ := fun z => ∫ t in (0 : ℝ)..1, ∑ μ, A (radSeg y₀ t z) μ * (z μ - y₀ μ)
    ∀ z ∈ Metric.ball y₀ δ, HasFDerivAt φ
      (∑ μ, (A z μ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ) z := by
  intro φ
  set Q := Metric.ball y₀ δ
  have hQ_open : IsOpen Q := Metric.isOpen_ball
  let H : Pt → ℝ → ℝ := fun z t => ∑ μ, A (radSeg y₀ t z) μ * (z μ - y₀ μ)
  let H' : Pt → ℝ → Pt →L[ℝ] ℝ := fun z t =>
    ∑ μ, ((z μ - y₀ μ) • (t • fderiv ℝ (fun w => A w μ) (radSeg y₀ t z)) +
      (A (radSeg y₀ t z) μ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ)
  have hrad_cont : Continuous (fun p : Pt × ℝ => radSeg y₀ p.2 p.1) :=
    continuous_const.add (continuous_snd.smul (continuous_fst.sub continuous_const))
  have hrad_maps : MapsTo (fun p : Pt × ℝ => radSeg y₀ p.2 p.1) (Q ×ˢ Icc (0 : ℝ) 1) Q :=
    fun p hp => radSeg_mem_ball hδ hp.1 hp.2
  have hA_cont : ∀ μ, ContinuousOn (fun w => A w μ) Q := fun μ => (hA μ).continuousOn
  have hA'_cont : ∀ μ, ContinuousOn (fderiv ℝ (fun w => A w μ)) Q := fun μ =>
    (((contDiffOn_succ_iff_fderiv_of_isOpen hQ_open (n := 1)).mp (hA μ)).2.2).continuousOn
  have hH_cont : ContinuousOn (fun p : Pt × ℝ => H p.1 p.2) (Q ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_finsetSum Finset.univ fun μ _ =>
      ((hA_cont μ).comp hrad_cont.continuousOn hrad_maps).mul
        (((continuous_apply μ).comp continuous_fst).sub continuous_const).continuousOn
  have hH'_cont : ContinuousOn (fun p : Pt × ℝ => H' p.1 p.2) (Q ×ˢ Icc (0 : ℝ) 1) :=
    continuousOn_finsetSum Finset.univ fun μ _ =>
      ((((continuous_apply μ).comp continuous_fst).sub continuous_const).continuousOn.smul
        (continuous_snd.continuousOn.smul ((hA'_cont μ).comp hrad_cont.continuousOn hrad_maps))).add
        (((hA_cont μ).comp hrad_cont.continuousOn hrad_maps).smul continuousOn_const)
  have hH_diff : ∀ z ∈ Q, ∀ t ∈ Icc (0 : ℝ) 1, HasFDerivAt (fun w => H w t) (H' z t) z := by
    intro z hz t ht
    have hrad_diff : HasFDerivAt (radSeg y₀ t) (t • ContinuousLinearMap.id ℝ Pt) z := by
      change HasFDerivAt (fun w : Pt => y₀ + t • (w - y₀)) (t • ContinuousLinearMap.id ℝ Pt) z
      exact (((hasFDerivAt_id z).sub_const y₀).const_smul t).const_add y₀
    refine HasFDerivAt.fun_sum fun μ _ => ?_
    have hA_d : HasFDerivAt (fun w => A w μ) (fderiv ℝ (fun w => A w μ) (radSeg y₀ t z)) (radSeg y₀ t z) :=
      ((hA μ).contDiffAt (hQ_open.mem_nhds (radSeg_mem_ball hδ hz ht))).differentiableAt (by norm_num) |>.hasFDerivAt
    have hcomp := hA_d.comp z hrad_diff
    have hcoord := hasFDerivAt_coordDiff y₀ μ z
    have hmul := hcomp.fun_mul hcoord
    have hder_eq :
        A (radSeg y₀ t z) μ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ +
          (z μ - y₀ μ) • (fderiv ℝ (fun w => A w μ) (radSeg y₀ t z)).comp (t • ContinuousLinearMap.id ℝ Pt) =
        (z μ - y₀ μ) • (t • fderiv ℝ (fun w => A w μ) (radSeg y₀ t z)) +
          A (radSeg y₀ t z) μ • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ := by
      ext h
      simp only [_root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.proj_apply, map_smul, smul_eq_mul]
      ring
    rw [← hder_eq]
    exact hmul
  intro z hz
  have hfd := hasFDerivAt_int01 hQ_open hH_cont hH'_cont hH_diff hz
  have hL_eq : (∫ t in (0 : ℝ)..1, H' z t) =
      ∑ μ, (A z μ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ := by
    have hpi : ∀ σ : Fin 4, (∫ t in (0 : ℝ)..1, H' z t) (Pi.single σ 1) =
        (∑ μ, (A z μ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ) (Pi.single σ 1) := by
      intro σ
      have hInt : IntervalIntegrable (H' z) volume 0 1 :=
        (hH'_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun t ht => ⟨hz, ht⟩).intervalIntegrable_of_Icc zero_le_one
      have happ := ContinuousLinearMap.intervalIntegral_comp_comm
        (ContinuousLinearMap.apply ℝ ℝ (Pi.single σ (1 : ℝ))) hInt
      simp only [ContinuousLinearMap.apply_apply] at happ
      rw [← happ]
      have hint_eq : ∀ t ∈ Icc (0 : ℝ) 1,
          H' z t (Pi.single σ 1) =
            t * (∑ μ, pd (fun w => A w σ) μ (radSeg y₀ t z) * (z μ - y₀ μ)) + A (radSeg y₀ t z) σ := by
        intro t ht
        have hw := radSeg_mem_ball hδ hz ht
        simp only [H', _root_.sum_apply, _root_.add_apply, _root_.smul_apply,
          ContinuousLinearMap.proj_apply, smul_eq_mul]
        rw [Finset.sum_add_distrib]
        have hsum2 : ∑ μ : Fin 4, A (radSeg y₀ t z) μ * Pi.single (M := fun _ : Fin 4 => ℝ) σ (1 : ℝ) μ =
            A (radSeg y₀ t z) σ := by
          rw [Finset.sum_eq_single σ (fun μ _ hμ => by simp [Pi.single_eq_of_ne hμ]) (by simp)]
          simp [Pi.single_eq_same]
        rw [hsum2, Finset.mul_sum]
        arith_congr
        refine Finset.sum_congr rfl fun μ _ => ?_
        have hpd_eq : fderiv ℝ (fun w => A w μ) (radSeg y₀ t z) (Pi.single σ 1) =
            pd (fun w => A w σ) μ (radSeg y₀ t z) := hclosed _ hw μ σ
        rw [hpd_eq]; ring
      have hderiv_g : ∀ t ∈ Icc (0 : ℝ) 1,
          HasDerivAt (fun s : ℝ => s * A (radSeg y₀ s z) σ)
            (t * (∑ μ, pd (fun w => A w σ) μ (radSeg y₀ t z) * (z μ - y₀ μ)) + A (radSeg y₀ t z) σ) t := by
        intro t ht
        have hw := radSeg_mem_ball hδ hz ht
        have hline : HasDerivAt (fun s : ℝ => radSeg y₀ s z) (z - y₀) t := by
          simpa only [radSeg, one_smul] using ((hasDerivAt_id' t).smul_const (z - y₀)).const_add y₀
        have hA_d : HasFDerivAt (fun w => A w σ) (fderiv ℝ (fun w => A w σ) (radSeg y₀ t z)) (radSeg y₀ t z) :=
          ((hA σ).contDiffAt (hQ_open.mem_nhds hw)).differentiableAt (by norm_num) |>.hasFDerivAt
        have hA_line : HasDerivAt (fun s : ℝ => A (radSeg y₀ s z) σ)
            (fderiv ℝ (fun w => A w σ) (radSeg y₀ t z) (z - y₀)) t := by
          simpa only [Function.comp_def] using hA_d.comp_hasDerivAt t hline
        have hexpand : fderiv ℝ (fun w => A w σ) (radSeg y₀ t z) (z - y₀) =
            ∑ μ, pd (fun w => A w σ) μ (radSeg y₀ t z) * (z μ - y₀ μ) := by
          have hvec : z - y₀ = ∑ μ : Fin 4, (z μ - y₀ μ) • Pi.single μ (1 : ℝ) := by
            ext i; simp [Finset.sum_apply, Pi.single_apply]
          conv_lhs => rw [hvec]
          rw [map_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [map_smul, smul_eq_mul, mul_comm]; rfl
        rw [hexpand] at hA_line
        convert (hasDerivAt_id' t).mul hA_line using 1
        simp only [one_mul]; ring
      have hcongr : ∫ t in (0 : ℝ)..1, H' z t (Pi.single σ 1) =
          ∫ t in (0 : ℝ)..1, (t * (∑ μ, pd (fun w => A w σ) μ (radSeg y₀ t z) * (z μ - y₀ μ)) + A (radSeg y₀ t z) σ) := by
        refine intervalIntegral.integral_congr fun t ht => ?_
        rw [Set.uIcc_of_le zero_le_one] at ht
        exact hint_eq t ht
      rw [hcongr]
      have hrad_t : ContinuousOn (fun t : ℝ => radSeg y₀ t z) (Icc 0 1) :=
        (hrad_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
      have hrad_t_maps : MapsTo (fun t : ℝ => radSeg y₀ t z) (Icc 0 1) Q :=
        fun t ht => radSeg_mem_ball hδ hz ht
      have hpd_cont : ∀ μ : Fin 4,
          ContinuousOn (fun t : ℝ => pd (fun w => A w σ) μ (radSeg y₀ t z)) (Icc 0 1) := fun μ => by
        let eμ : Pt := Pi.single μ (1 : ℝ)
        exact (ContinuousLinearMap.apply ℝ ℝ eμ).continuous.comp_continuousOn
          ((hA'_cont σ).comp hrad_t hrad_t_maps)
      have hscalar_cont : ContinuousOn (fun t : ℝ =>
          t * (∑ μ, pd (fun w => A w σ) μ (radSeg y₀ t z) * (z μ - y₀ μ)) + A (radSeg y₀ t z) σ) (Icc 0 1) :=
        (continuousOn_id.mul (continuousOn_finsetSum Finset.univ fun μ _ =>
          (hpd_cont μ).mul continuousOn_const)).add ((hA_cont σ).comp hrad_t hrad_t_maps)
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht => by rw [Set.uIcc_of_le zero_le_one] at ht; exact hderiv_g t ht)
        (hscalar_cont.intervalIntegrable_of_Icc zero_le_one)
      rw [hftc]
      simp only [radSeg, one_smul, add_sub_cancel, one_mul, zero_mul, sub_zero,
        _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
      rw [Finset.sum_eq_single σ (fun μ _ hμ => by simp [Pi.single_eq_of_ne hμ]) (by simp)]
      simp [Pi.single_eq_same]
    ext v
    have hv : v = ∑ σ : Fin 4, (v σ) • Pi.single σ (1 : ℝ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    conv_rhs => rw [hv]
    simp only [map_sum, map_smul, hpi]
  rwa [hL_eq] at hfd

/-- Derivative of matrix inverse `g⁻¹`: `∂_σ g^{μν} = - ∑ α β, g^{μα} (∂_σ g_{αβ}) g^{βν}`. -/
private lemma pd_inv_g {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt}
    (hU : IsOpen U) (hg : ∀ μ ν, ContDiffOn ℝ 2 (fun z => g z μ ν) U)
    (hd : ∀ z ∈ U, (g z).det ≠ 0) {z : Pt} (hz : z ∈ U) (μ ν σ : Fin 4) :
    pd (fun w => (g w)⁻¹ μ ν) σ z = -∑ α, ∑ β, (g z)⁻¹ μ α * pd (fun w => g w α β) σ z * (g z)⁻¹ β ν := by
  have hg_d : ∀ a b, DifferentiableAt ℝ (fun w => g w a b) z :=
    fun a b => ((hg a b).contDiffAt (hU.mem_nhds hz)).differentiableAt (by norm_num)
  have hinv_d : ∀ a b, DifferentiableAt ℝ (fun w => (g w)⁻¹ a b) z :=
    fun a b => (contDiffAt_inv4 (n := 2) (fun i j => (hg i j).contDiffAt (hU.mem_nhds hz)) (hd z hz) a b).differentiableAt (by norm_num)
  -- Differentiate ∑ α, (g w)⁻¹ μ α * g w α β = δ_{μβ}
  have hprod0 : ∀ β : Fin 4,
      ∑ α, (pd (fun w => (g w)⁻¹ μ α) σ z * g z α β + (g z)⁻¹ μ α * pd (fun w => g w α β) σ z) = 0 := by
    intro β
    have hev : (fun w => ∑ α, (g w)⁻¹ μ α * g w α β) =ᶠ[𝓝 z] (fun _ => if μ = β then (1 : ℝ) else 0) := by
      filter_upwards [hU.mem_nhds hz] with w hw
      have hmul := Matrix.nonsing_inv_mul (g w) (isUnit_iff_ne_zero.mpr (hd w hw))
      have hent := congrFun (congrFun hmul μ) β
      simpa only [Matrix.mul_apply, Matrix.one_apply] using hent
    have hpd0 : pd (fun w => ∑ α, (g w)⁻¹ μ α * g w α β) σ z = 0 := by
      simp only [pd, hev.fderiv_eq, fderiv_const_apply, _root_.zero_apply]
    rw [pd_sum Finset.univ (fun α w => (g w)⁻¹ μ α * g w α β) σ z
      (fun α _ => (hinv_d μ α).fun_mul (hg_d α β))] at hpd0
    simpa only [pd_mul (hinv_d μ _) (hg_d _ β)] using hpd0
  -- Multiply by (g z)⁻¹ β ν and sum over β
  have hsum0 : ∑ β, (∑ α, (pd (fun w => (g w)⁻¹ μ α) σ z * g z α β +
      (g z)⁻¹ μ α * pd (fun w => g w α β) σ z)) * (g z)⁻¹ β ν = 0 :=
    Finset.sum_eq_zero fun β _ => by rw [hprod0 β, zero_mul]
  have hmul_r : ∀ α : Fin 4, ∑ β, g z α β * (g z)⁻¹ β ν = if α = ν then 1 else 0 := by
    intro α
    have h := Matrix.mul_nonsing_inv (g z) (isUnit_iff_ne_zero.mpr (hd z hz))
    have hent := congrFun (congrFun h α) ν
    simpa only [Matrix.mul_apply, Matrix.one_apply] using hent
  have hpart1 : ∑ β, (∑ α, pd (fun w => (g w)⁻¹ μ α) σ z * g z α β) * (g z)⁻¹ β ν =
      pd (fun w => (g w)⁻¹ μ ν) σ z := by
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    have : ∀ α, ∑ β, pd (fun w => (g w)⁻¹ μ α) σ z * (g z α β * (g z)⁻¹ β ν) =
        pd (fun w => (g w)⁻¹ μ α) σ z * (if α = ν then 1 else 0) := by
      intro α; rw [← Finset.mul_sum, hmul_r α]
    simp_rw [this]
    rw [Finset.sum_eq_single ν (fun α _ hα => by simp [hα]) (by simp)]
    simp
  have hpart2 : ∑ β, (∑ α, (g z)⁻¹ μ α * pd (fun w => g w α β) σ z) * (g z)⁻¹ β ν =
      ∑ α, ∑ β, (g z)⁻¹ μ α * pd (fun w => g w α β) σ z * (g z)⁻¹ β ν := by
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  have hsplit : (∑ β, (∑ α, pd (fun w => (g w)⁻¹ μ α) σ z * g z α β) * (g z)⁻¹ β ν) +
      (∑ β, (∑ α, (g z)⁻¹ μ α * pd (fun w => g w α β) σ z) * (g z)⁻¹ β ν) = 0 := by
    simpa only [Finset.sum_add_distrib, add_mul] using hsum0
  rw [hpart1, hpart2] at hsplit
  linarith

/-- Contravariant metric compatibility:
`∂_σ g^{μν} + ∑_ρ ({ρσ, μ} g^{ρν} + {ρσ, ν} g^{μρ}) = 0`. -/
private lemma covDeriv_inv_g_eq_zero {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt}
    (hU : IsOpen U) (hg : ∀ μ ν, ContDiffOn ℝ 2 (fun z => g z μ ν) U)
    (hsym : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ)
    (hd : ∀ z ∈ U, (g z).det ≠ 0) {z : Pt} (hz : z ∈ U) (μ ν σ : Fin 4) :
    pd (fun w => (g w)⁻¹ μ ν) σ z +
      ∑ ρ, chr23 g ρ σ μ z * (g z)⁻¹ ρ ν +
      ∑ ρ, chr23 g ρ σ ν z * (g z)⁻¹ μ ρ = 0 := by
  have hinv_sym : ∀ a b, (g z)⁻¹ a b = (g z)⁻¹ b a := by
    have htr : (g z)ᵀ = g z := by ext a b; exact hsym z hz b a
    have hi : ((g z)⁻¹)ᵀ = (g z)⁻¹ := by rw [Matrix.transpose_nonsing_inv, htr]
    intro a b; exact congrFun (congrFun hi b) a
  have hpd_sym : ∀ a b c, pd (fun w => g w a b) c z = pd (fun w => g w b a) c z := by
    intro a b c
    have hev : (fun w => g w a b) =ᶠ[𝓝 z] (fun w => g w b a) := by
      filter_upwards [hU.mem_nhds hz] with w hw; exact hsym w hw a b
    simp only [pd, hev.fderiv_eq]
  rw [pd_inv_g hU hg hd hz μ ν σ]
  simp only [chr23, gup_apply, br]
  -- Expand both sums over ρ and α; cancel the antisymmetric terms using symmetry of g⁻¹ and ∂g
  have h1 : ∑ ρ, (∑ α, (g z)⁻¹ α μ * (1 / 2 * (pd (fun y => g y ρ α) σ z + pd (fun y => g y σ α) ρ z -
      pd (fun y => g y ρ σ) α z))) * (g z)⁻¹ ρ ν =
      1 / 2 * ∑ α, ∑ β, (g z)⁻¹ μ α * (pd (fun y => g y α β) σ z + pd (fun y => g y σ α) β z -
        pd (fun y => g y β σ) α z) * (g z)⁻¹ β ν := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [hinv_sym α μ, hpd_sym β α σ]
    ring
  have h2 : ∑ ρ, (∑ α, (g z)⁻¹ α ν * (1 / 2 * (pd (fun y => g y ρ α) σ z + pd (fun y => g y σ α) ρ z -
      pd (fun y => g y ρ σ) α z))) * (g z)⁻¹ μ ρ =
      1 / 2 * ∑ α, ∑ β, (g z)⁻¹ μ α * (pd (fun y => g y α β) σ z + pd (fun y => g y σ β) α z -
        pd (fun y => g y α σ) β z) * (g z)⁻¹ β ν := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [hinv_sym β ν]
    ring
  rw [h1, h2]
  have hcomb : (1 / 2 * ∑ α, ∑ β, (g z)⁻¹ μ α * (pd (fun y => g y α β) σ z + pd (fun y => g y σ α) β z -
      pd (fun y => g y β σ) α z) * (g z)⁻¹ β ν) +
      (1 / 2 * ∑ α, ∑ β, (g z)⁻¹ μ α * (pd (fun y => g y α β) σ z + pd (fun y => g y σ β) α z -
        pd (fun y => g y α σ) β z) * (g z)⁻¹ β ν) =
      ∑ α, ∑ β, (g z)⁻¹ μ α * pd (fun y => g y α β) σ z * (g z)⁻¹ β ν := by
    rw [← mul_add, ← Finset.sum_add_distrib]
    have hinner : ∀ α, (∑ β, (g z)⁻¹ μ α * (pd (fun y => g y α β) σ z + pd (fun y => g y σ α) β z -
        pd (fun y => g y β σ) α z) * (g z)⁻¹ β ν) +
        (∑ β, (g z)⁻¹ μ α * (pd (fun y => g y α β) σ z + pd (fun y => g y σ β) α z -
          pd (fun y => g y α σ) β z) * (g z)⁻¹ β ν) =
        ∑ β, 2 * ((g z)⁻¹ μ α * pd (fun y => g y α β) σ z * (g z)⁻¹ β ν) := by
      intro α
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun β _ => ?_
      rw [hpd_sym σ α β, hpd_sym σ β α]
      ring
    simp_rw [hinner, ← Finset.mul_sum]
    ring
  linarith

set_option maxHeartbeats 1000000 in
theorem eqFlatSufficient : EqFlatSufficient := by
  intro g U y₀ hU hy₀ hg hsym hd hflat
  obtain ⟨δ, hδ, hQ_sub, A, hA_cd, hA_0, hA_pde⟩ := eqFlatParallelFrame g U y₀ hU hy₀ hg hsym hd hflat
  have hQ_eq : ({z : Pt | ∀ i, |z i - y₀ i| < δ} : Set Pt) = Metric.ball y₀ δ := by
    ext z; exact (mem_ball_iff_abs hδ).symm
  rw [hQ_eq] at hQ_sub hA_cd hA_pde
  set Q := Metric.ball y₀ δ
  have hQ_open : IsOpen Q := Metric.isOpen_ball
  -- Symmetry of Christoffel symbols makes each 1-form A^a_μ closed on Q
  have hA_closed : ∀ a, ∀ z ∈ Q, ∀ μ σ, pd (fun w => A w a μ) σ z = pd (fun w => A w a σ) μ z := by
    intro a z hz μ σ
    rw [hA_pde z hz a μ σ, hA_pde z hz a σ μ]
    refine Finset.sum_congr rfl fun ρ _ => ?_
    rw [chr23_symm_on hU hsym (hQ_sub hz) μ σ ρ]
  -- The coordinate map e : Pt → Pt by radial Poincaré integration
  obtain ⟨e, he_comp_diff⟩ : ∃ e : Pt → Pt, ∀ a, ∀ z ∈ Q, HasFDerivAt (fun w => e w a)
      (∑ μ, (A z a μ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ) z :=
    ⟨fun z a => ∫ t in (0 : ℝ)..1, ∑ μ, A (radSeg y₀ t z) a μ * (z μ - y₀ μ),
      fun a z hz => by
        have h := poincare_ball hδ (fun μ => hA_cd a μ) (hA_closed a) z hz
        exact h⟩
  let LinA : Pt → Pt →L[ℝ] Pt := fun z =>
    ContinuousLinearMap.pi fun a =>
      ∑ μ, (A z a μ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ
  have he_diff : ∀ z ∈ Q, HasFDerivAt e (LinA z) z := by
    intro z hz
    rw [hasFDerivAt_pi]
    intro a
    exact he_comp_diff a z hz
  have hjac_e : ∀ z ∈ Q, jac e z = A z := by
    intro z hz
    ext a σ
    simp only [jac, Matrix.of_apply, pd, (he_comp_diff a z hz).fderiv,
      _root_.sum_apply, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    rw [Finset.sum_eq_single σ (fun μ _ hμ => by simp [Pi.single_eq_of_ne hμ]) (by simp)]
    simp [Pi.single_eq_same]
  -- Contravariant metric constancy: Ginv z a b = ∑ μ ν, (g z)⁻¹ μ ν * A z a μ * A z b ν is constant on Q
  let Ginv : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun z =>
    Matrix.of fun a b => ∑ μ, ∑ ν, (g z)⁻¹ μ ν * A z a μ * A z b ν
  have hGinv_const : ∀ z ∈ Q, Ginv z = (g y₀)⁻¹ := by
    have hpd0 : ∀ z ∈ Q, ∀ a b σ, pd (fun w => Ginv w a b) σ z = 0 := by
      intro z hz a b σ
      have hg2 : ∀ μ ν, ContDiffOn ℝ 2 (fun w => g w μ ν) U :=
        fun μ ν => (hg μ ν).of_le (by norm_num)
      have hinv_d : ∀ μ ν, DifferentiableAt ℝ (fun w => (g w)⁻¹ μ ν) z :=
        fun μ ν => (contDiffAt_inv4 (n := 2) (fun i j => (hg2 i j).contDiffAt (hU.mem_nhds (hQ_sub hz)))
          (hd z (hQ_sub hz)) μ ν).differentiableAt (by norm_num)
      have hA_d : ∀ c μ, DifferentiableAt ℝ (fun w => A w c μ) z :=
        fun c μ => ((hA_cd c μ).contDiffAt (hQ_open.mem_nhds hz)).differentiableAt (by norm_num)
      change pd (fun w => ∑ μ, ∑ ν, (g w)⁻¹ μ ν * A w a μ * A w b ν) σ z = 0
      rw [pd_sum Finset.univ (fun μ w => ∑ ν, (g w)⁻¹ μ ν * A w a μ * A w b ν) σ z
        (fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
          ((hinv_d μ ν).fun_mul (hA_d a μ)).fun_mul (hA_d b ν))]
      have hinner : ∀ μ, pd (fun w => ∑ ν, (g w)⁻¹ μ ν * A w a μ * A w b ν) σ z =
          ∑ ν, (pd (fun w => (g w)⁻¹ μ ν) σ z * A z a μ * A z b ν +
            (g z)⁻¹ μ ν * pd (fun w => A w a μ) σ z * A z b ν +
            (g z)⁻¹ μ ν * A z a μ * pd (fun w => A w b ν) σ z) := by
        intro μ
        rw [pd_sum Finset.univ (fun ν w => (g w)⁻¹ μ ν * A w a μ * A w b ν) σ z
          (fun ν _ => ((hinv_d μ ν).fun_mul (hA_d a μ)).fun_mul (hA_d b ν))]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [pd_mul ((hinv_d μ ν).fun_mul (hA_d a μ)) (hA_d b ν), pd_mul (hinv_d μ ν) (hA_d a μ)]
        ring
      simp_rw [hinner, hA_pde z hz]
      -- Regroup sums by A z a μ * A z b ν to match covDeriv_inv_g_eq_zero
      have hterm1 : ∑ μ, ∑ ν, (g z)⁻¹ μ ν * (∑ ρ, chr23 g μ σ ρ z * A z a ρ) * A z b ν =
          ∑ μ, ∑ ν, (∑ ρ, chr23 g ρ σ μ z * (g z)⁻¹ ρ ν) * A z a μ * A z b ν := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        conv_lhs => arg 2; ext ν; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ =>
          Finset.sum_congr rfl fun ρ _ => by ring
      have hterm2 : ∑ μ, ∑ ν, (g z)⁻¹ μ ν * A z a μ * (∑ ρ, chr23 g ν σ ρ z * A z b ρ) =
          ∑ μ, ∑ ν, (∑ ρ, chr23 g ρ σ ν z * (g z)⁻¹ μ ρ) * A z a μ * A z b ν := by
        simp_rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun ρ _ => by ring
      simp only [Finset.sum_add_distrib]
      rw [hterm1, hterm2]
      have hcomb : ∀ μ ν, (pd (fun w => (g w)⁻¹ μ ν) σ z * A z a μ * A z b ν) +
          ((∑ ρ, chr23 g ρ σ μ z * (g z)⁻¹ ρ ν) * A z a μ * A z b ν) +
          ((∑ ρ, chr23 g ρ σ ν z * (g z)⁻¹ μ ρ) * A z a μ * A z b ν) =
          (pd (fun w => (g w)⁻¹ μ ν) σ z + ∑ ρ, chr23 g ρ σ μ z * (g z)⁻¹ ρ ν +
            ∑ ρ, chr23 g ρ σ ν z * (g z)⁻¹ μ ρ) * A z a μ * A z b ν := fun μ ν => by ring
      calc (∑ μ, ∑ ν, pd (fun w => (g w)⁻¹ μ ν) σ z * A z a μ * A z b ν) +
            (∑ μ, ∑ ν, (∑ ρ, chr23 g ρ σ μ z * (g z)⁻¹ ρ ν) * A z a μ * A z b ν) +
            (∑ μ, ∑ ν, (∑ ρ, chr23 g ρ σ ν z * (g z)⁻¹ μ ρ) * A z a μ * A z b ν)
          = ∑ μ, ∑ ν, ((pd (fun w => (g w)⁻¹ μ ν) σ z + ∑ ρ, chr23 g ρ σ μ z * (g z)⁻¹ ρ ν +
              ∑ ρ, chr23 g ρ σ ν z * (g z)⁻¹ μ ρ) * A z a μ * A z b ν) := by
              simp only [← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
        _ = 0 := Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun ν _ => by
              rw [covDeriv_inv_g_eq_zero hU hg2 hsym hd (hQ_sub hz) μ ν σ, zero_mul, zero_mul]
    -- Zero gradient on convex ball Q implies Ginv z = Ginv y₀
    have hg2 : ∀ μ ν, ContDiffOn ℝ 2 (fun w => g w μ ν) U := fun μ ν => (hg μ ν).of_le (by norm_num)
    intro z hz
    ext a b
    have hconst_ab : Ginv z a b = Ginv y₀ a b := by
      have hconv := convex_ball y₀ δ
      have hdiff_ab : ∀ w ∈ Q, HasFDerivAt (fun u => Ginv u a b) (0 : Pt →L[ℝ] ℝ) w := by
        intro w hw
        have hda : DifferentiableAt ℝ (fun u => Ginv u a b) w := by
          change DifferentiableAt ℝ (fun u => ∑ μ, ∑ ν, (g u)⁻¹ μ ν * A u a μ * A u b ν) w
          exact DifferentiableAt.fun_sum fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
            (((contDiffAt_inv4 (n := 2) (fun i j => (hg2 i j).contDiffAt (hU.mem_nhds (hQ_sub hw)))
              (hd w (hQ_sub hw)) μ ν).differentiableAt (by norm_num)).fun_mul
              (((hA_cd a μ).contDiffAt (hQ_open.mem_nhds hw)).differentiableAt (by norm_num))).fun_mul
              (((hA_cd b ν).contDiffAt (hQ_open.mem_nhds hw)).differentiableAt (by norm_num))
        have hfd0 : fderiv ℝ (fun u => Ginv u a b) w = (0 : Pt →L[ℝ] ℝ) := by
          ext v
          have hv : v = ∑ σ : Fin 4, (v σ) • Pi.single σ (1 : ℝ) := by
            ext i; simp [Finset.sum_apply, Pi.single_apply]
          rw [hv, map_sum]
          exact Finset.sum_eq_zero fun σ _ => by
            rw [map_smul, show fderiv ℝ (fun u => Ginv u a b) w (Pi.single σ 1) = 0 from hpd0 w hw a b σ,
              smul_zero]
        simpa only [hfd0] using hda.hasFDerivAt
      exact hconv.is_const_of_fderivWithin_eq_zero
        (fun w hw => (hdiff_ab w hw).differentiableAt.differentiableWithinAt)
        (fun w hw => by
          rw [fderivWithin_of_isOpen hQ_open hw, (hdiff_ab w hw).fderiv])
        hz (Metric.mem_ball_self hδ)
    rw [hconst_ab]
    simp only [Ginv, Matrix.of_apply, hA_0, Matrix.one_apply]
    rw [Finset.sum_eq_single a (fun μ _ hμ => by simp [Ne.symm hμ]) (by simp)]
    rw [Finset.sum_eq_single b (fun ν _ hν => by simp [Ne.symm hν]) (by simp)]
    simp
  -- Matrix inversion: A z * (g z)⁻¹ * (A z)ᵀ = (g y₀)⁻¹ implies cov2 (A z) (g z) = g y₀!
  have hcov2_const : ∀ z ∈ Q, Matrix.of (cov2 (A z) (g z)) = g y₀ := by
    intro z hz
    have hmat : A z * (g z)⁻¹ * (A z)ᵀ = (g y₀)⁻¹ := by
      ext a b
      have h1 := congrFun (congrFun (hGinv_const z hz) a) b
      simp only [Ginv, Matrix.of_apply] at h1
      rw [← h1, Matrix.mul_apply]
      simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
    have hdet_y0 : ((g y₀)⁻¹).det ≠ 0 := by
      rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
      exact inv_ne_zero (hd y₀ hy₀)
    have hdet_A : (A z).det ≠ 0 := by
      intro h0
      have hdet_lhs : (A z * (g z)⁻¹ * (A z)ᵀ).det = 0 := by
        simp [Matrix.det_mul, h0]
      rw [hmat] at hdet_lhs
      exact hdet_y0 hdet_lhs
    have hA_unit : IsUnit (A z).det := isUnit_iff_ne_zero.mpr hdet_A
    have hAT_unit : IsUnit ((A z)ᵀ).det := by rw [Matrix.det_transpose]; exact hA_unit
    have hg_unit : IsUnit (g z).det := isUnit_iff_ne_zero.mpr (hd z (hQ_sub hz))
    have hgy0_unit : IsUnit (g y₀).det := isUnit_iff_ne_zero.mpr (hd y₀ hy₀)
    have hinv_mat : ((A z)⁻¹)ᵀ * g z * (A z)⁻¹ = g y₀ := by
      have hmul : (((A z)⁻¹)ᵀ * g z * (A z)⁻¹) * (A z * (g z)⁻¹ * (A z)ᵀ) = 1 := by
        calc (((A z)⁻¹)ᵀ * g z * (A z)⁻¹) * (A z * (g z)⁻¹ * (A z)ᵀ)
            = ((A z)⁻¹)ᵀ * g z * ((A z)⁻¹ * A z) * (g z)⁻¹ * (A z)ᵀ := by simp only [Matrix.mul_assoc]
          _ = ((A z)⁻¹)ᵀ * (g z * (g z)⁻¹) * (A z)ᵀ := by
              rw [Matrix.nonsing_inv_mul _ hA_unit, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = ((A z)⁻¹)ᵀ * (A z)ᵀ := by rw [Matrix.mul_nonsing_inv _ hg_unit, Matrix.mul_one]
          _ = (A z * (A z)⁻¹)ᵀ := by rw [Matrix.transpose_mul]
          _ = 1 := by rw [Matrix.mul_nonsing_inv _ hA_unit, Matrix.transpose_one]
      have hmul2 : (((A z)⁻¹)ᵀ * g z * (A z)⁻¹) * (g y₀)⁻¹ = 1 := by rwa [hmat] at hmul
      calc ((A z)⁻¹)ᵀ * g z * (A z)⁻¹
          = (((A z)⁻¹)ᵀ * g z * (A z)⁻¹) * ((g y₀)⁻¹ * g y₀) := by
              rw [Matrix.nonsing_inv_mul _ hgy0_unit, Matrix.mul_one]
        _ = ((((A z)⁻¹)ᵀ * g z * (A z)⁻¹) * (g y₀)⁻¹) * g y₀ := by simp only [Matrix.mul_assoc]
        _ = g y₀ := by rw [hmul2, Matrix.one_mul]
    ext σ τ
    have hent := congrFun (congrFun hinv_mat σ) τ
    rw [← hent]
    simp only [Matrix.of_apply, cov2, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  -- Inverse Function Theorem at y₀ where fderiv e y₀ = id (since A y₀ = 1)
  have he_cd2 : ContDiffOn ℝ 2 e Q := by
    refine contDiffOn_pi.mpr fun a => ?_
    rw [show (2 : WithTop ℕ∞) = (1 : ℕ) + 1 by norm_num,
        contDiffOn_succ_iff_fderiv_of_isOpen hQ_open]
    refine ⟨fun z hz => (he_comp_diff a z hz).differentiableAt.differentiableWithinAt,
      fun h => by norm_num at h, ?_⟩
    have hcd1 : ContDiffOn ℝ 1 (fun z => ∑ μ, (A z a μ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ) Q :=
      ContDiffOn.sum fun μ _ => ((hA_cd a μ).of_le (by norm_num)).smul contDiffOn_const
    exact hcd1.congr fun z hz => (he_comp_diff a z hz).fderiv
  have he_at : ContDiffAt ℝ 2 e y₀ := he_cd2.contDiffAt (hQ_open.mem_nhds (Metric.mem_ball_self hδ))
  have hLin_y0 : LinA y₀ = ContinuousLinearMap.id ℝ Pt := by
    ext v a
    simp only [LinA, ContinuousLinearMap.pi_apply, _root_.sum_apply,
      _root_.smul_apply, ContinuousLinearMap.proj_apply, ContinuousLinearMap.id_apply,
      hA_0, Matrix.one_apply, smul_eq_mul]
    rw [Finset.sum_eq_single a (fun μ _ hμ => by simp [Ne.symm hμ]) (by simp)]
    simp
  have hstrict : HasStrictFDerivAt e (ContinuousLinearEquiv.refl ℝ Pt : Pt →L[ℝ] Pt) y₀ := by
    have h1 := he_at.hasStrictFDerivAt' (he_diff y₀ (Metric.mem_ball_self hδ)) (by norm_num)
    rw [hLin_y0] at h1
    exact h1
  let e_loc := hstrict.toOpenPartialHomeomorph e
  have hsymm_loc : ContDiffAt ℝ 2 e_loc.symm (e y₀) :=
    he_at.to_localInverse (f' := ContinuousLinearEquiv.refl ℝ Pt) hstrict.hasFDerivAt (by norm_num)
  obtain ⟨W, hW_mem, hW_cd⟩ := hsymm_loc.contDiffOn (m := 2) (by norm_num) (by simp)
  obtain ⟨W₀, hW₀_sub, hW₀_open, hyW₀⟩ := mem_nhds_iff.mp hW_mem
  let V : Set Pt := (e_loc.source ∩ e_loc ⁻¹' W₀) ∩ Q
  have hV_isOpen : IsOpen V :=
    (e_loc.continuousOn_toFun.isOpen_inter_preimage e_loc.open_source hW₀_open).inter hQ_open
  let e_fin := e_loc.restrOpen V hV_isOpen
  have hy₀_src : y₀ ∈ e_fin.source := by
    refine ⟨hstrict.mem_toOpenPartialHomeomorph_source, ⟨⟨hstrict.mem_toOpenPartialHomeomorph_source, ?_⟩, Metric.mem_ball_self hδ⟩⟩
    exact hyW₀
  have hsrc_sub_Q : e_fin.source ⊆ Q := fun z hz => hz.2.2
  have hsrc_sub_U : e_fin.source ⊆ U := hsrc_sub_Q.trans hQ_sub
  have he_fin_cd : ContDiffOn ℝ 2 e_fin e_fin.source := he_cd2.mono hsrc_sub_Q
  have he_fin_symm_cd : ContDiffOn ℝ 2 e_fin.symm e_fin.target := by
    refine (hW_cd.mono hW₀_sub).mono ?_
    intro w hw
    have hms := e_fin.map_target hw
    have hmemW : e_loc (e_loc.symm w) ∈ W₀ := hms.2.1.2
    rwa [e_loc.right_inv hw.1] at hmemW
  refine ⟨e_fin, hy₀_src, hsrc_sub_U, he_fin_cd, he_fin_symm_cd, ?_, ?_⟩
  · have hjac_eq : jac e_fin y₀ = jac e y₀ := by
      ext a σ
      have hev : (fun w => e_fin w a) =ᶠ[𝓝 y₀] (fun w => e w a) := by
        filter_upwards [e_fin.open_source.mem_nhds hy₀_src] with w hw; rfl
      simp only [jac, Matrix.of_apply, pd, hev.fderiv_eq]
    rw [hjac_eq, hjac_e y₀ (Metric.mem_ball_self hδ), hA_0]
  · intro z hz
    have hjac_eq : jac e_fin z = jac e z := by
      ext a σ
      have hev : (fun w => e_fin w a) =ᶠ[𝓝 z] (fun w => e w a) := by
        filter_upwards [e_fin.open_source.mem_nhds hz] with w hw; rfl
      simp only [jac, Matrix.of_apply, pd, hev.fderiv_eq]
    rw [hjac_eq, hjac_e z (hsrc_sub_Q hz)]
    exact hcov2_const z (hsrc_sub_Q hz)

end PoincareAndDiffeo

end Einstein1916.Grundlage
