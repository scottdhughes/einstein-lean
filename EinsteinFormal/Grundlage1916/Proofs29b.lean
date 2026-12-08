import EinsteinFormal.Grundlage1916.Proofs26
import EinsteinFormal.Grundlage1916.Proofs29
import EinsteinFormal.Grundlage1916.Statements29b

/-!
# Proofs: geodesic existence in every direction and local diffeomorphism of `EqNoRelations`, leg 29b

Proves `EinsteinFormal.Grundlage1916.Statements29b`: `eqGeodesicInDirection`, `eq25RouteUnconditional`,
and `eqNoRelationsDiffeo`.
-/

namespace Einstein1916.Grundlage

open Matrix Finset Set Filter Topology
open Einstein1915.Nov4 (Pt pd br)
open scoped ContDiff

/-! ## 1. Globally C² local geodesic in every timelike direction -/

private lemma continuousOn_chr23 {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt}
    (hU : IsOpen U) (hg : ∀ μ ν, ContDiffOn ℝ 2 (fun z => g z μ ν) U)
    (hdet : ∀ z ∈ U, (g z).det ≠ 0) (μ ν τ : Fin 4) :
    ContinuousOn (chr23 g μ ν τ) U := fun z hz =>
  (contDiffAt_chr23 (fun a b => (hg a b).contDiffAt (hU.mem_nhds hz)) (hdet z hz) μ ν τ).continuousAt.continuousWithinAt

theorem eqGeodesicInDirection : EqGeodesicInDirection := by
  intro g U y v hU hy hg hsym hdet hv
  have hgAt : ∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) y :=
    fun μ ν => (hg μ ν).contDiffAt (hU.mem_nhds hy)
  obtain ⟨x₀, ε₀, hε₀, hx0, hdx0, hsol⟩ := eqDetermines.1 g y v hgAt (hdet y hy)
  -- Shrink interval so x₀ maps into U
  have hx₀_cont : ContinuousOn x₀ (Ioo (-ε₀) ε₀) :=
    fun s hs => (hsol s hs).1.continuousAt.continuousWithinAt
  have hpre : x₀ ⁻¹' U ∩ Ioo (-ε₀) ε₀ ∈ 𝓝 (0 : ℝ) := by
    have hopen_ioo : IsOpen (Ioo (-ε₀) ε₀) := isOpen_Ioo
    have h0_mem : (0 : ℝ) ∈ Ioo (-ε₀) ε₀ := ⟨by linarith, hε₀⟩
    have hcont0 : ContinuousAt x₀ 0 := (hsol 0 h0_mem).1.continuousAt
    have hU0 : x₀ ⁻¹' U ∈ 𝓝 (0 : ℝ) := hcont0.preimage_mem_nhds (by rw [hx0]; exact hU.mem_nhds hy)
    exact Filter.inter_mem hU0 (hopen_ioo.mem_nhds h0_mem)
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hpre
  set δ := r / 4 with hδ_def
  have hδ_pos : 0 < δ := by positivity
  have h2δ_sub : ∀ s : ℝ, |s| < 2 * δ → x₀ s ∈ U ∧ s ∈ Ioo (-ε₀) ε₀ := by
    intro s hs
    have hball : s ∈ Metric.ball (0 : ℝ) r := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]; linarith
    exact hr_sub hball
  -- x₀ is C² on Ioo (-(2 * δ)) (2 * δ)
  have hx₀_c2 : ContDiffOn ℝ 2 x₀ (Ioo (-(2 * δ)) (2 * δ)) := by
    have h2eq : (2 : WithTop ℕ∞) = (1 : ℕ) + 1 := rfl
    have h1eq : ((1 : ℕ) : WithTop ℕ∞) = (0 : ℕ) + 1 := rfl
    rw [h2eq, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun s hs => (hsol s (h2δ_sub s (abs_lt.mpr hs)).2).1.differentiableWithinAt, by simp, ?_⟩
    rw [h1eq, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun s hs => (hsol s (h2δ_sub s (abs_lt.mpr hs)).2).2.1.differentiableWithinAt, by simp, ?_⟩
    rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiffOn_zero]
    -- deriv (deriv x₀) agrees on Ioo (-(2 * δ)) (2 * δ) with s ↦ rhs46 g (x₀ s) (deriv x₀ s), which is continuous
    have hcont_rhs : ContinuousOn (fun s => rhs46 g (x₀ s) (deriv x₀ s)) (Ioo (-(2 * δ)) (2 * δ)) := by
      rw [continuousOn_pi]
      intro τ
      unfold rhs46 Gam45
      refine continuousOn_finsetSum _ fun μ _ => continuousOn_finsetSum _ fun ν _ => ?_
      have hchr : ContinuousOn (fun s => -chr23 g μ ν τ (x₀ s)) (Ioo (-(2 * δ)) (2 * δ)) :=
        (continuousOn_chr23 hU hg hdet μ ν τ).neg.comp
          (fun s hs => (hsol s (h2δ_sub s (abs_lt.mpr hs)).2).1.continuousAt.continuousWithinAt)
          (fun s hs => (h2δ_sub s (abs_lt.mpr hs)).1)
      have hdx_cont : ContinuousOn (deriv x₀) (Ioo (-(2 * δ)) (2 * δ)) :=
        fun s hs => (hsol s (h2δ_sub s (abs_lt.mpr hs)).2).2.1.continuousAt.continuousWithinAt
      exact (hchr.mul ((continuous_apply μ).comp_continuousOn hdx_cont)).mul
        ((continuous_apply ν).comp_continuousOn hdx_cont)
    refine hcont_rhs.congr fun s hs => ?_
    ext τ
    exact (hsol s (h2δ_sub s (abs_lt.mpr hs)).2).2.2 τ
  -- Smooth bump cutoff supported inside (-3δ/2, 3δ/2) and equal to 1 on [-δ, δ]
  let b : ContDiffBump (0 : ℝ) := ⟨δ, 3 * δ / 2, hδ_pos, by linarith⟩
  let x : ℝ → Pt := fun s => if |s| < 2 * δ then b s • x₀ s else 0
  have hx_eq_on : ∀ s ∈ Ioo (-δ) δ, x s = x₀ s := by
    intro s hs
    have habs : |s| < δ := abs_lt.mpr hs
    have hmem_in : s ∈ Metric.closedBall (0 : ℝ) b.rIn := by
      rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact habs.le
    simp only [x, show |s| < 2 * δ by linarith, ↓reduceIte, b.one_of_mem_closedBall hmem_in, one_smul]
  have hx_ev : ∀ s ∈ Icc (-(δ / 2)) (δ / 2), x =ᶠ[𝓝 s] x₀ := by
    intro s hs
    filter_upwards [isOpen_Ioo.mem_nhds (show s ∈ Ioo (-δ) δ from ⟨by linarith [hs.1], by linarith [hs.2]⟩)]
      with t ht
    exact hx_eq_on t ht
  have hx_c2 : ContDiff ℝ 2 x := by
    rw [contDiff_iff_contDiffAt]
    intro s
    by_cases hs : |s| < 7 * δ / 4
    · have hopen_lt : IsOpen {t : ℝ | |t| < 2 * δ} := isOpen_lt continuous_abs continuous_const
      have hev : x =ᶠ[𝓝 s] fun t => b t • x₀ t := by
        filter_upwards [hopen_lt.mem_nhds (by linarith : |s| < 2 * δ)] with t ht
        simp only [x, ht, ↓reduceIte]
      have hb_c2 : ContDiffAt ℝ 2 (b : ℝ → ℝ) s := (b.contDiff (n := (2 : ℕ∞))).contDiffAt
      have hx₀_at : ContDiffAt ℝ 2 x₀ s :=
        hx₀_c2.contDiffAt (isOpen_Ioo.mem_nhds (abs_lt.mp (by linarith : |s| < 2 * δ)))
      exact (hb_c2.smul hx₀_at).congr_of_eventuallyEq hev
    · have hgt : 3 * δ / 2 < |s| := by linarith [not_lt.mp hs]
      have hopen_gt : IsOpen {t : ℝ | 3 * δ / 2 < |t|} := isOpen_lt continuous_const continuous_abs
      have hev : x =ᶠ[𝓝 s] fun _ => (0 : Pt) := by
        filter_upwards [hopen_gt.mem_nhds hgt] with t ht
        have hnot : t ∉ Metric.ball (0 : ℝ) b.rOut := by
          rw [Metric.mem_ball, Real.dist_eq, sub_zero, not_lt]; exact ht.le
        have hb0 : b t = 0 := b.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact ht.le)
        by_cases ht2 : |t| < 2 * δ
        · simp only [x, ht2, ↓reduceIte, hb0, zero_smul]
        · simp only [x, ht2, ↓reduceIte]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  -- Arc length conservation on Ioo (-(2 * δ)) (2 * δ)
  have harc : ∀ s ∈ Ioo (-(2 * δ)) (2 * δ), wsq g x₀ s = 1 := by
    intro s hs
    have h0mem : (0 : ℝ) ∈ Ioo (-(2 * δ)) (2 * δ) := ⟨by linarith, by linarith⟩
    have hcons := eqArcConserved g U x₀ (-(2 * δ)) (2 * δ) hU
      (fun μ ν => (hg μ ν).of_le (by norm_num)) hsym hdet
      (fun t ht => ⟨(h2δ_sub t (abs_lt.mpr ht)).1, hsol t (h2δ_sub t (abs_lt.mpr ht)).2⟩)
      s hs 0 h0mem
    rw [hcons]
    unfold wsq
    rw [hx0, hdx0]
    exact hv
  refine ⟨x, hx_c2, ?_, ?_, δ / 2, by positivity, ?_⟩
  · exact (hx_eq_on 0 ⟨by linarith, hδ_pos⟩).trans hx0
  · rw [(hx_ev 0 ⟨by linarith, by linarith⟩).deriv_eq, hdx0]
  · intro s hs
    have hs_ioo : s ∈ Ioo (-(2 * δ)) (2 * δ) := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hev := hx_ev s hs
    have hxs : x s = x₀ s := hev.self_of_nhds
    have hdx : deriv x s = deriv x₀ s := hev.deriv_eq
    have hddx : deriv (deriv x) s = deriv (deriv x₀) s := by
      have hevd : deriv x =ᶠ[𝓝 s] deriv x₀ := by
        filter_upwards [hev.eventually_nhds] with t ht
        exact Filter.EventuallyEq.deriv_eq ht
      exact hevd.deriv_eq
    refine ⟨?_, ?_, ?_⟩
    · rw [hxs]; exact (h2δ_sub s (abs_lt.mpr hs_ioo)).1
    · unfold dsdl
      have hw : wsq g x s = wsq g x₀ s := by unfold wsq; rw [hxs, hdx]
      rw [hw, harc s hs_ioo, Real.sqrt_one]
    · have hm46 : Motion46 g x s := by
        intro τ
        rw [hddx, hxs, hdx]
        exact (hsol s (h2δ_sub s (abs_lt.mpr hs_ioo)).2).2.2 τ
      exact (eq46 g x s).mp hm46

theorem eq25RouteUnconditional : Eq25RouteUnconditional := by
  intro g g' e φ φ' U y he he' hg' hφ' hU hy hg hsym hdet hφ hv₀
  exact eq25Route g g' e φ φ' U y he he' hg' hφ' hU hy
    (fun μ ν => (hg μ ν).of_le (by norm_num)) hsym hdet hφ hv₀
    (fun v hv => eqGeodesicInDirection g U y v hU hy hg hsym hdet hv)

/-! ## 2. Local diffeomorphism of `EqNoRelations` via the Inverse Function Theorem -/

theorem eqNoRelationsDiffeo : EqNoRelationsDiffeo := by
  intro y M D hM hD
  obtain ⟨φ, hφ_smooth, hjac, hpull, hpd⟩ := eqNoRelations y M D hM hD
  have hφ_at : ContDiffAt ℝ ∞ φ y := hφ_smooth.contDiffAt
  -- Identify fderiv ℝ φ y with Matrix.toLin' M, which is invertible since M.det ≠ 0
  have hMinv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr hM)
  have hMinv' : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hM)
  let Llin : Pt ≃ₗ[ℝ] Pt :=
    LinearEquiv.ofLinearMap (Matrix.toLin' M) (Matrix.toLin' M⁻¹)
      (by rw [← Matrix.toLin'_mul, hMinv, Matrix.toLin'_one])
      (by rw [← Matrix.toLin'_mul, hMinv', Matrix.toLin'_one])
  let L : Pt ≃L[ℝ] Pt := Llin.toContinuousLinearEquiv
  have hfderiv_eq : HasFDerivAt φ (L : Pt →L[ℝ] Pt) y := by
    have hdiff : DifferentiableAt ℝ φ y := hφ_at.differentiableAt (by simp)
    have heq : fderiv ℝ φ y = (L : Pt →L[ℝ] Pt) := by
      ext v i
      have hcoord : (fderiv ℝ φ y v) i = ∑ j : Fin 4, jac φ y i j * v j := by
        let pr : Pt →L[ℝ] ℝ := ContinuousLinearMap.proj i
        have hcomp : fderiv ℝ (fun z : Pt => φ z i) y = pr.comp (fderiv ℝ φ y) :=
          (pr.hasFDerivAt.comp y hdiff.hasFDerivAt).fderiv
        have hv_sum : v = ∑ j : Fin 4, v j • (Pi.single j 1 : Pt) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        calc (fderiv ℝ φ y v) i
            = fderiv ℝ (fun z : Pt => φ z i) y v := by rw [hcomp]; rfl
          _ = fderiv ℝ (fun z : Pt => φ z i) y (∑ j : Fin 4, v j • (Pi.single j 1 : Pt)) := by rw [← hv_sum]
          _ = ∑ j : Fin 4, v j * pd (fun z : Pt => φ z i) j y := by
              rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
              rw [map_smul, smul_eq_mul]; rfl
          _ = ∑ j : Fin 4, jac φ y i j * v j := by
              refine Finset.sum_congr rfl fun j _ => ?_; simp only [jac, Matrix.of_apply, mul_comm]
      rw [hcoord, hjac]
      change ∑ j : Fin 4, M i j * v j = (M.mulVec v) i
      rfl
    rw [← heq]
    exact hdiff.hasFDerivAt
  -- Apply Mathlib's ContDiffAt inverse function theorem
  let e₀ : OpenPartialHomeomorph Pt Pt := hφ_at.toOpenPartialHomeomorph φ hfderiv_eq (by simp)
  have hy_src : y ∈ e₀.source := hφ_at.mem_toOpenPartialHomeomorph_source hfderiv_eq (by simp)
  -- Restrict to the open subset V = {z ∈ e₀.source | (jac φ z).det ≠ 0} so e.symm is C^∞ on ALL of e.target!
  have hjac_cont : Continuous (fun z : Pt => (jac φ z).det) := by
    rw [continuous_iff_continuousAt]
    intro z
    have hcd : ∀ i j : Fin 4, ContDiffAt ℝ 0 (fun u : Pt => jac φ u i j) z := by
      intro i j
      show ContDiffAt ℝ 0 (fun u : Pt => fderiv ℝ (fun w : Pt => φ w i) u (Pi.single j 1)) z
      have hci : ContDiffAt ℝ ∞ (fun w : Pt => φ w i) z := contDiffAt_pi.mp hφ_smooth.contDiffAt i
      exact (hci.fderiv_right (m := 0) (by simp)).clm_apply contDiffAt_const
    exact (contDiffAt_det4 hcd).continuousAt
  let V : Set Pt := e₀.source ∩ {z : Pt | (jac φ z).det ≠ 0}
  have hV_open : IsOpen V := e₀.open_source.inter (isOpen_ne.preimage hjac_cont)
  have hy_V : y ∈ V := ⟨hy_src, by change (jac φ y).det ≠ 0; rw [hjac]; exact hM⟩
  let e : OpenPartialHomeomorph Pt Pt := e₀.restrOpen V hV_open
  have he_coe : (e : Pt → Pt) = φ := rfl
  have he_src : e.source = V := by
    simp only [e, OpenPartialHomeomorph.restrOpen_source, V]
    exact Set.inter_eq_right.mpr Set.inter_subset_left
  refine ⟨e, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [he_src]; exact hy_V
  · rw [he_coe]; exact hφ_smooth.contDiffOn
  · -- Show e.symm is C^∞ at every w ∈ e.target
    intro w hw
    have hz_mem : e.symm w ∈ e.source := e.map_target hw
    have hz_V : e.symm w ∈ V := he_src ▸ hz_mem
    set z := e.symm w
    have hdet_z : (jac φ z).det ≠ 0 := hz_V.2
    have hMz : jac φ z * (jac φ z)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hdet_z)
    have hMz' : (jac φ z)⁻¹ * jac φ z = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hdet_z)
    let Lz : Pt ≃L[ℝ] Pt :=
      (LinearEquiv.ofLinearMap (Matrix.toLin' (jac φ z)) (Matrix.toLin' (jac φ z)⁻¹)
        (by rw [← Matrix.toLin'_mul, hMz, Matrix.toLin'_one])
        (by rw [← Matrix.toLin'_mul, hMz', Matrix.toLin'_one])).toContinuousLinearEquiv
    have hfz : HasFDerivAt (e : Pt → Pt) (Lz : Pt →L[ℝ] Pt) z := by
      rw [he_coe]
      have hdiff : DifferentiableAt ℝ φ z := hφ_smooth.contDiffAt.differentiableAt (by simp)
      have heq : fderiv ℝ φ z = (Lz : Pt →L[ℝ] Pt) := by
        ext v i
        let pr : Pt →L[ℝ] ℝ := ContinuousLinearMap.proj i
        have hcomp : fderiv ℝ (fun u : Pt => φ u i) z = pr.comp (fderiv ℝ φ z) :=
          (pr.hasFDerivAt.comp z hdiff.hasFDerivAt).fderiv
        have hv_sum : v = ∑ j : Fin 4, v j • (Pi.single j 1 : Pt) := by
          ext k; simp [Finset.sum_apply, Pi.single_apply]
        calc (fderiv ℝ φ z v) i
            = fderiv ℝ (fun u : Pt => φ u i) z v := by rw [hcomp]; rfl
          _ = fderiv ℝ (fun u : Pt => φ u i) z (∑ j : Fin 4, v j • (Pi.single j 1 : Pt)) := by rw [← hv_sum]
          _ = ∑ j : Fin 4, v j * pd (fun u : Pt => φ u i) j z := by
              rw [map_sum]; refine Finset.sum_congr rfl fun j _ => ?_
              rw [map_smul, smul_eq_mul]; rfl
          _ = ∑ j : Fin 4, jac φ z i j * v j := by
              refine Finset.sum_congr rfl fun j _ => ?_; simp only [jac, Matrix.of_apply, mul_comm]
      rw [← heq]; exact hdiff.hasFDerivAt
    exact (e.contDiffAt_symm hw hfz (by rw [he_coe]; exact hφ_smooth.contDiffAt)).contDiffWithinAt
  · rw [he_coe]; exact hjac
  · rw [he_coe]; exact hpull
  · rw [he_coe]; exact hpd

end Einstein1916.Grundlage
