import EinsteinFormal.Core.ArithCongr
import EinsteinFormal.Hamilton1916.Statements51c
import EinsteinFormal.Hamilton1916.Proofs51b
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Proofs: Integral variational Euler–Lagrange derivations (1916 *Hamilton*), leg 51c

Proves `EqEulerLagrangeIntegral` and `EqHamiltonIntegralGstar` of `EinsteinFormal.Hamilton1916.Statements51c`.

Proof outline:
1. Fundamental lemma of the calculus of variations (`duBois_reymond_pt`) on an open subset `U ⊆ ℝ⁴`
   via Mathlib's `ContDiffBump`.
2. `eqEulerLagrangeIntegral`:
   * Pointwise `ε`-derivative of `L(q + ε η, ∂(q + ε η))` along the coordinate basis of `(Fin m → ℝ) × (Fin 4 → Fin m → ℝ)`.
   * Compactly supported dominated differentiation under the 4D Lebesgue integral
     (`hasDerivAt_integral_of_dominated_loc_of_deriv_le`).
   * 4D integration by parts using `ja_integral_pd_eq_zero` from `Proofs51.lean`, yielding
     `∫ ∑_i eulerLagrange L q i x * η x i`.
   * Equivalence with `eulerLagrange L q i x = 0` on `U` via `duBois_reymond_pt`.
3. `eqHamiltonIntegralGstar`:
   * `C¹` smoothness of `GsG κ lam` on `{(G, D) | G.det < 0}` giving continuity of `dFg` and `dFd`.
   * Uniform negative-determinant margin `δ₀ > 0` on the compact set `tsupport h ⊆ U`, pointwise
     derivative via `hasDerivAt_GsG_line`, dominated differentiation under the 4D integral, and 4D
     integration by parts using `jg_dFd_contDiffAt` and `ja_integral_pd_eq_zero`, yielding
     `− ∫ ∑_{μ,ν} E7 κ lam g μ ν x * h x μ ν`.
   * Equivalence with Einstein's field equations `(7)` (`E7 κ lam g μ ν x = m μ ν x`) by testing
     against symmetric bump variations `h x = φ x • symE μ₀ ν₀` and applying `duBois_reymond_pt`.
-/

set_option autoImplicit false

namespace Einstein1916.Hamilton

open Matrix Finset MeasureTheory Filter Topology Set
open Einstein1915.Nov4 (Pt pd pd_add pd_mul pd_sum pd_eq_of_eventuallyEq)
open Einstein1916.Grundlage (gup sqrtg gup_symm)
open Einstein1918.Energiesatz (sG PG GsG chrG gupd)

/-! ## 1. Fundamental lemma of the calculus of variations on `ℝ⁴` -/

section DuBoisReymond

private lemma duBois_reymond_nonneg {f : Pt → ℝ} {U : Set Pt} (hU : IsOpen U)
    (hf : ContinuousOn f U)
    (hzero : ∀ φ : Pt → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, f x * φ x = 0)
    {x₀ : Pt} (hx₀ : x₀ ∈ U) (hpos : 0 < f x₀) : False := by
  have hmemU : U ∈ 𝓝 x₀ := hU.mem_nhds hx₀
  have hmemf : {x | f x₀ / 2 < f x} ∈ 𝓝 x₀ := by
    have hcont : ContinuousAt f x₀ := (hf x₀ hx₀).continuousAt hmemU
    exact hcont.preimage_mem_nhds (lt_mem_nhds (half_lt_self hpos))
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hmemU hmemf)
  let b : ContDiffBump x₀ := ⟨r / 4, r / 2, by linarith, by linarith⟩
  have hball_sub : Metric.closedBall x₀ (r / 2) ⊆ Metric.ball x₀ r :=
    Metric.closedBall_subset_ball (by linarith)
  have htsupp_sub : tsupport (b : Pt → ℝ) ⊆ U := by
    rw [b.tsupport_eq]
    exact fun x hx => (hsub (hball_sub hx)).1
  have hint0 : ∫ x, f x * b x = 0 := hzero b b.contDiff b.hasCompactSupport htsupp_sub
  have hprod_cont : Continuous (fun x : Pt => f x * b x) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hx : x ∈ U
    · exact ((hf x hx).continuousAt (hU.mem_nhds hx)).mul b.continuous.continuousAt
    · have hnot : x ∉ tsupport (b : Pt → ℝ) := fun h => hx (htsupp_sub h)
      have hev : (fun z => f z * b z) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
        filter_upwards [(isClosed_tsupport (b : Pt → ℝ)).isOpen_compl.mem_nhds hnot] with z hz
        rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
      exact (continuousAt_const (y := (0 : ℝ))).congr hev.symm
  have hprod_supp : HasCompactSupport (fun x : Pt => f x * b x) := b.hasCompactSupport.mul_left
  have hprod_int : Integrable (fun x : Pt => f x * b x) volume :=
    hprod_cont.integrable_of_hasCompactSupport hprod_supp
  have hprod_nn : ∀ x : Pt, 0 ≤ f x * b x := by
    intro x
    by_cases hx : x ∈ Metric.closedBall x₀ (r / 2)
    · have hf_ge : f x₀ / 2 < f x := (hsub (hball_sub hx)).2
      exact mul_nonneg (by linarith) b.nonneg
    · have hbx : b x = 0 := by
        apply image_eq_zero_of_notMem_tsupport
        rwa [b.tsupport_eq]
      rw [hbx, mul_zero]
  have hset_le : ∫ x in Metric.closedBall x₀ (r / 4), f x * b x ≤ ∫ x, f x * b x :=
    setIntegral_le_integral hprod_int (ae_of_all _ hprod_nn)
  have hlow : ∫ x in Metric.closedBall x₀ (r / 4), (f x₀ / 2) ≤
      ∫ x in Metric.closedBall x₀ (r / 4), f x * b x := by
    have hc_int : IntegrableOn (fun _ : Pt => f x₀ / 2) (Metric.closedBall x₀ (r / 4)) volume :=
      integrableOn_const (hs := (isCompact_closedBall x₀ (r / 4)).measure_lt_top.ne)
    refine setIntegral_mono_on hc_int hprod_int.integrableOn measurableSet_closedBall fun x hx => ?_
    have hbx : b x = 1 := b.one_of_mem_closedBall hx
    have hx_big : x ∈ Metric.ball x₀ r := hball_sub (Metric.closedBall_subset_closedBall (by linarith) hx)
    have hf_ge : f x₀ / 2 < f x := (hsub hx_big).2
    rw [hbx, mul_one]; exact hf_ge.le
  have hconst_int : ∫ _ in Metric.closedBall x₀ (r / 4), (f x₀ / 2) =
      (volume (Metric.closedBall x₀ (r / 4))).toReal * (f x₀ / 2) := by
    rw [setIntegral_const, smul_eq_mul, Measure.real]
  have hvol_pos : 0 < (volume (Metric.closedBall x₀ (r / 4))).toReal :=
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume x₀ (by linarith)).ne'
      (isCompact_closedBall x₀ (r / 4)).measure_lt_top.ne
  have hpos_prod : 0 < (volume (Metric.closedBall x₀ (r / 4))).toReal * (f x₀ / 2) :=
    mul_pos hvol_pos (half_pos hpos)
  linarith

private lemma duBois_reymond_pt {f : Pt → ℝ} {U : Set Pt} (hU : IsOpen U)
    (hf : ContinuousOn f U)
    (hzero : ∀ φ : Pt → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U →
      ∫ x, f x * φ x = 0) :
    ∀ x ∈ U, f x = 0 := by
  intro x₀ hx₀
  by_contra hne
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · refine duBois_reymond_nonneg (f := fun x => -f x) hU hf.neg ?_ hx₀ (neg_pos.mpr hneg)
    intro φ hφ hc hs
    have : (fun x => -f x * φ x) = fun x => -(f x * φ x) := funext fun x => by ring
    rw [this, integral_neg, hzero φ hφ hc hs, neg_zero]
  · exact duBois_reymond_nonneg hU hf hzero hx₀ hpos

end DuBoisReymond

/-! ## 2. General first-order integral Euler–Lagrange theorem (`EqEulerLagrangeIntegral`) -/

section GeneralEL

private lemma tsupport_pd_subset {f : Pt → ℝ} (c : Fin 4) :
    tsupport (pd f c) ⊆ tsupport f :=
  tsupport_fderiv_apply_subset ℝ (Pi.single c 1)

private lemma jetQ_zero_of_notMem_tsupport {m : ℕ} {η : Pt → Fin m → ℝ} {x : Pt}
    (hx : x ∉ tsupport η) : jetQ η x = 0 := by
  funext α i
  have hnot : x ∉ tsupport (fun z => η z i) := fun h =>
    hx (tsupport_comp_subset (g := fun v : Fin m → ℝ => v i) rfl η h)
  change pd (fun z => η z i) α x = 0
  exact image_eq_zero_of_notMem_tsupport (fun h => hnot (tsupport_pd_subset α h))

private lemma contDiff_jetQ {m : ℕ} {q : Pt → Fin m → ℝ} {n : ℕ∞}
    (hq : ContDiff ℝ (n + 1) q) : ContDiff ℝ n (jetQ q) := by
  refine contDiff_pi.mpr fun α => contDiff_pi.mpr fun i => ?_
  have hqi : ContDiff ℝ (n + 1) (fun z => q z i) := (contDiff_pi.mp hq) i
  change ContDiff ℝ n (fun z => fderiv ℝ (fun w => q w i) z (Pi.single α 1))
  exact (hqi.fderiv_right le_rfl).clm_apply contDiff_const

private lemma contDiff_dLq {m : ℕ} {L : (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ}
    (hL : ContDiff ℝ 2 (Function.uncurry L)) (i : Fin m) :
    ContDiff ℝ 1 (fun p : (Fin m → ℝ) × (Fin 4 → Fin m → ℝ) => dLq L p.1 p.2 i) := by
  have heq : (fun p : (Fin m → ℝ) × (Fin 4 → Fin m → ℝ) => dLq L p.1 p.2 i) =
      fun p => fderiv ℝ (Function.uncurry L) p (Pi.single i 1, 0) := by
    funext ⟨a, b⟩
    have hF := (hL.differentiable (by norm_num) (a, b)).hasFDerivAt
    have hl : HasDerivAt (fun ε : ℝ => (a + ε • Pi.single i (1 : ℝ), b)) (Pi.single i 1, 0) 0 := by
      refine HasDerivAt.prodMk ?_ (hasDerivAt_const 0 b)
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add a
    have hc := hF.comp_hasDerivAt_of_eq 0 hl (by simp)
    exact hc.deriv
  rw [heq]
  exact (hL.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private lemma contDiff_dLdq {m : ℕ} {L : (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ}
    (hL : ContDiff ℝ 2 (Function.uncurry L)) (i : Fin m) (α : Fin 4) :
    ContDiff ℝ 1 (fun p : (Fin m → ℝ) × (Fin 4 → Fin m → ℝ) => dLdq L p.1 p.2 i α) := by
  have heq : (fun p : (Fin m → ℝ) × (Fin 4 → Fin m → ℝ) => dLdq L p.1 p.2 i α) =
      fun p => fderiv ℝ (Function.uncurry L) p (0, dirQ α i) := by
    funext ⟨a, b⟩
    have hF := (hL.differentiable (by norm_num) (a, b)).hasFDerivAt
    have hl : HasDerivAt (fun ε : ℝ => (a, b + ε • dirQ α i)) (0, dirQ α i) 0 := by
      refine HasDerivAt.prodMk (hasDerivAt_const 0 a) ?_
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (dirQ α i)).const_add b
    have hc := hF.comp_hasDerivAt_of_eq 0 hl (by simp)
    exact hc.deriv
  rw [heq]
  exact (hL.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private lemma hasDerivAt_L_line {m : ℕ} {L : (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ}
    (hL : ContDiff ℝ 2 (Function.uncurry L))
    (a u : Fin m → ℝ) (b v : Fin 4 → Fin m → ℝ) (ε : ℝ) :
    HasDerivAt (fun t : ℝ => L (a + t • u) (b + t • v))
      (∑ i, dLq L (a + ε • u) (b + ε • v) i * u i +
        ∑ α, ∑ i, dLdq L (a + ε • u) (b + ε • v) i α * v α i) ε := by
  set aε := a + ε • u
  set bε := b + ε • v
  have hF := (hL.differentiable (by norm_num) (aε, bε)).hasFDerivAt
  have hl : HasDerivAt (fun t : ℝ => (a + t • u, b + t • v)) (u, v) ε := by
    simpa only [one_smul] using
      (((hasDerivAt_id' ε).smul_const u).const_add a).prodMk
        (((hasDerivAt_id' ε).smul_const v).const_add b)
  have hc : HasDerivAt (fun t : ℝ => L (a + t • u) (b + t • v))
      (fderiv ℝ (Function.uncurry L) (aε, bε) (u, v)) ε := by
    simpa only [Function.comp_def, Function.uncurry] using hF.comp_hasDerivAt ε hl
  have hdecomp' : (u, v) =
      (∑ i : Fin m, (u i) • (Pi.single i (1 : ℝ), (0 : Fin 4 → Fin m → ℝ))) +
      (∑ α : Fin 4, ∑ i : Fin m, (v α i) • ((0 : Fin m → ℝ), dirQ α i)) := by
    apply Prod.ext
    · ext j
      simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.zero_apply, mul_zero,
        Finset.sum_const_zero, add_zero]
      rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi.symm]) (by simp)]
      simp
    · funext c j
      simp only [Prod.snd_add, Prod.snd_sum, Prod.smul_snd, Pi.add_apply, Finset.sum_apply,
        Pi.smul_apply, smul_eq_mul, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add, dirQ]
      rw [Finset.sum_eq_single c (fun α _ hα => Finset.sum_eq_zero fun i _ => by simp [hα.symm]) (by simp)]
      rw [Finset.sum_eq_single j (fun i _ hi => by simp [hi.symm]) (by simp)]
      simp
  have hval : fderiv ℝ (Function.uncurry L) (aε, bε) (u, v) =
      ∑ i, dLq L aε bε i * u i + ∑ α, ∑ i, dLdq L aε bε i α * v α i := by
    conv_lhs => rw [hdecomp']
    rw [map_add, map_sum, map_sum]
    arith_congr
    · refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      have hdi : fderiv ℝ (Function.uncurry L) (aε, bε) (Pi.single i 1, 0) = dLq L aε bε i := by
        have hl1 : HasDerivAt (fun t : ℝ => aε + t • Pi.single i (1 : ℝ)) (Pi.single i 1) 0 := by
          simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (Pi.single i (1 : ℝ))).const_add aε
        have hl' : HasDerivAt (fun t : ℝ => (aε + t • Pi.single i (1 : ℝ), bε)) (Pi.single i 1, 0) 0 :=
          hl1.prodMk (hasDerivAt_const 0 bε)
        exact (hF.comp_hasDerivAt_of_eq 0 hl' (by simp)).deriv.symm
      rw [hdi]
    · refine Finset.sum_congr rfl fun α _ => ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
      have hdi : fderiv ℝ (Function.uncurry L) (aε, bε) (0, dirQ α i) = dLdq L aε bε i α := by
        have hl2 : HasDerivAt (fun t : ℝ => bε + t • dirQ α i) (dirQ α i) 0 := by
          simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (dirQ α i)).const_add bε
        have hl' : HasDerivAt (fun t : ℝ => (aε, bε + t • dirQ α i)) (0, dirQ α i) 0 :=
          (hasDerivAt_const 0 aε).prodMk hl2
        exact (hF.comp_hasDerivAt_of_eq 0 hl' (by simp)).deriv.symm
      rw [hdi]
  rwa [hval] at hc

private lemma hasDerivAt_actionDiffQ {m : ℕ} {L : (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ}
    {q η : Pt → Fin m → ℝ}
    (hL : ContDiff ℝ 2 (Function.uncurry L))
    (hq : ContDiff ℝ 2 q) (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η) :
    HasDerivAt (actionDiffQ L q η) (∫ x, ∑ i, eulerLagrange L q i x * η x i) 0 := by
  let F : ℝ → Pt → ℝ := fun ε x => L (q x + ε • η x) (jetQ q x + ε • jetQ η x) - L (q x) (jetQ q x)
  let F' : ℝ → Pt → ℝ := fun ε x =>
    ∑ i, dLq L (q x + ε • η x) (jetQ q x + ε • jetQ η x) i * η x i +
      ∑ α, ∑ i, dLdq L (q x + ε • η x) (jetQ q x + ε • jetQ η x) i α * jetQ η x α i
  set K : Set Pt := tsupport η
  have hK_comp : IsCompact K := hηc
  have hK_meas : MeasurableSet K := isClosed_tsupport η |>.measurableSet
  have hq_jet : ContDiff ℝ 1 (jetQ q) := contDiff_jetQ (n := 1) hq
  have hη_jet : ContDiff ℝ 1 (jetQ η) := contDiff_jetQ (n := 1) hη
  have hF_zero : ∀ ε x, x ∉ K → F ε x = 0 := by
    intro ε x hx
    simp only [F, image_eq_zero_of_notMem_tsupport hx, jetQ_zero_of_notMem_tsupport hx,
      smul_zero, add_zero, sub_self]
  have hF'_zero : ∀ ε x, x ∉ K → F' ε x = 0 := by
    intro ε x hx
    simp only [F', image_eq_zero_of_notMem_tsupport hx, jetQ_zero_of_notMem_tsupport hx,
      Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  have hF_cont : ∀ ε, Continuous (F ε) := fun ε => by
    have hqε : Continuous (fun x : Pt => q x + ε • η x) :=
      hq.continuous.add (hη.continuous.const_smul ε)
    have hjε : Continuous (fun x : Pt => jetQ q x + ε • jetQ η x) :=
      hq_jet.continuous.add (hη_jet.continuous.const_smul ε)
    have h1 : Continuous (fun x => L (q x + ε • η x) (jetQ q x + ε • jetQ η x)) :=
      hL.continuous.comp (hqε.prodMk hjε)
    have h2 : Continuous (fun x => L (q x) (jetQ q x)) :=
      hL.continuous.comp (hq.continuous.prodMk hq_jet.continuous)
    exact h1.sub h2
  have hF'_joint : Continuous (fun p : ℝ × Pt => F' p.1 p.2) := by
    have harg : Continuous (fun p : ℝ × Pt =>
        (q p.2 + p.1 • η p.2, jetQ q p.2 + p.1 • jetQ η p.2)) :=
      ((hq.continuous.comp continuous_snd).add (continuous_fst.smul (hη.continuous.comp continuous_snd))).prodMk
        ((hq_jet.continuous.comp continuous_snd).add (continuous_fst.smul (hη_jet.continuous.comp continuous_snd)))
    refine Continuous.fun_add (continuous_finsetSum Finset.univ fun i _ => ?_)
      (continuous_finsetSum Finset.univ fun α _ => continuous_finsetSum Finset.univ fun i _ => ?_)
    · exact ((contDiff_dLq hL i).continuous.comp harg).mul
        ((continuous_apply i).comp (hη.continuous.comp continuous_snd))
    · exact ((contDiff_dLdq hL i α).continuous.comp harg).mul
        ((continuous_apply i).comp ((continuous_apply α).comp (hη_jet.continuous.comp continuous_snd)))
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).prod hK_comp
    |>.exists_bound_of_continuousOn hF'_joint.continuousOn
  let bound : Pt → ℝ := K.indicator (fun _ => max M 0)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (hs := hK_comp.measure_lt_top.ne)).integrable_indicator hK_meas
  have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := F) (F' := F') (x₀ := 0) (s := Metric.ball (0 : ℝ) 1) (bound := bound)
    (Metric.ball_mem_nhds 0 zero_lt_one)
    (Filter.Eventually.of_forall fun ε => (hF_cont ε).aestronglyMeasurable)
    (by
      have h0 : F 0 = fun _ => 0 := funext fun x => by simp [F]
      rw [h0]; exact integrable_zero Pt ℝ volume)
    ((hF'_joint.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (ae_of_all _ fun x ε hε => by
      by_cases hx : x ∈ K
      · simp only [bound, indicator_of_mem hx]
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hε
        exact (hM (ε, x) ⟨⟨hε.1.le, hε.2.le⟩, hx⟩).trans (le_max_left _ _)
      · simp only [bound, indicator_of_notMem hx, hF'_zero ε x hx, norm_zero, le_rfl])
    hbound_int
    (ae_of_all _ fun x ε _ => (hasDerivAt_L_line hL (q x) (η x) (jetQ q x) (jetQ η x) ε).sub_const _)
  -- Rewrite the integral of F' 0 via 4D integration by parts (ja_integral_pd_eq_zero)
  have hIBP : ∫ x, F' 0 x = ∫ x, ∑ i, eulerLagrange L q i x * η x i := by
    have hdLq_cd : ∀ i, ContDiff ℝ 1 (fun x => dLq L (q x) (jetQ q x) i) := fun i =>
      (contDiff_dLq hL i).comp (hq.of_le (by norm_num) |>.prodMk hq_jet)
    have hdLdq_cd : ∀ i α, ContDiff ℝ 1 (fun x => dLdq L (q x) (jetQ q x) i α) := fun i α =>
      (contDiff_dLdq hL i α).comp (hq.of_le (by norm_num) |>.prodMk hq_jet)
    have hηi_cd : ∀ i, ContDiff ℝ 2 (fun x => η x i) := fun i => (contDiff_pi.mp hη) i
    have hηi_supp : ∀ i, HasCompactSupport (fun x => η x i) := fun i =>
      hηc.comp_left (g := fun v : Fin m → ℝ => v i) rfl
    have hterm1_int : ∀ i, Integrable (fun x => dLq L (q x) (jetQ q x) i * η x i) volume := fun i =>
      ((hdLq_cd i).continuous.mul (hηi_cd i).continuous).integrable_of_hasCompactSupport
        (hηi_supp i).mul_left
    have hterm2_int : ∀ α i, Integrable (fun x => dLdq L (q x) (jetQ q x) i α * pd (fun z => η z i) α x) volume :=
      fun α i => ((hdLdq_cd i α).continuous.mul (ja_continuous_pd ((hηi_cd i).of_le (by norm_num)) α))
        |>.integrable_of_hasCompactSupport
          (((hηi_supp i).fderiv_apply ℝ (Pi.single α 1)).mul_left)
    have hterm3_int : ∀ α i, Integrable (fun x => pd (fun z => dLdq L (q z) (jetQ q z) i α) α x * η x i) volume :=
      fun α i => ((ja_continuous_pd (hdLdq_cd i α) α).mul (hηi_cd i).continuous)
        |>.integrable_of_hasCompactSupport (hηi_supp i).mul_left
    have hparts : ∀ α i,
        ∫ x, dLdq L (q x) (jetQ q x) i α * pd (fun z => η z i) α x =
        - ∫ x, pd (fun z => dLdq L (q z) (jetQ q z) i α) α x * η x i := by
      intro α i
      have hw_cd : ContDiff ℝ 1 (fun x => dLdq L (q x) (jetQ q x) i α * η x i) :=
        (hdLdq_cd i α).mul ((hηi_cd i).of_le (by norm_num))
      have hw_supp : HasCompactSupport (fun x => dLdq L (q x) (jetQ q x) i α * η x i) :=
        (hηi_supp i).mul_left
      have h0 := ja_integral_pd_eq_zero hw_cd hw_supp α
      have hpd_eq : pd (fun x => dLdq L (q x) (jetQ q x) i α * η x i) α =
          fun x => pd (fun z => dLdq L (q z) (jetQ q z) i α) α x * η x i +
            dLdq L (q x) (jetQ q x) i α * pd (fun z => η z i) α x := by
        funext x
        rw [pd_mul ((hdLdq_cd i α).differentiable one_ne_zero x)
          (((hηi_cd i).of_le (by norm_num)).differentiable one_ne_zero x) α]
        ring
      rw [hpd_eq, integral_add (hterm3_int α i) (hterm2_int α i)] at h0
      linarith
    have hF'0 : F' 0 = fun x =>
        (∑ i, dLq L (q x) (jetQ q x) i * η x i) +
        (∑ α, ∑ i, dLdq L (q x) (jetQ q x) i α * pd (fun z => η z i) α x) := by
      funext x; simp [F', jetQ]
    rw [hF'0,
      integral_add (integrable_finsetSum _ fun i _ => hterm1_int i)
        (integrable_finsetSum _ fun α _ => integrable_finsetSum _ fun i _ => hterm2_int α i),
      integral_finsetSum _ fun i _ => hterm1_int i,
      integral_finsetSum _ fun α _ => integrable_finsetSum _ fun i _ => hterm2_int α i]
    simp_rw [integral_finsetSum _ fun i _ => hterm2_int _ i, hparts, Finset.sum_neg_distrib]
    rw [Finset.sum_comm]
    have hEL_int : ∀ i, Integrable (fun x => eulerLagrange L q i x * η x i) volume := fun i => by
      have heq : (fun x => eulerLagrange L q i x * η x i) =
          fun x => dLq L (q x) (jetQ q x) i * η x i -
            ∑ α, pd (fun z => dLdq L (q z) (jetQ q z) i α) α x * η x i := by
        funext x; simp [eulerLagrange, sub_mul, Finset.sum_mul]
      rw [heq]
      exact (hterm1_int i).sub (integrable_finsetSum _ fun α _ => hterm3_int α i)
    rw [integral_finsetSum _ fun i _ => hEL_int i]
    have hEL_i : ∀ i, ∫ x, eulerLagrange L q i x * η x i =
        (∫ x, dLq L (q x) (jetQ q x) i * η x i) -
        ∑ α, ∫ x, pd (fun z => dLdq L (q z) (jetQ q z) i α) α x * η x i := fun i => by
      have heq : (fun x => eulerLagrange L q i x * η x i) =
          fun x => dLq L (q x) (jetQ q x) i * η x i -
            ∑ α, pd (fun z => dLdq L (q z) (jetQ q z) i α) α x * η x i := by
        funext x; simp [eulerLagrange, sub_mul, Finset.sum_mul]
      rw [heq, integral_sub (hterm1_int i) (integrable_finsetSum _ fun α _ => hterm3_int α i),
        integral_finsetSum _ fun α _ => hterm3_int α i]
    simp_rw [hEL_i, Finset.sum_sub_distrib]
    ring
  have hact : actionDiffQ L q η = fun ε => ∫ x, F ε x := rfl
  rw [hact, ← hIBP]
  exact hder.2

theorem eqEulerLagrangeIntegral : EqEulerLagrangeIntegral := by
  refine ⟨fun m L q η hL hq hη hηc => hasDerivAt_actionDiffQ hL hq hη hηc, ?_⟩
  intro m L q U hU hL hq
  have hq_jet : ContDiff ℝ 1 (jetQ q) := contDiff_jetQ (n := 1) hq
  have hEL_cont : ∀ i : Fin m, Continuous (eulerLagrange L q i) := fun i => by
    have h1 : Continuous (fun x => dLq L (q x) (jetQ q x) i) :=
      (contDiff_dLq hL i).continuous.comp (hq.continuous.prodMk hq_jet.continuous)
    have h2 : Continuous (fun x => ∑ α, pd (fun z => dLdq L (q z) (jetQ q z) i α) α x) :=
      continuous_finsetSum Finset.univ fun α _ =>
        ja_continuous_pd ((contDiff_dLdq hL i α).comp ((hq.of_le (by norm_num)).prodMk hq_jet)) α
    exact h1.sub h2
  constructor
  · intro hstat x hx i₀
    refine duBois_reymond_pt hU (hEL_cont i₀).continuousOn ?_ x hx
    intro φ hφ hφc hφs
    let η : Pt → Fin m → ℝ := fun z i => if i = i₀ then φ z else 0
    have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η := by
      refine contDiff_pi.mpr fun i => ?_
      by_cases hi : i = i₀
      · subst hi; simpa only [η, ↓reduceIte] using hφ
      · simpa only [η, hi, ↓reduceIte] using contDiff_const
    have hη_supp_sub : tsupport η ⊆ tsupport φ := by
      refine closure_minimal (fun z hz => ?_) (isClosed_tsupport φ)
      rw [Function.mem_support] at hz
      have hφz : φ z ≠ 0 := by
        intro h0
        apply hz
        funext i; dsimp [η]; split_ifs <;> simp [h0]
      exact subset_closure hφz
    have hη_comp : HasCompactSupport η :=
      hφc.of_isClosed_subset (isClosed_tsupport η) hη_supp_sub
    have hd := hasDerivAt_actionDiffQ hL hq (hη_cd.of_le (by norm_cast)) hη_comp
    have hzero := hstat η hη_cd hη_comp (hη_supp_sub.trans hφs)
    rw [hd.deriv] at hzero
    have hsimp : (fun z => ∑ i, eulerLagrange L q i z * η z i) = fun z => eulerLagrange L q i₀ z * φ z := by
      funext z
      rw [Finset.sum_eq_single i₀ (fun i _ hi => by simp [η, hi]) (by simp)]
      simp [η]
    rwa [hsimp] at hzero
  · intro hEL η hη hηc hηs
    have hd := hasDerivAt_actionDiffQ hL hq (hη.of_le (by norm_cast)) hηc
    rw [hd.deriv]
    have h0 : (fun z => ∑ i, eulerLagrange L q i z * η z i) = fun _ => 0 := by
      funext z
      by_cases hz : z ∈ U
      · exact Finset.sum_eq_zero fun i _ => by rw [hEL z hz i, zero_mul]
      · have hnot : z ∉ tsupport η := fun h => hz (hηs h)
        exact Finset.sum_eq_zero fun i _ => by
          rw [congrFun (image_eq_zero_of_notMem_tsupport hnot) i, Pi.zero_apply, mul_zero]
    rw [h0, integral_zero]

end GeneralEL

/-! ## 3. Gravitational integral variation for Einstein's `𝔊*` (`EqHamiltonIntegralGstar`) -/

section GravityIntegral

private abbrev JetSpace := (Fin 4 → Fin 4 → ℝ) × (Fin 4 → Fin 4 → Fin 4 → ℝ)

private lemma symE_swap (μ ν : Fin 4) : symE μ ν = symE ν μ := by
  ext a b
  simp only [symE, Matrix.of_apply]
  ring

private lemma symE3_swap (α μ ν : Fin 4) : symE3 α μ ν = symE3 α ν μ := by
  funext c a b
  simp only [symE3, symE_swap μ ν]

private lemma dFg_symm (F : Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → ℝ) → ℝ)
    (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (μ ν : Fin 4) :
    dFg F G D μ ν = dFg F G D ν μ := by
  unfold dFg; rw [symE_swap μ ν]

private lemma dFd_symm (F : Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → ℝ) → ℝ)
    (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (μ ν α : Fin 4) :
    dFd F G D μ ν α = dFd F G D ν μ α := by
  unfold dFd; rw [symE3_swap α μ ν]

private lemma E7_symm (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) (y : Pt) :
    E7 κ lam g μ ν y = E7 κ lam g ν μ y := by
  unfold E7
  simp_rw [dFd_symm (GsG κ lam) _ _ μ ν, dFg_symm (GsG κ lam) _ _ μ ν]

private lemma sum_symE_eq (A : Fin 4 → Fin 4 → ℝ) (hA : ∀ μ ν, A μ ν = A ν μ) (μ₀ ν₀ : Fin 4) :
    ∑ μ, ∑ ν, A μ ν * symE μ₀ ν₀ μ ν = A μ₀ ν₀ := by
  have h1 : ∀ μ ν, A μ ν * symE μ₀ ν₀ μ ν =
      (if μ = μ₀ then (if ν = ν₀ then 1 / 2 * A μ ν else 0) else 0) +
      (if μ = ν₀ then (if ν = μ₀ then 1 / 2 * A μ ν else 0) else 0) := by
    intro μ ν; simp only [symE, Matrix.of_apply, ite_and]; split_ifs <;> ring
  simp only [h1, Finset.sum_add_distrib]
  have h2 : ∀ (p q : Fin 4),
      ∑ μ, ∑ ν, (if μ = p then (if ν = q then 1 / 2 * A μ ν else 0) else 0) = 1 / 2 * A p q := by
    intro p q
    rw [Finset.sum_eq_single p (fun μ _ hμ => by simp [hμ]) (by simp)]
    simp
  rw [h2 μ₀ ν₀, h2 ν₀ μ₀, hA ν₀ μ₀]
  ring

private lemma continuousAt_sum {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    {f : ι → α → ℝ} {a : α} (hf : ∀ i ∈ s, ContinuousAt (f i) a) :
    ContinuousAt (fun x => ∑ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using continuousAt_const
  | @insert j s hj ih =>
    have heq : (fun x => ∑ i ∈ insert j s, f i x) = fun x => f j x + ∑ i ∈ s, f i x :=
      funext fun x => Finset.sum_insert hj
    rw [heq]
    exact (hf j (Finset.mem_insert_self j s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma continuousAt_prod {α ι : Type*} [TopologicalSpace α] {s : Finset ι}
    {f : ι → α → ℝ} {a : α} (hf : ∀ i ∈ s, ContinuousAt (f i) a) :
    ContinuousAt (fun x => ∏ i ∈ s, f i x) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.prod_empty] using continuousAt_const
  | @insert j s hj ih =>
    have heq : (fun x => ∏ i ∈ insert j s, f i x) = fun x => f j x * ∏ i ∈ s, f i x :=
      funext fun x => Finset.prod_insert hj
    rw [heq]
    exact (hf j (Finset.mem_insert_self j s)).mul (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma contDiffAt_jetG {n : WithTop ℕ∞} (p₀ : JetSpace) (i j : Fin 4) :
    ContDiffAt ℝ n (fun p : JetSpace => (Matrix.of p.1) i j) p₀ := by
  change ContDiffAt ℝ n (fun p : JetSpace => p.1 i j) p₀
  fun_prop

private lemma contDiffAt_jetD {n : WithTop ℕ∞} (p₀ : JetSpace) (c i j : Fin 4) :
    ContDiffAt ℝ n (fun p : JetSpace => p.2 c i j) p₀ := by
  fun_prop

private lemma contDiffAt_det_jet {n : WithTop ℕ∞} {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : JetSpace → Matrix ι ι ℝ} {p₀ : JetSpace}
    (hM : ∀ i j, ContDiffAt ℝ n (fun p => M p i j) p₀) :
    ContDiffAt ℝ n (fun p => (M p).det) p₀ := by
  classical
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => hM (σ i) i)

private lemma contDiffAt_matInv4 {n : WithTop ℕ∞}
    {p₀ : JetSpace} (hdet : (Matrix.of p₀.1).det ≠ 0) (μ ν : Fin 4) :
    ContDiffAt ℝ n (fun p : JetSpace => (Matrix.of p.1)⁻¹ μ ν) p₀ := by
  have hg := contDiffAt_jetG (n := n) p₀
  have heq : (fun p : JetSpace => (Matrix.of p.1)⁻¹ μ ν) =
      fun p : JetSpace => gup (Matrix.of p.1) ν μ := by
    funext p
    rw [Einstein1916.Grundlage.gup_eq, Matrix.transpose_apply]
  rw [heq]
  unfold gup Einstein1916.Grundlage.minor
  exact (contDiffAt_const.mul (contDiffAt_det_jet fun i j => hg (ν.succAbove i) (μ.succAbove j))).div
    (contDiffAt_det_jet hg) hdet

private lemma contDiffAt_GsG (κ lam : ℝ)
    {p₀ : JetSpace} (hG : (Matrix.of p₀.1).det < 0) :
    ContDiffAt ℝ 1 (fun p : JetSpace => GsG κ lam (Matrix.of p.1) p.2) p₀ := by
  have hg := contDiffAt_jetG (n := 1) p₀
  have hd := contDiffAt_jetD (n := 1) p₀
  have hi := fun i j => contDiffAt_matInv4 (n := 1) (p₀ := p₀) hG.ne i j
  have ht : ContDiffAt ℝ 1 (fun p : JetSpace => (Matrix.of p.1).det) p₀ :=
    contDiffAt_det_jet hg
  have hs : ContDiffAt ℝ 1 (fun p : JetSpace => sG (Matrix.of p.1)) p₀ := by
    simp only [sG, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact (ht.inv hG.ne).neg.sqrt (neg_ne_zero.mpr (inv_ne_zero hG.ne))
  have hl : ∀ c m n, ContDiffAt ℝ 1
      (fun p : JetSpace => Einstein1915.Nov4.dlow (Matrix.of p.1) p.2 c m n) p₀ :=
    fun c m n => (ContDiffAt.sum fun s _ => ContDiffAt.sum fun t _ =>
      ((hd c s t).mul (hi s m)).mul (hi t n)).neg
  have hb : ∀ μ ν α, ContDiffAt ℝ 1
      (fun p : JetSpace => Einstein1915.Nov4.brJ (Matrix.of p.1) p.2 μ ν α) p₀ :=
    fun μ ν α => contDiffAt_const.mul (((hl ν μ α).add (hl μ ν α)).sub (hl α μ ν))
  have hc : ∀ μ ν α, ContDiffAt ℝ 1
      (fun p : JetSpace => chrG (Matrix.of p.1) p.2 μ ν α) p₀ :=
    fun μ ν α => (ContDiffAt.sum fun a _ => (hg α a).mul (hb μ ν a)).neg.neg
  have hp : ContDiffAt ℝ 1 (fun p : JetSpace => PG (Matrix.of p.1) p.2) p₀ :=
    ContDiffAt.sum fun μ _ => ContDiffAt.sum fun ν _ =>
      ContDiffAt.sum fun α _ => ContDiffAt.sum fun β _ =>
        (hg μ ν).mul (((hc μ α β).mul (hc ν β α)).sub ((hc μ ν α).mul (hc α β β)))
  exact (contDiffAt_const.mul (hs.mul hp)).add (contDiffAt_const.mul hs)

private lemma continuousAt_dFg_GsG (κ lam : ℝ)
    {p₀ : JetSpace} (hG : (Matrix.of p₀.1).det < 0) (μ ν : Fin 4) :
    ContinuousAt (fun p : JetSpace => dFg (GsG κ lam) (Matrix.of p.1) p.2 μ ν) p₀ := by
  let F : JetSpace → ℝ := fun p => GsG κ lam (Matrix.of p.1) p.2
  have hcd : ContDiffAt ℝ 1 F p₀ := contDiffAt_GsG κ lam hG
  have hdet_cont : ContinuousAt (fun p : JetSpace => (Matrix.of p.1).det) p₀ :=
    (contDiffAt_det_jet (n := 1) (p₀ := p₀) (contDiffAt_jetG p₀)).continuousAt
  have hev_neg : ∀ᶠ p : JetSpace in 𝓝 p₀, (Matrix.of p.1).det < 0 :=
    hdet_cont.preimage_mem_nhds (isOpen_Iio.mem_nhds hG)
  have hfd_cont : ContinuousAt (fun p : JetSpace => fderiv ℝ F p ((fun i j => symE μ ν i j), 0)) p₀ :=
    (ContinuousLinearMap.apply ℝ ℝ ((fun i j => symE μ ν i j), (0 : Fin 4 → Fin 4 → Fin 4 → ℝ))).continuous.continuousAt.comp
      (hcd.continuousAt_fderiv one_ne_zero)
  refine hfd_cont.congr ?_
  filter_upwards [hev_neg] with p hp
  have hd : DifferentiableAt ℝ F p := differentiableAt_GsG κ lam (Matrix.of p.1) p.2 hp
  have hc := jd_line F p ((fun i j => symE μ ν i j), 0) hd
  have hfn : (fun ε : ℝ => F (p + ε • ((fun i j => symE μ ν i j), (0 : Fin 4 → Fin 4 → Fin 4 → ℝ)))) =
      fun ε : ℝ => GsG κ lam (Matrix.of p.1 + ε • symE μ ν) p.2 := by
    funext ε; dsimp only [F]
    arith_congr
    ext i j; simp
  rw [hfn] at hc
  exact hc.deriv.symm

private lemma continuousAt_dFd_GsG (κ lam : ℝ)
    {p₀ : JetSpace} (hG : (Matrix.of p₀.1).det < 0) (μ ν α : Fin 4) :
    ContinuousAt (fun p : JetSpace => dFd (GsG κ lam) (Matrix.of p.1) p.2 μ ν α) p₀ := by
  let F : JetSpace → ℝ := fun p => GsG κ lam (Matrix.of p.1) p.2
  have hcd : ContDiffAt ℝ 1 F p₀ := contDiffAt_GsG κ lam hG
  have hdet_cont : ContinuousAt (fun p : JetSpace => (Matrix.of p.1).det) p₀ :=
    (contDiffAt_det_jet (n := 1) (p₀ := p₀) (contDiffAt_jetG p₀)).continuousAt
  have hev_neg : ∀ᶠ p : JetSpace in 𝓝 p₀, (Matrix.of p.1).det < 0 :=
    hdet_cont.preimage_mem_nhds (isOpen_Iio.mem_nhds hG)
  have hfd_cont : ContinuousAt (fun p : JetSpace => fderiv ℝ F p (0, symE3 α μ ν)) p₀ :=
    (ContinuousLinearMap.apply ℝ ℝ ((0 : Fin 4 → Fin 4 → ℝ), symE3 α μ ν)).continuous.continuousAt.comp
      (hcd.continuousAt_fderiv one_ne_zero)
  refine hfd_cont.congr ?_
  filter_upwards [hev_neg] with p hp
  have hd : DifferentiableAt ℝ F p := differentiableAt_GsG κ lam (Matrix.of p.1) p.2 hp
  have hc := jd_line F p (0, symE3 α μ ν) hd
  have hfn : (fun ε : ℝ => F (p + ε • ((0 : Fin 4 → Fin 4 → ℝ), symE3 α μ ν))) =
      fun ε : ℝ => GsG κ lam (Matrix.of p.1) (p.2 + ε • symE3 α μ ν) := by
    funext ε; dsimp only [F]
    arith_congr
    ext i j; simp
  rw [hfn] at hc
  exact hc.deriv.symm

private lemma jetU_zero_of_notMem_tsupport {h : Pt → Matrix (Fin 4) (Fin 4) ℝ} {x : Pt}
    (hx : x ∉ tsupport h) : jetU h x = 0 := by
  funext c μ ν
  have hnot : x ∉ tsupport (fun z => h z μ ν) := fun hmem =>
    hx (tsupport_comp_subset (g := fun M : Matrix (Fin 4) (Fin 4) ℝ => M μ ν) rfl h hmem)
  change pd (fun z => h z μ ν) c x = 0
  exact image_eq_zero_of_notMem_tsupport (fun hmem => hnot (tsupport_pd_subset c hmem))

private lemma jetU_symm {h : Pt → Matrix (Fin 4) (Fin 4) ℝ}
    (hhs : ∀ z μ ν, h z μ ν = h z ν μ) (x : Pt) (c μ ν : Fin 4) :
    jetU h x c μ ν = jetU h x c ν μ := by
  unfold jetU
  have heq : (fun z => h z μ ν) = fun z => h z ν μ := funext fun z => hhs z μ ν
  rw [heq]

private lemma gup_gupd_continuousAt {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt}
    (hf : Fld 2 g U) {x : Pt} (hx : x ∈ U) :
    (∀ μ ν, ContinuousAt (fun z => gup (g z) μ ν) x) ∧
    ContinuousAt (gupd g) x := by
  have hg : ∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) x :=
    fun μ ν => (hf.2.1 μ ν x hx).contDiffAt (hf.1.mem_nhds hx)
  have hd : (g x).det ≠ 0 := (hf.2.2.2 x hx).ne
  have hG : ∀ μ ν, ContDiffAt ℝ 2 (fun z => gup (g z) μ ν) x :=
    fun μ ν => jg_gup_contDiffAt hg hd μ ν
  constructor
  · exact fun μ ν => (hG μ ν).continuousAt
  · exact continuousAt_pi.mpr fun c => continuousAt_pi.mpr fun μ => continuousAt_pi.mpr fun ν =>
      (jg_pd_contDiffAt (hG μ ν) (k := 1) (by norm_num) c).continuousAt

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1000000 in
private lemma exists_neg_det_margin {g h : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt}
    (hf : Fld 2 g U) (hh : ∀ μ ν, Continuous (fun z => h z μ ν))
    (hhc : HasCompactSupport h) (hhsU : tsupport h ⊆ U) :
    ∃ (δ₀ : ℝ) (W : Set Pt), 0 < δ₀ ∧ IsOpen W ∧ tsupport h ⊆ W ∧ W ⊆ U ∧
      ∀ ε ∈ Metric.ball (0 : ℝ) δ₀, ∀ x ∈ W, (gup (g x) + ε • h x).det < 0 := by
  set K : Set Pt := tsupport h
  have hdet_contAt : ∀ x ∈ U, ContinuousAt (fun p : ℝ × Pt => (gup (g p.2) + p.1 • h p.2).det) (0, x) := by
    intro x hx
    have hG := (gup_gupd_continuousAt hf hx).1
    have harg : ∀ μ ν, ContinuousAt (fun p : ℝ × Pt => (gup (g p.2) + p.1 • h p.2) μ ν) (0, x) := fun μ ν => by
      have h1 : ContinuousAt (fun p : ℝ × Pt => gup (g p.2) μ ν) (0, x) :=
        show ContinuousAt ((fun z => gup (g z) μ ν) ∘ Prod.snd) (0, x) from
          (hG μ ν).comp continuous_snd.continuousAt
      have h2 : ContinuousAt (fun p : ℝ × Pt => p.1 * h p.2 μ ν) (0, x) :=
        continuous_fst.continuousAt.mul
          (show ContinuousAt ((fun z => h z μ ν) ∘ Prod.snd) (0, x) from
            (hh μ ν).continuousAt.comp continuous_snd.continuousAt)
      have h12 : ContinuousAt (fun p : ℝ × Pt => gup (g p.2) μ ν + p.1 * h p.2 μ ν) (0, x) :=
        h1.fun_add h2
      simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using h12
    have hM : ContinuousAt (fun p : ℝ × Pt => gup (g p.2) + p.1 • h p.2) (0, x) :=
      continuousAt_pi.mpr fun μ => continuousAt_pi.mpr fun ν => harg μ ν
    exact (Continuous.matrix_det continuous_id).continuousAt.comp hM
  have hloc : ∀ x ∈ K, ∃ (δx : ℝ) (Vx : Set Pt), 0 < δx ∧ IsOpen Vx ∧ x ∈ Vx ∧ Vx ⊆ U ∧
      ∀ ε ∈ Metric.ball (0 : ℝ) δx, ∀ y ∈ Vx, (gup (g y) + ε • h y).det < 0 := by
    intro x hx
    have hxU : x ∈ U := hhsU hx
    have h0 : (gup (g x) + (0 : ℝ) • h x).det < 0 := by
      simpa only [zero_smul, add_zero] using jg_det_gup_neg (hf.2.2.2 x hxU)
    have hmem : ∀ᶠ p : ℝ × Pt in 𝓝 ((0 : ℝ), x), (gup (g p.2) + p.1 • h p.2).det < 0 :=
      (hdet_contAt x hxU).eventually (isOpen_Iio.mem_nhds h0)
    rw [nhds_prod_eq, Filter.eventually_prod_iff] at hmem
    obtain ⟨P, hP, Q, hQ, hPQ⟩ := hmem
    obtain ⟨δx, hδx, hball⟩ := Metric.eventually_nhds_iff_ball.mp hP
    obtain ⟨Vx, hVx_sub, hVx_open, hxVx⟩ := mem_nhds_iff.mp (Filter.inter_mem (Filter.mem_of_superset hQ (fun _ h => h)) (hf.1.mem_nhds hxU))
    refine ⟨δx, Vx, hδx, hVx_open, hxVx, fun y hy => (hVx_sub hy).2, fun ε hε y hy => ?_⟩
    exact hPQ (hball ε hε) (hVx_sub hy).1
  choose δx Vx hδx hVx_open hxVx hVxU hVx_neg using fun x : K => hloc x.1 x.2
  have hcov : K ⊆ ⋃ x : K, Vx x := fun y hy => mem_iUnion.mpr ⟨⟨y, hy⟩, hxVx ⟨y, hy⟩⟩
  obtain ⟨s, hs⟩ := hhc.elim_finite_subcover Vx hVx_open hcov
  by_cases hsne : s.Nonempty
  · refine ⟨s.inf' hsne (fun x => δx x), ⋃ x ∈ s, Vx x, ?_, isOpen_biUnion fun x _ => hVx_open x,
      hs, iUnion₂_subset fun x _ => hVxU x, ?_⟩
    · exact (Finset.lt_inf'_iff hsne).mpr fun x _ => hδx x
    · intro ε hε y hy
      obtain ⟨x, hxs, hyx⟩ := mem_iUnion₂.mp hy
      have hle : s.inf' hsne (fun z => δx z) ≤ δx x := Finset.inf'_le _ hxs
      exact hVx_neg x ε (Metric.ball_subset_ball hle hε) y hyx
  · rw [Finset.not_nonempty_iff_eq_empty] at hsne
    have hKe : K = ∅ := by
      simp only [hsne, Finset.notMem_empty, iUnion_of_empty, iUnion_empty] at hs
      exact subset_empty_iff.mp hs
    exact ⟨1, ∅, zero_lt_one, isOpen_empty, by simp [hKe], empty_subset U, fun _ _ _ hy => hy.elim⟩

set_option maxRecDepth 4000 in
set_option maxHeartbeats 4000000 in
private lemma hasDerivAt_actionDiffGstar {κ lam : ℝ} {g h : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt}
    (hκ : κ ≠ 0) (hf : Fld 2 g U)
    (hh : ∀ μ ν, ContDiff ℝ 2 (fun z => h z μ ν))
    (hhs : ∀ z μ ν, h z μ ν = h z ν μ)
    (hhc : HasCompactSupport h) (hhsU : tsupport h ⊆ U) :
    HasDerivAt (actionDiffGstar κ lam g h) (- ∫ x, ∑ μ, ∑ ν, E7 κ lam g μ ν x * h x μ ν) 0 := by
  set K : Set Pt := tsupport h
  have hK_comp : IsCompact K := hhc
  have hK_meas : MeasurableSet K := isClosed_tsupport h |>.measurableSet
  have hh_cont : ∀ μ ν, Continuous (fun z => h z μ ν) := fun μ ν => (hh μ ν).continuous
  have hjet_cont : Continuous (jetU h) := continuous_pi fun c => continuous_pi fun μ =>
    continuous_pi fun ν => ja_continuous_pd ((hh μ ν).of_le (by norm_num)) c
  obtain ⟨δ₀, W, hδ₀, hW_open, hKW, hWU, hW_neg⟩ := exists_neg_det_margin hf hh_cont hhc hhsU
  set δ₁ := δ₀ / 2 with hδ₁_def
  have hδ₁ : 0 < δ₁ := half_pos hδ₀
  let jp : ℝ × Pt → JetSpace := fun p =>
    ((fun i j => (gup (g p.2) + p.1 • h p.2) i j), gupd g p.2 + p.1 • jetU h p.2)
  let jp0 : Pt → JetSpace := fun z => ((fun i j => gup (g z) i j), gupd g z)
  have hjp : ∀ ε x, Matrix.of (jp (ε, x)).1 = gup (g x) + ε • h x := fun _ _ => Matrix.ext fun _ _ => rfl
  have hjp0 : ∀ x, Matrix.of (jp0 x).1 = gup (g x) := fun _ => Matrix.ext fun _ _ => rfl
  let F : ℝ → Pt → ℝ := fun ε x =>
    GsG κ lam (gup (g x) + ε • h x) (gupd g x + ε • jetU h x) - GsG κ lam (gup (g x)) (gupd g x)
  let F' : ℝ → Pt → ℝ := fun ε x =>
    ∑ μ, ∑ ν, dFg (GsG κ lam) (gup (g x) + ε • h x) (gupd g x + ε • jetU h x) μ ν * h x μ ν +
    ∑ c, ∑ μ, ∑ ν, dFd (GsG κ lam) (gup (g x) + ε • h x) (gupd g x + ε • jetU h x) μ ν c * jetU h x c μ ν
  have hF_zero : ∀ ε x, x ∉ K → F ε x = 0 := by
    intro ε x hx
    simp only [F, image_eq_zero_of_notMem_tsupport hx, jetU_zero_of_notMem_tsupport hx,
      smul_zero, add_zero, sub_self]
  have hF'_zero : ∀ ε x, x ∉ K → F' ε x = 0 := by
    intro ε x hx
    have hh0 : ∀ μ ν, h x μ ν = 0 := fun μ ν => by
      rw [image_eq_zero_of_notMem_tsupport hx]; rfl
    have hj0 : ∀ c μ ν, jetU h x c μ ν = 0 := fun c μ ν => by
      rw [jetU_zero_of_notMem_tsupport hx]; rfl
    simp only [F', hh0, hj0, mul_zero, Finset.sum_const_zero, add_zero]
  have hjp_contAt : ∀ ε : ℝ, ∀ x ∈ U, ContinuousAt jp (ε, x) := by
    intro ε x hx
    have hGg := gup_gupd_continuousAt hf hx
    refine ContinuousAt.prodMk ?_ ?_
    · exact continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => by
        have h1 : ContinuousAt (fun p : ℝ × Pt => gup (g p.2) i j) (ε, x) :=
          show ContinuousAt ((fun z => gup (g z) i j) ∘ Prod.snd) (ε, x) from
            (hGg.1 i j).comp continuous_snd.continuousAt
        have h2 : ContinuousAt (fun p : ℝ × Pt => p.1 * h p.2 i j) (ε, x) :=
          continuous_fst.continuousAt.mul
            (show ContinuousAt ((fun z => h z i j) ∘ Prod.snd) (ε, x) from
              (hh_cont i j).continuousAt.comp continuous_snd.continuousAt)
        have h12 : ContinuousAt (fun p : ℝ × Pt => gup (g p.2) i j + p.1 * h p.2 i j) (ε, x) :=
          h1.fun_add h2
        simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using h12
    · exact (show ContinuousAt (gupd g ∘ Prod.snd) (ε, x) from hGg.2.comp continuous_snd.continuousAt).add
        (continuous_fst.continuousAt.smul
          (show ContinuousAt (jetU h ∘ Prod.snd) (ε, x) from hjet_cont.continuousAt.comp continuous_snd.continuousAt))
  have hjp0_contAt : ∀ x ∈ U, ContinuousAt jp0 x := by
    intro x hx
    have hGg := gup_gupd_continuousAt hf hx
    exact (continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => hGg.1 i j).prodMk hGg.2
  have hF_cont : ∀ ε ∈ Metric.ball (0 : ℝ) δ₀, Continuous (F ε) := by
    intro ε hε
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hxW : x ∈ W
    · have hxU : x ∈ U := hWU hxW
      let jpε : Pt → JetSpace := fun z => jp (ε, z)
      have hneg1 : (Matrix.of (jpε x).1).det < 0 := by
        rw [show Matrix.of (jpε x).1 = _ from hjp ε x]; exact hW_neg ε hε x hxW
      have hneg0 : (Matrix.of (jp0 x).1).det < 0 := by rw [hjp0]; exact jg_det_gup_neg (hf.2.2.2 x hxU)
      have harg1 : ContinuousAt jpε x :=
        show ContinuousAt (jp ∘ fun z : Pt => (ε, z)) x from
          (hjp_contAt ε x hxU).comp (continuousAt_const.prodMk continuousAt_id)
      have h1 : ContinuousAt (fun z => GsG κ lam (gup (g z) + ε • h z) (gupd g z + ε • jetU h z)) x := by
        have hc := ((contDiffAt_GsG κ lam hneg1).continuousAt).comp harg1
        exact hc.congr (Filter.Eventually.of_forall fun z => by dsimp only [Function.comp_def, jpε, jp]; rw [jd_of_eta])
      have h2 : ContinuousAt (fun z => GsG κ lam (gup (g z)) (gupd g z)) x := by
        have hc := ((contDiffAt_GsG κ lam hneg0).continuousAt).comp (hjp0_contAt x hxU)
        exact hc.congr (Filter.Eventually.of_forall fun z => by dsimp only [Function.comp_def, jp0]; rw [jd_of_eta])
      exact h1.sub h2
    · have hnotK : x ∉ K := fun hK => hxW (hKW hK)
      have hev : F ε =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport h).isOpen_compl.mem_nhds hnotK] with z hz
        exact hF_zero ε z hz
      exact (continuousAt_const (y := (0 : ℝ))).congr hev.symm
  have hF'_contOn : ContinuousOn (fun p : ℝ × Pt => F' p.1 p.2) (Icc (-δ₁) δ₁ ×ˢ K) := by
    intro ⟨ε, x⟩ ⟨hε, hxK⟩
    have hxW : x ∈ W := hKW hxK
    have hxU : x ∈ U := hWU hxW
    have hε_ball : ε ∈ Metric.ball (0 : ℝ) δ₀ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [hε.1, hδ₁_def, hδ₀], by linarith [hε.2, hδ₁_def, hδ₀]⟩
    have hneg : (Matrix.of (jp (ε, x)).1).det < 0 := by
      rw [hjp]; exact hW_neg ε hε_ball x hxW
    have harg := hjp_contAt ε x hxU
    refine ContinuousAt.continuousWithinAt ?_
    refine (continuousAt_sum fun μ _ => continuousAt_sum fun ν _ => ?_).add
      (continuousAt_sum fun c _ => continuousAt_sum fun μ _ =>
        continuousAt_sum fun ν _ => ?_)
    · exact (show ContinuousAt ((fun p : JetSpace => dFg (GsG κ lam) (Matrix.of p.1) p.2 μ ν) ∘ jp) (ε, x) from
        (continuousAt_dFg_GsG κ lam hneg μ ν).comp harg).mul
        (show ContinuousAt ((fun z => h z μ ν) ∘ Prod.snd) (ε, x) from
          (hh_cont μ ν).continuousAt.comp continuous_snd.continuousAt)
    · exact (show ContinuousAt ((fun p : JetSpace => dFd (GsG κ lam) (Matrix.of p.1) p.2 μ ν c) ∘ jp) (ε, x) from
        (continuousAt_dFd_GsG κ lam hneg μ ν c).comp harg).mul
        (show ContinuousAt ((fun z => jetU h z c μ ν) ∘ Prod.snd) (ε, x) from
          ((continuous_apply ν).comp ((continuous_apply μ).comp ((continuous_apply c).comp hjet_cont))).continuousAt.comp
            continuous_snd.continuousAt)
  have hF'0_cont : Continuous (F' 0) := by
    rw [continuous_iff_continuousAt]
    intro x
    by_cases hxW : x ∈ W
    · have hxU : x ∈ U := hWU hxW
      let jpz : Pt → JetSpace := fun z => jp (0, z)
      have hneg0 : (Matrix.of (jpz x).1).det < 0 := by
        simpa [jpz, jp, jd_of_eta] using jg_det_gup_neg (hf.2.2.2 x hxU)
      have harg0 : ContinuousAt jpz x :=
        show ContinuousAt (jp ∘ fun z : Pt => ((0 : ℝ), z)) x from
          (hjp_contAt 0 x hxU).comp (continuousAt_const.prodMk continuousAt_id)
      refine (continuousAt_sum fun μ _ => continuousAt_sum fun ν _ => ?_).add
        (continuousAt_sum fun c _ => continuousAt_sum fun μ _ =>
          continuousAt_sum fun ν _ => ?_)
      · have hc := (continuousAt_dFg_GsG κ lam hneg0 μ ν).comp harg0
        exact (hc.congr (Filter.Eventually.of_forall fun z => by dsimp only [Function.comp_def, jpz, jp]; rw [jd_of_eta])).mul
          (hh_cont μ ν).continuousAt
      · have hc := (continuousAt_dFd_GsG κ lam hneg0 μ ν c).comp harg0
        exact (hc.congr (Filter.Eventually.of_forall fun z => by dsimp only [Function.comp_def, jpz, jp]; rw [jd_of_eta])).mul
          (((continuous_apply ν).comp ((continuous_apply μ).comp ((continuous_apply c).comp hjet_cont))).continuousAt)
    · have hnotK : x ∉ K := fun hK => hxW (hKW hK)
      have hev : F' 0 =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
        filter_upwards [(isClosed_tsupport h).isOpen_compl.mem_nhds hnotK] with z hz
        exact hF'_zero 0 z hz
      exact (continuousAt_const (y := (0 : ℝ))).congr hev.symm
  obtain ⟨M, hM⟩ := ((isCompact_Icc (a := -δ₁) (b := δ₁)).prod hK_comp).exists_bound_of_continuousOn hF'_contOn
  let bound : Pt → ℝ := K.indicator (fun _ => max M 0)
  have hbound_int : Integrable bound volume :=
    (integrableOn_const (hs := hK_comp.measure_lt_top.ne)).integrable_indicator hK_meas
  have hder := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := F) (F' := F') (x₀ := 0) (s := Metric.ball (0 : ℝ) δ₁) (bound := bound)
    (Metric.ball_mem_nhds 0 hδ₁)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ₀) fun ε hε => (hF_cont ε hε).aestronglyMeasurable)
    (by
      have h0 : F 0 = fun _ => 0 := funext fun x => by simp [F]
      rw [h0]; exact integrable_zero Pt ℝ volume)
    hF'0_cont.aestronglyMeasurable
    (ae_of_all _ fun x ε hε => by
      by_cases hx : x ∈ K
      · simp only [bound, indicator_of_mem hx]
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hε
        exact (hM (ε, x) ⟨⟨hε.1.le, hε.2.le⟩, hx⟩).trans (le_max_left _ _)
      · simp only [bound, indicator_of_notMem hx, hF'_zero ε x hx, norm_zero, le_rfl])
    hbound_int
    (ae_of_all _ fun x ε hε => by
      by_cases hx : x ∈ K
      · have hε_big : ε ∈ Metric.ball (0 : ℝ) δ₀ := Metric.ball_subset_ball (by linarith [hδ₁_def, hδ₀]) hε
        have hneg : (gup (g x) + ε • h x).det < 0 := hW_neg ε hε_big x (hKW hx)
        have hline := hasDerivAt_GsG_line κ lam (gup (g x) + ε • h x) (h x)
          (gupd g x + ε • jetU h x) (jetU h x) hneg (hhs x) (jetU_symm hhs x)
        have hshift : HasDerivAt (fun u : ℝ => u - ε) 1 ε := (hasDerivAt_id' ε).sub_const ε
        have hcomp : HasDerivAt (fun u : ℝ => GsG κ lam ((gup (g x) + ε • h x) + (u - ε) • h x)
            ((gupd g x + ε • jetU h x) + (u - ε) • jetU h x)) (F' ε x * 1) ε :=
          hline.comp_of_eq ε hshift (sub_self ε).symm
        have hfn : (fun u : ℝ => GsG κ lam ((gup (g x) + ε • h x) + (u - ε) • h x)
            ((gupd g x + ε • jetU h x) + (u - ε) • jetU h x)) =
            fun u : ℝ => GsG κ lam (gup (g x) + u • h x) (gupd g x + u • jetU h x) := by
          funext u
          arith_congr
          · ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
          · funext c i j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hfn, mul_one] at hcomp
        exact hcomp.sub_const _
      · have hconst : (fun u : ℝ => F u x) = fun _ => 0 := funext fun u => hF_zero u x hx
        rw [hconst, hF'_zero ε x hx]
        exact hasDerivAt_const ε (0 : ℝ))
  -- 4D integration by parts on ∫ x, F' 0 x
  have hIBP : ∫ x, F' 0 x = - ∫ x, ∑ μ, ∑ ν, E7 κ lam g μ ν x * h x μ ν := by
    have hh_supp : ∀ μ ν, HasCompactSupport (fun z => h z μ ν) := fun μ ν =>
      hhc.comp_left (g := fun M : Matrix (Fin 4) (Fin 4) ℝ => M μ ν) rfl
    have ht1_cont : ∀ μ ν, Continuous (fun x => dFg (GsG κ lam) (gup (g x)) (gupd g x) μ ν * h x μ ν) := by
      intro μ ν
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hxU : x ∈ U
      · have hneg : (Matrix.of (jp0 x).1).det < 0 := by rw [hjp0]; exact jg_det_gup_neg (hf.2.2.2 x hxU)
        exact (show ContinuousAt ((fun p : JetSpace => dFg (GsG κ lam) (Matrix.of p.1) p.2 μ ν) ∘ jp0) x from
          (continuousAt_dFg_GsG κ lam hneg μ ν).comp (hjp0_contAt x hxU)).mul
          (hh_cont μ ν).continuousAt
      · have hnot : x ∉ K := fun hK => hxU (hhsU hK)
        have hev : (fun z => dFg (GsG κ lam) (gup (g z)) (gupd g z) μ ν * h z μ ν) =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [(isClosed_tsupport h).isOpen_compl.mem_nhds hnot] with z hz
          rw [image_eq_zero_of_notMem_tsupport hz]; simp
        exact (continuousAt_const (y := (0 : ℝ))).congr hev.symm
    have ht2_cont : ∀ c μ ν, Continuous (fun x => dFd (GsG κ lam) (gup (g x)) (gupd g x) μ ν c * jetU h x c μ ν) := by
      intro c μ ν
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hxU : x ∈ U
      · have hneg : (Matrix.of (jp0 x).1).det < 0 := by rw [hjp0]; exact jg_det_gup_neg (hf.2.2.2 x hxU)
        exact (show ContinuousAt ((fun p : JetSpace => dFd (GsG κ lam) (Matrix.of p.1) p.2 μ ν c) ∘ jp0) x from
          (continuousAt_dFd_GsG κ lam hneg μ ν c).comp (hjp0_contAt x hxU)).mul
          ((continuous_apply ν).comp ((continuous_apply μ).comp ((continuous_apply c).comp hjet_cont))).continuousAt
      · have hnot : x ∉ K := fun hK => hxU (hhsU hK)
        have hev : (fun z => dFd (GsG κ lam) (gup (g z)) (gupd g z) μ ν c * jetU h z c μ ν) =ᶠ[𝓝 x] fun _ => 0 := by
          filter_upwards [(isClosed_tsupport h).isOpen_compl.mem_nhds hnot] with z hz
          rw [jetU_zero_of_notMem_tsupport hz]; simp
        exact (continuousAt_const (y := (0 : ℝ))).congr hev.symm
    have ht3_cont : ∀ c μ ν, Continuous (fun x =>
        pd (fun z => dFd (GsG κ lam) (gup (g z)) (gupd g z) μ ν c) c x * h x μ ν) := by
      intro c μ ν
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hxU : x ∈ U
      · have hdFd_cd : ContDiffAt ℝ 1 (fun z => dFd (GsG κ lam) (gup (g z)) (gupd g z) μ ν c) x :=
          jg_dFd_contDiffAt (lam := lam) hκ hf hxU (k := 1) (by norm_num) μ ν c
        exact ((jg_pd_contDiffAt hdFd_cd (k := 0) (by norm_num) c).continuousAt).mul (hh_cont μ ν).continuousAt
      · have hnot : x ∉ K := fun hK => hxU (hhsU hK)
        have hev : (fun z => pd (fun w => dFd (GsG κ lam) (gup (g w)) (gupd g w) μ ν c) c z * h z μ ν) =ᶠ[𝓝 x]
            fun _ => 0 := by
          filter_upwards [(isClosed_tsupport h).isOpen_compl.mem_nhds hnot] with z hz
          rw [image_eq_zero_of_notMem_tsupport hz]; simp
        exact (continuousAt_const (y := (0 : ℝ))).congr hev.symm
    have ht1_int : ∀ μ ν, Integrable (fun x => dFg (GsG κ lam) (gup (g x)) (gupd g x) μ ν * h x μ ν) volume :=
      fun μ ν => (ht1_cont μ ν).integrable_of_hasCompactSupport (hh_supp μ ν).mul_left
    have ht2_int : ∀ c μ ν, Integrable (fun x => dFd (GsG κ lam) (gup (g x)) (gupd g x) μ ν c * jetU h x c μ ν) volume :=
      fun c μ ν => (ht2_cont c μ ν).integrable_of_hasCompactSupport
        (((hh_supp μ ν).fderiv_apply ℝ (Pi.single c 1)).mul_left)
    have ht3_int : ∀ c μ ν, Integrable (fun x =>
        pd (fun z => dFd (GsG κ lam) (gup (g z)) (gupd g z) μ ν c) c x * h x μ ν) volume :=
      fun c μ ν => (ht3_cont c μ ν).integrable_of_hasCompactSupport (hh_supp μ ν).mul_left
    have hparts : ∀ c μ ν,
        ∫ x, dFd (GsG κ lam) (gup (g x)) (gupd g x) μ ν c * jetU h x c μ ν =
        - ∫ x, pd (fun z => dFd (GsG κ lam) (gup (g z)) (gupd g z) μ ν c) c x * h x μ ν := by
      intro c μ ν
      let w : Pt → ℝ := fun z => dFd (GsG κ lam) (gup (g z)) (gupd g z) μ ν c * h z μ ν
      have hw_cd : ContDiff ℝ 1 w := by
        rw [contDiff_iff_contDiffAt]
        intro x
        by_cases hxU : x ∈ U
        · exact (jg_dFd_contDiffAt (lam := lam) hκ hf hxU (k := 1) (by norm_num) μ ν c).mul
            ((hh μ ν).of_le (by norm_num)).contDiffAt
        · have hnot : x ∉ K := fun hK => hxU (hhsU hK)
          have hev : w =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
            filter_upwards [(isClosed_tsupport h).isOpen_compl.mem_nhds hnot] with z hz
            dsimp [w]; rw [image_eq_zero_of_notMem_tsupport hz]; simp
          exact (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq hev
      have hw_supp : HasCompactSupport w := (hh_supp μ ν).mul_left
      have h0 := ja_integral_pd_eq_zero hw_cd hw_supp c
      have hpd_eq : pd w c = fun x =>
          pd (fun z => dFd (GsG κ lam) (gup (g z)) (gupd g z) μ ν c) c x * h x μ ν +
          dFd (GsG κ lam) (gup (g x)) (gupd g x) μ ν c * jetU h x c μ ν := by
        funext x
        by_cases hxU : x ∈ U
        · rw [pd_mul
            ((jg_dFd_contDiffAt (lam := lam) hκ hf hxU (k := 1) (by norm_num) μ ν c).differentiableAt one_ne_zero)
            ((hh μ ν).differentiable (by norm_num) x) c]
          unfold jetU; ring
        · have hnot : x ∉ K := fun hK => hxU (hhsU hK)
          have hev : w =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
            filter_upwards [(isClosed_tsupport h).isOpen_compl.mem_nhds hnot] with z hz
            dsimp [w]; rw [image_eq_zero_of_notMem_tsupport hz]; simp
          have hpd0 : pd w c x = 0 := by
            rw [pd_eq_of_eventuallyEq hev c]
            simp [pd]
          rw [hpd0, image_eq_zero_of_notMem_tsupport hnot, jetU_zero_of_notMem_tsupport hnot]
          simp
      rw [hpd_eq, integral_add (ht3_int c μ ν) (ht2_int c μ ν)] at h0
      linarith
    have hF'0 : F' 0 = fun x =>
        (∑ μ, ∑ ν, dFg (GsG κ lam) (gup (g x)) (gupd g x) μ ν * h x μ ν) +
        (∑ c, ∑ μ, ∑ ν, dFd (GsG κ lam) (gup (g x)) (gupd g x) μ ν c * jetU h x c μ ν) := by
      funext x; simp [F']
    rw [hF'0,
      integral_add (integrable_finsetSum _ fun μ _ => integrable_finsetSum _ fun ν _ => ht1_int μ ν)
        (integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun μ _ =>
          integrable_finsetSum _ fun ν _ => ht2_int c μ ν),
      integral_finsetSum _ fun μ _ => integrable_finsetSum _ fun ν _ => ht1_int μ ν,
      integral_finsetSum _ fun c _ => integrable_finsetSum _ fun μ _ =>
        integrable_finsetSum _ fun ν _ => ht2_int c μ ν]
    simp_rw [integral_finsetSum _ fun ν _ => ht1_int _ ν,
      integral_finsetSum _ fun μ _ => integrable_finsetSum _ fun ν _ => ht2_int _ μ ν,
      integral_finsetSum _ fun ν _ => ht2_int _ _ ν, hparts, Finset.sum_neg_distrib]
    have hE7_int : ∀ μ ν, Integrable (fun x => E7 κ lam g μ ν x * h x μ ν) volume := fun μ ν => by
      have heq : (fun x => E7 κ lam g μ ν x * h x μ ν) = fun x =>
          (∑ c, pd (fun z => dFd (GsG κ lam) (gup (g z)) (gupd g z) μ ν c) c x * h x μ ν) -
          dFg (GsG κ lam) (gup (g x)) (gupd g x) μ ν * h x μ ν := by
        funext x; simp [E7, sub_mul, Finset.sum_mul]
      rw [heq]
      exact (integrable_finsetSum _ fun c _ => ht3_int c μ ν).sub (ht1_int μ ν)
    rw [integral_finsetSum _ fun μ _ => integrable_finsetSum _ fun ν _ => hE7_int μ ν]
    simp_rw [integral_finsetSum _ fun ν _ => hE7_int _ ν]
    have hE7_eq : ∀ μ ν, ∫ x, E7 κ lam g μ ν x * h x μ ν =
        (∑ c, ∫ x, pd (fun z => dFd (GsG κ lam) (gup (g z)) (gupd g z) μ ν c) c x * h x μ ν) -
        ∫ x, dFg (GsG κ lam) (gup (g x)) (gupd g x) μ ν * h x μ ν := fun μ ν => by
      have heq : (fun x => E7 κ lam g μ ν x * h x μ ν) = fun x =>
          (∑ c, pd (fun z => dFd (GsG κ lam) (gup (g z)) (gupd g z) μ ν c) c x * h x μ ν) -
          dFg (GsG κ lam) (gup (g x)) (gupd g x) μ ν * h x μ ν := by
        funext x; simp [E7, sub_mul, Finset.sum_mul]
      rw [heq, integral_sub (integrable_finsetSum _ fun c _ => ht3_int c μ ν) (ht1_int μ ν),
        integral_finsetSum _ fun c _ => ht3_int c μ ν]
    simp_rw [hE7_eq, Finset.sum_sub_distrib]
    have hcomm : ∑ c, ∑ μ, ∑ ν, ∫ x, pd (fun z => dFd (GsG κ lam) (gup (g z)) (gupd g z) μ ν c) c x * h x μ ν =
        ∑ μ, ∑ ν, ∑ c, ∫ x, pd (fun z => dFd (GsG κ lam) (gup (g z)) (gupd g z) μ ν c) c x * h x μ ν := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
    rw [hcomm]
    ring
  have hact : actionDiffGstar κ lam g h = fun ε => ∫ x, F ε x := rfl
  rw [hact, ← hIBP]
  exact hder.2

private lemma continuousOn_E7 {κ lam : ℝ} {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt}
    (hκ : κ ≠ 0) (hf : Fld 2 g U) (μ ν : Fin 4) :
    ContinuousOn (E7 κ lam g μ ν) U := by
  intro x hx
  refine ContinuousAt.continuousWithinAt ?_
  have h1 : ContinuousAt (fun z => ∑ α, pd (fun w => dFd (GsG κ lam) (gup (g w)) (gupd g w) μ ν α) α z) x :=
    continuousAt_sum fun α _ =>
      (jg_pd_contDiffAt (jg_dFd_contDiffAt (lam := lam) hκ hf hx (k := 1) (by norm_num) μ ν α)
        (k := 0) (by norm_num) α).continuousAt
  let jp0 : Pt → JetSpace := fun z => ((fun i j => gup (g z) i j), gupd g z)
  have hGg := gup_gupd_continuousAt hf hx
  have hjp0 : ContinuousAt jp0 x :=
    (continuousAt_pi.mpr fun i => continuousAt_pi.mpr fun j => hGg.1 i j).prodMk hGg.2
  have hneg : (Matrix.of (jp0 x).1).det < 0 := jg_det_gup_neg (hf.2.2.2 x hx)
  have h2 : ContinuousAt (fun z => dFg (GsG κ lam) (gup (g z)) (gupd g z) μ ν) x :=
    show ContinuousAt ((fun p : JetSpace => dFg (GsG κ lam) (Matrix.of p.1) p.2 μ ν) ∘ jp0) x from
      (continuousAt_dFg_GsG κ lam hneg μ ν).comp hjp0
  exact h1.sub h2

theorem eqHamiltonIntegralGstar : EqHamiltonIntegralGstar := by
  refine ⟨fun κ lam g h U hκ hf hh hhs hhc hhsU =>
    hasDerivAt_actionDiffGstar hκ hf hh hhs hhc hhsU, ?_⟩
  intro κ lam g U m hκ hf hm_cont hm_symm
  constructor
  · intro hstat x hx μ₀ ν₀
    have hdiff_cont : ContinuousOn (fun z => m μ₀ ν₀ z - E7 κ lam g μ₀ ν₀ z) U :=
      (hm_cont μ₀ ν₀).sub (continuousOn_E7 hκ hf μ₀ ν₀)
    have h0 : m μ₀ ν₀ x - E7 κ lam g μ₀ ν₀ x = 0 := by
      refine duBois_reymond_pt hf.1 hdiff_cont ?_ x hx
      intro φ hφ hφc hφs
      let h : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun z => φ z • symE μ₀ ν₀
      have hh_cd : ∀ μ ν, ContDiff ℝ (⊤ : ℕ∞) (fun z => h z μ ν) := fun μ ν =>
        hφ.mul contDiff_const
      have hh_symm : ∀ z μ ν, h z μ ν = h z ν μ := fun z μ ν => by
        simp only [h, Matrix.smul_apply, smul_eq_mul, symE_symm]
      have hh_supp_sub : tsupport h ⊆ tsupport φ := by
        refine closure_minimal (fun z hz => ?_) (isClosed_tsupport φ)
        rw [Function.mem_support] at hz
        have hφz : φ z ≠ 0 := by
          intro h0; apply hz; simp [h, h0]
        exact subset_closure hφz
      have hh_comp : HasCompactSupport h :=
        hφc.of_isClosed_subset (isClosed_tsupport h) hh_supp_sub
      have hd := hasDerivAt_actionDiffGstar (lam := lam) hκ hf
        (fun μ ν => (hh_cd μ ν).of_le (by norm_cast)) hh_symm hh_comp (hh_supp_sub.trans hφs)
      have hzero := hstat h hh_cd hh_symm hh_comp (hh_supp_sub.trans hφs)
      rw [hd.deriv] at hzero
      have hE7_int : Integrable (fun z => ∑ μ, ∑ ν, E7 κ lam g μ ν z * h z μ ν) volume := by
        have hcont : Continuous (fun z => ∑ μ, ∑ ν, E7 κ lam g μ ν z * h z μ ν) := by
          rw [continuous_iff_continuousAt]
          intro z
          by_cases hzU : z ∈ U
          · exact continuousAt_sum fun μ _ =>
              continuousAt_sum fun ν _ =>
                ((continuousOn_E7 hκ hf μ ν z hzU).continuousAt (hf.1.mem_nhds hzU)).mul
                  (hh_cd μ ν).continuous.continuousAt
          · have hnot : z ∉ tsupport h := fun hk => hzU ((hh_supp_sub.trans hφs) hk)
            have hev : (fun w => ∑ μ, ∑ ν, E7 κ lam g μ ν w * h w μ ν) =ᶠ[𝓝 z] fun _ => 0 := by
              filter_upwards [(isClosed_tsupport h).isOpen_compl.mem_nhds hnot] with w hw
              rw [image_eq_zero_of_notMem_tsupport hw]; simp
            exact (continuousAt_const (y := (0 : ℝ))).congr hev.symm
        have hsupp : HasCompactSupport (fun z => ∑ μ, ∑ ν, E7 κ lam g μ ν z * h z μ ν) := by
          refine hh_comp.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun z hz => ?_) (isClosed_tsupport h))
          rw [Function.mem_support] at hz
          by_contra hnot
          apply hz
          rw [image_eq_zero_of_notMem_tsupport hnot]; simp
        exact hcont.integrable_of_hasCompactSupport hsupp
      have hm_int : Integrable (fun z => ∑ μ, ∑ ν, m μ ν z * h z μ ν) volume := by
        have hcont : Continuous (fun z => ∑ μ, ∑ ν, m μ ν z * h z μ ν) := by
          rw [continuous_iff_continuousAt]
          intro z
          by_cases hzU : z ∈ U
          · exact continuousAt_sum fun μ _ =>
              continuousAt_sum fun ν _ =>
                ((hm_cont μ ν z hzU).continuousAt (hf.1.mem_nhds hzU)).mul
                  (hh_cd μ ν).continuous.continuousAt
          · have hnot : z ∉ tsupport h := fun hk => hzU ((hh_supp_sub.trans hφs) hk)
            have hev : (fun w => ∑ μ, ∑ ν, m μ ν w * h w μ ν) =ᶠ[𝓝 z] fun _ => 0 := by
              filter_upwards [(isClosed_tsupport h).isOpen_compl.mem_nhds hnot] with w hw
              rw [image_eq_zero_of_notMem_tsupport hw]; simp
            exact (continuousAt_const (y := (0 : ℝ))).congr hev.symm
        have hsupp : HasCompactSupport (fun z => ∑ μ, ∑ ν, m μ ν z * h z μ ν) := by
          refine hh_comp.of_isClosed_subset (isClosed_tsupport _) (closure_minimal (fun z hz => ?_) (isClosed_tsupport h))
          rw [Function.mem_support] at hz
          by_contra hnot
          apply hz
          rw [image_eq_zero_of_notMem_tsupport hnot]; simp
        exact hcont.integrable_of_hasCompactSupport hsupp
      have hcomb : ∫ z, (m μ₀ ν₀ z - E7 κ lam g μ₀ ν₀ z) * φ z =
          (∫ z, ∑ μ, ∑ ν, m μ ν z * h z μ ν) - ∫ z, ∑ μ, ∑ ν, E7 κ lam g μ ν z * h z μ ν := by
        rw [← integral_sub hm_int hE7_int]
        arith_congr; funext z
        by_cases hzU : z ∈ U
        · have hsub : (∑ μ, ∑ ν, m μ ν z * h z μ ν) - ∑ μ, ∑ ν, E7 κ lam g μ ν z * h z μ ν =
              (∑ μ, ∑ ν, (m μ ν z - E7 κ lam g μ ν z) * symE μ₀ ν₀ μ ν) * φ z := by
            simp only [h, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, sub_mul]
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun μ _ => ?_
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun ν _ => by ring
          rw [hsub, sum_symE_eq (fun μ ν => m μ ν z - E7 κ lam g μ ν z)
            (fun μ ν => by rw [hm_symm z hzU μ ν, E7_symm]) μ₀ ν₀]
        · have hnot : z ∉ tsupport φ := fun hmem => hzU (hφs hmem)
          have hφ0 : φ z = 0 := image_eq_zero_of_notMem_tsupport hnot
          simp [h, hφ0]
      linarith
    linarith
  · intro hE7 h hh_cd hh_symm hh_comp hh_supp
    have hd := hasDerivAt_actionDiffGstar (lam := lam) hκ hf
      (fun μ ν => (hh_cd μ ν).of_le (by norm_cast)) hh_symm hh_comp hh_supp
    rw [hd.deriv]
    have heq : (fun z => ∑ μ, ∑ ν, E7 κ lam g μ ν z * h z μ ν) =
        fun z => ∑ μ, ∑ ν, m μ ν z * h z μ ν := by
      funext z
      by_cases hzU : z ∈ U
      · refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
        rw [hE7 z hzU μ ν]
      · have hnot : z ∉ tsupport h := fun hk => hzU (hh_supp hk)
        rw [image_eq_zero_of_notMem_tsupport hnot]
        simp
    rw [heq]
    ring

end GravityIntegral

end Einstein1916.Hamilton
