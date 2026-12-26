import EinsteinFormal.Hamilton1916.Statements51d
import EinsteinFormal.Hamilton1916.Proofs51c

/-!
# Proofs: the common variation of gravitation and matter (1916 *Hamilton*), leg 51d

Proves `EqHamiltonJoint` and `EqHamiltonSeparated` of `Statements51d`.

Outline:
1. For fields `u : ℝ⁴ → V` in a finite-dimensional space `V` and `L(u, ∂u)`, C² on an open set of arguments: the first
   variation is `∫ elForm L u x (v x)` (`fv_hasDerivAt`), `elForm L u x : V →L[ℝ] ℝ` the Euler–Lagrange form. The variation
   stays in the open set for small `ε` by the tube lemma; then differentiation under the integral and partial integration.
2. The fundamental lemma for test fields `φ • w` (`fund_lemma`).
3. `V = (g^{μν}) × (q_(ϱ))`: `elForm` on the directions `(symE μ ν, 0)` and `(0, e_i)` is `−E4` and `−E5`.
4. `ℌ* = 𝔊* + 𝔐`: `E4 = E7 − ∂𝔐/∂g^{μν}`, `E5 = E8`.
5. The electromagnetic `𝔐` as an example of the hypotheses, and the conservation law (21) from the variational principle.
-/

set_option autoImplicit false

namespace Einstein1916.Hamilton

open Matrix Finset MeasureTheory Filter Topology Set
open Einstein1915.Nov4 (Pt pd pd_mul pd_eq_of_eventuallyEq)
open Einstein1916.Grundlage (gup)
open Einstein1918.Energiesatz (sG PG GsG chrG gupd)

/-! ## 1. The first variation for fields in a finite-dimensional space -/

section FirstVariation

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The field and its four partial derivatives at `x`. -/
private noncomputable def jet (u : Pt → V) (x : Pt) : V × (Fin 4 → V) :=
  (u x, fun c => fderiv ℝ u x (Pi.single c 1))

/-- The partial derivative of `L` by `∂u/∂x_c` along the field. -/
private noncomputable def momForm (L : V × (Fin 4 → V) → ℝ) (u : Pt → V) (c : Fin 4) (x : Pt) : V →L[ℝ] ℝ :=
  (fderiv ℝ L (jet u x)).comp
    ((ContinuousLinearMap.inr ℝ V (Fin 4 → V)).comp (ContinuousLinearMap.single ℝ (fun _ : Fin 4 => V) c))

/-- The Euler–Lagrange form `∂L/∂u − ∑_c ∂_c (∂L/∂(∂_c u))`. -/
private noncomputable def elForm (L : V × (Fin 4 → V) → ℝ) (u : Pt → V) (x : Pt) : V →L[ℝ] ℝ :=
  (fderiv ℝ L (jet u x)).comp (ContinuousLinearMap.inl ℝ V (Fin 4 → V))
    - ∑ c, fderiv ℝ (momForm L u c) x (Pi.single c 1)

private lemma cont_of_zero_off {W : Type*} [TopologicalSpace W] [Zero W] {f : Pt → W} {U K : Set Pt}
    (hK : IsClosed K) (hKU : K ⊆ U) (h1 : ∀ x ∈ U, ContinuousAt f x) (h0 : ∀ x, x ∉ K → f x = 0) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x ∈ U
  · exact h1 x hx
  · refine (continuousAt_const (y := (0 : W))).congr ?_
    filter_upwards [hK.isOpen_compl.mem_nhds fun h => hx (hKU h)] with z hz
    exact (h0 z hz).symm

private lemma jet_contDiffAt {u : Pt → V} {x : Pt} (hu : ContDiffAt ℝ 2 u x) : ContDiffAt ℝ 1 (jet u) x := by
  refine (hu.of_le (by norm_num)).prodMk (contDiffAt_pi.mpr fun c => ?_)
  exact (hu.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

private lemma jet_zero_off {v : Pt → V} {x : Pt} (hx : x ∉ tsupport v) : jet v x = 0 := by
  have h1 : v x = 0 := image_eq_zero_of_notMem_tsupport hx
  have h2 : fderiv ℝ v x = 0 :=
    image_eq_zero_of_notMem_tsupport fun h => hx (tsupport_fderiv_subset ℝ h)
  ext <;> simp [jet, h1, h2]

private lemma momForm_contDiffAt {L : V × (Fin 4 → V) → ℝ} {O : Set (V × (Fin 4 → V))} (hO : IsOpen O)
    (hL : ContDiffOn ℝ 2 L O) {u : Pt → V} {x : Pt} (hu : ContDiffAt ℝ 2 u x) (hx : jet u x ∈ O) (c : Fin 4) :
    ContDiffAt ℝ 1 (momForm L u c) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ L) (jet u x) :=
    ((hL _ hx).contDiffAt (hO.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)
  exact (h1.comp x (jet_contDiffAt hu)).clm_comp contDiffAt_const

private lemma elForm_continuousAt {L : V × (Fin 4 → V) → ℝ} {O : Set (V × (Fin 4 → V))} (hO : IsOpen O)
    (hL : ContDiffOn ℝ 2 L O) {u : Pt → V} {x : Pt} (hu : ContDiffAt ℝ 2 u x) (hx : jet u x ∈ O) :
    ContinuousAt (elForm L u) x := by
  have h1 : ContinuousAt (fderiv ℝ L) (jet u x) :=
    (((hL _ hx).contDiffAt (hO.mem_nhds hx)).fderiv_right (m := 1) (by norm_num)).continuousAt
  have h2 : ContinuousAt (fun z => fderiv ℝ L (jet u z)) x :=
    ContinuousAt.comp (f := jet u) (g := fderiv ℝ L) h1 (jet_contDiffAt hu).continuousAt
  refine (h2.clm_comp continuousAt_const).sub ?_
  refine tendsto_finsetSum _ fun c _ => ?_
  exact ((momForm_contDiffAt hO hL hu hx c).continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const

set_option maxHeartbeats 2000000 in
/-- The first variation of `∫ L(u, ∂u)`. -/
private theorem fv_hasDerivAt {L : V × (Fin 4 → V) → ℝ} {O : Set (V × (Fin 4 → V))} (hO : IsOpen O)
    (hL : ContDiffOn ℝ 2 L O) {u v : Pt → V} {U : Set Pt} (hU : IsOpen U) (hu : ContDiffOn ℝ 2 u U)
    (hj : ∀ x ∈ U, jet u x ∈ O) (hv : ContDiff ℝ 2 v) (hvc : HasCompactSupport v) (hvU : tsupport v ⊆ U) :
    HasDerivAt (fun ε : ℝ => ∫ x, (L (jet u x + ε • jet v x) - L (jet u x))) (∫ x, elForm L u x (v x)) 0 := by
  have huA : ∀ x ∈ U, ContDiffAt ℝ 2 u x := fun x hx => (hu x hx).contDiffAt (hU.mem_nhds hx)
  have hjv : Continuous (jet v) := continuous_iff_continuousAt.mpr fun x => (jet_contDiffAt hv.contDiffAt).continuousAt
  have hLd : ∀ p ∈ O, HasFDerivAt L (fderiv ℝ L p) p := fun p hp =>
    (((hL p hp).contDiffAt (hO.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt
  have hLc : ∀ p ∈ O, ContinuousAt (fderiv ℝ L) p := fun p hp =>
    (((hL p hp).contDiffAt (hO.mem_nhds hp)).fderiv_right (m := 1) (by norm_num)).continuousAt
  -- the varied argument, and the open set of (ε, x) where it lies in O
  let ψ : ℝ × Pt → V × (Fin 4 → V) := fun p => jet u p.2 + p.1 • jet v p.2
  have hψ : ∀ p : ℝ × Pt, p.2 ∈ U → ContinuousAt ψ p := fun p hp =>
    (ContinuousAt.comp (f := Prod.snd) (g := jet u) (jet_contDiffAt (huA p.2 hp)).continuousAt
      continuous_snd.continuousAt).add
      (continuous_fst.smul (hjv.comp continuous_snd)).continuousAt
  let S : Set (ℝ × Pt) := (univ ×ˢ U) ∩ ψ ⁻¹' O
  have hS : IsOpen S :=
    ContinuousOn.isOpen_inter_preimage (fun p hp => (hψ p hp.2).continuousWithinAt) (isOpen_univ.prod hU) hO
  have hK : IsCompact (tsupport v) := hvc
  have h0S : ({0} : Set ℝ) ×ˢ tsupport v ⊆ S := by
    rintro ⟨ε, x⟩ ⟨hε, hx⟩
    rw [mem_singleton_iff] at hε
    simp only at hε hx
    subst hε
    refine ⟨⟨mem_univ _, hvU hx⟩, ?_⟩
    simpa [ψ] using hj x (hvU hx)
  obtain ⟨T, W, hT, hW, h0T, hKW, hTW⟩ := generalized_tube_lemma isCompact_singleton hK hS h0S
  obtain ⟨δ, hδ, hδT⟩ := Metric.isOpen_iff.mp hT 0 (h0T rfl)
  have hmem : ∀ ε ∈ Metric.ball (0 : ℝ) δ, ∀ x ∈ W, (ε, x) ∈ S := fun ε hε x hx => hTW ⟨hδT hε, hx⟩
  have hWU : W ⊆ U := fun x hx => (hmem 0 (Metric.mem_ball_self hδ) x hx).1.2
  let F : ℝ → Pt → ℝ := fun ε x => L (jet u x + ε • jet v x) - L (jet u x)
  let F' : ℝ → Pt → ℝ := fun ε x => fderiv ℝ L (jet u x + ε • jet v x) (jet v x)
  have hF0 : ∀ ε x, x ∉ tsupport v → F ε x = 0 := fun ε x hx => by simp [F, jet_zero_off hx]
  have hF'0 : ∀ ε x, x ∉ tsupport v → F' ε x = 0 := fun ε x hx => by simp [F', jet_zero_off hx]
  have hψx : ∀ ε, ∀ x ∈ U, ContinuousAt (fun z => jet u z + ε • jet v z) x := fun ε x hx =>
    (jet_contDiffAt (huA x hx)).continuousAt.fun_add
      ((continuous_const_smul (T := V × (Fin 4 → V)) (ε : ℝ)).comp hjv).continuousAt
  have hFc : ∀ ε ∈ Metric.ball (0 : ℝ) δ, Continuous (F ε) := fun ε hε =>
    cont_of_zero_off (isClosed_tsupport v) hKW (fun x hx =>
      (ContinuousAt.comp (f := fun z => jet u z + ε • jet v z) (g := L)
        (hLd _ (hmem ε hε x hx).2).continuousAt (hψx ε x (hWU hx))).sub
      (ContinuousAt.comp (f := jet u) (g := L) (hLd _ (hj x (hWU hx))).continuousAt
        (jet_contDiffAt (huA x (hWU hx))).continuousAt)) (hF0 ε)
  have hF'c0 : Continuous (F' 0) :=
    cont_of_zero_off (isClosed_tsupport v) hKW (fun x hx =>
      (ContinuousAt.comp (f := fun z => jet u z + (0 : ℝ) • jet v z) (g := fderiv ℝ L)
        (hLc _ (hmem 0 (Metric.mem_ball_self hδ) x hx).2) (hψx 0 x (hWU hx))).clm_apply hjv.continuousAt) (hF'0 0)
  have hball : ∀ ε ∈ Icc (-(δ / 2)) (δ / 2), ε ∈ Metric.ball (0 : ℝ) δ := fun ε hε => by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hε.1, hε.2]
  have hF'on : ContinuousOn (fun p : ℝ × Pt => F' p.1 p.2) (Icc (-(δ / 2)) (δ / 2) ×ˢ tsupport v) := by
    rintro ⟨ε, x⟩ ⟨hε, hx⟩
    have hm := hmem ε (hball ε hε) x (hKW hx)
    exact ((ContinuousAt.comp (f := ψ) (g := fderiv ℝ L) (x := (ε, x)) (hLc _ hm.2) (hψ _ hm.1.2)).clm_apply
      (hjv.comp continuous_snd).continuousAt).continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hF'on
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
    (F := F) (F' := F') (x₀ := 0) (s := Metric.ball (0 : ℝ) (δ / 2))
    (bound := (tsupport v).indicator fun _ => max M 0)
    (Metric.ball_mem_nhds 0 (half_pos hδ))
    (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) fun ε hε => (hFc ε hε).aestronglyMeasurable)
    (by
      have h0 : F 0 = fun _ => 0 := funext fun x => by simp [F]
      rw [h0]; exact integrable_zero Pt ℝ volume)
    hF'c0.aestronglyMeasurable
    (ae_of_all _ fun x ε hε => by
      by_cases hx : x ∈ tsupport v
      · rw [indicator_of_mem hx]
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hε
        exact (hM (ε, x) ⟨⟨hε.1.le, hε.2.le⟩, hx⟩).trans (le_max_left _ _)
      · rw [indicator_of_notMem hx, hF'0 ε x hx, norm_zero])
    ((integrableOn_const (hs := hK.measure_lt_top.ne)).integrable_indicator (isClosed_tsupport v).measurableSet)
    (ae_of_all _ fun x ε hε => by
      by_cases hx : x ∈ tsupport v
      · have hm := hmem ε (Metric.ball_subset_ball (by linarith) hε) x (hKW hx)
        have hl : HasDerivAt (fun t : ℝ => jet u x + t • jet v x) (jet v x) ε := by
          simpa only [one_smul] using ((hasDerivAt_id' ε).smul_const (jet v x)).const_add (jet u x)
        exact ((hLd _ hm.2).comp_hasDerivAt ε hl).sub_const _
      · have hc : (fun t : ℝ => F t x) = fun _ => 0 := funext fun t => hF0 t x hx
        rw [hc, hF'0 ε x hx]
        exact hasDerivAt_const ε (0 : ℝ))).2
  -- partial integration
  let w : Fin 4 → Pt → ℝ := fun c x => momForm L u c x (v x)
  have hw0 : ∀ c x, x ∉ tsupport v → w c x = 0 := fun c x hx => by
    simp [w, image_eq_zero_of_notMem_tsupport hx]
  have hwA : ∀ c, ∀ x ∈ U, ContDiffAt ℝ 1 (w c) x := fun c x hx =>
    (momForm_contDiffAt hO hL (huA x hx) (hj x hx) c).clm_apply (hv.of_le (by norm_num)).contDiffAt
  have hw1 : ∀ c, ContDiff ℝ 1 (w c) := fun c => contDiff_iff_contDiffAt.mpr fun x => by
    by_cases hx : x ∈ U
    · exact hwA c x hx
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds fun h => hx (hvU h)] with z hz
      exact hw0 c z hz
  have hwc : ∀ c, HasCompactSupport (w c) := fun c => HasCompactSupport.intro hK fun x hx => hw0 c x hx
  have hpt : ∀ x, F' 0 x = elForm L u x (v x) + ∑ c, pd (w c) c x := by
    intro x
    by_cases hx : x ∈ U
    · have hpd : ∀ c, pd (w c) c x = fderiv ℝ (momForm L u c) x (Pi.single c 1) (v x)
          + fderiv ℝ L (jet u x) (0, Pi.single c (fderiv ℝ v x (Pi.single c 1))) := fun c => by
        have h := (((momForm_contDiffAt hO hL (huA x hx) (hj x hx) c).differentiableAt one_ne_zero).hasFDerivAt).clm_apply
          (hv.differentiable (by norm_num) x).hasFDerivAt
        have h' : fderiv ℝ (w c) x = _ := h.fderiv
        rw [pd, h']
        simp [momForm, add_comm]
      have hsplit : jet v x = (v x, 0) + ∑ c, ((0 : V), (Pi.single c (fderiv ℝ v x (Pi.single c 1)) : Fin 4 → V)) := by
        refine Prod.ext (by simp [jet, Prod.fst_sum]) ?_
        simp only [jet, Prod.snd_add, Prod.snd_sum, zero_add]
        exact (Finset.univ_sum_single fun c => fderiv ℝ v x (Pi.single c 1)).symm
      have hz : F' 0 x = fderiv ℝ L (jet u x) (jet v x) := by simp [F']
      rw [hz, hsplit, map_add, map_sum, Finset.sum_congr rfl fun c _ => hpd c, Finset.sum_add_distrib]
      have he : elForm L u x (v x) = fderiv ℝ L (jet u x) (v x, 0)
          - ∑ c, fderiv ℝ (momForm L u c) x (Pi.single c 1) (v x) := by
        unfold elForm
        rw [_root_.sub_apply, _root_.sum_apply]
        rfl
      rw [he]
      ring
    · have hnot : x ∉ tsupport v := fun h => hx (hvU h)
      have hpd : ∀ c, pd (w c) c x = 0 := fun c => by
        have h : w c =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
          filter_upwards [(isClosed_tsupport v).isOpen_compl.mem_nhds hnot] with z hz
          exact hw0 c z hz
        rw [pd_eq_of_eventuallyEq h c]; simp [pd]
      simp [hF'0 0 x hnot, hpd, image_eq_zero_of_notMem_tsupport hnot]
  have hpdi : ∀ c, Integrable (pd (w c) c) volume := fun c =>
    (ja_continuous_pd (hw1 c) c).integrable_of_hasCompactSupport ((hwc c).fderiv_apply ℝ (Pi.single c 1))
  have hF'i : Integrable (F' 0) volume :=
    hF'c0.integrable_of_hasCompactSupport (HasCompactSupport.intro hK fun x hx => hF'0 0 x hx)
  have hfin : ∫ x, elForm L u x (v x) = ∫ x, F' 0 x := by
    have h : (fun x => elForm L u x (v x)) = fun x => F' 0 x - ∑ c, pd (w c) c x := funext fun x => by
      rw [hpt x]; ring
    rw [h, integral_sub hF'i (integrable_finsetSum _ fun c _ => hpdi c),
      integral_finsetSum _ fun c _ => hpdi c,
      Finset.sum_eq_zero fun c _ => ja_integral_pd_eq_zero (hw1 c) (hwc c) c, sub_zero]
  rw [hfin]
  exact hder

end FirstVariation

/-! ## 2. The fundamental lemma -/

private lemma fund_lemma {f : Pt → ℝ} {U : Set Pt} (hU : IsOpen U) (hf : ContinuousOn f U)
    (h0 : ∀ φ : Pt → ℝ, ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ U → ∫ x, φ x * f x = 0) :
    ∀ x ∈ U, f x = 0 := by
  have hae := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (μ := volume)
    (hf.locallyIntegrableOn hU.measurableSet) (fun φ h1 h2 h3 => by simpa [smul_eq_mul] using h0 φ h1 h2 h3)
  have hr : f =ᵐ[volume.restrict U] fun _ => 0 := (ae_restrict_iff' hU.measurableSet).mpr hae
  exact fun x hx => MeasureTheory.Measure.eqOn_open_of_ae_eq hr hU hf continuousOn_const hx

/-! ## 3. The `g^{μν}` and the `q_(ϱ)` together -/

section Joint

variable {m : ℕ}

/-- The values of the varied fields. -/
private abbrev GQ (m : ℕ) := (Fin 4 → Fin 4 → ℝ) × (Fin m → ℝ)

/-- The field `(g^{μν}, q_(ϱ))`. -/
private noncomputable def fld (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (q : Pt → Fin m → ℝ) (x : Pt) : GQ m :=
  (fun μ ν => gup (g x) μ ν, q x)

/-- The variation `(h, η)`. -/
private def var (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ) (x : Pt) : GQ m := (fun μ ν => h x μ ν, η x)

/-- The arguments of `ℌ*` from the field and its derivatives. -/
private noncomputable def reord (m : ℕ) : GQ m × (Fin 4 → GQ m) →L[ℝ] JetH m :=
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (p.1.1, fun c => (p.2 c).1, p.1.2, fun c => (p.2 c).2)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

private lemma reord_apply (p : GQ m × (Fin 4 → GQ m)) :
    reord m p = (p.1.1, fun c => (p.2 c).1, p.1.2, fun c => (p.2 c).2) := rfl

private lemma pd_pair {a : Pt → Fin 4 → Fin 4 → ℝ} {b : Pt → Fin m → ℝ} {x : Pt} (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) (c : Fin 4) :
    fderiv ℝ (fun z => (a z, b z)) x (Pi.single c 1) =
      (fun μ ν => pd (fun z => a z μ ν) c x, fun i => pd (fun z => b z i) c x) := by
  have ha' : ∀ μ, DifferentiableAt ℝ (fun z => a z μ) x := fun μ => differentiableAt_pi.mp ha μ
  rw [ha.fderiv_prodMk hb]
  refine Prod.ext ?_ ?_
  · funext μ ν
    simp only [ContinuousLinearMap.prod_apply, pd]
    rw [fderiv_pi ha', ContinuousLinearMap.pi_apply, fderiv_pi (fun ν => differentiableAt_pi.mp (ha' μ) ν),
      ContinuousLinearMap.pi_apply]
  · funext i
    simp only [ContinuousLinearMap.prod_apply, pd]
    rw [fderiv_pi (fun i => differentiableAt_pi.mp hb i), ContinuousLinearMap.pi_apply]

private lemma fld_contDiffAt {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {q : Pt → Fin m → ℝ} {U : Set Pt}
    (hg : Fld 2 g U) (hq : ContDiffOn ℝ 2 q U) {x : Pt} (hx : x ∈ U) :
    ContDiffAt ℝ 2 (fun z => fun μ ν => gup (g z) μ ν : Pt → Fin 4 → Fin 4 → ℝ) x ∧ ContDiffAt ℝ 2 q x :=
  ⟨contDiffAt_pi.mpr fun μ => contDiffAt_pi.mpr fun ν =>
      jg_gup_contDiffAt (fun a b => (hg.2.1 a b x hx).contDiffAt (hg.1.mem_nhds hx)) (hg.2.2.2 x hx).ne μ ν,
    (hq x hx).contDiffAt (hg.1.mem_nhds hx)⟩

private lemma reord_jet_fld {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {q : Pt → Fin m → ℝ} {U : Set Pt}
    (hg : Fld 2 g U) (hq : ContDiffOn ℝ 2 q U) {x : Pt} (hx : x ∈ U) :
    reord m (jet (fld g q) x) = jetH g q x := by
  obtain ⟨h1, h2⟩ := fld_contDiffAt hg hq hx
  have h := pd_pair (h1.differentiableAt (by norm_num)) (h2.differentiableAt (by norm_num))
  rw [reord_apply]
  simp only [jet]
  unfold fld
  simp only [h]
  rfl

private lemma reord_jet_var {h : Pt → Matrix (Fin 4) (Fin 4) ℝ} {η : Pt → Fin m → ℝ}
    (hh : ∀ μ ν, ContDiff ℝ 2 (fun z => h z μ ν)) (hη : ContDiff ℝ 2 η) (x : Pt) :
    reord m (jet (var h η) x) = (fun μ ν => h x μ ν, jetU h x, η x, jetQ η x) := by
  have h1 : ContDiff ℝ 2 (fun z => fun μ ν => h z μ ν : Pt → Fin 4 → Fin 4 → ℝ) :=
    contDiff_pi.mpr fun μ => contDiff_pi.mpr fun ν => hh μ ν
  have h' := pd_pair (h1.differentiable (by norm_num) x) (hη.differentiable (by norm_num) x)
  rw [reord_apply]
  simp only [jet]
  unfold var
  simp only [h']
  rfl

/-- The derivative of a function of `JetH m` along a line. -/
private lemma line_deriv {f : JetH m → ℝ} {p : JetH m} (hf : DifferentiableAt ℝ f p) (w : JetH m) :
    deriv (fun ε : ℝ => f (p + ε • w)) 0 = fderiv ℝ f p w := by
  have hl : HasDerivAt (fun ε : ℝ => p + ε • w) w 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add p
  exact (hf.hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)).deriv

variable {H : Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → ℝ) → (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ}
  {O : Set (JetH m)} {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {q : Pt → Fin m → ℝ} {U : Set Pt}

private lemma dFg_eq {x : Pt} (hd : DifferentiableAt ℝ (ofJetH H) (jetH g q x)) (μ ν : Fin 4) :
    dFg (fun G D => H G D (q x) (jetQ q x)) (gup (g x)) (gupd g x) μ ν =
      fderiv ℝ (ofJetH H) (jetH g q x) (fun a b => symE μ ν a b, 0, 0, 0) := by
  rw [← line_deriv hd, dFg]
  congr 1; funext ε
  simp only [ofJetH, jetH, Prod.mk_add_mk, Prod.smul_mk, smul_zero, add_zero]
  rfl

private lemma dFd_eq {x : Pt} (hd : DifferentiableAt ℝ (ofJetH H) (jetH g q x)) (μ ν c : Fin 4) :
    dFd (fun G D => H G D (q x) (jetQ q x)) (gup (g x)) (gupd g x) μ ν c =
      fderiv ℝ (ofJetH H) (jetH g q x) (0, symE3 c μ ν, 0, 0) := by
  rw [← line_deriv hd, dFd]
  congr 1; funext ε
  simp only [ofJetH, jetH, Prod.mk_add_mk, Prod.smul_mk, smul_zero, add_zero]
  rfl

private lemma dLq_eq {x : Pt} (hd : DifferentiableAt ℝ (ofJetH H) (jetH g q x)) (i : Fin m) :
    dLq (H (gup (g x)) (gupd g x)) (q x) (jetQ q x) i =
      fderiv ℝ (ofJetH H) (jetH g q x) (0, 0, Pi.single i 1, 0) := by
  rw [← line_deriv hd, dLq]
  congr 1; funext ε
  simp only [ofJetH, jetH, Prod.mk_add_mk, Prod.smul_mk, smul_zero, add_zero]
  rfl

private lemma dLdq_eq {x : Pt} (hd : DifferentiableAt ℝ (ofJetH H) (jetH g q x)) (i : Fin m) (c : Fin 4) :
    dLdq (H (gup (g x)) (gupd g x)) (q x) (jetQ q x) i c =
      fderiv ℝ (ofJetH H) (jetH g q x) (0, 0, 0, dirQ c i) := by
  rw [← line_deriv hd, dLdq]
  congr 1; funext ε
  simp only [ofJetH, jetH, Prod.mk_add_mk, Prod.smul_mk, smul_zero, add_zero]
  rfl

private lemma reord_inl (w : GQ m) : reord m (w, 0) = (w.1, 0, w.2, 0) := rfl

private lemma reord_single_g (c μ ν : Fin 4) :
    reord m (0, Pi.single c ((fun a b => symE μ ν a b, 0) : GQ m)) = (0, symE3 c μ ν, 0, 0) := by
  rw [reord_apply]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))
  · funext d a b
    by_cases h : d = c
    · subst h; simp [symE3]
    · simp [symE3, h]
  · funext d
    by_cases h : d = c
    · subst h; simp
    · simp [h]

private lemma reord_single_q (c : Fin 4) (i : Fin m) :
    reord m (0, Pi.single c ((0, Pi.single i 1) : GQ m)) = (0, 0, 0, dirQ c i) := by
  rw [reord_apply]
  refine Prod.ext rfl (Prod.ext ?_ (Prod.ext rfl ?_))
  · funext d
    by_cases h : d = c
    · subst h; simp
    · simp [h]
  · funext d j
    by_cases h : d = c
    · subst h; by_cases hj : j = i
      · subst hj; simp [dirQ]
      · simp [dirQ, hj]
    · simp [dirQ, h]

/-- `elForm` in a direction `w`, with the partial derivatives along `reord`. -/
private lemma elForm_apply (hO : IsOpen O) (hH : ContDiffOn ℝ 2 (ofJetH H) O) (hg : Fld 2 g U)
    (hq : ContDiffOn ℝ 2 q U) (hj : ∀ x ∈ U, jetH g q x ∈ O) {x : Pt} (hx : x ∈ U) (w : GQ m) :
    elForm (ofJetH H ∘ reord m) (fld g q) x w =
      fderiv ℝ (ofJetH H) (jetH g q x) (reord m (w, 0))
        - ∑ c, pd (fun z => fderiv ℝ (ofJetH H) (jetH g q z) (reord m (0, Pi.single c w))) c x := by
  have hO' : IsOpen (reord m ⁻¹' O) := hO.preimage (reord m).continuous
  have hL : ContDiffOn ℝ 2 (ofJetH H ∘ reord m) (reord m ⁻¹' O) :=
    hH.comp (reord m).contDiff.contDiffOn fun _ h => h
  have hu : ∀ z ∈ U, ContDiffAt ℝ 2 (fld g q) z := fun z hz => (fld_contDiffAt hg hq hz).1.prodMk (fld_contDiffAt hg hq hz).2
  have hjO : ∀ z ∈ U, jet (fld g q) z ∈ reord m ⁻¹' O := fun z hz => by
    rw [Set.mem_preimage, reord_jet_fld hg hq hz]; exact hj z hz
  have hfd : ∀ z ∈ U, ∀ p, fderiv ℝ (ofJetH H ∘ reord m) (jet (fld g q) z) p =
      fderiv ℝ (ofJetH H) (jetH g q z) (reord m p) := fun z hz p => by
    have hd : DifferentiableAt ℝ (ofJetH H) (reord m (jet (fld g q) z)) :=
      ((hH _ (hjO z hz)).contDiffAt (hO.mem_nhds (hjO z hz))).differentiableAt (by norm_num)
    rw [fderiv_comp _ hd (reord m).differentiableAt, ContinuousLinearMap.fderiv, reord_jet_fld hg hq hz]
    rfl
  unfold elForm
  rw [_root_.sub_apply, _root_.sum_apply]
  congr 1
  · exact hfd x hx (w, 0)
  · refine Finset.sum_congr rfl fun c _ => ?_
    have hP := (momForm_contDiffAt hO' hL (hu x hx) (hjO x hx) c).differentiableAt one_ne_zero
    have h1 : fderiv ℝ (momForm (ofJetH H ∘ reord m) (fld g q) c) x (Pi.single c 1) w =
        pd (fun z => momForm (ofJetH H ∘ reord m) (fld g q) c z w) c x := by
      have h := (hP.hasFDerivAt.clm_apply (hasFDerivAt_const w x)).fderiv
      rw [pd, h]; simp
    rw [h1]
    refine pd_eq_of_eventuallyEq ?_ c
    filter_upwards [hg.1.mem_nhds hx] with z hz
    exact hfd z hz _

private lemma diffAt_ofJetH (hO : IsOpen O) (hH : ContDiffOn ℝ 2 (ofJetH H) O) {p : JetH m} (hp : p ∈ O) :
    DifferentiableAt ℝ (ofJetH H) p := ((hH p hp).contDiffAt (hO.mem_nhds hp)).differentiableAt (by norm_num)

private lemma elForm_g (hO : IsOpen O) (hH : ContDiffOn ℝ 2 (ofJetH H) O) (hg : Fld 2 g U)
    (hq : ContDiffOn ℝ 2 q U) (hj : ∀ x ∈ U, jetH g q x ∈ O) {x : Pt} (hx : x ∈ U) (μ ν : Fin 4) :
    elForm (ofJetH H ∘ reord m) (fld g q) x (fun a b => symE μ ν a b, 0) = -E4 H g q μ ν x := by
  rw [elForm_apply hO hH hg hq hj hx, reord_inl, E4, dFg_eq (diffAt_ofJetH hO hH (hj x hx)), neg_sub]
  congr 1
  refine Finset.sum_congr rfl fun c _ => pd_eq_of_eventuallyEq ?_ c
  filter_upwards [hg.1.mem_nhds hx] with z hz
  rw [dFd_eq (diffAt_ofJetH hO hH (hj z hz)), reord_single_g]

private lemma elForm_q (hO : IsOpen O) (hH : ContDiffOn ℝ 2 (ofJetH H) O) (hg : Fld 2 g U)
    (hq : ContDiffOn ℝ 2 q U) (hj : ∀ x ∈ U, jetH g q x ∈ O) {x : Pt} (hx : x ∈ U) (i : Fin m) :
    elForm (ofJetH H ∘ reord m) (fld g q) x (0, Pi.single i 1) = -E5 H g q i x := by
  rw [elForm_apply hO hH hg hq hj hx, reord_inl, E5, dLq_eq (diffAt_ofJetH hO hH (hj x hx)), neg_sub]
  congr 1
  refine Finset.sum_congr rfl fun c _ => pd_eq_of_eventuallyEq ?_ c
  filter_upwards [hg.1.mem_nhds hx] with z hz
  rw [dLdq_eq (diffAt_ofJetH hO hH (hj z hz)), reord_single_q]

/-- A symmetric array is the sum of its entries times the `symE μ ν`. -/
private lemma sym_decomp (A : Fin 4 → Fin 4 → ℝ) (hA : ∀ μ ν, A μ ν = A ν μ) (b : Fin m → ℝ) :
    ((A, b) : GQ m) = ∑ μ, ∑ ν, A μ ν • ((fun a b => symE μ ν a b, 0) : GQ m)
      + ∑ i, b i • ((0, Pi.single i 1) : GQ m) := by
  refine Prod.ext ?_ ?_
  · funext a c
    simp only [Prod.fst_add, Prod.fst_sum, Prod.smul_fst, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      smul_zero, Finset.sum_const_zero, add_zero, Pi.zero_apply]
    have h : ∀ μ ν, A μ ν * symE μ ν a c =
        (if a = μ then (if c = ν then A μ ν * (1 / 2) else 0) else 0)
        + (if c = μ then (if a = ν then A μ ν * (1 / 2) else 0) else 0) := fun μ ν => by
      simp only [symE, Matrix.of_apply, ite_and]; split_ifs <;> ring
    simp only [h, Finset.sum_add_distrib]
    simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [hA c a]; ring
  · funext j
    simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply]

private lemma elForm_pair (hO : IsOpen O) (hH : ContDiffOn ℝ 2 (ofJetH H) O) (hg : Fld 2 g U)
    (hq : ContDiffOn ℝ 2 q U) (hj : ∀ x ∈ U, jetH g q x ∈ O) {x : Pt} (hx : x ∈ U) (A : Fin 4 → Fin 4 → ℝ)
    (hA : ∀ μ ν, A μ ν = A ν μ) (b : Fin m → ℝ) :
    elForm (ofJetH H ∘ reord m) (fld g q) x (A, b) =
      -(∑ μ, ∑ ν, E4 H g q μ ν x * A μ ν + ∑ i, E5 H g q i x * b i) := by
  rw [sym_decomp A hA b, map_add, map_sum, map_sum]
  simp only [map_sum, map_smul, smul_eq_mul, elForm_g hO hH hg hq hj hx, elForm_q hO hH hg hq hj hx]
  simp only [mul_neg, Finset.sum_neg_distrib, neg_add, mul_comm]

private lemma tsupport_var_subset (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ) :
    tsupport (var h η) ⊆ tsupport h ∪ tsupport η := by
  refine closure_minimal (fun x hx => ?_) ((isClosed_tsupport h).union (isClosed_tsupport η))
  by_contra hn
  rw [mem_union, not_or] at hn
  refine hx ?_
  simp only [var, image_eq_zero_of_notMem_tsupport hn.1, image_eq_zero_of_notMem_tsupport hn.2]
  rfl

private theorem hasDerivAt_actionDiffH (hO : IsOpen O) (hH : ContDiffOn ℝ 2 (ofJetH H) O) (hg : Fld 2 g U)
    (hq : ContDiffOn ℝ 2 q U) (hj : ∀ x ∈ U, jetH g q x ∈ O) {h : Pt → Matrix (Fin 4) (Fin 4) ℝ} {η : Pt → Fin m → ℝ}
    (hh : ∀ μ ν, ContDiff ℝ 2 (fun z => h z μ ν)) (hhs : ∀ z μ ν, h z μ ν = h z ν μ)
    (hhc : HasCompactSupport h) (hhU : tsupport h ⊆ U)
    (hη : ContDiff ℝ 2 η) (hηc : HasCompactSupport η) (hηU : tsupport η ⊆ U) :
    HasDerivAt (actionDiffH H g q h η)
      (-∫ x, (∑ μ, ∑ ν, E4 H g q μ ν x * h x μ ν + ∑ i, E5 H g q i x * η x i)) 0 := by
  have hvs := tsupport_var_subset h η
  have hvU : tsupport (var h η) ⊆ U := hvs.trans (union_subset hhU hηU)
  have hvc : HasCompactSupport (var h η) :=
    (IsCompact.union hhc hηc).of_isClosed_subset (isClosed_tsupport _) hvs
  have hv : ContDiff ℝ 2 (var h η) :=
    (contDiff_pi.mpr fun μ => contDiff_pi.mpr fun ν => hh μ ν).prodMk hη
  have hmain := fv_hasDerivAt (hO.preimage (reord m).continuous)
    (hH.comp (reord m).contDiff.contDiffOn fun _ h => h) hg.1
    (fun x hx => ((fld_contDiffAt hg hq hx).1.prodMk (fld_contDiffAt hg hq hx).2).contDiffWithinAt)
    (fun x hx => show reord m (jet (fld g q) x) ∈ O from (reord_jet_fld hg hq hx).symm ▸ hj x hx) hv hvc hvU
  have hz : ∀ x, x ∉ U → h x = 0 ∧ η x = 0 ∧ jetU h x = 0 ∧ jetQ η x = 0 := fun x hx => by
    have hn : x ∉ tsupport (var h η) := fun k => hx (hvU k)
    have h0 := reord_jet_var hh hη x
    rw [jet_zero_off hn, map_zero] at h0
    exact ⟨image_eq_zero_of_notMem_tsupport fun k => hx (hhU k), image_eq_zero_of_notMem_tsupport fun k => hx (hηU k),
      (congrArg (fun p : JetH m => p.2.1) h0).symm, (congrArg (fun p : JetH m => p.2.2.2) h0).symm⟩
  have hfun : actionDiffH H g q h η = fun ε : ℝ => ∫ x, ((ofJetH H ∘ reord m) (jet (fld g q) x + ε • jet (var h η) x)
      - (ofJetH H ∘ reord m) (jet (fld g q) x)) := by
    funext ε
    unfold actionDiffH
    congr 1; funext x
    by_cases hx : x ∈ U
    · simp only [Function.comp_apply, map_add, map_smul, reord_jet_fld hg hq hx, reord_jet_var hh hη x]
      rfl
    · obtain ⟨h1, h2, h3, h4⟩ := hz x hx
      rw [jet_zero_off fun k => hx (hvU k)]
      simp [h1, h2, h3, h4]
  have hval : (-∫ x, (∑ μ, ∑ ν, E4 H g q μ ν x * h x μ ν + ∑ i, E5 H g q i x * η x i)) =
      ∫ x, elForm (ofJetH H ∘ reord m) (fld g q) x (var h η x) := by
    rw [← integral_neg]
    congr 1; funext x
    by_cases hx : x ∈ U
    · exact (elForm_pair hO hH hg hq hj hx (fun μ ν => h x μ ν) (hhs x) (η x)).symm
    · obtain ⟨h1, h2, -, -⟩ := hz x hx
      rw [show var h η x = 0 from image_eq_zero_of_notMem_tsupport fun k => hx (hvU k)]
      simp [h1, h2]
  rw [hfun, hval]
  exact hmain

/-- (1a), (4), (5), p. 1112. -/
theorem eqHamiltonJoint : EqHamiltonJoint := by
  intro m H O g q U hO hH hg hq hj
  refine ⟨fun h η hh hhs hhc hhU hη hηc hηU => hasDerivAt_actionDiffH hO hH hg hq hj hh hhs hhc hhU hη hηc hηU, ?_, ?_⟩
  · intro hstat
    -- test fields `φ • w`, `w` symmetric in its first component
    have key : ∀ (A : Matrix (Fin 4) (Fin 4) ℝ) (b : Fin m → ℝ), (∀ μ ν, A μ ν = A ν μ) → ∀ x ∈ U,
        elForm (ofJetH H ∘ reord m) (fld g q) x (fun μ ν => A μ ν, b) = 0 := by
      intro A b hA
      refine fund_lemma hg.1 (fun x hx => ?_) ?_
      · refine ContinuousAt.continuousWithinAt ?_
        exact (elForm_continuousAt (hO.preimage (reord m).continuous)
          (hH.comp (reord m).contDiff.contDiffOn fun _ h => h)
          ((fld_contDiffAt hg hq hx).1.prodMk (fld_contDiffAt hg hq hx).2)
          (show reord m (jet (fld g q) x) ∈ O from (reord_jet_fld hg hq hx).symm ▸ hj x hx)).clm_apply continuousAt_const
      · intro φ hφ hφc hφU
        have hsub : ∀ {W : Type} [AddCommGroup W] [Module ℝ W] (w : W),
            tsupport (fun z => φ z • w) ⊆ tsupport φ := fun w =>
          closure_mono fun z hz h0 => hz (by simp [h0])
        have hhc : HasCompactSupport (fun z => φ z • A) :=
          IsCompact.of_isClosed_subset hφc (isClosed_tsupport _) (hsub A)
        have hηc : HasCompactSupport (fun z => φ z • b) :=
          IsCompact.of_isClosed_subset hφc (isClosed_tsupport _) (hsub b)
        have hh : ∀ μ ν, ContDiff ℝ (⊤ : ℕ∞) (fun z => (φ z • A) μ ν) := fun μ ν => hφ.mul contDiff_const
        have hhs : ∀ z μ ν, (φ z • A) μ ν = (φ z • A) ν μ := fun z μ ν => by
          simp only [Matrix.smul_apply, hA μ ν]
        have hη : ContDiff ℝ (⊤ : ℕ∞) (fun z => φ z • b) := hφ.smul contDiff_const
        have hd := hasDerivAt_actionDiffH hO hH hg hq hj (fun μ ν => (hh μ ν).of_le (by norm_cast)) hhs hhc
          ((hsub A).trans hφU) (hη.of_le (by norm_cast)) hηc ((hsub b).trans hφU)
        have h0 := hstat _ _ hh hhs hhc ((hsub A).trans hφU) hη hηc ((hsub b).trans hφU)
        rw [hd.deriv, ← integral_neg] at h0
        rw [← h0]
        congr 1; funext x
        by_cases hx : x ∈ U
        · rw [elForm_pair hO hH hg hq hj hx (fun μ ν => A μ ν) hA b]
          simp only [Matrix.smul_apply, Pi.smul_apply, smul_eq_mul, mul_neg, mul_add, Finset.mul_sum]
          congr 2
          · exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
          · exact Finset.sum_congr rfl fun i _ => by ring
        · have hφ0 : φ x = 0 := image_eq_zero_of_notMem_tsupport fun k => hx (hφU k)
          simp [hφ0]
    constructor
    · intro x hx μ ν
      have h := key (symE μ ν) 0 (fun a b => by simp only [symE, Matrix.of_apply]; ring_nf; simp only [and_comm, add_comm]) x hx
      rw [elForm_g hO hH hg hq hj hx] at h
      linarith
    · intro x hx i
      have h := key 0 (Pi.single i 1) (fun _ _ => rfl) x hx
      have h' := elForm_q hO hH hg hq hj hx i
      have h0 : ((fun μ ν => (0 : Matrix (Fin 4) (Fin 4) ℝ) μ ν, Pi.single i 1) : GQ m) = (0, Pi.single i 1) := rfl
      rw [h0, h'] at h
      linarith
  · rintro ⟨h4, h5⟩ h η hh hhs hhc hhU hη hηc hηU
    rw [(hasDerivAt_actionDiffH hO hH hg hq hj (fun μ ν => (hh μ ν).of_le (by norm_cast)) hhs hhc hhU
      (hη.of_le (by norm_cast)) hηc hηU).deriv]
    have h0 : (fun x => ∑ μ, ∑ ν, E4 H g q μ ν x * h x μ ν + ∑ i, E5 H g q i x * η x i) = fun _ => 0 := by
      funext x
      by_cases hx : x ∈ U
      · simp [h4 x hx, h5 x hx]
      · rw [image_eq_zero_of_notMem_tsupport fun k => hx (hhU k), image_eq_zero_of_notMem_tsupport fun k => hx (hηU k)]
        simp
    rw [h0, integral_zero, neg_zero]

end Joint

/-! ## 4. The separation `ℌ* = 𝔊* + 𝔐` -/

section Separated

variable {m : ℕ}

private lemma contDiffAt_GsG_two (κ lam : ℝ) {p₀ : (Fin 4 → Fin 4 → ℝ) × (Fin 4 → Fin 4 → Fin 4 → ℝ)}
    (hG : (Matrix.of p₀.1).det < 0) :
    ContDiffAt ℝ 2 (fun p : (Fin 4 → Fin 4 → ℝ) × (Fin 4 → Fin 4 → Fin 4 → ℝ) => GsG κ lam (Matrix.of p.1) p.2) p₀ := by
  have hg : ∀ i j, ContDiffAt ℝ 2 (fun p : (Fin 4 → Fin 4 → ℝ) × (Fin 4 → Fin 4 → Fin 4 → ℝ) =>
      (Matrix.of p.1) i j) p₀ := fun i j => by
    change ContDiffAt ℝ 2 (fun p : (Fin 4 → Fin 4 → ℝ) × (Fin 4 → Fin 4 → Fin 4 → ℝ) => p.1 i j) p₀
    fun_prop
  have hd : ∀ c i j, ContDiffAt ℝ 2 (fun p : (Fin 4 → Fin 4 → ℝ) × (Fin 4 → Fin 4 → Fin 4 → ℝ) => p.2 c i j) p₀ :=
    fun c i j => by fun_prop
  have hdet : ∀ {ι : Type} [Fintype ι] [DecidableEq ι]
      {N : (Fin 4 → Fin 4 → ℝ) × (Fin 4 → Fin 4 → Fin 4 → ℝ) → Matrix ι ι ℝ},
      (∀ i j, ContDiffAt ℝ 2 (fun p => N p i j) p₀) → ContDiffAt ℝ 2 (fun p => (N p).det) p₀ := fun hN => by
    simp only [Matrix.det_apply']
    exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => hN (σ i) i)
  have hi : ∀ i j, ContDiffAt ℝ 2 (fun p : (Fin 4 → Fin 4 → ℝ) × (Fin 4 → Fin 4 → Fin 4 → ℝ) =>
      (Matrix.of p.1)⁻¹ i j) p₀ := fun i j => by
    have heq : (fun p : (Fin 4 → Fin 4 → ℝ) × (Fin 4 → Fin 4 → Fin 4 → ℝ) => (Matrix.of p.1)⁻¹ i j) =
        fun p => gup (Matrix.of p.1) j i := by
      funext p
      rw [Einstein1916.Grundlage.gup_eq, Matrix.transpose_apply]
    rw [heq]
    unfold gup Einstein1916.Grundlage.minor
    exact (contDiffAt_const.mul (hdet fun a b => hg (j.succAbove a) (i.succAbove b))).div (hdet hg) hG.ne
  have hs : ContDiffAt ℝ 2 (fun p : (Fin 4 → Fin 4 → ℝ) × (Fin 4 → Fin 4 → Fin 4 → ℝ) => sG (Matrix.of p.1)) p₀ := by
    simp only [sG, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact ((hdet hg).inv hG.ne).neg.sqrt (neg_ne_zero.mpr (inv_ne_zero hG.ne))
  have hl : ∀ c a b, ContDiffAt ℝ 2 (fun p : (Fin 4 → Fin 4 → ℝ) × (Fin 4 → Fin 4 → Fin 4 → ℝ) =>
      Einstein1915.Nov4.dlow (Matrix.of p.1) p.2 c a b) p₀ :=
    fun c a b => (ContDiffAt.sum fun s _ => ContDiffAt.sum fun t _ => ((hd c s t).mul (hi s a)).mul (hi t b)).neg
  have hb : ∀ μ ν α, ContDiffAt ℝ 2 (fun p : (Fin 4 → Fin 4 → ℝ) × (Fin 4 → Fin 4 → Fin 4 → ℝ) =>
      Einstein1915.Nov4.brJ (Matrix.of p.1) p.2 μ ν α) p₀ :=
    fun μ ν α => contDiffAt_const.mul (((hl ν μ α).add (hl μ ν α)).sub (hl α μ ν))
  have hc : ∀ μ ν α, ContDiffAt ℝ 2 (fun p : (Fin 4 → Fin 4 → ℝ) × (Fin 4 → Fin 4 → Fin 4 → ℝ) =>
      chrG (Matrix.of p.1) p.2 μ ν α) p₀ :=
    fun μ ν α => (ContDiffAt.sum fun a _ => (hg α a).mul (hb μ ν a)).neg.neg
  have hp : ContDiffAt ℝ 2 (fun p : (Fin 4 → Fin 4 → ℝ) × (Fin 4 → Fin 4 → Fin 4 → ℝ) => PG (Matrix.of p.1) p.2) p₀ :=
    ContDiffAt.sum fun μ _ => ContDiffAt.sum fun ν _ => ContDiffAt.sum fun α _ => ContDiffAt.sum fun β _ =>
      (hg μ ν).mul (((hc μ α β).mul (hc ν β α)).sub ((hc μ ν α).mul (hc α β β)))
  exact (contDiffAt_const.mul (hs.mul hp)).add (contDiffAt_const.mul hs)

private lemma isOpen_detNeg {X : Type*} [TopologicalSpace X] {f : X → Fin 4 → Fin 4 → ℝ} (hf : Continuous f) :
    IsOpen {p : X | (Matrix.of (f p)).det < 0} :=
  isOpen_lt (Continuous.matrix_det hf) continuous_const

set_option maxHeartbeats 1000000 in
/-- `ℌ* = 𝔊* + 𝔐`: C² on an open set that contains the arguments given by the fields, and its `E4`, `E5`. -/
lemma addGM_facts {m : ℕ} (κ lam : ℝ) {M : Matrix (Fin 4) (Fin 4) ℝ → (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ}
    {O : Set (JetM m)} {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {q : Pt → Fin m → ℝ} {U : Set Pt}
    (hO : IsOpen O) (hM : ContDiffOn ℝ 2 (ofJetM M) O) (hg : Fld 2 g U) (hj : ∀ x ∈ U, jetM g q x ∈ O) :
    ∃ O' : Set (JetH m), IsOpen O' ∧ ContDiffOn ℝ 2 (ofJetH (addGM κ lam M)) O' ∧ (∀ x ∈ U, jetH g q x ∈ O') ∧
      (∀ p ∈ O', (Matrix.of p.1).det < 0) ∧
      (∀ x ∈ U, ∀ μ ν, E4 (addGM κ lam M) g q μ ν x = E7 κ lam g μ ν x - dMg M g q μ ν x) ∧
      ∀ x i, E5 (addGM κ lam M) g q i x = E8 M g q i x := by
  let π : JetH m → JetM m := fun p => (p.1, p.2.2.1, p.2.2.2)
  have hπ : ContDiff ℝ 2 π := by fun_prop
  let O' : Set (JetH m) := {p | (Matrix.of p.1).det < 0} ∩ π ⁻¹' O
  have hO' : IsOpen O' := (isOpen_detNeg continuous_fst).inter (hO.preimage hπ.continuous)
  have hH : ContDiffOn ℝ 2 (ofJetH (addGM κ lam M)) O' := by
    have hπ' : ContDiff ℝ 2 (fun p : JetH m => (p.1, p.2.1)) := by fun_prop
    have h1 : ContDiffOn ℝ 2 (fun p : JetH m => GsG κ lam (Matrix.of p.1) p.2.1) O' := fun p hp =>
      (ContDiffAt.comp (f := fun p : JetH m => (p.1, p.2.1))
        (g := fun p : (Fin 4 → Fin 4 → ℝ) × (Fin 4 → Fin 4 → Fin 4 → ℝ) => GsG κ lam (Matrix.of p.1) p.2) p
        (contDiffAt_GsG_two κ lam (p₀ := (p.1, p.2.1)) hp.1) hπ'.contDiffAt).contDiffWithinAt
    exact h1.add (hM.comp hπ.contDiffOn fun p hp => hp.2)
  have hdet : ∀ x ∈ U, (gup (g x)).det < 0 := fun x hx => jg_det_gup_neg (hg.2.2.2 x hx)
  have hj' : ∀ x ∈ U, jetH g q x ∈ O' := fun x hx => by
    refine ⟨?_, hj x hx⟩
    rw [Set.mem_ofPred_eq]
    simp only [jetH, jd_of_eta]
    exact hdet x hx
  have h4 : ∀ x ∈ U, ∀ μ ν, E4 (addGM κ lam M) g q μ ν x = E7 κ lam g μ ν x - dMg M g q μ ν x := by
    intro x hx μ ν
    have hD : ∀ z α, dFd (fun G D => addGM κ lam M G D (q z) (jetQ q z)) (gup (g z)) (gupd g z) μ ν α =
        dFd (GsG κ lam) (gup (g z)) (gupd g z) μ ν α := fun z α => deriv_add_const _
    have hGd : DifferentiableAt ℝ (fun ε : ℝ => GsG κ lam (gup (g x) + ε • symE μ ν) (gupd g x)) 0 := by
      simpa only [smul_zero, add_zero] using (hasDerivAt_GsG_line κ lam (gup (g x)) (symE μ ν) (gupd g x) 0 (hdet x hx)
        (symE_symm μ ν) fun _ _ _ => rfl).differentiableAt
    have hMd : DifferentiableAt ℝ (fun ε : ℝ => M (gup (g x) + ε • symE μ ν) (q x) (jetQ q x)) 0 := by
      have hd : DifferentiableAt ℝ (ofJetM M) (jetM g q x) :=
        ((hM _ (hj x hx)).contDiffAt (hO.mem_nhds (hj x hx))).differentiableAt (by norm_num)
      have hl : DifferentiableAt ℝ (fun ε : ℝ => jetM g q x + ε • ((fun a b => symE μ ν a b, 0, 0) : JetM m)) 0 := by
        fun_prop
      have hc := DifferentiableAt.comp (0 : ℝ) (f := fun ε : ℝ => jetM g q x + ε • ((fun a b => symE μ ν a b, 0, 0) : JetM m))
        (g := ofJetM M) (by simpa using hd) hl
      refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun ε => ?_)
      simp only [Function.comp_apply, ofJetM, jetM, Prod.smul_mk, Prod.mk_add_mk, smul_zero, add_zero]
      rfl
    have hG : dFg (fun G D => addGM κ lam M G D (q x) (jetQ q x)) (gup (g x)) (gupd g x) μ ν =
        dFg (GsG κ lam) (gup (g x)) (gupd g x) μ ν + dMg M g q μ ν x := deriv_fun_add hGd hMd
    unfold E4 E7
    simp only [hD, hG]
    ring
  have h5 : ∀ x i, E5 (addGM κ lam M) g q i x = E8 M g q i x := by
    intro x i
    have hD : ∀ z α, dLdq (addGM κ lam M (gup (g z)) (gupd g z)) (q z) (jetQ q z) i α =
        dLdq (M (gup (g z))) (q z) (jetQ q z) i α := fun z α => deriv_const_add _
    have hG : dLq (addGM κ lam M (gup (g x)) (gupd g x)) (q x) (jetQ q x) i =
        dLq (M (gup (g x))) (q x) (jetQ q x) i := deriv_const_add _
    unfold E5 E8
    simp only [hD, hG]
  exact ⟨O', hO', hH, hj', fun p hp => hp.1, h4, h5⟩

/-- (6), (7), (8), pp. 1112–1113. -/
theorem eqHamiltonSeparated : EqHamiltonSeparated := by
  intro m κ lam M O g q U _ hO hM hg hq hj
  obtain ⟨O', hO', hH, hj', -, h4, h5⟩ := addGM_facts κ lam hO hM hg hj
  rw [(eqHamiltonJoint m (addGM κ lam M) O' g q U hO' hH hg hq hj').2]
  refine and_congr (forall₂_congr fun x hx => forall₂_congr fun μ ν => ?_) (forall₂_congr fun x _ => forall_congr' fun i => ?_)
  · rw [h4 x hx, sub_eq_zero]
  · rw [h5]

/-! ## 5. An example and a consequence -/

/-- An electromagnetic `𝔐`, up to a constant factor: `√−g ∑ g^{μα} g^{νβ} F_μν F_αβ`, `F_μν = ∂q_ν/∂x_μ − ∂q_μ/∂x_ν`, for the
four functions `q_ν`. -/
noncomputable def maxM (c : ℝ) (G : Matrix (Fin 4) (Fin 4) ℝ) (_ : Fin 4 → ℝ) (dq : Fin 4 → Fin 4 → ℝ) : ℝ :=
  c * (sG G * ∑ μ, ∑ ν, ∑ α, ∑ β, G μ α * G ν β * (dq μ ν - dq ν μ) * (dq α β - dq β α))

/-- `maxM` meets the hypotheses of `EqHamiltonSeparated` with `O` the arguments for which `|g^{μν}| < 0`. -/
theorem maxM_contDiffOn (c : ℝ) :
    IsOpen {p : JetM 4 | (Matrix.of p.1).det < 0} ∧
      ContDiffOn ℝ 2 (ofJetM (maxM c)) {p : JetM 4 | (Matrix.of p.1).det < 0} := by
  refine ⟨isOpen_detNeg continuous_fst, fun p hp => ContDiffAt.contDiffWithinAt ?_⟩
  have hp' : (Matrix.of p.1).det < 0 := hp
  have hdet : ContDiffAt ℝ 2 (fun p : JetM 4 => (Matrix.of p.1).det) p := by
    simp only [Matrix.det_apply', Matrix.of_apply]
    exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => by fun_prop)
  have hs : ContDiffAt ℝ 2 (fun p : JetM 4 => sG (Matrix.of p.1)) p := by
    simp only [sG, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact (hdet.inv hp'.ne).neg.sqrt (neg_ne_zero.mpr (inv_ne_zero hp'.ne))
  have hsum : ContDiffAt ℝ 2 (fun p : JetM 4 => ∑ μ, ∑ ν, ∑ α, ∑ β,
      p.1 μ α * p.1 ν β * (p.2.2 μ ν - p.2.2 ν μ) * (p.2.2 α β - p.2.2 β α)) p := by fun_prop
  exact contDiffAt_const.mul (hs.mul hsum)

/-- (21), p. 1115, from the variational principle: where the first variation of `∫ (𝔊* + 𝔐)` vanishes and the `g_μν` are C³,
`∂(𝔗^ν_σ + 𝔱^ν_σ)/∂x_ν = 0`, with (19) for `𝔗`. -/
theorem eq21_of_principle {κ lam : ℝ} (hκ : κ ≠ 0)
    {M : Matrix (Fin 4) (Fin 4) ℝ → (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ} {O : Set (JetM m)}
    {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {q : Pt → Fin m → ℝ} {U : Set Pt} (hO : IsOpen O)
    (hM : ContDiffOn ℝ 2 (ofJetM M) O) (hg : Fld 3 g U) (hq : ContDiffOn ℝ 2 q U) (hj : ∀ x ∈ U, jetM g q x ∈ O)
    (hstat : ∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ),
      (∀ μ ν, ContDiff ℝ (⊤ : ℕ∞) (fun z => h z μ ν)) → (∀ z μ ν, h z μ ν = h z ν μ) →
      HasCompactSupport h → tsupport h ⊆ U → ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ U →
      deriv (actionDiffH (addGM κ lam M) g q h η) 0 = 0) :
    ∀ y ∈ U, ∀ σ, ∑ ν, pd (fun z => T19 g (dMg M g q) ν σ z + t20a κ lam g ν σ z) ν y = 0 := by
  have hg2 : Fld 2 g U := ⟨hg.1, fun μ ν => (hg.2.1 μ ν).of_le (by norm_num), hg.2.2⟩
  have h7 := ((eqHamiltonSeparated m κ lam M O g q U hκ hO hM hg2 hq hj).1 hstat).1
  exact fun y hy σ => (eq21 κ lam g U (dMg M g q) hκ hg h7 y hy σ).2

end Separated

end Einstein1916.Hamilton
