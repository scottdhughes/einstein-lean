import EinsteinFormal.Hamilton1916.Boundary51e
import EinsteinFormal.Hamilton1916.Defs51e

/-!
# The first variation on a bounded region under the boundary conditions of p. 1112 (1916 *Hamilton*), leg 51e

`region1`: for fields C² on an open `U` with g < 0, `ℌ*` C² on an open set that contains their arguments on `U`, a bounded open `Ω`
whose closure lies in `U`, and a variation of p. 1112 (`VarBd`), `∫_Ω ℌ* dτ` exists for small `ε` and has at `ε = 0` the derivative `−∫_Ω (Σ E4 h + Σ E5 η)`.
`region_iff`: the derivative vanishes for all of these variations if and only if (4) and (5) hold in `Ω`.
-/

set_option autoImplicit false

namespace Einstein1916.Hamilton

open Matrix Finset MeasureTheory Filter Topology Set
open Einstein1915.Nov4 (Pt pd pd2 pd_mul pd_eq_of_eventuallyEq)
open Einstein1916.Grundlage (gup)
open Einstein1918.Energiesatz (gupd)

open private jet momForm elForm jet_contDiffAt momForm_contDiffAt elForm_continuousAt GQ fld var reord fld_contDiffAt
  reord_jet_fld reord_jet_var elForm_pair from EinsteinFormal.Hamilton1916.Proofs51d

section First

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- For small `ε` the varied arguments stay in the open set, near the closure of `Ω`. -/
lemma tube {O : Set (V × (Fin 4 → V))} (hO : IsOpen O) {u v : Pt → V} {U Ω : Set Pt} (hU : IsOpen U)
    (hu : ∀ x ∈ U, ContDiffAt ℝ 2 u x) (hj : ∀ x ∈ U, jet u x ∈ O) (hv : ContDiff ℝ 2 v)
    (hb : Bornology.IsBounded Ω) (hΩU : closure Ω ⊆ U) :
    ∃ δ > 0, ∃ W, IsOpen W ∧ closure Ω ⊆ W ∧ W ⊆ U ∧
      ∀ ε ∈ Metric.ball (0 : ℝ) δ, ∀ x ∈ W, jet u x + ε • jet v x ∈ O := by
  have hjv : Continuous (jet v) := continuous_iff_continuousAt.mpr fun x => (jet_contDiffAt hv.contDiffAt).continuousAt
  let ψ : ℝ × Pt → V × (Fin 4 → V) := fun p => jet u p.2 + p.1 • jet v p.2
  have hψ : ∀ p : ℝ × Pt, p.2 ∈ U → ContinuousAt ψ p := fun p hp =>
    (ContinuousAt.comp (f := Prod.snd) (g := jet u) (jet_contDiffAt (hu p.2 hp)).continuousAt
      continuous_snd.continuousAt).add
      (continuous_fst.smul (hjv.comp continuous_snd)).continuousAt
  let S : Set (ℝ × Pt) := (univ ×ˢ U) ∩ ψ ⁻¹' O
  have hS : IsOpen S :=
    ContinuousOn.isOpen_inter_preimage (fun p hp => (hψ p hp.2).continuousWithinAt) (isOpen_univ.prod hU) hO
  have h0S : ({0} : Set ℝ) ×ˢ closure Ω ⊆ S := by
    rintro ⟨ε, x⟩ ⟨hε, hx⟩
    rw [mem_singleton_iff] at hε
    simp only at hε hx
    subst hε
    refine ⟨⟨mem_univ _, hΩU hx⟩, ?_⟩
    simpa [ψ] using hj x (hΩU hx)
  obtain ⟨T, W, hT, hW, h0T, hKW, hTW⟩ := generalized_tube_lemma isCompact_singleton hb.isCompact_closure hS h0S
  obtain ⟨δ, hδ, hδT⟩ := Metric.isOpen_iff.mp hT 0 (h0T rfl)
  have hmem : ∀ ε ∈ Metric.ball (0 : ℝ) δ, ∀ x ∈ W, (ε, x) ∈ S := fun ε hε x hx => hTW ⟨hδT hε, hx⟩
  exact ⟨δ, hδ, W, hW, hKW, fun x hx => (hmem 0 (Metric.mem_ball_self hδ) x hx).1.2, fun ε hε x hx => (hmem ε hε x hx).2⟩

set_option maxHeartbeats 1000000 in
/-- The first variation of `∫_Ω L(u, ∂u)` for a variation that vanishes on the boundary of `Ω`. -/
theorem fv_region {L : V × (Fin 4 → V) → ℝ} {O : Set (V × (Fin 4 → V))} (hO : IsOpen O)
    (hL : ContDiffOn ℝ 2 L O) {u v : Pt → V} {U Ω : Set Pt} (hU : IsOpen U) (hu : ∀ x ∈ U, ContDiffAt ℝ 2 u x)
    (hj : ∀ x ∈ U, jet u x ∈ O) (hv : ContDiff ℝ 2 v) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hΩU : closure Ω ⊆ U) (h0 : ∀ x ∈ frontier Ω, v x = 0) :
    (∀ᶠ ε in 𝓝 (0 : ℝ), IntegrableOn (fun x => L (jet u x + ε • jet v x)) Ω) ∧
    HasDerivAt (fun ε : ℝ => ∫ x in Ω, L (jet u x + ε • jet v x)) (∫ x in Ω, elForm L u x (v x)) 0 := by
  obtain ⟨δ, hδ, W, hW, hKW, hWU, hmem⟩ := tube hO hU hu hj hv hb hΩU
  have hjv : Continuous (jet v) := continuous_iff_continuousAt.mpr fun x => (jet_contDiffAt hv.contDiffAt).continuousAt
  have hLd : ∀ p ∈ O, HasFDerivAt L (fderiv ℝ L p) p := fun p hp =>
    (((hL p hp).contDiffAt (hO.mem_nhds hp)).differentiableAt (by norm_num)).hasFDerivAt
  have hLc : ∀ p ∈ O, ContinuousAt (fderiv ℝ L) p := fun p hp =>
    (((hL p hp).contDiffAt (hO.mem_nhds hp)).fderiv_right (m := 1) (by norm_num)).continuousAt
  have hψx : ∀ ε : ℝ, ∀ x ∈ U, ContinuousAt (fun z => jet u z + ε • jet v z) x := fun ε x hx =>
    (jet_contDiffAt (hu x hx)).continuousAt.fun_add
      ((continuous_const_smul (T := V × (Fin 4 → V)) (ε : ℝ)).comp hjv).continuousAt
  have hint : ∀ ε ∈ Metric.ball (0 : ℝ) δ, IntegrableOn (fun x => L (jet u x + ε • jet v x)) Ω := fun ε hε =>
    intOn hb fun x hx => ContinuousAt.comp (f := fun z => jet u z + ε • jet v z) (g := L)
      (hLd _ (hmem ε hε x (hKW hx))).continuousAt (hψx ε x (hΩU hx))
  refine ⟨Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) hint, ?_⟩
  let F' : ℝ → Pt → ℝ := fun ε x => fderiv ℝ L (jet u x + ε • jet v x) (jet v x)
  have hF'c0 : ∀ x ∈ closure Ω, ContinuousAt (F' 0) x := fun x hx =>
    (ContinuousAt.comp (f := fun z => jet u z + (0 : ℝ) • jet v z) (g := fderiv ℝ L)
      (hLc _ (hmem 0 (Metric.mem_ball_self hδ) x (hKW hx))) (hψx 0 x (hΩU hx))).clm_apply hjv.continuousAt
  have hball : ∀ ε ∈ Icc (-(δ / 2)) (δ / 2), ε ∈ Metric.ball (0 : ℝ) δ := fun ε hε => by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hε.1, hε.2]
  have hF'on : ContinuousOn (fun p : ℝ × Pt => F' p.1 p.2) (Icc (-(δ / 2)) (δ / 2) ×ˢ closure Ω) := by
    rintro ⟨ε, x⟩ ⟨hε, hx⟩
    have hψ : ContinuousAt (fun p : ℝ × Pt => jet u p.2 + p.1 • jet v p.2) (ε, x) :=
      (ContinuousAt.comp (f := Prod.snd) (g := jet u) (x := (ε, x)) (jet_contDiffAt (hu x (hΩU hx))).continuousAt
        continuous_snd.continuousAt).add (continuous_fst.smul (hjv.comp continuous_snd)).continuousAt
    exact ((ContinuousAt.comp (f := fun p : ℝ × Pt => jet u p.2 + p.1 • jet v p.2) (g := fderiv ℝ L) (x := (ε, x))
      (hLc _ (hmem ε (hball ε hε) x (hKW hx))) hψ).clm_apply
      (hjv.comp continuous_snd).continuousAt).continuousWithinAt
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod hb.isCompact_closure).exists_bound_of_continuousOn hF'on
  have hder := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict Ω)
    (F := fun ε x => L (jet u x + ε • jet v x)) (F' := F') (x₀ := 0) (s := Metric.ball (0 : ℝ) (δ / 2))
    (bound := fun _ => M)
    (Metric.ball_mem_nhds 0 (half_pos hδ))
    (Filter.eventually_of_mem (Metric.ball_mem_nhds 0 hδ) fun ε hε => (hint ε hε).aestronglyMeasurable)
    (hint 0 (Metric.mem_ball_self hδ))
    (intOn hb hF'c0).aestronglyMeasurable
    (ae_restrict_of_forall_mem hΩ.measurableSet fun x hx ε hε => by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hε
      exact hM (ε, x) ⟨⟨hε.1.le, hε.2.le⟩, subset_closure hx⟩)
    (integrableOn_const (hs := (hb.measure_lt_top).ne))
    (ae_restrict_of_forall_mem hΩ.measurableSet fun x hx ε hε => by
      have hm := hmem ε (Metric.ball_subset_ball (by linarith) hε) x (hKW (subset_closure hx))
      have hl : HasDerivAt (fun t : ℝ => jet u x + t • jet v x) (jet v x) ε := by
        simpa only [one_smul] using ((hasDerivAt_id' ε).smul_const (jet v x)).const_add (jet u x)
      exact (hLd _ hm).comp_hasDerivAt ε hl)).2
  -- partial integration
  let w : Fin 4 → Pt → ℝ := fun c x => momForm L u c x (v x)
  have hwA : ∀ c, ∀ x ∈ U, ContDiffAt ℝ 1 (w c) x := fun c x hx =>
    (momForm_contDiffAt hO hL (hu x hx) (hj x hx) c).clm_apply (hv.of_le (by norm_num)).contDiffAt
  have hpt : ∀ x ∈ Ω, F' 0 x = elForm L u x (v x) + ∑ c, pd (w c) c x := by
    intro x hxΩ
    have hx : x ∈ U := hΩU (subset_closure hxΩ)
    have hpd : ∀ c, pd (w c) c x = fderiv ℝ (momForm L u c) x (Pi.single c 1) (v x)
        + fderiv ℝ L (jet u x) (0, Pi.single c (fderiv ℝ v x (Pi.single c 1))) := fun c => by
      have h := (((momForm_contDiffAt hO hL (hu x hx) (hj x hx) c).differentiableAt one_ne_zero).hasFDerivAt).clm_apply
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
  have hpdi : ∀ c, IntegrableOn (pd (w c) c) Ω := fun c => intOn hb fun x hx => contAt_pd (hwA c x (hΩU hx)) c
  have heli : IntegrableOn (fun x => elForm L u x (v x)) Ω := intOn hb fun x hx =>
    (elForm_continuousAt hO hL (hu x (hΩU hx)) (hj x (hΩU hx))).clm_apply hv.continuous.continuousAt
  have hfin : ∫ x in Ω, F' 0 x = ∫ x in Ω, elForm L u x (v x) := by
    rw [setIntegral_congr_fun hΩ.measurableSet hpt, integral_add heli (integrable_finsetSum _ fun c _ => hpdi c),
      integral_finsetSum _ fun c _ => hpdi c, Finset.sum_eq_zero fun c _ => region_pd_zero hU (hwA c) hΩ hb hΩU
        (fun x hx => by simp only [w, h0 x hx, map_zero]) c, add_zero]
  rw [← hfin]
  exact hder

end First

section Joint

variable {m : ℕ}
  {H : Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → ℝ) → (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ}
  {O : Set (JetH m)} {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {q : Pt → Fin m → ℝ} {U Ω : Set Pt}
  {h : Pt → Matrix (Fin 4) (Fin 4) ℝ} {η : Pt → Fin m → ℝ}

lemma var_contDiff (hv : VarBd h η Ω) : ContDiff ℝ 2 (var h η) :=
  (contDiff_pi.mpr fun μ => contDiff_pi.mpr fun ν => hv.1 μ ν).prodMk hv.2.2.1

/-- The varied arguments as a point of `JetH m`. -/
noncomputable def jetV (g h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (q η : Pt → Fin m → ℝ) (ε : ℝ) (x : Pt) : JetH m :=
  jetH g q x + ε • ((fun μ ν => h x μ ν, jetU h x, η x, jetQ η x) : JetH m)

lemma jetV_of (g h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (q η : Pt → Fin m → ℝ) (ε : ℝ) (x : Pt) :
    Matrix.of (jetV g h q η ε x).1 = gup (g x) + ε • h x := by
  ext μ ν
  simp only [jetV, jetH, Prod.smul_mk, Prod.mk_add_mk, Matrix.of_apply, Pi.add_apply, Pi.smul_apply, Matrix.add_apply,
    Matrix.smul_apply]

lemma reord_jetV (hg : Fld 2 g U) (hq : ContDiffOn ℝ 2 q U) (hv : VarBd h η Ω) {x : Pt} (hx : x ∈ U) (ε : ℝ) :
    reord m (jet (fld g q) x + ε • jet (var h η) x) = jetV g h q η ε x := by
  rw [map_add, map_smul, reord_jet_fld hg hq hx, reord_jet_var hv.1 hv.2.2.1 x]; rfl

/-- For small `ε` the varied arguments stay in `O` near the closure of `Ω`. -/
lemma tubeH (hO : IsOpen O) (hg : Fld 2 g U) (hq : ContDiffOn ℝ 2 q U) (hj : ∀ x ∈ U, jetH g q x ∈ O)
    (hb : Bornology.IsBounded Ω) (hΩU : closure Ω ⊆ U) (hv : VarBd h η Ω) :
    ∃ δ > 0, ∃ W, IsOpen W ∧ closure Ω ⊆ W ∧ W ⊆ U ∧
      ∀ ε ∈ Metric.ball (0 : ℝ) δ, ∀ x ∈ W, jetV g h q η ε x ∈ O := by
  obtain ⟨δ, hδ, W, hW, hKW, hWU, hmem⟩ := tube (hO.preimage (reord m).continuous) hg.1
    (fun x hx => (fld_contDiffAt hg hq hx).1.prodMk (fld_contDiffAt hg hq hx).2)
    (fun x hx => show reord m (jet (fld g q) x) ∈ O from (reord_jet_fld hg hq hx).symm ▸ hj x hx) (var_contDiff hv) hb hΩU
  exact ⟨δ, hδ, W, hW, hKW, hWU, fun ε hε x hx => reord_jetV hg hq hv (hWU hx) ε ▸ hmem ε hε x hx⟩

/-- The first variation of `∫_Ω ℌ* dτ` under the boundary conditions of p. 1112. -/
theorem region1 (hO : IsOpen O) (hH : ContDiffOn ℝ 2 (ofJetH H) O) (hg : Fld 2 g U)
    (hq : ContDiffOn ℝ 2 q U) (hj : ∀ x ∈ U, jetH g q x ∈ O) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hΩU : closure Ω ⊆ U) (hv : VarBd h η Ω) :
    (∀ᶠ ε in 𝓝 (0 : ℝ), IntegrableOn (fun x => H (gup (g x) + ε • h x) (gupd g x + ε • jetU h x) (q x + ε • η x)
      (jetQ q x + ε • jetQ η x)) Ω) ∧
    HasDerivAt (action1 H g q h η Ω)
      (-∫ x in Ω, (∑ μ, ∑ ν, E4 H g q μ ν x * h x μ ν + ∑ i, E5 H g q i x * η x i)) 0 := by
  have hmain := fv_region (hO.preimage (reord m).continuous)
    (hH.comp (reord m).contDiff.contDiffOn fun _ h => h) hg.1
    (fun x hx => (fld_contDiffAt hg hq hx).1.prodMk (fld_contDiffAt hg hq hx).2)
    (fun x hx => show reord m (jet (fld g q) x) ∈ O from (reord_jet_fld hg hq hx).symm ▸ hj x hx) (var_contDiff hv) hΩ hb hΩU
    (fun x hx => by
      obtain ⟨h1, -, h2⟩ := hv.2.2.2 x hx
      simp only [var, h1, h2]; rfl)
  have hpt : ∀ ε : ℝ, ∀ x ∈ Ω, (ofJetH H ∘ reord m) (jet (fld g q) x + ε • jet (var h η) x) =
      H (gup (g x) + ε • h x) (gupd g x + ε • jetU h x) (q x + ε • η x) (jetQ q x + ε • jetQ η x) := fun ε x hx => by
    rw [Function.comp_apply, reord_jetV hg hq hv (hΩU (subset_closure hx)) ε]; rfl
  refine ⟨hmain.1.mono fun ε hε => hε.congr_fun (hpt ε) hΩ.measurableSet, ?_⟩
  have hfun : action1 H g q h η Ω = fun ε : ℝ => ∫ x in Ω, (ofJetH H ∘ reord m) (jet (fld g q) x + ε • jet (var h η) x) :=
    funext fun ε => (setIntegral_congr_fun hΩ.measurableSet (hpt ε)).symm
  have hval : (-∫ x in Ω, (∑ μ, ∑ ν, E4 H g q μ ν x * h x μ ν + ∑ i, E5 H g q i x * η x i)) =
      ∫ x in Ω, elForm (ofJetH H ∘ reord m) (fld g q) x (var h η x) := by
    rw [← integral_neg]
    exact setIntegral_congr_fun hΩ.measurableSet fun x hx =>
      (elForm_pair hO hH hg hq hj (hΩU (subset_closure hx)) (fun μ ν => h x μ ν) (hv.2.1 x) (η x)).symm
  rw [hfun, hval]
  exact hmain.2

/-- (1a) for the variations of p. 1112 on `Ω` holds if and only if (4) and (5) hold in `Ω`. -/
theorem region_iff (hO : IsOpen O) (hH : ContDiffOn ℝ 2 (ofJetH H) O) (hg : Fld 2 g U)
    (hq : ContDiffOn ℝ 2 q U) (hj : ∀ x ∈ U, jetH g q x ∈ O) (hΩ : IsOpen Ω) (hb : Bornology.IsBounded Ω)
    (hΩU : closure Ω ⊆ U) :
    (∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ), VarBd h η Ω → deriv (action1 H g q h η Ω) 0 = 0) ↔
      (∀ x ∈ Ω, ∀ μ ν, E4 H g q μ ν x = 0) ∧ (∀ x ∈ Ω, ∀ i, E5 H g q i x = 0) := by
  have hsub : Ω ⊆ U := subset_closure.trans hΩU
  have hgΩ : Fld 2 g Ω := ⟨hΩ, fun μ ν => (hg.2.1 μ ν).mono hsub, fun z hz => hg.2.2.1 z (hsub hz),
    fun z hz => hg.2.2.2 z (hsub hz)⟩
  have hJ := eqHamiltonJoint m H O g q Ω hO hH hgΩ (hq.mono hsub) fun x hx => hj x (hsub hx)
  constructor
  · intro hstat
    refine hJ.2.mp fun h η hh hhs hhc hhU hη hηc hηU => ?_
    have hh2 : ∀ μ ν, ContDiff ℝ 2 (fun z => h z μ ν) := fun μ ν => (hh μ ν).of_le (by norm_cast)
    have hη2 : ContDiff ℝ 2 η := hη.of_le (by norm_cast)
    have hfr : ∀ x ∈ frontier Ω, x ∉ Ω := fun x hx => by rw [hΩ.frontier_eq] at hx; exact hx.2
    have hv : VarBd h η Ω := ⟨hh2, hhs, hη2, fun x hx => by
      have hn : x ∉ tsupport h := fun k => hfr x hx (hhU k)
      refine ⟨image_eq_zero_of_notMem_tsupport hn, ?_, image_eq_zero_of_notMem_tsupport fun k => hfr x hx (hηU k)⟩
      funext c μ ν
      have he : (fun z => h z μ ν) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isClosed_tsupport h).isOpen_compl.mem_nhds hn] with z hz
        rw [image_eq_zero_of_notMem_tsupport hz]; rfl
      rw [jetU, pd_eq_of_eventuallyEq he c]; simp [pd]⟩
    rw [(hJ.1 h η hh2 hhs hhc hhU hη2 hηc hηU).deriv]
    have h1 := (region1 hO hH hg hq hj hΩ hb hΩU hv).2.deriv
    rw [hstat h η hv] at h1
    rw [h1, setIntegral_eq_integral_of_forall_compl_eq_zero]
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport fun k => hx (hhU k), image_eq_zero_of_notMem_tsupport fun k => hx (hηU k)]
    simp
  · rintro ⟨h4, h5⟩ h η hv
    rw [(region1 hO hH hg hq hj hΩ hb hΩU hv).2.deriv, setIntegral_eq_zero_of_forall_eq_zero, neg_zero]
    intro x hx
    simp [h4 x hx, h5 x hx]

end Joint

end Einstein1916.Hamilton
