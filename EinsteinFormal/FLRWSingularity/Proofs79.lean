import EinsteinFormal.FLRWSingularity.Statements79
import EinsteinFormal.FLRWSingularity.Curvature79
import EinsteinFormal.FLRW1935.Proofs74
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Proofs for the initial singularity of Robertson–Walker universes, leg 79
-/

set_option autoImplicit false

namespace EinsteinFormal.FLRWSingularity

open Set Filter Topology
open EinsteinFormal.Core
open Einstein1916.Schwarzschild (kretschmann)
open Einstein1935.FLRW

/-! ## 1. From the field equations to the two Friedmann equations -/

private lemma rwChart_of {k : ℝ} {a : ℝ → ℝ} {x : Point 4} (h : rwLorentzianChart k a x) : rwChart k x :=
  ⟨h.2.1, h.2.2.1.ne', h.2.2.2⟩

/-- Every time has an event in the chart. -/
private lemma exists_event (k : ℝ) (a : ℝ → ℝ) (t : ℝ) (ha : a t ≠ 0) :
    ∃ x : Point 4, rwLorentzianChart k a x ∧ x 3 = t := by
  have h1 : 0 < 1 + |k| := by positivity
  refine ⟨![1 / (1 + |k|), Real.pi / 2, 0, t], ⟨by simpa using ha, ?_, ?_, ?_⟩, by simp⟩
  · simpa using h1.ne'
  · have h2 : k * (1 / (1 + |k|)) ^ 2 < 1 := by
      rw [div_pow, one_pow, mul_one_div, div_lt_one (by positivity)]
      nlinarith [le_abs_self k, abs_nonneg k]
    simpa using h2
  · simp

variable {κ k : ℝ} {a ρ p : ℝ → ℝ} {tb t₀ : ℝ}

private lemma ExpandingUniverse.friedmann (h : ExpandingUniverse κ k a ρ p tb t₀) {t : ℝ} (ht : t ∈ Ioc tb t₀) :
    RWEq1 κ 0 k a ρ t ∧ RWEq2 κ 0 k a p t := by
  obtain ⟨x, hx, rfl⟩ := exists_event k a t (h.pos t ht).ne'
  exact ((eqRWEinsteinEquations.1 k κ 0 a ρ p x (h.smooth _ ht) hx.1 (rwChart_of hx)).2.2).1 (h.einstein x hx ht)

private lemma ExpandingUniverse.deriv2_nonpos (h : ExpandingUniverse κ k a ρ p tb t₀) (hκ : 0 < κ) {t : ℝ}
    (ht : t ∈ Ioc tb t₀) : deriv (deriv a) t ≤ 0 := by
  have ha := h.pos t ht
  have hacc := eqRWEinsteinEquations.2.1 κ 0 k a ρ p t ha.ne' (h.friedmann ht).1 (h.friedmann ht).2
  have hle : deriv (deriv a) t / a t ≤ 0 := by
    rw [hacc]; have := mul_nonneg hκ.le (h.energy t ht); linarith
  by_contra hc
  exact absurd (div_pos (not_le.1 hc) ha) (not_lt.2 hle)

/-! ## 2. Concavity on the regular interval -/

private lemma diff_deriv {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 2 f t) : DifferentiableAt ℝ (deriv f) t := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) t :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hclm : DifferentiableAt ℝ (fun s => fderiv ℝ f s 1) t :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp t hfd
  refine hclm.congr_of_eventuallyEq ?_
  filter_upwards [hf.eventually (by simp)] with s hs
  exact (hs.differentiableAt (by norm_num)).hasFDerivAt.hasDerivAt.deriv

private lemma ExpandingUniverse.deriv_anti (h : ExpandingUniverse κ k a ρ p tb t₀) (hκ : 0 < κ) :
    AntitoneOn (deriv a) (Ioc tb t₀) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ioc _ _)
    (fun t ht => (diff_deriv (h.smooth t ht)).continuousAt.continuousWithinAt) ?_ ?_ <;>
    rw [interior_Ioc]
  · exact fun t ht => (diff_deriv (h.smooth t (Ioo_subset_Ioc_self ht))).differentiableWithinAt
  · exact fun t ht => h.deriv2_nonpos hκ (Ioo_subset_Ioc_self ht)

private lemma ExpandingUniverse.deriv_ge (h : ExpandingUniverse κ k a ρ p tb t₀) (hκ : 0 < κ) {t : ℝ}
    (ht : t ∈ Ioc tb t₀) : deriv a t₀ ≤ deriv a t :=
  h.deriv_anti hκ ht (right_mem_Ioc.2 h.lt) ht.2

private lemma ExpandingUniverse.diffAt (h : ExpandingUniverse κ k a ρ p tb t₀) {t : ℝ}
    (ht : t ∈ Ioc tb t₀) : DifferentiableAt ℝ a t := (h.smooth t ht).differentiableAt (by norm_num)

private lemma ExpandingUniverse.mono (h : ExpandingUniverse κ k a ρ p tb t₀) (hκ : 0 < κ) :
    MonotoneOn a (Ioc tb t₀) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioc _ _)
    (fun t ht => (h.diffAt ht).continuousAt.continuousWithinAt) ?_ ?_ <;> rw [interior_Ioc]
  · exact fun t ht => (h.diffAt (Ioo_subset_Ioc_self ht)).differentiableWithinAt
  · exact fun t ht => h.expanding.le.trans (h.deriv_ge hκ (Ioo_subset_Ioc_self ht))

/-- `a(t₀) − a(t) ≥ a'(t₀)(t₀ − t)`. -/
private lemma ExpandingUniverse.tangent (h : ExpandingUniverse κ k a ρ p tb t₀) (hκ : 0 < κ) {t : ℝ}
    (ht : t ∈ Ioc tb t₀) : deriv a t₀ * (t₀ - t) ≤ a t₀ - a t := by
  have hsub : Icc t t₀ ⊆ Ioc tb t₀ := fun s hs => ⟨ht.1.trans_le hs.1, hs.2⟩
  refine (convex_Icc t t₀).mul_sub_le_image_sub_of_le_deriv
    (fun s hs => (h.diffAt (hsub hs)).continuousAt.continuousWithinAt) ?_ ?_ t (left_mem_Icc.2 ht.2) t₀
    (right_mem_Icc.2 ht.2) ht.2 <;> rw [interior_Icc]
  · exact fun s hs => (h.diffAt (hsub (Ioo_subset_Icc_self hs))).differentiableWithinAt
  · exact fun s hs => h.deriv_ge hκ (hsub (Ioo_subset_Icc_self hs))

theorem finiteAge : FiniteAge := by
  intro κ k a ρ p tb t₀ hκ h
  rw [le_div_iff₀ h.expanding]
  by_contra hc
  rw [not_le] at hc
  have hH := h.expanding
  have ha := h.pos t₀ (right_mem_Ioc.2 h.lt)
  -- the tangent line vanishes at a time inside the interval, where `a` is positive
  have ht : t₀ - a t₀ / deriv a t₀ ∈ Ioc tb t₀ := by
    constructor
    · have : a t₀ / deriv a t₀ < t₀ - tb := by rwa [div_lt_iff₀ hH]
      linarith
    · have := div_pos ha hH; linarith
  have h1 := h.tangent hκ ht
  have h2 := h.pos _ ht
  have h3 : deriv a t₀ * (t₀ - (t₀ - a t₀ / deriv a t₀)) = a t₀ := by field_simp; ring
  linarith

/-! ## 3. Curves into the past -/

private lemma hasDerivAt_comp {γ : ℝ → Point 4} {s : ℝ} (h : DifferentiableAt ℝ γ s) (i : Fin 4) :
    DifferentiableAt ℝ (fun u => γ u i) s := (differentiableAt_pi.1 h) i

private lemma speedSq_gRW (γ : ℝ → Point 4) (s : ℝ) :
    speedSq (gRW k a) γ s = deriv (fun u => γ u 3) s ^ 2 -
      a (γ s 3) ^ 2 * (deriv (fun u => γ u 0) s ^ 2 / (1 - k * γ s 0 ^ 2) +
        γ s 0 ^ 2 * deriv (fun u => γ u 1) s ^ 2 +
        γ s 0 ^ 2 * Real.sin (γ s 1) ^ 2 * deriv (fun u => γ u 2) s ^ 2) := by
  simp [speedSq, gRW, Matrix.diagonal_apply, Fin.sum_univ_four]
  ring

/-- If `dt/ds ≤ −c` along the curve, then `c·S ≤ t(0) − tb`. -/
private lemma PastCurve.length_le {q S c : ℝ} {γ : ℝ → Point 4} (hγ : PastCurve k a tb t₀ q γ S)
    (hc : ∀ s ∈ Ico 0 S, deriv (fun u => γ u 3) s ≤ -c) (hc0 : 0 < c) : c * S ≤ t₀ - tb := by
  by_contra hcon
  rw [not_le] at hcon
  have h0 := hγ.mem 0 (left_mem_Ico.2 hγ.pos)
  have hs : (t₀ - tb) / c ∈ Ico 0 S :=
    ⟨div_nonneg (by linarith [h0.1, h0.2]) hc0.le, by rw [div_lt_iff₀ hc0]; linarith⟩
  have hsub : Icc 0 ((t₀ - tb) / c) ⊆ Ico 0 S := fun u hu => ⟨hu.1, hu.2.trans_lt hs.2⟩
  have key := (convex_Icc 0 ((t₀ - tb) / c)).image_sub_le_mul_sub_of_deriv_le (f := fun u => γ u 3) (C := -c)
    (fun u hu => (hasDerivAt_comp (hγ.diff u (hsub hu)) 3).continuousAt.continuousWithinAt)
    (by rw [interior_Icc]
        exact fun u hu => (hasDerivAt_comp (hγ.diff u (hsub (Ioo_subset_Icc_self hu))) 3).differentiableWithinAt)
    (by rw [interior_Icc]; exact fun u hu => hc u (hsub (Ioo_subset_Icc_self hu)))
    0 (left_mem_Icc.2 hs.1) _ (right_mem_Icc.2 hs.1) hs.1
  have h1 := (hγ.mem _ hs).1
  have h2 : -c * ((t₀ - tb) / c - 0) = -(t₀ - tb) := by field_simp; ring
  simp only [h2] at key
  linarith [h0.2]

theorem pastTimelikeBound : PastTimelikeBound := by
  intro κ k a ρ p tb t₀ hκ h γ S hγ
  refine le_trans ?_ (finiteAge κ k a ρ p tb t₀ hκ h)
  have := hγ.length_le (c := 1) (fun s hs => ?_) one_pos
  · simpa using this
  have h1 := hγ.speed s hs
  rw [speedSq_gRW] at h1
  have hch := hγ.chart s hs
  have h2 : 0 ≤ a (γ s 3) ^ 2 * (deriv (fun u => γ u 0) s ^ 2 / (1 - k * γ s 0 ^ 2) +
        γ s 0 ^ 2 * deriv (fun u => γ u 1) s ^ 2 +
        γ s 0 ^ 2 * Real.sin (γ s 1) ^ 2 * deriv (fun u => γ u 2) s ^ 2) := by
    have := hch.2.2.1; positivity
  nlinarith [hγ.past s hs]

/-- `a · dt/ds` is constant along null geodesics. -/
private lemma energy_const {S : ℝ} {γ : ℝ → Point 4} (h : ExpandingUniverse κ k a ρ p tb t₀)
    (hγ : PastCurve k a tb t₀ 0 γ S) (hgeo : ∀ s ∈ Ico 0 S, IsGeodesicAt (gRW k a) γ s)
    {s : ℝ} (hs : s ∈ Ico 0 S) :
    HasDerivAt (fun u => a (γ u 3) * deriv (fun u => γ u 3) u) 0 s := by
  have hch := hγ.chart s hs
  have ha := h.diffAt (hγ.mem s hs)
  have hd : ContDiffAt ℝ 2 (fun u => γ u 3) s := (contDiffAt_pi.1 (hgeo s hs).1) 3
  have h1 : HasDerivAt (fun u => γ u 3) (deriv (fun u => γ u 3) s) s :=
    (hd.differentiableAt (by norm_num)).hasDerivAt
  have h2 := (diff_deriv hd).hasDerivAt
  have h3 := (ha.hasDerivAt.comp s h1).mul h2
  refine h3.congr_deriv ?_
  have hg := (hgeo s hs).2 3
  have hn := hγ.speed s hs
  rw [speedSq_gRW] at hn
  simp only [christoffel2_gRW_eq' k a (γ s) ha hch.1 (rwChart_of hch), Fin.sum_univ_four, rwChr, Fin.isValue,
    Fin.reduceEq, and_self, and_false, false_and, or_self, ite_true, ite_false, zero_mul, add_zero,
    zero_add] at hg
  have hne := hch.1
  have hf := hch.2.2.1.ne'
  have hg' : deriv (deriv fun u => γ u 3) s = -(a (γ s 3) * deriv a (γ s 3) *
      (deriv (fun u => γ u 0) s ^ 2 / (1 - k * γ s 0 ^ 2) + γ s 0 ^ 2 * deriv (fun u => γ u 1) s ^ 2 +
        γ s 0 ^ 2 * Real.sin (γ s 1) ^ 2 * deriv (fun u => γ u 2) s ^ 2)) := by
    linear_combination hg
  rw [hg']
  simp only [Function.comp]
  linear_combination deriv a (γ s 3) * hn

theorem pastNullBound : PastNullBound := by
  intro κ k a ρ p tb t₀ hκ h γ S hγ hgeo
  have h00 : (0 : ℝ) ∈ Ico 0 S := left_mem_Ico.2 hγ.pos
  set E := a (γ 0 3) * -deriv (fun u => γ u 3) 0 with hE
  have hEpos : 0 < E := mul_pos (h.pos _ (hγ.mem 0 h00)) (neg_pos.2 (hγ.past 0 h00))
  have ht0 := right_mem_Ioc.2 h.lt
  have ha0 := h.pos t₀ ht0
  have hconst : ∀ s ∈ Ico 0 S, a (γ s 3) * deriv (fun u => γ u 3) s = -E := by
    intro s hs
    have hsub : Icc 0 s ⊆ Ico 0 S := fun u hu => ⟨hu.1, hu.2.trans_lt hs.2⟩
    have := constant_of_has_deriv_right_zero
      (f := fun u => a (γ u 3) * deriv (fun u => γ u 3) u) (a := 0) (b := s)
      (fun u hu => (energy_const h hγ hgeo (hsub hu)).continuousAt.continuousWithinAt)
      (fun u hu => (energy_const h hγ hgeo (hsub (Ico_subset_Icc_self hu))).hasDerivWithinAt) s
      (right_mem_Icc.2 hs.1)
    rw [this, hE]; ring
  have key := hγ.length_le (c := E / a t₀) (fun s hs => ?_) (div_pos hEpos ha0)
  · rw [le_div_iff₀ hEpos]
    rw [div_mul_eq_mul_div, div_le_iff₀ ha0] at key
    linarith
  · have hm := hγ.mem s hs
    have ha := h.pos _ hm
    have hle := h.mono hκ hm ht0 hm.2
    have hc := hconst s hs
    have hp := hγ.past s hs
    rw [← neg_div, le_div_iff₀ ha0]
    nlinarith

/-! ## 4. Divergence of the density and of the curvature -/

private lemma ExpandingUniverse.lower (h : ExpandingUniverse κ k a ρ p tb t₀) (hκ : 0 < κ) {t : ℝ}
    (ht : t ∈ Ioc tb t₀) :
    κ * ρ t₀ * a t₀ ^ 2 / 3 / a t ^ 2 ≤ (deriv a t ^ 2 + k) / a t ^ 2 := by
  have ht0 := right_mem_Ioc.2 h.lt
  have ha0 := h.pos t₀ ht0
  have h1 : κ * ρ t₀ * a t₀ ^ 2 / 3 = deriv a t₀ ^ 2 + k := by
    have := (h.friedmann ht0).1
    unfold RWEq1 at this
    rw [← this]; field_simp; ring
  rw [h1]
  have h2 := h.deriv_ge hκ ht
  have h3 := h.expanding
  have : deriv a t₀ ^ 2 ≤ deriv a t ^ 2 := by nlinarith
  gcongr

private lemma ExpandingUniverse.tendsto_lower (h : ExpandingUniverse κ k a ρ p tb t₀) (hκ : 0 < κ)
    (hρ : 0 < ρ t₀) (ha : Tendsto a (𝓝[>] tb) (𝓝 0)) :
    Tendsto (fun t => (deriv a t ^ 2 + k) / a t ^ 2) (𝓝[>] tb) atTop := by
  have hev : ∀ᶠ t in 𝓝[>] tb, t ∈ Ioc tb t₀ := Ioc_mem_nhdsGT h.lt
  have hc : 0 < κ * ρ t₀ * a t₀ ^ 2 / 3 := by have := h.pos t₀ (right_mem_Ioc.2 h.lt); positivity
  have h1 : Tendsto (fun t => a t ^ 2) (𝓝[>] tb) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨by simpa using ha.pow 2, ?_⟩
    filter_upwards [hev] with t ht
    exact pow_pos (h.pos t ht) 2
  have h2 := (tendsto_inv_nhdsGT_zero.comp h1).const_mul_atTop hc
  refine tendsto_atTop_mono' _ ?_ h2
  filter_upwards [hev] with t ht
  simpa [div_eq_mul_inv] using h.lower hκ ht

theorem blowUpAlong : BlowUpAlong := by
  intro κ k a ρ p tb t₀ hκ h hρ ha q γ S hγ hlim
  have hev : ∀ᶠ s in 𝓝[<] S, s ∈ Ico 0 S := Ico_mem_nhdsLT hγ.pos
  have ht : Tendsto (fun s => γ s 3) (𝓝[<] S) (𝓝[>] tb) :=
    tendsto_nhdsWithin_iff.2 ⟨hlim, by filter_upwards [hev] with s hs using (hγ.mem s hs).1⟩
  have hB := (h.tendsto_lower hκ hρ ha).comp ht
  constructor
  · refine Tendsto.congr' ?_ (hB.const_mul_atTop (show (0 : ℝ) < 3 / κ by positivity))
    filter_upwards [hev] with s hs
    have := (h.friedmann (hγ.mem s hs)).1
    unfold RWEq1 at this
    calc 3 / κ * ((deriv a (γ s 3) ^ 2 + k) / a (γ s 3) ^ 2)
        = (3 * (deriv a (γ s 3) ^ 2 + k) / a (γ s 3) ^ 2 - 0) / κ := by ring
      _ = ρ (γ s 3) := by rw [this]; field_simp
  · refine tendsto_atTop_mono' _ ?_ hB
    filter_upwards [hev, hB.eventually_ge_atTop 1] with s hs h1
    have hch := hγ.chart s hs
    rw [kretschmann_gRW k a (γ s) (h.smooth _ (hγ.mem s hs)) hch.1 (rwChart_of hch)]
    simp only [Function.comp] at h1 ⊢
    nlinarith [sq_nonneg (deriv (deriv a) (γ s 3) / a (γ s 3))]

/-! ## 5. The comoving geodesic -/

private lemma deriv_comoving (x₀ : Point 4) (i : Fin 4) :
    deriv (fun u => comoving x₀ u i) = fun _ => if i = 3 then -1 else 0 := by
  funext s
  fin_cases i <;> simp [comoving]

private lemma pastCurve_comoving (h : ExpandingUniverse κ k a ρ p tb t₀) {x₀ : Point 4}
    (hx : rwLorentzianChart k a x₀) (ht : x₀ 3 = t₀) :
    PastCurve k a tb t₀ 1 (comoving x₀) (t₀ - tb) := by
  have hmem : ∀ s ∈ Ico 0 (t₀ - tb), comoving x₀ s 3 ∈ Ioc tb t₀ := by
    intro s hs
    simp only [comoving, ht, Matrix.cons_val]
    exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
  refine ⟨sub_pos.2 h.lt, fun s _ => ?_, fun s hs => ?_, hmem, fun s _ => ?_, fun s _ => ?_⟩
  · refine differentiableAt_pi.2 fun i => ?_
    fin_cases i <;> simp only [comoving] <;>
      first | exact differentiableAt_const _ | exact (differentiableAt_const _).sub differentiableAt_id
  · exact ⟨(h.pos _ (hmem s hs)).ne', hx.2⟩
  · rw [speedSq_gRW]; simp [deriv_comoving]
  · simp [deriv_comoving]

theorem initialSingularity : InitialSingularity := by
  intro κ k a ρ p tb t₀ hκ h hρ ha x₀ hx ht
  have hγ := pastCurve_comoving h hx ht
  have hlim : Tendsto (fun s => comoving x₀ s 3) (𝓝[<] (t₀ - tb)) (𝓝 tb) := by
    have : Tendsto (fun s : ℝ => t₀ - s) (𝓝 (t₀ - tb)) (𝓝 (t₀ - (t₀ - tb))) :=
      (continuous_const.sub continuous_id).tendsto _
    simpa [comoving, ht] using this.mono_left nhdsWithin_le_nhds
  refine ⟨?_, hγ, fun s hs => ⟨?_, fun σ => ?_⟩, finiteAge κ k a ρ p tb t₀ hκ h,
    blowUpAlong κ k a ρ p tb t₀ hκ h hρ ha 1 _ _ hγ hlim⟩
  · funext i; fin_cases i <;> simp [comoving]
  · refine contDiffAt_pi.2 fun i => ?_
    fin_cases i <;> simp only [comoving] <;> first | exact contDiffAt_const | exact contDiffAt_const.sub contDiffAt_id
  · have hch := hγ.chart s hs
    simp only [christoffel2_gRW_eq' k a _ (h.diffAt (hγ.mem s hs)) hch.1 (rwChart_of hch), deriv_comoving,
      Fin.sum_univ_four]
    fin_cases σ <;> simp [rwChr]

theorem pastIncompleteness : PastIncompleteness := by
  intro κ k a ρ p tb t₀ hκ h hρ ha x₀ hx ht
  obtain ⟨-, hγ, hgeo, hage, -, hK⟩ := initialSingularity κ k a ρ p tb t₀ hκ h hρ ha x₀ hx ht
  have hev : ∀ᶠ s in 𝓝[<] (t₀ - tb), s ∈ Ico 0 (t₀ - tb) := Ico_mem_nhdsLT (sub_pos.2 h.lt)
  refine ⟨hγ, hgeo, hage, ?_, ?_⟩
  · rintro ⟨δ, hδ, hcont, hlt⟩
    have h1 : Tendsto (fun s => δ s 3) (𝓝[<] (t₀ - tb)) (𝓝 (δ (t₀ - tb) 3)) :=
      ((continuous_apply 3).continuousAt.comp hcont).tendsto.mono_left nhdsWithin_le_nhds
    have h2 : Tendsto (fun s => δ s 3) (𝓝[<] (t₀ - tb)) (𝓝 tb) := by
      have h3 : Tendsto (fun s : ℝ => t₀ - s) (𝓝[<] (t₀ - tb)) (𝓝 (t₀ - (t₀ - tb))) :=
        ((continuous_const.sub continuous_id).tendsto _).mono_left nhdsWithin_le_nhds
      rw [sub_sub_cancel] at h3
      refine h3.congr' ?_
      filter_upwards [hev] with s hs
      rw [hδ s hs]; simp [comoving, ht]
    exact hlt.ne (tendsto_nhds_unique h2 h1)
  · intro X _ δ K hKδ hcont hKc
    have h1 : Tendsto (fun s => K (δ s)) (𝓝[<] (t₀ - tb)) (𝓝 (K (δ (t₀ - tb)))) :=
      (ContinuousAt.comp (f := δ) (g := K) hKc hcont).tendsto.mono_left nhdsWithin_le_nhds
    refine not_tendsto_nhds_of_tendsto_atTop (hK.congr' ?_) _ h1
    filter_upwards [hev] with s hs using (hKδ s hs).symm

/-! ## 6. Examples and controls -/

/-- The two Friedmann equations give the full field equations. -/
private lemma einstein_of {κ lam k : ℝ} {a ρ p : ℝ → ℝ} {x : Point 4} (h2 : ContDiffAt ℝ 2 a (x 3))
    (hx : rwLorentzianChart k a x) (e1 : RWEq1 κ lam k a ρ (x 3)) (e2 : RWEq2 κ lam k a p (x 3)) :
    rwFieldEq κ lam k a ρ p x :=
  ((eqRWEinsteinEquations.1 k κ lam a ρ p x h2 hx.1 (rwChart_of hx)).2.2).2 ⟨e1, e2⟩

theorem radiationUniverse : RadiationUniverse := by
  intro κ k t₀ hκ ht₀ hk a ρ
  have hq : ∀ t ∈ Ioc 0 t₀, 0 < 2 * t - k * t ^ 2 ∧ 0 < 1 - k * t := by
    intro t ht
    have h1 : k * t < 1 := by
      rcases le_or_gt k 0 with h | h
      · nlinarith [ht.1]
      · nlinarith [ht.2]
    exact ⟨by nlinarith [ht.1], by linarith⟩
  have hd : ∀ t, 0 < 2 * t - k * t ^ 2 → HasDerivAt a ((1 - k * t) / a t) t := by
    intro t ht
    have h1 : HasDerivAt (fun s : ℝ => 2 * s - k * s ^ 2) (2 - k * (2 * t)) t := by
      refine (((hasDerivAt_id' t).const_mul 2).fun_sub ((hasDerivAt_pow 2 t).const_mul k)).congr_deriv ?_
      norm_num
    refine (h1.sqrt ht.ne').congr_deriv ?_
    have := (Real.sqrt_pos.2 ht).ne'
    simp only [a]; field_simp
  have hsm : ∀ t, 0 < 2 * t - k * t ^ 2 → ContDiffAt ℝ 2 a t := fun t ht =>
    ContDiffAt.sqrt (by fun_prop) ht.ne'
  have hpos : ∀ t, 0 < 2 * t - k * t ^ 2 → 0 < a t := fun t ht => Real.sqrt_pos.2 ht
  have hsq : ∀ t, 0 < 2 * t - k * t ^ 2 → a t ^ 2 = 2 * t - k * t ^ 2 := fun t ht => Real.sq_sqrt ht.le
  have hdd : ∀ t, 0 < 2 * t - k * t ^ 2 → deriv (deriv a) t = -1 / a t ^ 3 := by
    intro t ht
    have hopen : ∀ᶠ s in 𝓝 t, 0 < 2 * s - k * s ^ 2 :=
      (by fun_prop : Continuous fun s : ℝ => 2 * s - k * s ^ 2).continuousAt.eventually (lt_mem_nhds ht)
    have heq : deriv a =ᶠ[𝓝 t] fun s => (1 - k * s) / a s := by
      filter_upwards [hopen] with s hs using (hd s hs).deriv
    have h1 : HasDerivAt (fun s : ℝ => 1 - k * s) (-k) t := by
      simpa using ((hasDerivAt_id t).const_mul k).const_sub 1
    have ha := (hpos t ht).ne'
    rw [heq.deriv_eq, (h1.fun_div (hd t ht) ha).deriv]
    field_simp
    linear_combination (-k) * hsq t ht
  have hρa : ∀ t, 0 < 2 * t - k * t ^ 2 → ρ t = 3 / (κ * a t ^ 4) := by
    intro t ht
    simp only [ρ]; rw [← hsq t ht]; ring_nf
  have ht0 : t₀ ∈ Ioc 0 t₀ := right_mem_Ioc.2 ht₀
  refine ⟨⟨ht₀, fun t ht => hsm t (hq t ht).1, fun t ht => hpos t (hq t ht).1, ?_, fun x hx hm => ?_,
    fun t ht => ?_⟩, ?_, ?_⟩
  · rw [(hd t₀ (hq t₀ ht0).1).deriv]; exact div_pos (hq t₀ ht0).2 (hpos t₀ (hq t₀ ht0).1)
  · have hQ := (hq _ hm).1
    have ha := (hpos _ hQ).ne'
    have hs := hsq _ hQ
    refine einstein_of (hsm _ hQ) hx ?_ ?_
    · unfold RWEq1
      rw [hρa _ hQ, (hd _ hQ).deriv]; field_simp
      linear_combination (3 * k) * hs
    · unfold RWEq2
      beta_reduce
      rw [hρa _ hQ, (hd _ hQ).deriv, hdd _ hQ]; field_simp
      linear_combination k * hs
  · have : 0 < ρ t := by have := (hq t ht).1; simp only [ρ]; positivity
    linarith
  · have := (hq t₀ ht0).1; simp only [ρ]; positivity
  · have : Continuous a := by simp only [a]; fun_prop
    simpa [a] using (this.tendsto 0).mono_left nhdsWithin_le_nhds

theorem dustUniverse : DustUniverse := by
  intro κ t₀ hκ ht₀ a ρ
  have hd : ∀ t : ℝ, 0 < t → HasDerivAt a (2 / 3 * t ^ (-(1 : ℝ) / 3)) t := by
    intro t ht
    convert Real.hasDerivAt_rpow_const (p := (2 : ℝ) / 3) (Or.inl ht.ne') using 3; norm_num
  have hcon := eqRWCurvaturePullbacks.2.2.1 1 1 κ
  have hae : (fun s : ℝ => 1 * (s / 1) ^ ((2 : ℝ) / 3)) = a := by funext s; simp [a]
  refine ⟨⟨ht₀, fun t ht => Real.contDiffAt_rpow_const_of_ne ht.1.ne', fun t ht => Real.rpow_pos_of_pos ht.1 _,
    ?_, fun x hx hm => ?_, fun t ht => ?_⟩, ?_, ?_⟩
  · rw [(hd t₀ ht₀).deriv]; positivity
  · have := hcon (x 3) one_pos one_pos hκ.ne' hm.1
    simp only [hae] at this
    exact einstein_of (Real.contDiffAt_rpow_const_of_ne hm.1.ne') hx this.1 this.2
  · have := ht.1; simp only [ρ]; positivity
  · simp only [ρ]; positivity
  · have h1 : ContinuousAt a 0 := Real.continuousAt_rpow_const _ _ (Or.inr (by norm_num))
    have h2 : a 0 = 0 := Real.zero_rpow (by norm_num)
    simpa [h2] using h1.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))

theorem milneControl : MilneControl := by
  intro κ t₀ hκ ht₀
  refine ⟨⟨ht₀, fun t _ => contDiffAt_id, fun t ht => ht.1, by simp, fun x hx hm => ?_, by simp⟩,
    tendsto_id.mono_left nhdsWithin_le_nhds, fun x hx => ?_⟩
  · have := eqRWCurvaturePullbacks.2.2.2.2 κ (x 3) hm.1.ne'
    exact einstein_of contDiffAt_id hx this.1 this.2
  · have hd : deriv (id : ℝ → ℝ) = fun _ => 1 := by funext s; simp
    constructor
    · intro i j l m
      rw [riemann_gRW_eq (-1) id x contDiffAt_id hx.1 (rwChart_of hx)]
      simp [rwRiem, hd]
    · rw [kretschmann_gRW (-1) id x contDiffAt_id hx.1 (rwChart_of hx)]
      simp [hd]

theorem deSitterControl : DeSitterControl := by
  intro κ tb t₀ hκ _
  refine ⟨fun t => ⟨Real.contDiff_exp.contDiffAt, Real.exp_pos t⟩, by simp [Real.exp_pos], fun x hx _ => ?_,
    fun h => ?_⟩
  · have hne := (Real.exp_pos (x 3)).ne'
    refine einstein_of Real.contDiff_exp.contDiffAt hx ?_ ?_
    · unfold RWEq1; simp only [Real.deriv_exp]; field_simp; ring
    · unfold RWEq2; simp only [Real.deriv_exp]; field_simp; ring
  · simp only [Real.deriv_exp, div_self (Real.exp_pos t₀).ne', not_le]; exact h

end EinsteinFormal.FLRWSingularity
