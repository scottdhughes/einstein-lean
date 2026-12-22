import EinsteinFormal.Gravitationswellen1918.Statements44
import EinsteinFormal.Gravitationswellen1918.Proofs43
import EinsteinFormal.Gravitationswellen1918.Proofs40
import EinsteinFormal.Grundlage1916.Proofs31
import EinsteinFormal.Nov1915.Proofs4

/-!
# Proofs for *Über Gravitationswellen* (1918), § 6, leg 44

The six Props of `Statements44.lean`.

* (35): `pdx` is additive where the fields are differentiable (`pdx_add`) and is `pdc` on a spatial index
  (`pdx_castSucc`); Σ_ν ∂/∂x_ν with x₄ = it is Σ_k ∂/∂x_k − i ∂/∂t (`sum_pdx_four`); `eq35`.
* (36): a ℂ-valued copy of leg 31's (49a) with the outward normal: where Σ_ν ∂F^ν/∂x_ν = 0 in the box at the time
  s₀, d/ds ∫F⁴ dV over the box at s₀ is −i times the outward flux of the F^k (`box36`, by the Leibniz rule and
  Mathlib's divergence theorem on a box, `integral_divergence_of_hasFDerivAt_off_countable'`); the faces lie outside
  the open box (`face_out`), so the flux of 𝔗 + 𝔱 is that of 𝔱 where every 𝔗 is 0 there (`flux36_congr`);
  `eq36_main`; the control on [0, 1]³ with 𝔱₄¹ = x₁ and 𝔱₄⁴ = −it (`tmC`, `lhs35_C`, `setIntegral_box_const`); `eq36`.
* The integrated form: the flux is continuous in the time (`continuous_flux36`), the box integral of a sum is the sum
  of the box integrals (`boxE_add`), and the fundamental theorem of calculus gives i ∫ R dt = E(s₀) − E(s₁)
  (`boxFTC`); `eqLoss167_i`, `eqLoss167_main`; with no flux through S the total energy at s₀ is that at s₁
  (`flux36_zero`, `eqNichts167_i`).
* Witnesses: static matter 𝔗₄⁴ = ρ(x) = φ(x₁)φ(x₂)φ(x₃) for a smooth bump φ, 1 on [−1, 1] and 0 outside (−2, 2)
  (`bL`, `rhoB`; its box integral is (∫φ)³ > 0, `intB_pos`, `boxE_rhoB`), with 𝔱₄⁴ = ε sin ωt and
  𝔱₄¹ = iεω cos(ωt) x₁ (`TmW`, `tmW`, `lhs35_W`, `boxE_tmW33`, `flux_tmW`), ε = ηM/216 and ω = |L|/(ηM) + 1
  (`eqLoss167_iii`); the dissolving T₄₄ = −ρ(x) ψ(t) for a smooth bump ψ, 1 on [−½, ½] and 0 outside (−1, 1)
  (`bT`), with A = −T (`eqNichts167_ii`); the static matter with 𝔱 = 0 (`eqNichts167_iii`).
* The t of (9): for ξ = (x₁x₂, 0, 0, 0) (`pd_xiNT`) the γ′ of `gshift 0 ξ` is `gpNT` (`prime3_gshift_xiNT`), whose
  derivatives are constant (`pd_gpNT`, `trp_gpNT`, `pd_trp_gpNT`), and its t of (9) is diag(0, 0, −1/2ϰ, −1/2ϰ)
  (`t9_gpNT`); (3) is linear and (9) homogeneous of degree 2 (`prime3_smul`, `t9_smul`), both 0 for γ = 0
  (`prime3_zero`, `t9_zero`); `eqTensor167`.
* (37): `eq37`. The assembly: `eqLoss167`, `eqNichts167`.
* Further lemmas: the witness of `EqLoss167` (iii) with ε = ω = 1 meets the hypotheses of (i), with the value 216 (sin
  s₀ − sin s₁) (`loss_witness`); the dissolving system read under (35) with 𝔱 = 0 violates (35) (`Tdis`, `Tdis33`,
  `Tdis_other`, `Tdis_contDiff`, `dissolving_violates35`); the exact g′ of the substitution, −1 + ε gshift 0 ξ − ε²
  ∂ξᵀ∂ξ (`qNT`, `xiNT_diff`, `gpull_xiNT`), and its t of (9), ε² times that of the first-order part plus terms of the
  orders ε³ and ε⁴ (`t9b`, `t9_eq_t9b`, `trp_diff`, `t9_expand`, `prime3_lin`, `prime3_diff`, `t9_exact_xiNT`); with 𝔱 =
  −𝔗 for that system (35) holds for every σ and the system vanishes, its total energy 0 at every time (`Tdis_contDiff'`,
  `vanish35_zero_energy`); the exact t of (9) in closed form, t₃₃ = t₄₄ = −ε²[(1 + εx₂)² + ε²x₁²]/2ϰ (`pd_quad`, `rP`,
  `rQ`, `rR`, `rNT`, `prime3_qNT`, `pd_rNT`, `pd_trp_rNT`, `t9_exact_closed`), and det ∂x/∂x′ = 1 + εx₂′ (`jac_xiNT`,
  `det_jac_xiNT`); (37) with A the tensor of the field equations of 25 November 1915 forces the divergence (5) of T to
  vanish (`eq37_field`); `Eq35` (i) fails without its differentiability hypothesis (`not_diff_abs0`,
  `eq35_i_needs_diff`).
-/

set_option autoImplicit false

open Einstein1915.Nov4 (Pt pd pd2)
open Einstein1916.Grundlage (delta)
open Matrix Finset Filter Topology MeasureTheory
open scoped ContDiff

namespace Einstein1918.Gravitationswellen

/-! ## (35) -/

theorem pdx_add {F G : Pt → ℂ} {y : Pt} (hF : DifferentiableAt ℝ F y) (hG : DifferentiableAt ℝ G y) (c : Fin 4) :
    pdx (fun z => F z + G z) c y = pdx F c y + pdx G c y := by
  unfold pdx; split_ifs <;> rw [pdc_add hF hG]; ring

theorem pdx_castSucc (F : Pt → ℂ) (k : Fin 3) (y : Pt) : pdx F k.castSucc y = pdc F k.castSucc y := by
  simp [pdx, Einstein1916.Grundlage.castSucc_ne3 k]

/-- (35) at σ = 4 written with the real time: Σ_k ∂F^k/∂x_k − i ∂F⁴/∂t. -/
theorem sum_pdx_four (F : Fin 4 → Pt → ℂ) (y : Pt) :
    ∑ ν, pdx (F ν) ν y = ∑ k : Fin 3, pdc (F k.castSucc) k.castSucc y - Complex.I * pdc (F 3) 3 y := by
  rw [Fin.sum_univ_castSucc]
  simp only [pdx_castSucc, Einstein1916.Grundlage.last3, pdx_three]
  ring

theorem eq35 : Eq35 := by
  refine ⟨fun Tm tm Tl gup σ y hd hm => ?_, fun Tm tm y => ?_⟩
  · have hl : lhs35 Tm tm σ y = divT Tm σ y + divT tm σ y := by
      simp only [lhs35, divT, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ν _ => pdx_add (hd ν).1 (hd ν).2 ν
    have hm' : divT Tm σ y = -(1 / 2 * ∑ ϱ, ∑ μ, pdx (fun z => gup z ϱ μ) σ y * Tl ϱ μ y) := by
      simp only [matEq] at hm; simp only [divT]; linear_combination hm
    rw [hl, hm']
    constructor <;> intro h <;> linear_combination h
  · have h := sum_pdx_four (fun ν z => Tm 3 ν z + tm 3 ν z) y
    simp only [lhs35]
    rw [h]
    set S := ∑ k : Fin 3, pdc (fun z => Tm 3 k.castSucc z + tm 3 k.castSucc z) k.castSucc y
    set P := pdc (fun z => Tm 3 3 z + tm 3 3 z) 3 y
    constructor <;> intro h'
    · linear_combination Complex.I * h' + P * Complex.I_mul_I
    · linear_combination -Complex.I * h' + S * Complex.I_mul_I

/-! ## The box: (36) from (35) at σ = 4 (leg 31's `eq49a` with values in ℂ) -/

open Einstein1916.Grundlage (snocL snocL_apply hasFDerivAt_snoc hasDerivAt_snoc snoc_single last3) in
/-- For F^ν C¹ on an open W containing the box at every time of [s₀ − r, s₀ + r], with Σ_ν ∂F^ν/∂x_ν = 0 (x₄ = it)
in the box at s₀: d/dt ∫F⁴ dV = −i (outward flux of F^k). -/
theorem box36 (t : Fin 4 → Pt → ℂ) (W : Set Pt) (a b : Fin 3 → ℝ) (s₀ r : ℝ) (hab : a ≤ b) (hr : 0 < r)
    (hW : IsOpen W) (hC : ∀ α, ContDiffOn ℝ 1 (t α) W)
    (hin : ∀ y ∈ Set.Icc a b, ∀ s ∈ Set.Icc (s₀ - r) (s₀ + r), (Fin.snoc y s : Pt) ∈ W)
    (hdiv : ∀ y ∈ Set.Icc a b, ∑ α, pdx (t α) α (Fin.snoc y s₀ : Pt) = 0) :
    HasDerivAt (boxE (t 3) a b) (-Complex.I * flux36 (fun k => t k.castSucc) a b s₀) s₀ := by
  have hP : Continuous (fun q : (Fin 3 → ℝ) × ℝ => (Fin.snoc q.1 q.2 : Pt)) := by
    refine continuous_pi fun j => ?_
    induction j using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact continuous_snd
    | cast i => simp only [Fin.snoc_castSucc]; exact (continuous_apply i).comp continuous_fst
  have hPy : ∀ s, Continuous (fun y : Fin 3 → ℝ => (Fin.snoc y s : Pt)) := fun s =>
    hP.comp (continuous_id.prodMk continuous_const)
  have hdt : ∀ α, ∀ p ∈ W, DifferentiableAt ℝ (t α) p := fun α p hp =>
    ((hC α).differentiableOn one_ne_zero p hp).differentiableAt (hW.mem_nhds hp)
  have hpdc : ∀ α c, ContinuousOn (fun p => pdc (t α) c p) W := fun α c =>
    ((hC α).continuousOn_fderiv_of_isOpen hW le_rfl).clm_apply continuousOn_const
  have htc : ∀ α, ContinuousOn (t α) W := fun α => (hC α).continuousOn
  have hs₀ : s₀ ∈ Set.Icc (s₀ - r) (s₀ + r) := ⟨by linarith, by linarith⟩
  have hslice : ∀ f : Pt → ℂ, ContinuousOn f W → ∀ s ∈ Set.Icc (s₀ - r) (s₀ + r),
      ContinuousOn (fun y => f (Fin.snoc y s : Pt)) (Set.Icc a b) := fun f hf s hs =>
    hf.comp (hPy s).continuousOn fun y hy => hin y hy s hs
  set K := (fun q : (Fin 3 → ℝ) × ℝ => (Fin.snoc q.1 q.2 : Pt)) '' (Set.Icc a b ×ˢ Set.Icc (s₀ - r) (s₀ + r))
    with hKdef
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image hP
  have hKW : K ⊆ W := by
    rintro _ ⟨q, ⟨hq1, hq2⟩, rfl⟩
    exact hin q.1 hq1 q.2 hq2
  obtain ⟨C, hCb⟩ := hK.exists_bound_of_continuousOn ((hpdc 3 3).mono hKW)
  have hball : Set.Ioo (s₀ - r) (s₀ + r) ∈ 𝓝 s₀ := Ioo_mem_nhds (by linarith) (by linarith)
  have hIoo : ∀ s ∈ Set.Ioo (s₀ - r) (s₀ + r), s ∈ Set.Icc (s₀ - r) (s₀ + r) :=
    fun s hs => Set.Ioo_subset_Icc_self hs
  have hL := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Set.Icc a b))
    (F := fun s y => t 3 (Fin.snoc y s : Pt)) (F' := fun s y => pdc (t 3) 3 (Fin.snoc y s : Pt))
    (bound := fun _ => C) hball
    (Filter.eventually_of_mem hball fun s hs =>
      (hslice _ (htc 3) s (hIoo s hs)).aestronglyMeasurable measurableSet_Icc)
    ((hslice _ (htc 3) s₀ hs₀).integrableOn_compact isCompact_Icc)
    ((hslice _ (hpdc 3 3) s₀ hs₀).aestronglyMeasurable measurableSet_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc fun y hy s hs =>
      hCb _ ⟨(y, s), ⟨hy, hIoo s hs⟩, rfl⟩)
    (continuousOn_const.integrableOn_compact isCompact_Icc)
    (ae_restrict_of_forall_mem measurableSet_Icc fun y hy s hs =>
      (hdt 3 _ (hin y hy s (hIoo s hs))).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_snoc y s))
  have hf'e : ∀ (i : Fin 3) (y : Fin 3 → ℝ),
      ((fderiv ℝ (t i.castSucc) (Fin.snoc y s₀ : Pt)).comp snocL) (Pi.single i 1)
        = pdc (t i.castSucc) i.castSucc (Fin.snoc y s₀ : Pt) := fun i y => by
    rw [ContinuousLinearMap.comp_apply, snocL_apply, snoc_single]; rfl
  have hdivthm := integral_divergence_of_hasFDerivAt_off_countable' a b hab
    (fun i y => t i.castSucc (Fin.snoc y s₀ : Pt))
    (fun i y => (fderiv ℝ (t i.castSucc) (Fin.snoc y s₀ : Pt)).comp snocL) ∅ Set.countable_empty
    (fun i => hslice _ (htc _) s₀ hs₀)
    (fun y hy i => (hdt _ _ (hin y ⟨fun k => (hy.1 k (Set.mem_univ k)).1.le,
      fun k => (hy.1 k (Set.mem_univ k)).2.le⟩ s₀ hs₀)).hasFDerivAt.comp y (hasFDerivAt_snoc s₀ y))
    (by
      simp only [hf'e]
      exact (continuousOn_finsetSum _ fun i _ => hslice _ (hpdc _ _) s₀ hs₀).integrableOn_compact
        isCompact_Icc)
  have hint : ∫ y in Set.Icc a b, pdc (t 3) 3 (Fin.snoc y s₀ : Pt)
      = -Complex.I * ∫ y in Set.Icc a b, ∑ i : Fin 3,
          ((fderiv ℝ (t i.castSucc) (Fin.snoc y s₀ : Pt)).comp snocL) (Pi.single i 1) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun y hy => ?_
    simp only [hf'e]
    have h := hdiv y hy
    rw [sum_pdx_four] at h
    linear_combination Complex.I * h + pdc (t 3) 3 (Fin.snoc y s₀ : Pt) * Complex.I_mul_I
  have h := hL.2
  rw [hint, hdivthm] at h
  exact h

/-! ## (36) -/

theorem snoc_three (y : Fin 3 → ℝ) (s : ℝ) : (Fin.snoc y s : Pt) 3 = s := Fin.snoc_last (α := fun _ => ℝ) s y

theorem snoc_cs (y : Fin 3 → ℝ) (s : ℝ) (i : Fin 3) : (Fin.snoc y s : Pt) i.castSucc = y i :=
  Fin.snoc_castSucc (α := fun _ => ℝ) s y i

theorem face_out {a b : Fin 3 → ℝ} (i : Fin 3) (z : Fin 2 → ℝ) :
    i.insertNth (b i) z ∉ Set.univ.pi (fun j => Set.Ioo (a j) (b j))
    ∧ i.insertNth (a i) z ∉ Set.univ.pi (fun j => Set.Ioo (a j) (b j)) := by
  constructor <;> intro h <;> have hi := h i (Set.mem_univ i) <;> simp [Fin.insertNth_apply_same] at hi

theorem flux36_congr {F G : Fin 3 → Pt → ℂ} {a b : Fin 3 → ℝ} {s : ℝ}
    (h : ∀ i (z : Fin 2 → ℝ), F i (Fin.snoc (i.insertNth (b i) z) s : Pt) = G i (Fin.snoc (i.insertNth (b i) z) s : Pt)
      ∧ F i (Fin.snoc (i.insertNth (a i) z) s : Pt) = G i (Fin.snoc (i.insertNth (a i) z) s : Pt)) :
    flux36 F a b s = flux36 G a b s := by
  unfold flux36
  refine Finset.sum_congr rfl fun i _ => ?_
  have hb : (fun z : Fin 2 → ℝ => F i (Fin.snoc (i.insertNth (b i) z) s : Pt))
      = fun z => G i (Fin.snoc (i.insertNth (b i) z) s : Pt) := funext fun z => (h i z).1
  have ha : (fun z : Fin 2 → ℝ => F i (Fin.snoc (i.insertNth (a i) z) s : Pt))
      = fun z => G i (Fin.snoc (i.insertNth (a i) z) s : Pt) := funext fun z => (h i z).2
  rw [hb, ha]

/-- −d/dx₄ of a function with derivative −i R at s₀ is R. -/
theorem neg_dx4_of_hasDerivAt {f : ℝ → ℂ} {R : ℂ} {s₀ : ℝ} (h : HasDerivAt f (-Complex.I * R) s₀) :
    -dx4 f s₀ = R := by
  simp only [dx4, h.deriv]; linear_combination (-R) * Complex.I_mul_I

theorem eq36_main : ∀ (Tm tm : Fin 4 → Fin 4 → Pt → ℂ) (W : Set Pt) (a b : Fin 3 → ℝ) (s₀ r : ℝ), a ≤ b → 0 < r →
    IsOpen W → (∀ ν, ContDiffOn ℝ 1 (Tm 3 ν) W ∧ ContDiffOn ℝ 1 (tm 3 ν) W) →
    (∀ y ∈ Set.Icc a b, ∀ s ∈ Set.Icc (s₀ - r) (s₀ + r), (Fin.snoc y s : Pt) ∈ W) →
    (∀ y ∈ Set.Icc a b, lhs35 Tm tm 3 (Fin.snoc y s₀ : Pt) = 0) →
      HasDerivAt (boxE (fun z => Tm 3 3 z + tm 3 3 z) a b)
        (-Complex.I * flux36 (fun k z => Tm 3 k.castSucc z + tm 3 k.castSucc z) a b s₀) s₀ :=
  fun Tm tm W a b s₀ r hab hr hW hC hin hdiv =>
    box36 (fun ν z => Tm 3 ν z + tm 3 ν z) W a b s₀ r hab hr hW (fun ν => (hC ν).1.add (hC ν).2) hin hdiv

theorem pdc_coordC (i c : Fin 4) (y : Pt) : pdc (fun z : Pt => (z i : ℂ)) c y = if i = c then 1 else 0 := by
  rw [pdc_ofReal (differentiableAt_apply i y), Einstein1915.Nov18.pd_coord]
  split_ifs <;> simp

theorem setIntegral_box_const {ι : Type*} [Fintype ι] (a b : ι → ℝ) (h : a ≤ b) (c : ℂ) :
    ∫ _ in Set.Icc a b, c = ((∏ i, (b i - a i) : ℝ) : ℂ) * c := by
  rw [setIntegral_const, Measure.real, Real.volume_Icc_pi_toReal h, Complex.real_smul]

/-- The control of (36): F¹ = x₁, F⁴ = −it on [0, 1]³. -/
noncomputable def tmC : Fin 4 → Fin 4 → Pt → ℂ := fun μ ν z =>
  if μ = 3 ∧ ν = 0 then (z 0 : ℂ) else if μ = 3 ∧ ν = 3 then -Complex.I * (z 3 : ℂ) else 0

theorem contDiff_ptC (i : Fin 4) : ContDiff ℝ 1 fun z : Pt => (z i : ℂ) :=
  Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ (fun _ => ℝ) i)

theorem tmC30 : tmC 3 0 = fun z => (z 0 : ℂ) := by funext z; simp [tmC]

theorem tmC33 : tmC 3 3 = fun z => -Complex.I * (z 3 : ℂ) := by funext z; simp [tmC]

theorem tmC_other {μ ν : Fin 4} (h1 : ¬(μ = 3 ∧ ν = 0)) (h2 : ¬(μ = 3 ∧ ν = 3)) : tmC μ ν = fun _ => 0 := by
  funext z; simp only [tmC, h1, h2, ite_false]

theorem tmC_contDiff (μ ν : Fin 4) : ContDiff ℝ 1 (tmC μ ν) := by
  by_cases h1 : μ = 3 ∧ ν = 0
  · obtain ⟨rfl, rfl⟩ := h1; rw [tmC30]; exact contDiff_ptC 0
  · by_cases h2 : μ = 3 ∧ ν = 3
    · obtain ⟨rfl, rfl⟩ := h2; rw [tmC33]; exact contDiff_const.mul (contDiff_ptC 3)
    · rw [tmC_other h1 h2]; exact contDiff_const

theorem pdc_mI3 (y : Pt) : pdc (fun z : Pt => -Complex.I * (z 3 : ℂ)) 3 y = -Complex.I := by
  rw [pdc_mul (differentiableAt_const _) ((contDiff_ptC 3).differentiable one_ne_zero y), pdc_const, pdc_coordC]
  simp

theorem lhs35_C (σ : Fin 4) (y : Pt) : lhs35 (fun _ _ _ => 0) tmC σ y = 0 := by
  by_cases hσ : σ = 3
  · subst hσ
    rw [lhs35, sum_pdx_four]
    simp only [zero_add, Fin.sum_univ_three]
    rw [show (Fin.castSucc (0 : Fin 3) : Fin 4) = 0 from rfl, show (Fin.castSucc (1 : Fin 3) : Fin 4) = 1 from rfl,
      show (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 from rfl, tmC30, tmC33,
      tmC_other (by decide) (by decide), tmC_other (by decide) (by decide), pdc_coordC, pdc_const, pdc_const,
      pdc_mI3]
    simp only [ite_true]
    linear_combination Complex.I_mul_I
  · have h : ∀ ν, tmC σ ν = fun _ => 0 := fun ν => tmC_other (fun h => hσ h.1) (fun h => hσ h.1)
    simp only [lhs35, h, add_zero, pdx_const, Finset.sum_const_zero]

theorem eq36 : Eq36 := by
  refine ⟨fun Tm tm W a b s₀ r hab hr hW hC hin hdiv => ?_, ?_⟩
  · have hD := eq36_main Tm tm W a b s₀ r hab hr hW hC hin hdiv
    have hE := neg_dx4_of_hasDerivAt hD
    refine ⟨hD.differentiableAt, hE, fun hz => ?_⟩
    rw [hE]
    exact flux36_congr fun i z =>
      ⟨by rw [hz 3 _ _ (face_out i z).1, zero_add], by rw [hz 3 _ _ (face_out i z).2, zero_add]⟩
  · refine ⟨fun _ _ _ => 0, tmC, fun _ => 0, fun _ => 1, fun _ => zero_le_one,
      fun μ ν => ⟨contDiff_const, tmC_contDiff μ ν⟩, lhs35_C, ?_⟩
    have hE : boxE (fun z => (0 : ℂ) + tmC 3 3 z) (fun _ => 0) (fun _ => 1) = fun s : ℝ => -Complex.I * (s : ℂ) := by
      funext s
      simp only [boxE, zero_add, tmC33, snoc_three]
      rw [setIntegral_box_const _ _ (fun _ => zero_le_one)]
      simp
    have hF : flux36 (fun k z => (0 : ℂ) + tmC 3 k.castSucc z) (fun _ => 0) (fun _ => 1) 0 = 1 := by
      simp only [flux36, Fin.sum_univ_three, zero_add]
      rw [show (Fin.castSucc (0 : Fin 3) : Fin 4) = 0 from rfl, show (Fin.castSucc (1 : Fin 3) : Fin 4) = 1 from rfl,
        show (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 from rfl, tmC30, tmC_other (by decide) (by decide),
        tmC_other (by decide) (by decide)]
      simp only [integral_zero, sub_zero, add_zero]
      have h0 : ∀ (x : ℝ) (z : Fin 2 → ℝ), (Fin.snoc ((0 : Fin 3).insertNth x z) 0 : Pt) 0 = x := fun x z => by
        rw [show (0 : Fin 4) = (0 : Fin 3).castSucc from rfl, snoc_cs, Fin.insertNth_apply_same]
      simp only [h0, Complex.ofReal_one, Complex.ofReal_zero, integral_zero, sub_zero]
      rw [setIntegral_box_const _ _ (fun _ => by simp)]
      simp
    rw [hE, hF]
    have hd : deriv (fun s : ℝ => -Complex.I * (s : ℂ)) 0 = -Complex.I := by
      have := ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).const_mul (-Complex.I))
      simpa using this.deriv
    simp only [dx4, hd]
    intro h
    have : (1 : ℂ) = -1 := by linear_combination h + Complex.I_mul_I
    norm_num at this

/-! ## The integrated form: over [s₀, s₁] -/

theorem continuous_snoc2 : Continuous (fun q : (Fin 3 → ℝ) × ℝ => (Fin.snoc q.1 q.2 : Pt)) := by
  refine continuous_pi fun j => ?_
  induction j using Fin.lastCases with
  | last => simp only [Fin.snoc_last]; exact continuous_snd
  | cast i => simp only [Fin.snoc_castSucc]; exact (continuous_apply i).comp continuous_fst

theorem continuous_snoc_y (s : ℝ) : Continuous (fun y : Fin 3 → ℝ => (Fin.snoc y s : Pt)) :=
  continuous_snoc2.comp (continuous_id.prodMk continuous_const)

theorem continuous_face (i : Fin 3) (x : ℝ) :
    Continuous (fun q : ℝ × (Fin 2 → ℝ) => (Fin.snoc (i.insertNth x q.2) q.1 : Pt)) :=
  continuous_snoc2.comp ((Continuous.finInsertNth i continuous_const continuous_snd).prodMk continuous_fst)

theorem continuous_flux36 {F : Fin 3 → Pt → ℂ} (hF : ∀ k, Continuous (F k)) (a b : Fin 3 → ℝ) :
    Continuous (flux36 F a b) := by
  unfold flux36
  refine continuous_finsetSum _ fun i _ => Continuous.sub ?_ ?_
  · exact continuous_parametric_integral_of_continuous
      (f := fun s z => F i (Fin.snoc (i.insertNth (b i) z) s : Pt)) ((hF i).comp (continuous_face i (b i)))
      isCompact_Icc
  · exact continuous_parametric_integral_of_continuous
      (f := fun s z => F i (Fin.snoc (i.insertNth (a i) z) s : Pt)) ((hF i).comp (continuous_face i (a i)))
      isCompact_Icc

theorem boxE_add {F G : Pt → ℂ} (hF : Continuous F) (hG : Continuous G) (a b : Fin 3 → ℝ) (s : ℝ) :
    boxE (fun z => F z + G z) a b s = boxE F a b s + boxE G a b s :=
  integral_add ((hF.comp (continuous_snoc_y s)).integrableOn_Icc) ((hG.comp (continuous_snoc_y s)).integrableOn_Icc)

/-- The box integral of F⁴ at s₁ minus that at s₀ is ∫ −i (outward flux of F^k) dt, for F^ν C¹ with (35) at σ = 4 in
the box at every time of [s₀, s₁]. -/
theorem boxFTC (t : Fin 4 → Pt → ℂ) (a b : Fin 3 → ℝ) (s₀ s₁ : ℝ) (hab : a ≤ b) (hs : s₀ ≤ s₁)
    (hC : ∀ α, ContDiff ℝ 1 (t α))
    (hdiv : ∀ y ∈ Set.Icc a b, ∀ s ∈ Set.Icc s₀ s₁, ∑ α, pdx (t α) α (Fin.snoc y s : Pt) = 0) :
    boxE (t 3) a b s₁ - boxE (t 3) a b s₀
      = ∫ s in s₀..s₁, -Complex.I * flux36 (fun k => t k.castSucc) a b s := by
  refine (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s hs' => ?_) ?_).symm
  · rw [Set.uIcc_of_le hs] at hs'
    exact box36 t Set.univ a b s 1 hab one_pos isOpen_univ (fun α => (hC α).contDiffOn)
      (fun _ _ _ _ => Set.mem_univ _) (fun y hy => hdiv y hy s hs')
  · exact (continuous_const.mul (continuous_flux36 (fun k => (hC _).continuous) a b)).intervalIntegrable _ _

theorem eqLoss167_i : ∀ (Tm tm : Fin 4 → Fin 4 → Pt → ℂ) (a b : Fin 3 → ℝ) (s₀ s₁ : ℝ), a ≤ b → s₀ ≤ s₁ →
    (∀ ν, ContDiff ℝ 1 (Tm 3 ν) ∧ ContDiff ℝ 1 (tm 3 ν)) →
    (∀ y ∈ Set.Icc a b, ∀ s ∈ Set.Icc s₀ s₁, lhs35 Tm tm 3 (Fin.snoc y s : Pt) = 0) →
    (∀ μ ν (y : Fin 3 → ℝ) (s : ℝ), s ∈ Set.Icc s₀ s₁ → y ∉ Set.univ.pi (fun i => Set.Ioo (a i) (b i)) →
      Tm μ ν (Fin.snoc y s : Pt) = 0) →
      Complex.I * ∫ s in s₀..s₁, flux36 (fun k => tm 3 k.castSucc) a b s
          = (boxE (Tm 3 3) a b s₀ - boxE (Tm 3 3) a b s₁) + (boxE (tm 3 3) a b s₀ - boxE (tm 3 3) a b s₁) := by
  intro Tm tm a b s₀ s₁ hab hs hC hdiv hz
  have h := boxFTC (fun ν z => Tm 3 ν z + tm 3 ν z) a b s₀ s₁ hab hs (fun ν => (hC ν).1.add (hC ν).2) hdiv
  have hfl : ∫ s in s₀..s₁, -Complex.I * flux36 (fun k z => Tm 3 k.castSucc z + tm 3 k.castSucc z) a b s
      = -Complex.I * ∫ s in s₀..s₁, flux36 (fun k => tm 3 k.castSucc) a b s := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs' => ?_
    rw [Set.uIcc_of_le hs] at hs'
    rw [flux36_congr fun i z =>
      ⟨by rw [hz 3 _ _ s hs' (face_out i z).1, zero_add], by rw [hz 3 _ _ s hs' (face_out i z).2, zero_add]⟩]
  rw [hfl, boxE_add (hC 3).1.continuous (hC 3).2.continuous, boxE_add (hC 3).1.continuous (hC 3).2.continuous] at h
  linear_combination h

theorem eqLoss167_main : ∀ (Tm tm : Fin 4 → Fin 4 → Pt → ℂ) (a b : Fin 3 → ℝ) (s₀ s₁ : ℝ), a ≤ b → s₀ ≤ s₁ →
    (∀ ν, ContDiff ℝ 1 (Tm 3 ν) ∧ ContDiff ℝ 1 (tm 3 ν)) →
    (∀ y ∈ Set.Icc a b, ∀ s ∈ Set.Icc s₀ s₁, lhs35 Tm tm 3 (Fin.snoc y s : Pt) = 0) →
    (∀ μ ν (y : Fin 3 → ℝ) (s : ℝ), s ∈ Set.Icc s₀ s₁ → y ∉ Set.univ.pi (fun i => Set.Ioo (a i) (b i)) →
      Tm μ ν (Fin.snoc y s : Pt) = 0) →
      Complex.I * ∫ s in s₀..s₁, flux36 (fun k => tm 3 k.castSucc) a b s
          = (boxE (Tm 3 3) a b s₀ - boxE (Tm 3 3) a b s₁) + (boxE (tm 3 3) a b s₀ - boxE (tm 3 3) a b s₁)
      ∧ ∀ η : ℝ, ‖boxE (tm 3 3) a b s₀‖ ≤ η * ‖boxE (Tm 3 3) a b s₀‖ →
          ‖boxE (tm 3 3) a b s₁‖ ≤ η * ‖boxE (Tm 3 3) a b s₁‖ →
          ‖Complex.I * (∫ s in s₀..s₁, flux36 (fun k => tm 3 k.castSucc) a b s)
              - (boxE (Tm 3 3) a b s₀ - boxE (Tm 3 3) a b s₁)‖
            ≤ η * (‖boxE (Tm 3 3) a b s₀‖ + ‖boxE (Tm 3 3) a b s₁‖) := by
  intro Tm tm a b s₀ s₁ hab hs hC hdiv hz
  have h := eqLoss167_i Tm tm a b s₀ s₁ hab hs hC hdiv hz
  refine ⟨h, fun η h0 h1 => ?_⟩
  rw [h, show boxE (Tm 3 3) a b s₀ - boxE (Tm 3 3) a b s₁ + (boxE (tm 3 3) a b s₀ - boxE (tm 3 3) a b s₁)
      - (boxE (Tm 3 3) a b s₀ - boxE (Tm 3 3) a b s₁) = boxE (tm 3 3) a b s₀ - boxE (tm 3 3) a b s₁ by ring]
  calc ‖boxE (tm 3 3) a b s₀ - boxE (tm 3 3) a b s₁‖
      ≤ ‖boxE (tm 3 3) a b s₀‖ + ‖boxE (tm 3 3) a b s₁‖ := norm_sub_le _ _
    _ ≤ η * ‖boxE (Tm 3 3) a b s₀‖ + η * ‖boxE (Tm 3 3) a b s₁‖ := add_le_add h0 h1
    _ = η * (‖boxE (Tm 3 3) a b s₀‖ + ‖boxE (Tm 3 3) a b s₁‖) := by ring

theorem flux36_zero (a b : Fin 3 → ℝ) (s : ℝ) : flux36 (fun _ _ => (0 : ℂ)) a b s = 0 := by
  simp [flux36]

theorem eqNichts167_i : ∀ (Tm tm : Fin 4 → Fin 4 → Pt → ℂ) (a b : Fin 3 → ℝ) (s₀ s₁ : ℝ), a ≤ b → s₀ ≤ s₁ →
    (∀ ν, ContDiff ℝ 1 (Tm 3 ν) ∧ ContDiff ℝ 1 (tm 3 ν)) →
    (∀ y ∈ Set.Icc a b, ∀ s ∈ Set.Icc s₀ s₁, lhs35 Tm tm 3 (Fin.snoc y s : Pt) = 0) →
    (∀ ν (y : Fin 3 → ℝ) (s : ℝ), s ∈ Set.Icc s₀ s₁ → y ∉ Set.univ.pi (fun i => Set.Ioo (a i) (b i)) →
      Tm 3 ν (Fin.snoc y s : Pt) + tm 3 ν (Fin.snoc y s : Pt) = 0) →
    (∀ y ∈ Set.Icc a b, Tm 3 3 (Fin.snoc y s₁ : Pt) + tm 3 3 (Fin.snoc y s₁ : Pt) = 0) →
      boxE (fun z => Tm 3 3 z + tm 3 3 z) a b s₀ = 0 := by
  intro Tm tm a b s₀ s₁ hab hs hC hdiv hz h1
  have h := boxFTC (fun ν z => Tm 3 ν z + tm 3 ν z) a b s₀ s₁ hab hs (fun ν => (hC ν).1.add (hC ν).2) hdiv
  have hfl : ∫ s in s₀..s₁, -Complex.I * flux36 (fun k z => Tm 3 k.castSucc z + tm 3 k.castSucc z) a b s = 0 := by
    rw [← intervalIntegral.integral_zero (a := s₀) (b := s₁) (μ := volume) (E := ℂ)]
    refine intervalIntegral.integral_congr fun s hs' => ?_
    rw [Set.uIcc_of_le hs] at hs'
    rw [flux36_congr (G := fun _ _ => 0) fun i z => ⟨hz _ _ s hs' (face_out i z).1, hz _ _ s hs' (face_out i z).2⟩,
      flux36_zero, mul_zero]
  have hE1 : boxE (fun z => Tm 3 3 z + tm 3 3 z) a b s₁ = 0 := by
    simp only [boxE]
    rw [setIntegral_congr_fun measurableSet_Icc (g := fun _ => (0 : ℂ)) fun y hy => h1 y hy]
    simp
  rw [hfl, hE1] at h
  simpa using h

/-! ## The witnesses: a static product bump, a radiating field, a dissolving system -/

theorem snoc0 (y : Fin 3 → ℝ) (s : ℝ) : (Fin.snoc y s : Pt) 0 = y 0 := snoc_cs y s 0

theorem snoc1 (y : Fin 3 → ℝ) (s : ℝ) : (Fin.snoc y s : Pt) 1 = y 1 := snoc_cs y s 1

theorem snoc2 (y : Fin 3 → ℝ) (s : ℝ) : (Fin.snoc y s : Pt) 2 = y 2 := snoc_cs y s 2

theorem pd_comp_coord {g : ℝ → ℝ} {i : Fin 4} {y : Pt} (hg : DifferentiableAt ℝ g (y i)) (c : Fin 4) :
    pd (fun z => g (z i)) c y = if i = c then deriv g (y i) else 0 := by
  have h : HasFDerivAt (fun z : Pt => g (z i))
      (deriv g (y i) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) y :=
    hg.hasDerivAt.comp_hasFDerivAt y (hasFDerivAt_apply i y)
  rw [Einstein1915.Nov4.pd, h.fderiv]
  simp [Pi.single_apply]

/-- The bump on the line: 1 on [−1, 1], 0 outside (−2, 2). -/
noncomputable def bL : ContDiffBump (0 : ℝ) := ⟨1, 2, one_pos, one_lt_two⟩

/-- The bump in time: 1 on [−½, ½], 0 outside (−1, 1). -/
noncomputable def bT : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- ρ = bL(x₁) bL(x₂) bL(x₃). -/
noncomputable def rhoB (z : Pt) : ℝ := bL (z 0) * bL (z 1) * bL (z 2)

theorem bL_contDiff (i : Fin 4) : ContDiff ℝ 1 fun z : Pt => bL (z i) :=
  bL.contDiff.comp (contDiff_apply ℝ (fun _ => ℝ) i)

theorem rhoB_contDiff : ContDiff ℝ 1 rhoB := ((bL_contDiff 0).mul (bL_contDiff 1)).mul (bL_contDiff 2)

theorem rhoB_snoc (y : Fin 3 → ℝ) (s : ℝ) : rhoB (Fin.snoc y s : Pt) = bL (y 0) * bL (y 1) * bL (y 2) := by
  rw [rhoB, snoc0, snoc1, snoc2]

theorem bL_far {x : ℝ} (hx : x ∉ Set.Ioo (-3 : ℝ) 3) : bL x = 0 := by
  refine bL.zero_of_le_dist ?_
  rw [Real.dist_eq, sub_zero]
  show (2 : ℝ) ≤ |x|
  simp only [Set.mem_Ioo, not_and_or, not_lt] at hx
  rcases hx with h | h
  · rw [abs_of_neg (by linarith)]; linarith
  · rw [abs_of_pos (by linarith)]; linarith

theorem rhoB_far {y : Fin 3 → ℝ} (s : ℝ) (hy : y ∉ Set.univ.pi fun _ => Set.Ioo (-3 : ℝ) 3) :
    rhoB (Fin.snoc y s : Pt) = 0 := by
  simp only [Set.mem_univ_pi, not_forall] at hy
  obtain ⟨i, hi⟩ := hy
  have hb := bL_far hi
  rw [rhoB_snoc]
  fin_cases i <;> simp at hb <;> simp [hb]

theorem pdc_rhoB3 (y : Pt) : pdc (fun z => (rhoB z : ℂ)) 3 y = 0 := by
  rw [pdc_ofReal (rhoB_contDiff.differentiable one_ne_zero y)]
  have h := pd3_eq_zero_of_inv (f := rhoB) (fun z t => by simp [rhoB]) y
  simp [h]

theorem bL_one {x : ℝ} (hx : |x| ≤ 1) : bL x = 1 :=
  bL.one_of_mem_closedBall (by rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact hx)

/-- ∫ bL over [−3, 3]. -/
noncomputable def intB : ℝ := ∫ x in Set.Icc (-3 : ℝ) 3, bL x

theorem intB_pos : 0 < intB := by
  rw [intB, setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => bL_far fun h => hx (Set.Ioo_subset_Icc_self h)]
  exact bL.integral_pos

theorem boxE_rhoB (s : ℝ) :
    boxE (fun z => (rhoB z : ℂ)) (fun _ => -3) (fun _ => 3) s = ((intB ^ 3 : ℝ) : ℂ) := by
  have h : ∀ y : Fin 3 → ℝ, ((rhoB (Fin.snoc y s : Pt) : ℝ) : ℂ) = ∏ i : Fin 3, ((bL (y i) : ℝ) : ℂ) := by
    intro y; rw [rhoB_snoc, Fin.prod_univ_three]; push_cast; ring
  simp only [boxE, h]
  have hP := integral_fintype_prod_eq_prod (𝕜 := ℂ) (f := fun (_ : Fin 3) (x : ℝ) => ((bL x : ℝ) : ℂ))
    (μ := fun _ => volume.restrict (Set.Icc (-3 : ℝ) 3))
  rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi, hP]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [integral_complex_ofReal, intB]
  push_cast; ring

theorem pdc_ofReal_t {g : ℝ → ℝ} (hg : Differentiable ℝ g) (c : Fin 4) (y : Pt) :
    pdc (fun z : Pt => ((g (z 3) : ℝ) : ℂ)) c y = if c = 3 then ((deriv g (y 3) : ℝ) : ℂ) else 0 := by
  rw [pdc_ofReal (f := fun z : Pt => g (z 3)) ((hg (y 3)).comp y (differentiableAt_apply 3 y)),
    pd_comp_coord (hg (y 3)) c]
  by_cases h : c = 3
  · subst h; simp
  · simp [h, Ne.symm h]

/-- The matter of the witnesses: 𝔗₄⁴ = ρ, all other components 0. -/
noncomputable def TmW : Fin 4 → Fin 4 → Pt → ℂ := fun μ ν z => if μ = 3 ∧ ν = 3 then (rhoB z : ℂ) else 0

/-- The radiating field: 𝔱₄⁴ = ε sin ωt, 𝔱₄¹ = iεω cos(ωt) x₁, all other components 0. -/
noncomputable def tmW (ε w : ℝ) : Fin 4 → Fin 4 → Pt → ℂ := fun μ ν z =>
  if μ = 3 ∧ ν = 0 then Complex.I * ((ε * w * Real.cos (w * z 3) * z 0 : ℝ) : ℂ)
  else if μ = 3 ∧ ν = 3 then ((ε * Real.sin (w * z 3) : ℝ) : ℂ) else 0

theorem TmW33 : TmW 3 3 = fun z => (rhoB z : ℂ) := by funext z; simp [TmW]

theorem TmW_other {μ ν : Fin 4} (h : ¬(μ = 3 ∧ ν = 3)) : TmW μ ν = fun _ => 0 := by
  funext z; simp only [TmW, h, ite_false]

theorem tmW30 (ε w : ℝ) : tmW ε w 3 0 = fun z => Complex.I * ((ε * w * Real.cos (w * z 3) * z 0 : ℝ) : ℂ) := by
  funext z; simp [tmW]

theorem tmW33 (ε w : ℝ) : tmW ε w 3 3 = fun z => ((ε * Real.sin (w * z 3) : ℝ) : ℂ) := by
  funext z; simp [tmW]

theorem tmW_other (ε w : ℝ) {μ ν : Fin 4} (h1 : ¬(μ = 3 ∧ ν = 0)) (h2 : ¬(μ = 3 ∧ ν = 3)) :
    tmW ε w μ ν = fun _ => 0 := by
  funext z; simp only [tmW, h1, h2, ite_false]

theorem TmW_contDiff (μ ν : Fin 4) : ContDiff ℝ 1 (TmW μ ν) := by
  by_cases h : μ = 3 ∧ ν = 3
  · obtain ⟨rfl, rfl⟩ := h; rw [TmW33]; exact Complex.ofRealCLM.contDiff.comp rhoB_contDiff
  · rw [TmW_other h]; exact contDiff_const

theorem tmW_contDiff (ε w : ℝ) (μ ν : Fin 4) : ContDiff ℝ 1 (tmW ε w μ ν) := by
  by_cases h1 : μ = 3 ∧ ν = 0
  · obtain ⟨rfl, rfl⟩ := h1; rw [tmW30]
    refine contDiff_const.mul (Complex.ofRealCLM.contDiff.comp ?_)
    exact (contDiff_const.mul ((Real.contDiff_cos.comp (contDiff_const.mul (contDiff_apply ℝ (fun _ => ℝ) 3))))).mul
      (contDiff_apply ℝ (fun _ => ℝ) 0)
  · by_cases h2 : μ = 3 ∧ ν = 3
    · obtain ⟨rfl, rfl⟩ := h2; rw [tmW33]
      exact Complex.ofRealCLM.contDiff.comp
        (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul (contDiff_apply ℝ (fun _ => ℝ) 3))))
    · rw [tmW_other ε w h1 h2]; exact contDiff_const

theorem hasDerivAt_sinw (ε w u : ℝ) :
    HasDerivAt (fun u => ε * Real.sin (w * u)) (ε * (Real.cos (w * u) * w)) u := by
  have := ((hasDerivAt_id u).const_mul w).sin.const_mul ε
  simpa using this

theorem lhs35_W (ε w : ℝ) (σ : Fin 4) (y : Pt) : lhs35 TmW (tmW ε w) σ y = 0 := by
  by_cases hσ : σ = 3
  · subst hσ
    rw [lhs35, sum_pdx_four, Fin.sum_univ_three]
    rw [show (Fin.castSucc (0 : Fin 3) : Fin 4) = 0 from rfl, show (Fin.castSucc (1 : Fin 3) : Fin 4) = 1 from rfl,
      show (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 from rfl, TmW33, tmW30, tmW33, TmW_other (by decide),
      TmW_other (by decide), TmW_other (by decide), tmW_other ε w (by decide) (by decide),
      tmW_other ε w (by decide) (by decide)]
    simp only [zero_add, add_zero, pdc_const]
    have h0 : pdc (fun z : Pt => Complex.I * ((ε * w * Real.cos (w * z 3) * z 0 : ℝ) : ℂ)) 0 y
        = Complex.I * ((ε * w * Real.cos (w * y 3) : ℝ) : ℂ) := by
      have hd : DifferentiableAt ℝ (fun z : Pt => ε * w * Real.cos (w * z 3) * z 0) y := by fun_prop
      rw [pdc_mul (F := fun _ => Complex.I) (G := fun z : Pt => ((ε * w * Real.cos (w * z 3) * z 0 : ℝ) : ℂ))
          (differentiableAt_const _) (Complex.ofRealCLM.differentiableAt.comp y hd), pdc_const,
        pdc_ofReal hd, Einstein1915.Nov4.pd_mul (by fun_prop) (differentiableAt_apply 0 y), Einstein1915.Nov18.pd_coord,
        pd_comp_coord (g := fun u => ε * w * Real.cos (w * u)) (by fun_prop) 0]
      simp
    have h3 : pdc (fun z => (rhoB z : ℂ) + ((ε * Real.sin (w * z 3) : ℝ) : ℂ)) 3 y
        = ((ε * (Real.cos (w * y 3) * w) : ℝ) : ℂ) := by
      have hs : DifferentiableAt ℝ (fun z : Pt => ε * Real.sin (w * z 3)) y := by fun_prop
      rw [pdc_add (F := fun z => (rhoB z : ℂ)) (G := fun z : Pt => ((ε * Real.sin (w * z 3) : ℝ) : ℂ))
          (Complex.ofRealCLM.differentiableAt.comp y (rhoB_contDiff.differentiable one_ne_zero y))
          (Complex.ofRealCLM.differentiableAt.comp y hs), pdc_rhoB3,
        pdc_ofReal_t (g := fun u => ε * Real.sin (w * u)) (fun u => (hasDerivAt_sinw ε w u).differentiableAt) 3 y,
        (hasDerivAt_sinw ε w (y 3)).deriv]
      simp
    rw [h0, h3]
    push_cast
    ring
  · have h1 : ∀ ν, TmW σ ν = fun _ => 0 := fun ν => TmW_other fun h => hσ h.1
    have h2 : ∀ ν, tmW ε w σ ν = fun _ => 0 := fun ν => tmW_other ε w (fun h => hσ h.1) (fun h => hσ h.1)
    simp only [lhs35, h1, h2, add_zero, pdx_const, Finset.sum_const_zero]

theorem TmW_far (μ ν : Fin 4) {y : Fin 3 → ℝ} (s : ℝ) (hy : y ∉ Set.univ.pi fun _ => Set.Ioo (-3 : ℝ) 3) :
    TmW μ ν (Fin.snoc y s : Pt) = 0 := by
  by_cases h : μ = 3 ∧ ν = 3
  · obtain ⟨rfl, rfl⟩ := h; rw [TmW33]; simp [rhoB_far s hy]
  · rw [TmW_other h]

theorem boxE_tmW33 (ε w s : ℝ) :
    boxE (tmW ε w 3 3) (fun _ => -3) (fun _ => 3) s = ((216 * (ε * Real.sin (w * s)) : ℝ) : ℂ) := by
  rw [tmW33]
  simp only [boxE, snoc_three]
  rw [setIntegral_box_const _ _ (fun _ => by norm_num)]
  simp only [Fin.prod_univ_three]
  push_cast; ring

theorem flux_tmW (ε w : ℝ) :
    flux36 (fun k => tmW ε w 3 k.castSucc) (fun _ => -3) (fun _ => 3) 0 = 216 * Complex.I * ((ε * w : ℝ) : ℂ) := by
  simp only [flux36, Fin.sum_univ_three]
  rw [show (Fin.castSucc (0 : Fin 3) : Fin 4) = 0 from rfl, show (Fin.castSucc (1 : Fin 3) : Fin 4) = 1 from rfl,
    show (Fin.castSucc (2 : Fin 3) : Fin 4) = 2 from rfl, tmW30, tmW_other ε w (by decide) (by decide),
    tmW_other ε w (by decide) (by decide)]
  simp only [integral_zero, sub_zero, add_zero]
  have h0 : ∀ (x : ℝ) (z : Fin 2 → ℝ), (Fin.snoc ((0 : Fin 3).insertNth x z) 0 : Pt) 0 = x := fun x z => by
    rw [snoc0, Fin.insertNth_apply_same]
  simp only [h0, snoc_three, mul_zero, Real.cos_zero, mul_one]
  rw [setIntegral_box_const _ _ (fun _ => by norm_num), setIntegral_box_const _ _ (fun _ => by norm_num)]
  simp only [Fin.prod_univ_two, Function.comp_apply]
  push_cast; ring

theorem eqLoss167_iii : ∀ η : ℝ, 0 < η → ∀ L : ℝ, ∃ Tm tm : Fin 4 → Fin 4 → Pt → ℂ,
      (∀ μ ν, ContDiff ℝ 1 (Tm μ ν) ∧ ContDiff ℝ 1 (tm μ ν)) ∧ (∀ σ y, lhs35 Tm tm σ y = 0)
      ∧ (∀ μ ν (y : Fin 3 → ℝ) (s : ℝ), y ∉ Set.univ.pi (fun _ => Set.Ioo (-3) 3) → Tm μ ν (Fin.snoc y s : Pt) = 0)
      ∧ (∀ s, boxE (Tm 3 3) (fun _ => -3) (fun _ => 3) s ≠ 0
          ∧ ‖boxE (tm 3 3) (fun _ => -3) (fun _ => 3) s‖ ≤ η * ‖boxE (Tm 3 3) (fun _ => -3) (fun _ => 3) s‖)
      ∧ L ≤ ‖flux36 (fun k => tm 3 k.castSucc) (fun _ => -3) (fun _ => 3) 0
          - -dx4 (boxE (Tm 3 3) (fun _ => -3) (fun _ => 3)) 0‖ := by
  intro η hη L
  have hM : 0 < intB ^ 3 := pow_pos intB_pos 3
  set M := intB ^ 3 with hMdef
  set ε := η * M / 216 with hε
  set w := |L| / (η * M) + 1 with hw
  have hεpos : 0 < ε := by positivity
  have hwpos : 0 < w := by positivity
  have hEm : boxE (TmW 3 3) (fun _ => -3) (fun _ => 3) = fun _ => ((M : ℝ) : ℂ) := by
    funext s; rw [TmW33, boxE_rhoB]
  refine ⟨TmW, tmW ε w, fun μ ν => ⟨TmW_contDiff μ ν, tmW_contDiff ε w μ ν⟩, lhs35_W ε w,
    fun μ ν y s hy => TmW_far μ ν s hy, fun s => ⟨?_, ?_⟩, ?_⟩
  · rw [hEm]; show ((M : ℝ) : ℂ) ≠ 0; exact_mod_cast hM.ne'
  · rw [hEm, boxE_tmW33, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos hM]
    calc |216 * (ε * Real.sin (w * s))| = 216 * ε * |Real.sin (w * s)| := by
          rw [abs_mul, abs_mul, abs_of_pos hεpos]; norm_num; ring
      _ ≤ 216 * ε * 1 := by gcongr; exact Real.abs_sin_le_one _
      _ = η * M := by rw [hε]; ring
  · rw [hEm, flux_tmW]
    have hd : deriv (fun _ : ℝ => ((M : ℝ) : ℂ)) 0 = 0 := deriv_const _ _
    simp only [dx4, hd, mul_zero, neg_zero, sub_zero]
    rw [norm_mul, norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have h216 : ‖(216 : ℂ)‖ = 216 := by norm_num
    rw [h216]
    have : 216 * 1 * (ε * w) = |L| + η * M := by
      rw [hε, hw]; field_simp
    rw [this]
    linarith [le_abs_self L, mul_pos hη hM]

theorem eqNichts167_ii : ∃ T A : Fin 4 → Fin 4 → Pt → ℂ, (∀ i m, ContDiff ℝ 1 (T i m) ∧ ContDiff ℝ 1 (A i m))
      ∧ (∀ i m y, T i m y + A i m y = 0) ∧ (∃ y : Pt, y 3 = 0 ∧ T 3 3 y ≠ 0)
      ∧ (∀ i m (y : Pt), 1 ≤ y 3 → T i m y = 0 ∧ A i m y = 0)
      ∧ ∀ t : ℝ, vint (fun y => T 3 3 y + A 3 3 y) t = 0 := by
  set T : Fin 4 → Fin 4 → Pt → ℂ := fun i m z => if i = 3 ∧ m = 3 then -((rhoB z * bT (z 3) : ℝ) : ℂ) else 0
  have hC : ∀ i m, ContDiff ℝ 1 (T i m) := fun i m => by
    by_cases h : i = 3 ∧ m = 3
    · have e : T i m = fun z => -((rhoB z * bT (z 3) : ℝ) : ℂ) := by funext z; simp only [T, h, and_self, ite_true]
      rw [e]
      exact (Complex.ofRealCLM.contDiff.comp
        (rhoB_contDiff.mul (bT.contDiff.comp (contDiff_apply ℝ (fun _ => ℝ) 3)))).neg
    · have e : T i m = fun _ => 0 := by funext z; simp only [T, h, ite_false]
      rw [e]; exact contDiff_const
  refine ⟨T, fun i m z => -T i m z, fun i m => ⟨hC i m, (hC i m).neg⟩, fun i m y => add_neg_cancel _,
    ⟨0, rfl, ?_⟩, fun i m y hy => ?_, fun t => ?_⟩
  · have h0 : bL 0 = 1 := bL_one (by simp)
    have h1 : bT 0 = 1 := bT.one_of_mem_closedBall (by simp; norm_num [bT])
    simp [T, rhoB, h0, h1]
  · have hz : bT (y 3) = 0 := bT.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; exact hy)
    have : T i m y = 0 := by simp [T, hz]
    exact ⟨this, show -T i m y = 0 by rw [this, neg_zero]⟩
  · simp [vint]

theorem eqNichts167_iii : ∃ Tm tm : Fin 4 → Fin 4 → Pt → ℂ,
      (∀ μ ν, ContDiff ℝ 1 (Tm μ ν) ∧ ContDiff ℝ 1 (tm μ ν)) ∧ (∀ σ y, lhs35 Tm tm σ y = 0)
      ∧ (∀ μ ν (y : Fin 3 → ℝ) (s : ℝ), y ∉ Set.univ.pi (fun _ => Set.Ioo (-3) 3) → Tm μ ν (Fin.snoc y s : Pt) = 0)
      ∧ ∀ s, boxE (fun z => Tm 3 3 z + tm 3 3 z) (fun _ => -3) (fun _ => 3) s ≠ 0 := by
  refine ⟨TmW, tmW 0 0, fun μ ν => ⟨TmW_contDiff μ ν, tmW_contDiff 0 0 μ ν⟩, lhs35_W 0 0,
    fun μ ν y s hy => TmW_far μ ν s hy, fun s => ?_⟩
  rw [TmW33, tmW33]
  simp only [zero_mul, Complex.ofReal_zero, add_zero]
  rw [boxE_rhoB]
  exact_mod_cast (pow_pos intB_pos 3).ne'

/-! ## The t of (9) is no tensor -/

theorem pd_xiNT (a b : Fin 4) (z : Pt) :
    pd (fun w => xiNT w a) b z = if a = 0 ∧ b = 0 then z 1 else if a = 0 ∧ b = 1 then z 0 else 0 := by
  by_cases ha : a = 0
  · subst ha
    have e : (fun w => xiNT w 0) = fun w : Pt => w 0 * w 1 := by funext w; simp [xiNT]
    rw [e, Einstein1915.Nov4.pd_mul (differentiableAt_apply 0 z) (differentiableAt_apply 1 z),
      Einstein1915.Nov18.pd_coord, Einstein1915.Nov18.pd_coord]
    fin_cases b <;> simp
  · have e : (fun w => xiNT w a) = fun _ : Pt => (0 : ℝ) := by
      funext w; fin_cases a <;> simp_all [xiNT]
    rw [e, Einstein1915.Nov4.pd_const]
    simp [ha]

/-- γ′ of the first-order part for ξ = `xiNT`, per unit ε: γ′₁₁ = −x₂, γ′₂₂ = γ′₃₃ = γ′₄₄ = x₂,
γ′₁₂ = γ′₂₁ = −x₁. -/
noncomputable def gpNT : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun z => Matrix.of fun a b =>
  if a = 0 ∧ b = 0 then -z 1 else if a = b then z 1 else if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then -z 0 else 0

theorem prime3_gshift_xiNT : prime3 (gshift (fun _ => 0) xiNT) = gpNT := by
  funext z; ext a b
  simp only [prime3, gshift, of_apply, pd_xiNT, gpNT, Fin.sum_univ_four, delta, Matrix.zero_apply]
  fin_cases a <;> fin_cases b <;> simp <;> ring

theorem pd_gpNT (a b c : Fin 4) (y : Pt) : pd (fun z => gpNT z a b) c y =
    if a = 0 ∧ b = 0 then (if c = 1 then -1 else 0) else if a = b then (if c = 1 then 1 else 0)
    else if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then (if c = 0 then -1 else 0) else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [gpNT, Einstein1915.Nov4.pd_neg, Einstein1915.Nov18.pd_coord, Einstein1915.Nov4.pd_const, eq_comm] <;>
    split_ifs <;> norm_num

theorem trp_gpNT : trp gpNT = fun z => 2 * z 1 := by
  funext z; simp [trp, gpNT, Fin.sum_univ_four]; ring

theorem pd_trp_gpNT (c : Fin 4) (y : Pt) : pd (trp gpNT) c y = if c = 1 then 2 else 0 := by
  rw [trp_gpNT, Einstein1916.Grundlage.pd_cmul, Einstein1915.Nov18.pd_coord]
  by_cases h : c = 1 <;> simp [h, eq_comm]

theorem t9_gpNT (κ : ℝ) (y : Pt) (μ σ : Fin 4) :
    t9 gpNT κ μ σ y = if (μ = 2 ∧ σ = 2) ∨ (μ = 3 ∧ σ = 3) then -1 / (2 * κ) else 0 := by
  simp only [t9, pd_gpNT, pd_trp_gpNT, Fin.sum_univ_four, delta]
  fin_cases μ <;> fin_cases σ <;> norm_num <;> ring

theorem prime3_smul (G : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ) :
    prime3 (fun z => ε • G z) = fun z => ε • prime3 G z := by
  funext z; ext a b
  simp only [prime3, of_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
  ring

theorem t9_smul (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ε κ : ℝ) (y : Pt) (μ σ : Fin 4) :
    t9 (fun z => ε • γ' z) κ μ σ y = ε ^ 2 * t9 γ' κ μ σ y := by
  have h1 : ∀ a b c, pd (fun z => (ε • γ' z) a b) c y = ε * pd (fun z => γ' z a b) c y := fun a b c => by
    simp only [Matrix.smul_apply, smul_eq_mul]; exact Einstein1916.Grundlage.pd_cmul ε _ c y
  have h2 : ∀ c, pd (trp (fun z => ε • γ' z)) c y = ε * pd (trp γ') c y := fun c => by
    have : trp (fun z => ε • γ' z) = fun z => ε * trp γ' z := by
      funext z; simp [trp, Finset.mul_sum]
    rw [this, Einstein1916.Grundlage.pd_cmul]
  have e1 : ∀ p q : ℝ, ε * p * (ε * q) = ε ^ 2 * (p * q) := fun p q => by ring
  have e2 : ∀ p : ℝ, (ε * p) ^ 2 = ε ^ 2 * p ^ 2 := fun p => by ring
  simp only [t9, h1, h2, e1, e2, ← Finset.mul_sum]
  ring

theorem prime3_zero : prime3 (fun _ : Pt => (0 : Matrix (Fin 4) (Fin 4) ℝ)) = fun _ => 0 := by
  funext z; ext a b; simp [prime3]

theorem t9_zero (κ : ℝ) (y : Pt) (μ σ : Fin 4) : t9 (prime3 (fun _ => 0)) κ μ σ y = 0 := by
  have e : trp (fun _ : Pt => (0 : Matrix (Fin 4) (Fin 4) ℝ)) = fun _ => 0 := by funext z; simp [trp]
  rw [prime3_zero]
  simp [t9, e, Einstein1915.Nov4.pd_const]

theorem eqTensor167 : EqTensor167 := by
  have hξ : ∀ (y : Pt) (a : Fin 4), DifferentiableAt ℝ (fun z => xiNT z a) y := fun y a => by
    fin_cases a <;> simp [xiNT]
    fun_prop
  refine ⟨fun y => (eq5.1 (fun _ => 0) xiNT y (fun _ _ => continuousAt_const) (hξ y)), fun y => ⟨fun μ => ?_,
    fun μ ν => ?_⟩, fun κ y μ σ => by rw [prime3_gshift_xiNT, t9_gpNT], t9_zero, t9_smul, ?_⟩
  · rw [prime3_gshift_xiNT]
    simp only [div5, pd_gpNT, Fin.sum_univ_four]
    fin_cases μ <;> simp
  · rw [prime3_gshift_xiNT]
    simp only [box6]
    refine Finset.sum_eq_zero fun α _ => ?_
    have e : pd (fun z => gpNT z μ ν) α = fun _ => pd (fun z => gpNT z μ ν) α 0 := by
      funext x; rw [pd_gpNT, pd_gpNT]
    show pd (pd (fun z => gpNT z μ ν) α) α y = 0
    rw [e, Einstein1915.Nov4.pd_const]
  · intro Λ y y' ε κ hε hκ h
    have h0 : (fun μ σ => t9 (prime3 (fun _ => 0)) κ μ σ y') = 0 := by
      funext μ σ; exact t9_zero κ y' μ σ
    rw [h0, map_zero] at h
    have hp : prime3 (fun z => ε • gshift (fun _ => 0) xiNT z) = fun z => ε • gpNT z := by
      rw [prime3_smul, prime3_gshift_xiNT]
    have h22 := congrFun (congrFun h 2) 2
    rw [hp, t9_smul, t9_gpNT] at h22
    simp [hε, hκ] at h22

/-! ## (37) -/

theorem eq37 : Eq37 := by
  refine ⟨fun T A h t => ?_, fun T i m y => add_neg_cancel _⟩
  have e : (fun y => T 3 3 y + A 3 3 y) = fun _ => 0 := funext fun y => h 3 3 y
  rw [e]
  exact ⟨by simp [vint], fun a b => by simp [boxE]⟩

/-! ## The six Props -/

theorem eqLoss167 : EqLoss167 := ⟨eqLoss167_main, eqLoss167_iii⟩

theorem eqNichts167 : EqNichts167 := ⟨eqNichts167_i, eqNichts167_ii, eqNichts167_iii⟩

/-! ## Further lemmas -/

/-! ## `EqLoss167` (i) is met by a radiating field, with a nonzero value -/

/-- The witness of `EqLoss167` (iii) with ε = ω = 1 meets every hypothesis of `EqLoss167` (i) on the box [−3, 3]³ over
every [s₀, s₁], and the integrated right side of (36) is then 216 (sin s₀ − sin s₁). -/
theorem loss_witness (s₀ s₁ : ℝ) (hs : s₀ ≤ s₁) :
    (∀ ν, ContDiff ℝ 1 (TmW 3 ν) ∧ ContDiff ℝ 1 (tmW 1 1 3 ν))
    ∧ (∀ y ∈ Set.Icc (fun _ : Fin 3 => (-3 : ℝ)) (fun _ => 3), ∀ s ∈ Set.Icc s₀ s₁,
        lhs35 TmW (tmW 1 1) 3 (Fin.snoc y s : Pt) = 0)
    ∧ (∀ μ ν (y : Fin 3 → ℝ) (s : ℝ), s ∈ Set.Icc s₀ s₁ → y ∉ Set.univ.pi (fun _ => Set.Ioo (-3 : ℝ) 3) →
        TmW μ ν (Fin.snoc y s : Pt) = 0)
    ∧ Complex.I * ∫ s in s₀..s₁, flux36 (fun k => tmW 1 1 3 k.castSucc) (fun _ => -3) (fun _ => 3) s
        = ((216 * (Real.sin s₀ - Real.sin s₁) : ℝ) : ℂ) := by
  have hC : ∀ ν, ContDiff ℝ 1 (TmW 3 ν) ∧ ContDiff ℝ 1 (tmW 1 1 3 ν) := fun ν =>
    ⟨TmW_contDiff 3 ν, tmW_contDiff 1 1 3 ν⟩
  have hd : ∀ y ∈ Set.Icc (fun _ : Fin 3 => (-3 : ℝ)) (fun _ => 3), ∀ s ∈ Set.Icc s₀ s₁,
      lhs35 TmW (tmW 1 1) 3 (Fin.snoc y s : Pt) = 0 := fun y _ s _ => lhs35_W 1 1 3 _
  have hz : ∀ μ ν (y : Fin 3 → ℝ) (s : ℝ), s ∈ Set.Icc s₀ s₁ → y ∉ Set.univ.pi (fun _ => Set.Ioo (-3 : ℝ) 3) →
      TmW μ ν (Fin.snoc y s : Pt) = 0 := fun μ ν y s _ hy => TmW_far μ ν s hy
  refine ⟨hC, hd, hz, ?_⟩
  rw [(eqLoss167_main TmW (tmW 1 1) _ _ s₀ s₁ (fun _ => by norm_num) hs hC hd hz).1, TmW33, boxE_rhoB, boxE_rhoB,
    boxE_tmW33, boxE_tmW33]
  simp only [one_mul]
  push_cast; ring

/-! ## The system that dissolves under (37) violates (35) -/

/-- The dissolving system of `EqNichts167` (ii): T₄₄ = −ρ(x) ψ(t), every other component 0. -/
noncomputable def Tdis : Fin 4 → Fin 4 → Pt → ℂ := fun i m z =>
  if i = 3 ∧ m = 3 then -((rhoB z * bT (z 3) : ℝ) : ℂ) else 0

theorem Tdis33 : Tdis 3 3 = fun z => -((rhoB z * bT (z 3) : ℝ) : ℂ) := by funext z; simp [Tdis]

theorem Tdis_other {ν : Fin 4} (h : ν ≠ 3) : Tdis 3 ν = fun _ => 0 := by funext z; simp [Tdis, h]

theorem Tdis_contDiff (ν : Fin 4) : ContDiff ℝ 1 (Tdis 3 ν) := by
  by_cases h : ν = 3
  · subst h; rw [Tdis33]
    exact (Complex.ofRealCLM.contDiff.comp
      (rhoB_contDiff.mul (bT.contDiff.comp (contDiff_apply ℝ (fun _ => ℝ) 3)))).neg
  · rw [Tdis_other h]; exact contDiff_const

/-- Read as a system under (35) with 𝔱 = 0, the dissolving system violates (35) at σ = 4 somewhere in the box
[−3, 3]³ between the times 0 and 1: by `EqNichts167` (i) its energy at the time 0 would be 0, and it is −(∫φ)³. -/
theorem dissolving_violates35 :
    ¬ ∀ y ∈ Set.Icc (fun _ : Fin 3 => (-3 : ℝ)) (fun _ => 3), ∀ s ∈ Set.Icc (0 : ℝ) 1,
      lhs35 Tdis (fun _ _ _ => 0) 3 (Fin.snoc y s : Pt) = 0 := by
  intro h
  have hC : ∀ ν, ContDiff ℝ 1 (Tdis 3 ν) ∧ ContDiff ℝ 1 ((fun _ _ _ => (0 : ℂ)) 3 ν : Pt → ℂ) := fun ν =>
    ⟨Tdis_contDiff ν, contDiff_const⟩
  have hout : ∀ ν (y : Fin 3 → ℝ) (s : ℝ), s ∈ Set.Icc (0 : ℝ) 1 →
      y ∉ Set.univ.pi (fun _ => Set.Ioo (-3 : ℝ) 3) →
      Tdis 3 ν (Fin.snoc y s : Pt) + (fun _ _ _ => (0 : ℂ)) 3 ν (Fin.snoc y s : Pt) = 0 := by
    intro ν y s _ hy
    by_cases hν : ν = 3
    · subst hν; rw [Tdis33]; simp [rhoB_far s hy]
    · rw [Tdis_other hν]; simp
  have hend : ∀ y ∈ Set.Icc (fun _ : Fin 3 => (-3 : ℝ)) (fun _ => 3),
      Tdis 3 3 (Fin.snoc y 1 : Pt) + (fun _ _ _ => (0 : ℂ)) 3 3 (Fin.snoc y 1 : Pt) = 0 := by
    intro y _
    have hb : bT 1 = 0 := bT.zero_of_le_dist (by norm_num [bT])
    rw [Tdis33]; simp [snoc_three, hb]
  have h0 := eqNichts167_i Tdis (fun _ _ _ => 0) _ _ 0 1 (fun _ => by norm_num) zero_le_one hC h hout hend
  have hb0 : bT 0 = 1 := bT.one_of_mem_closedBall (by simp; norm_num [bT])
  have hE : boxE (fun z => Tdis 3 3 z + (fun _ _ _ => (0 : ℂ)) 3 3 z) (fun _ => -3) (fun _ => 3) 0
      = -boxE (fun z => (rhoB z : ℂ)) (fun _ => -3) (fun _ => 3) 0 := by
    simp only [boxE]
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Icc fun y _ => ?_
    rw [Tdis33]; simp [snoc_three, hb0]
  rw [hE, boxE_rhoB, neg_eq_zero] at h0
  exact (pow_pos intB_pos 3).ne' (by exact_mod_cast h0)

/-! ## The exact new field: its t of (9) is ε² times that of the first-order part, up to O(ε³) -/

/-- ∂ξᵀ∂ξ for ξ = `xiNT`: the entries (∂ξ₁/∂x_a)(∂ξ₁/∂x_b), with ∂ξ₁/∂x₁ = x₂, ∂ξ₁/∂x₂ = x₁. -/
noncomputable def qNT : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun z => Matrix.of fun a b =>
  (if a = 0 then z 1 else if a = 1 then z 0 else 0) * (if b = 0 then z 1 else if b = 1 then z 0 else 0)

theorem xiNT_diff (y : Pt) (a : Fin 4) : DifferentiableAt ℝ (fun z => xiNT z a) y := by
  fin_cases a <;> simp [xiNT]
  fun_prop

/-- The exact g′ of the new system, flat space and x = x′ + εξ(x′) with ξ = `xiNT`:
g′ = −1 + ε gshift 0 ξ − ε² ∂ξᵀ∂ξ. -/
theorem gpull_xiNT (ε : ℝ) (y : Pt) :
    Einstein1915.Nov11.gpull (gamFam (fun _ => 0) ε) (shiftMap xiNT ε) y
      = -1 + ε • gshift (fun _ => 0) xiNT y - ε ^ 2 • qNT y := by
  have hJ : Einstein1915.Nov11.jac (shiftMap xiNT ε) y = Matrix.of fun μ a =>
      (if μ = a then 1 else 0) + ε * (if μ = 0 ∧ a = 0 then y 1 else if μ = 0 ∧ a = 1 then y 0 else 0) := by
    ext μ a
    have e : (fun z => shiftMap xiNT ε z μ) = fun z => z μ + ε * xiNT z μ := by
      funext z; simp [shiftMap]
    simp only [Einstein1915.Nov11.jac, of_apply, e]
    rw [Einstein1915.Nov4.pd_add (differentiableAt_apply μ y) ((xiNT_diff y μ).const_mul ε),
      Einstein1915.Nov18.pd_coord, Einstein1916.Grundlage.pd_cmul, pd_xiNT]
  have hg : gamFam (fun _ => 0) ε (shiftMap xiNT ε y) = -1 := by simp [gamFam]
  ext a b
  simp only [Einstein1915.Nov11.gpull, hJ, hg, Matrix.mul_apply, Matrix.transpose_apply, of_apply,
    Fin.sum_univ_four, gshift, pd_xiNT, qNT, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    Matrix.neg_apply, Matrix.one_apply, Matrix.zero_apply]
  fin_cases a <;> fin_cases b <;> simp <;> ring

/-- The bilinear form of (9): t of (9) for γ′ is `t9b γ′ γ′ ϰ`. -/
noncomputable def t9b (A B : Pt → Matrix (Fin 4) (Fin 4) ℝ) (κ : ℝ) (μ σ : Fin 4) (y : Pt) : ℝ :=
  ((∑ α, ∑ β, pd (fun z => A z α β) μ y * pd (fun z => B z α β) σ y
      - 1 / 2 * pd (trp A) μ y * pd (trp B) σ y)
    - 1 / 2 * delta μ σ * (∑ α, ∑ β, ∑ l, pd (fun z => A z α β) l y * pd (fun z => B z α β) l y
      - 1 / 2 * ∑ l, pd (trp A) l y * pd (trp B) l y)) / (4 * κ)

theorem t9_eq_t9b (A : Pt → Matrix (Fin 4) (Fin 4) ℝ) (κ : ℝ) (μ σ : Fin 4) (y : Pt) :
    t9 A κ μ σ y = t9b A A κ μ σ y := by
  simp only [t9, t9b, sq]

theorem trp_diff {A : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt} (hA : ∀ α β, DifferentiableAt ℝ (fun z => A z α β) y) :
    DifferentiableAt ℝ (trp A) y := by
  have e : trp A = fun z => ∑ α, A z α α := rfl
  rw [e]
  exact DifferentiableAt.fun_sum fun α _ => hA α α

/-- t of (9) along εA + ε²B, for A and B with entries differentiable at y: ε² t(A) + ε³ (cross terms) + ε⁴ t(B). -/
theorem t9_expand (A B : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt)
    (hA : ∀ α β, DifferentiableAt ℝ (fun z => A z α β) y) (hB : ∀ α β, DifferentiableAt ℝ (fun z => B z α β) y)
    (ε κ : ℝ) (μ σ : Fin 4) :
    t9 (fun z => ε • A z + ε ^ 2 • B z) κ μ σ y
      = ε ^ 2 * t9 A κ μ σ y + ε ^ 3 * (t9b A B κ μ σ y + t9b B A κ μ σ y) + ε ^ 4 * t9 B κ μ σ y := by
  have h1 : ∀ a b c, pd (fun z => (ε • A z + ε ^ 2 • B z) a b) c y
      = ε * pd (fun z => A z a b) c y + ε ^ 2 * pd (fun z => B z a b) c y := fun a b c => by
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Einstein1915.Nov4.pd_add ((hA a b).const_mul ε) ((hB a b).const_mul (ε ^ 2)),
      Einstein1916.Grundlage.pd_cmul, Einstein1916.Grundlage.pd_cmul]
  have h2 : ∀ c, pd (trp (fun z => ε • A z + ε ^ 2 • B z)) c y = ε * pd (trp A) c y + ε ^ 2 * pd (trp B) c y := by
    intro c
    have e : trp (fun z => ε • A z + ε ^ 2 • B z) = fun z => ε * trp A z + ε ^ 2 * trp B z := by
      funext z; simp [trp, Finset.mul_sum, Finset.sum_add_distrib]
    rw [e, Einstein1915.Nov4.pd_add ((trp_diff hA).const_mul ε) ((trp_diff hB).const_mul (ε ^ 2)),
      Einstein1916.Grundlage.pd_cmul, Einstein1916.Grundlage.pd_cmul]
  rw [t9_eq_t9b, t9_eq_t9b A, t9_eq_t9b B]
  simp only [t9b, h1, h2, Fin.sum_univ_four]
  ring

theorem prime3_lin (A B : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ) :
    prime3 (fun z => ε • A z + ε ^ 2 • B z) = fun z => ε • prime3 A z + ε ^ 2 • prime3 B z := by
  funext z; ext a b
  simp only [prime3, of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four]
  ring

theorem prime3_diff {G : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt}
    (hG : ∀ a b, DifferentiableAt ℝ (fun z => G z a b) y) (a b : Fin 4) :
    DifferentiableAt ℝ (fun z => prime3 G z a b) y := by
  simp only [prime3, of_apply]
  have h1 : DifferentiableAt ℝ (fun z => ∑ α, G z α α) y := DifferentiableAt.fun_sum fun α _ => hG α α
  exact (hG a b).fun_sub (h1.const_mul _)

/-- For flat space and x = x′ + εξ(x′) with ξ = `xiNT`, the exact γ of the new system (g′ = −1 + γ) has t of (9)
equal to ε² times t of (9) for the first-order part `gshift 0 ξ`, plus ε³ c₃ + ε⁴ c₄ with c₃, c₄ independent of ε:
the second-order terms of g′ enter t only at the order ε³. -/
theorem t9_exact_xiNT (κ : ℝ) (y : Pt) (μ σ : Fin 4) : ∃ c₃ c₄ : ℝ, ∀ ε : ℝ,
    t9 (prime3 (fun z => Einstein1915.Nov11.gpull (gamFam (fun _ => 0) ε) (shiftMap xiNT ε) z + 1)) κ μ σ y
      = ε ^ 2 * t9 (prime3 (gshift (fun _ => 0) xiNT)) κ μ σ y + ε ^ 3 * c₃ + ε ^ 4 * c₄ := by
  have hq : ∀ a b, DifferentiableAt ℝ (fun z => (-qNT z) a b) y := fun a b => by
    fin_cases a <;> fin_cases b <;> simp [qNT] <;> fun_prop
  have hgs : ∀ a b, DifferentiableAt ℝ (fun z => gshift (fun _ => 0) xiNT z a b) y := fun a b => by
    have e : (fun z => gshift (fun _ => 0) xiNT z a b) = fun z =>
        0 - (if a = 0 ∧ b = 0 then z 1 else if a = 0 ∧ b = 1 then z 0 else 0)
          - (if b = 0 ∧ a = 0 then z 1 else if b = 0 ∧ a = 1 then z 0 else 0) := by
      funext z; simp only [gshift, of_apply, pd_xiNT, Matrix.zero_apply]
    rw [e]
    fin_cases a <;> fin_cases b <;> simp <;> fun_prop
  refine ⟨t9b (prime3 (gshift (fun _ => 0) xiNT)) (prime3 fun z => -qNT z) κ μ σ y
      + t9b (prime3 fun z => -qNT z) (prime3 (gshift (fun _ => 0) xiNT)) κ μ σ y,
    t9 (prime3 fun z => -qNT z) κ μ σ y, fun ε => ?_⟩
  have e : (fun z => Einstein1915.Nov11.gpull (gamFam (fun _ => 0) ε) (shiftMap xiNT ε) z + 1)
      = fun z => ε • gshift (fun _ => 0) xiNT z + ε ^ 2 • (-qNT z) := by
    funext z; rw [gpull_xiNT]; rw [smul_neg]; abel
  rw [e, prime3_lin, t9_expand _ _ y (prime3_diff hgs) (prime3_diff hq)]

/-! ## Further lemmas -/

/-! ## (35) does not exclude the vanishing of a system whose total energy is 0 -/

theorem Tdis_contDiff' (μ ν : Fin 4) : ContDiff ℝ 1 (Tdis μ ν) := by
  by_cases h : μ = 3
  · subst h; exact Tdis_contDiff ν
  · have e : Tdis μ ν = fun _ => 0 := by funext z; simp [Tdis, h]
    rw [e]; exact contDiff_const

/-- An example: with 𝔱 = −𝔗 for the dissolving system of `Tdis`, every total component 𝔗_σ^ν + 𝔱_σ^ν is 0, so (35) holds
for every σ; 𝔗₄⁴ is not 0 at the origin at the time 0, every component is 0 from the time 1 on, and the total energy
over the box is 0 at every time. So "(im Gegensatz zu den Gleichungen (35))" holds for a system whose total energy is
not 0 (`EqNichts167` (i)), not for every system. -/
theorem vanish35_zero_energy : ∃ Tm tm : Fin 4 → Fin 4 → Pt → ℂ,
    (∀ μ ν, ContDiff ℝ 1 (Tm μ ν) ∧ ContDiff ℝ 1 (tm μ ν)) ∧ (∀ σ y, lhs35 Tm tm σ y = 0)
    ∧ (∀ μ ν (y : Fin 3 → ℝ) (s : ℝ), y ∉ Set.univ.pi (fun _ => Set.Ioo (-3) 3) → Tm μ ν (Fin.snoc y s : Pt) = 0)
    ∧ Tm 3 3 0 ≠ 0
    ∧ (∀ μ ν (z : Pt), 1 ≤ z 3 → Tm μ ν z = 0 ∧ tm μ ν z = 0)
    ∧ ∀ s, boxE (fun z => Tm 3 3 z + tm 3 3 z) (fun _ => -3) (fun _ => 3) s = 0 := by
  refine ⟨Tdis, fun μ ν z => -Tdis μ ν z, fun μ ν => ⟨Tdis_contDiff' μ ν, (Tdis_contDiff' μ ν).neg⟩,
    fun σ y => ?_, fun μ ν y s hy => ?_, ?_, fun μ ν z hz => ?_, fun s => ?_⟩
  · have e : ∀ ν, (fun z => Tdis σ ν z + -Tdis σ ν z) = fun _ => (0 : ℂ) := fun ν => by funext z; ring
    simp only [lhs35, e, pdx_const, Finset.sum_const_zero]
  · by_cases h : μ = 3 ∧ ν = 3
    · obtain ⟨rfl, rfl⟩ := h; rw [Tdis33]; simp [rhoB_far s hy]
    · simp [Tdis, h]
  · have hb0 : bT 0 = 1 := bT.one_of_mem_closedBall (by simp; norm_num [bT])
    have hL : bL 0 = 1 := bL_one (by simp)
    rw [Tdis33]; simp [rhoB, hb0, hL]
  · have hb : bT (z 3) = 0 := bT.zero_of_le_dist (by
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by linarith)]; norm_num [bT]; exact hz)
    by_cases h : μ = 3 ∧ ν = 3
    · obtain ⟨rfl, rfl⟩ := h; simp [Tdis, hb]
    · simp [Tdis, h]
  · simp [boxE]

/-! ## The exact t of (9) of the substitution, in closed form -/

/-- The quadratic form p x₁² + q x₂² + r x₁x₂ and its derivative. -/
theorem pd_quad (p q r : ℝ) (c : Fin 4) (y : Pt) :
    pd (fun z : Pt => p * (z 0 * z 0) + q * (z 1 * z 1) + r * (z 0 * z 1)) c y
      = (if c = 0 then 2 * p * y 0 + r * y 1 else 0) + (if c = 1 then 2 * q * y 1 + r * y 0 else 0) := by
  have d0 := differentiableAt_apply (𝕜 := ℝ) (0 : Fin 4) y
  have d1 := differentiableAt_apply (𝕜 := ℝ) (1 : Fin 4) y
  rw [Einstein1915.Nov4.pd_add (by fun_prop) (by fun_prop), Einstein1915.Nov4.pd_add (by fun_prop) (by fun_prop),
    Einstein1916.Grundlage.pd_cmul, Einstein1916.Grundlage.pd_cmul, Einstein1916.Grundlage.pd_cmul,
    Einstein1915.Nov4.pd_mul d0 d0, Einstein1915.Nov4.pd_mul d1 d1, Einstein1915.Nov4.pd_mul d0 d1,
    Einstein1915.Nov18.pd_coord, Einstein1915.Nov18.pd_coord]
  fin_cases c <;> simp <;> ring

/-- The coefficients of x₁², x₂², x₁x₂ in the second-order part of γ′ (per unit ε²). -/
noncomputable def rP (a b : Fin 4) : ℝ :=
  if a = 0 ∧ b = 0 then 1 / 2 else if a = 1 ∧ b = 1 then -1 / 2 else if a = b then 1 / 2 else 0

noncomputable def rQ (a b : Fin 4) : ℝ := if a = 0 ∧ b = 0 then -1 / 2 else if a = b then 1 / 2 else 0

def rR (a b : Fin 4) : ℝ := if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then -1 else 0

/-- γ′ of the second-order part −∂ξᵀ∂ξ (per unit ε²): γ′₁₁ = (x₁² − x₂²)/2, γ′₂₂ = (x₂² − x₁²)/2,
γ′₃₃ = γ′₄₄ = (x₁² + x₂²)/2, γ′₁₂ = γ′₂₁ = −x₁x₂. -/
noncomputable def rNT : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun z => Matrix.of fun a b =>
  rP a b * (z 0 * z 0) + rQ a b * (z 1 * z 1) + rR a b * (z 0 * z 1)

theorem prime3_qNT : prime3 (fun z => -qNT z) = rNT := by
  funext z; ext a b
  simp only [prime3, rNT, qNT, of_apply, Matrix.neg_apply, Fin.sum_univ_four, delta, rP, rQ, rR]
  fin_cases a <;> fin_cases b <;> simp <;> ring

theorem pd_rNT (a b c : Fin 4) (y : Pt) : pd (fun z => rNT z a b) c y
    = (if c = 0 then 2 * rP a b * y 0 + rR a b * y 1 else 0) + (if c = 1 then 2 * rQ a b * y 1 + rR a b * y 0 else 0) :=
  pd_quad _ _ _ c y

theorem pd_trp_rNT (c : Fin 4) (y : Pt) :
    pd (trp rNT) c y = (if c = 0 then 2 * y 0 else 0) + (if c = 1 then 2 * y 1 else 0) := by
  have e : trp rNT = fun z : Pt => 1 * (z 0 * z 0) + 1 * (z 1 * z 1) + 0 * (z 0 * z 1) := by
    funext z; simp only [trp, rNT, of_apply, Fin.sum_univ_four, rP, rQ, rR]; norm_num; ring
  rw [e, pd_quad]; simp

/-- The exact γ′ of the new system (flat space, x = x′ + εξ(x′), ξ = `xiNT`) has t of (9) t₃₃ = t₄₄ = −ε²[(1 + εx₂)² +
ε²x₁²]/2ϰ and every other component 0, in closed form. Its leading term is ε² times `t9_gpNT`. -/
theorem t9_exact_closed (κ ε : ℝ) (y : Pt) (μ σ : Fin 4) :
    t9 (prime3 (fun z => Einstein1915.Nov11.gpull (gamFam (fun _ => 0) ε) (shiftMap xiNT ε) z + 1)) κ μ σ y
      = if (μ = 2 ∧ σ = 2) ∨ (μ = 3 ∧ σ = 3) then -ε ^ 2 * ((1 + ε * y 1) ^ 2 + ε ^ 2 * y 0 ^ 2) / (2 * κ)
        else 0 := by
  have hg : ∀ a b, DifferentiableAt ℝ (fun z => gpNT z a b) y := fun a b => by
    fin_cases a <;> fin_cases b <;> simp [gpNT] <;> fun_prop
  have hr : ∀ a b, DifferentiableAt ℝ (fun z => rNT z a b) y := fun a b => by
    simp only [rNT, of_apply]; fun_prop
  have e : (fun z => Einstein1915.Nov11.gpull (gamFam (fun _ => 0) ε) (shiftMap xiNT ε) z + 1)
      = fun z => ε • gshift (fun _ => 0) xiNT z + ε ^ 2 • (-qNT z) := by
    funext z; rw [gpull_xiNT]; rw [smul_neg]; abel
  rw [e, prime3_lin, prime3_gshift_xiNT, prime3_qNT, t9_expand _ _ y hg hr, t9_gpNT]
  simp only [t9b, t9, pd_gpNT, pd_rNT, pd_trp_gpNT, pd_trp_rNT, Fin.sum_univ_four, delta, rP, rQ, rR]
  fin_cases μ <;> fin_cases σ <;> norm_num <;> ring

/-! ## The Jacobian of the substitution -/

theorem jac_xiNT (ε : ℝ) (y : Pt) : Einstein1915.Nov11.jac (shiftMap xiNT ε) y = Matrix.of fun μ a =>
    (if μ = a then 1 else 0) + ε * (if μ = 0 ∧ a = 0 then y 1 else if μ = 0 ∧ a = 1 then y 0 else 0) := by
  ext μ a
  have e : (fun z => shiftMap xiNT ε z μ) = fun z => z μ + ε * xiNT z μ := by
    funext z; simp [shiftMap]
  simp only [Einstein1915.Nov11.jac, of_apply, e]
  rw [Einstein1915.Nov4.pd_add (differentiableAt_apply μ y) ((xiNT_diff y μ).const_mul ε),
    Einstein1915.Nov18.pd_coord, Einstein1916.Grundlage.pd_cmul, pd_xiNT]

/-- det ∂x/∂x′ = 1 + εx₂′ for x = x′ + εξ(x′), ξ = `xiNT`: the substitution is a change of coordinates near every x′
with 1 + εx₂′ ≠ 0, near the origin for every ε. On that plane, at x₁′ = 0, the exact t of (9) is 0
(`t9_exact_closed`). -/
theorem det_jac_xiNT (ε : ℝ) (y : Pt) : (Einstein1915.Nov11.jac (shiftMap xiNT ε) y).det = 1 + ε * y 1 := by
  rw [jac_xiNT, Matrix.det_of_isUpperTriangular]
  · simp [Fin.prod_univ_four]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

/-! ## (37) with A the tensor of the field equations conditions T -/

/-- In the real layer of the 25 November 1915 paper (leg 4): take for A_im the tensor of the field equations,
A = −T(2a), with T(2a) the T_im that (2a) assigns to g, so that (37) is (2a) solved for T. Then every T with (37)
everywhere is T(2a), and the divergence (5) of its T^{μν} vanishes on U (`Div2a`, the contracted Bianchi identity).
So (37) read with this A conditions T, unlike `Eq37` (ii) with A arbitrary; given g it determines T. Nothing here
concerns which g exist for a given T. -/
theorem eq37_field (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (hU : IsOpen U)
    (hg : ∀ μ ν, ContDiffOn ℝ 3 (fun y => g y μ ν) U) (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ)
    (hd : ∀ y ∈ U, (g y).det ≠ 0) (κ : ℝ) (hκ : κ ≠ 0) (T : Fin 4 → Fin 4 → Pt → ℝ)
    (h37 : ∀ i m y, T i m y + -Einstein1915.Nov25.T2a g κ i m y = 0) :
    ∀ x ∈ U, ∀ μ : Fin 4, Einstein1915.Nov4.div5 g 1 (Einstein1915.Nov25.up g T) ![μ] x = 0 := by
  have e : T = Einstein1915.Nov25.T2a g κ := by
    funext i m y; linarith [h37 i m y]
  rw [e]
  exact Einstein1915.Nov25.div2a U g hU hg hs hd κ hκ

/-! ## `Eq35` (i) needs its differentiability hypothesis -/

theorem not_diff_abs0 : ¬ DifferentiableAt ℝ (fun z : Pt => ((|z 0| : ℝ) : ℂ)) 0 := by
  intro h
  have hl : DifferentiableAt ℝ (fun t : ℝ => t • (Pi.single 0 1 : Pt)) 0 :=
    differentiableAt_id.smul_const _
  have h0 : (0 : ℝ) • (Pi.single 0 1 : Pt) = 0 := zero_smul ℝ _
  have hc : DifferentiableAt ℝ (fun t : ℝ => ((|(t • (Pi.single 0 1 : Pt)) 0| : ℝ) : ℂ)) 0 :=
    (h0 ▸ h).comp (0 : ℝ) hl
  have hre := Complex.reCLM.differentiableAt.comp (0 : ℝ) hc
  have e : (Complex.reCLM ∘ fun t : ℝ => ((|(t • (Pi.single 0 1 : Pt)) 0| : ℝ) : ℂ)) = fun t => |t| := by
    funext t; simp
  rw [e] at hre
  exact not_differentiableAt_abs_zero hre

/-- An example: at the origin, 𝔗₁¹ = |x₁| and 𝔱₁¹ = x₁ − |x₁| (all other components 0, g^ϱμ constant, 𝔗_ϱμ = 0) meet the
matter equation at σ = 1, and the two sides of `Eq35` (i)'s equivalence differ: Σ_ν ∂(𝔗₁^ν + 𝔱₁^ν)/∂x_ν = 1, while Σ_ν
∂𝔱₁^ν/∂x_ν = 0 = ½ Σ ∂g^ϱμ/∂x₁ 𝔗_ϱμ. -/
theorem eq35_i_needs_diff : ¬ ∀ (Tm tm Tl : Fin 4 → Fin 4 → Pt → ℂ) (gup : Pt → Matrix (Fin 4) (Fin 4) ℂ)
    (σ : Fin 4) (y : Pt), matEq Tm gup Tl σ y = 0 →
      (lhs35 Tm tm σ y = 0 ↔ divT tm σ y = 1 / 2 * ∑ ϱ, ∑ μ, pdx (fun z => gup z ϱ μ) σ y * Tl ϱ μ y) := by
  intro H
  set Tm : Fin 4 → Fin 4 → Pt → ℂ := fun μ ν z => if μ = 0 ∧ ν = 0 then ((|z 0| : ℝ) : ℂ) else 0
  set tm : Fin 4 → Fin 4 → Pt → ℂ := fun μ ν z => if μ = 0 ∧ ν = 0 then ((z 0 - |z 0| : ℝ) : ℂ) else 0
  have nd2 : ¬ DifferentiableAt ℝ (fun z : Pt => ((z 0 - |z 0| : ℝ) : ℂ)) 0 := by
    intro h
    have hx : DifferentiableAt ℝ (fun z : Pt => ((z 0 : ℝ) : ℂ)) 0 :=
      Complex.ofRealCLM.differentiableAt.comp _ (differentiableAt_apply 0 0)
    apply not_diff_abs0
    have e : (fun z : Pt => ((|z 0| : ℝ) : ℂ)) = fun z => ((z 0 : ℝ) : ℂ) - ((z 0 - |z 0| : ℝ) : ℂ) := by
      funext z; push_cast; ring
    rw [e]; exact hx.sub h
  have hTm0 : ∀ ν, ν ≠ 0 → Tm 0 ν = fun _ => 0 := fun ν h => by funext z; simp [Tm, h]
  have htm0 : ∀ ν, ν ≠ 0 → tm 0 ν = fun _ => 0 := fun ν h => by funext z; simp [tm, h]
  have hTm : Tm 0 0 = fun z => ((|z 0| : ℝ) : ℂ) := by funext z; simp [Tm]
  have htm : tm 0 0 = fun z => ((z 0 - |z 0| : ℝ) : ℂ) := by funext z; simp [tm]
  have hsum : (fun z => Tm 0 0 z + tm 0 0 z) = fun z => ((z 0 : ℝ) : ℂ) := by
    rw [hTm, htm]; funext z; push_cast; ring
  have hmat : matEq Tm (fun _ => 0) (fun _ _ _ => 0) 0 0 = 0 := by
    simp only [matEq, Fin.sum_univ_four, mul_zero, Finset.sum_const_zero, add_zero]
    rw [hTm, hTm0 1 (by decide), hTm0 2 (by decide), hTm0 3 (by decide)]
    simp only [pdx_const, add_zero]
    simp [pdx, pdc, fderiv_zero_of_not_differentiableAt not_diff_abs0]
  have h := (H Tm tm (fun _ _ _ => 0) (fun _ => 0) 0 0 hmat).2
  have hdiv : divT tm 0 0 = 0 := by
    simp only [divT, Fin.sum_univ_four]
    rw [htm, htm0 1 (by decide), htm0 2 (by decide), htm0 3 (by decide)]
    simp only [pdx_const, add_zero]
    rw [show pdx (fun z : Pt => ((z 0 - |z 0| : ℝ) : ℂ)) 0 0 = pdc (fun z : Pt => ((z 0 - |z 0| : ℝ) : ℂ)) 0 0 by
      simp [pdx], pdc, fderiv_zero_of_not_differentiableAt nd2]; rfl
  have hl : lhs35 Tm tm 0 0 = 1 := by
    simp only [lhs35, Fin.sum_univ_four]
    have e : ∀ ν, ν ≠ 0 → (fun z => Tm 0 ν z + tm 0 ν z) = fun _ => (0 : ℂ) := fun ν hν => by
      rw [hTm0 ν hν, htm0 ν hν]; funext z; simp
    rw [hsum, e 1 (by decide), e 2 (by decide), e 3 (by decide)]
    simp only [pdx_const, add_zero]
    rw [show pdx (fun z : Pt => ((z 0 : ℝ) : ℂ)) 0 0 = pdc (fun z : Pt => ((z 0 : ℝ) : ℂ)) 0 0 by simp [pdx],
      pdc_ofReal (differentiableAt_apply 0 0), Einstein1915.Nov18.pd_coord]
    simp
  have := h (by rw [hdiv]; simp)
  rw [hl] at this
  exact one_ne_zero this

end Einstein1918.Gravitationswellen
