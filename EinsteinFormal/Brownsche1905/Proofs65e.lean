import EinsteinFormal.Brownsche1905.Statements65e
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Proofs of leg 65e: the equilibrium of suspended particles under a force (1905, pp. 554–555)

`K` and `ν` are continuous on `[0, l]`; `c = N/(RT)`.

* `eq_exp_of_variation`: `δF = 0` for the smooth `δx` with compact support in `(0, l)` gives `ν(x) = ν(0) exp(c∫₀ˣ K)` on `[0, l]`. With `W(x) = ∫₀ˣ Kν`,
  integration by parts turns `δF` into `∫ (W − (RT/N)ν) (δx)′`, so `W − (RT/N)ν` is constant (`const_of_integral_mul_deriv`, the lemma of du Bois-Reymond).
  Hence `ν′ = cKν`, and `ν exp(−c∫₀ˣ K)` is constant.
* `eqForceBalance1905`: integration by parts for the two forms of `δS` and for the step from (1) to `δF = 0`; the exponential solution for the step from
  `δF = 0` to (1); the displacement `δx = x` for the last part.
* `eqDiffusionForce1905`: `ν` is zero nowhere if it is not zero at one point, so `∂ν/∂x ≠ 0` where `K ≠ 0`.
* `eqDisplacedColumn1905`: for small `ε` the map `x ↦ x + ε δx(x)` is increasing from `[0, l]` onto itself. A change of variables turns `E` and `S` into
  integrals over the first positions, which are differentiated under the integral sign.
* `eqColumnMinimum1905`: for the exponential solution `ν` and a density `μ` with the same number of particles, `F(μ) − F(ν)` is
  `(RT/N)∫ (μ lg μ − μ lg ν − μ + ν) dx`, and the integrand is not negative and is zero only for `μ = ν`.
-/

namespace Einstein1905.Brownsche

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- A function continuous on `[0, l]` agrees there with a function continuous on the line. -/
private lemma exists_extension {l : ℝ} (hl : 0 < l) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 l)) :
    ∃ g : ℝ → ℝ, Continuous g ∧ EqOn g f (Icc 0 l) :=
  ⟨IccExtend hl.le ((Icc 0 l).domRestrict f), (continuousOn_iff_continuous_domRestrict.1 hf).Icc_extend',
    fun _ hx => IccExtend_of_mem hl.le _ hx⟩

/-- A smooth function with integral zero and compact support in `(0, l)` is the derivative of a function of the same kind. -/
private lemma exists_primitive {l : ℝ} (hl : 0 < l) {ψ : ℝ → ℝ} (h : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ)
    (hs : tsupport ψ ⊆ Ioo 0 l) (h0 : ∫ x, ψ x = 0) :
    ∃ ξ : ℝ → ℝ, ContDiff ℝ ∞ ξ ∧ HasCompactSupport ξ ∧ tsupport ξ ⊆ Ioo 0 l ∧ deriv ξ = ψ := by
  have hK : IsCompact (tsupport ψ ∪ {l / 2}) := hc.isCompact.union isCompact_singleton
  have hKs : tsupport ψ ∪ {l / 2} ⊆ Ioo 0 l := union_subset hs (by simp [hl])
  obtain ⟨a, ha, ha'⟩ := hK.exists_isLeast ⟨l / 2, by simp⟩
  obtain ⟨b, hb, hb'⟩ := hK.exists_isGreatest ⟨l / 2, by simp⟩
  have hz : ∀ x, x < a ∨ b < x → ψ x = 0 := fun x hx => image_eq_zero_of_notMem_tsupport fun hx' =>
    hx.elim (fun h => (ha' (Or.inl hx')).not_gt h) fun h => (hb' (Or.inl hx')).not_gt h
  have hd : ∀ x, HasDerivAt (fun x => ∫ y in (0 : ℝ)..x, ψ y) (ψ x) x := fun x =>
    (h.continuous.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hd' : deriv (fun x => ∫ y in (0 : ℝ)..x, ψ y) = ψ := funext fun x => (hd x).deriv
  have hsub : ∀ x ∉ Icc a b, (∫ y in (0 : ℝ)..x, ψ y) = 0 := by
    intro x hx
    by_cases hxa : x < a
    · refine intervalIntegral.integral_zero_ae (ae_of_all _ fun y hy => hz y (Or.inl ?_))
      exact lt_of_le_of_lt hy.2 (max_lt (hKs ha).1 hxa)
    · have hxb : b < x := by by_contra h; exact hx ⟨not_lt.1 hxa, not_lt.1 h⟩
      rw [intervalIntegral.integral_eq_integral_of_support_subset, h0]
      intro y hy
      have := hs (subset_tsupport _ hy)
      exact ⟨this.1, ((hb' (Or.inl (subset_tsupport _ hy))).trans_lt hxb).le⟩
  have hsup : Function.support (fun x => ∫ y in (0 : ℝ)..x, ψ y) ⊆ Icc a b := fun x hx => by_contra fun h => hx (hsub x h)
  exact ⟨_, contDiff_infty_iff_deriv.2 ⟨fun x => (hd x).differentiableAt, hd'.symm ▸ h⟩, HasCompactSupport.intro isCompact_Icc hsub,
    (closure_minimal hsup isClosed_Icc).trans (Icc_subset_Ioo (hKs ha).1 (hKs hb).2), hd'⟩

/-- The lemma of du Bois-Reymond: a continuous `g` with `∫ g ξ′ = 0` for every smooth `ξ` with compact support in `(0, l)` is constant. -/
private lemma const_of_integral_mul_deriv {l : ℝ} (hl : 0 < l) {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ ξ : ℝ → ℝ, ContDiff ℝ ∞ ξ → HasCompactSupport ξ → tsupport ξ ⊆ Ioo 0 l → ∫ x in (0 : ℝ)..l, g x * deriv ξ x = 0) :
    ∃ C, ∀ x ∈ Icc 0 l, g x = C := by
  let b : ContDiffBump (l / 2) := ⟨l / 8, l / 4, by positivity, by linarith⟩
  set η : ℝ → ℝ := b.normed volume with hηd
  have hη : ContDiff ℝ ∞ η := b.contDiff_normed
  have hηs : tsupport η ⊆ Ioo 0 l := by
    rw [hηd, b.tsupport_normed_eq, Real.closedBall_eq_Icc]
    intro x hx
    have h1 : l / 2 - l / 4 ≤ x := hx.1
    have h2 : x ≤ l / 2 + l / 4 := hx.2
    constructor <;> linarith
  have hη1 : ∫ x, η x = 1 := b.integral_normed
  have hηc : HasCompactSupport η := b.hasCompactSupport_normed
  refine ⟨∫ x in (0 : ℝ)..l, g x * η x, ?_⟩
  set C := ∫ x in (0 : ℝ)..l, g x * η x
  have hgC : Continuous fun x => g x - C := hg.sub continuous_const
  have hae : ∀ᵐ x, x ∈ Ioo 0 l → g x - C = 0 := by
    refine isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hgC.locallyIntegrable.locallyIntegrableOn _) ?_
    intro ψ hψ hψc hψs
    have hi : Integrable ψ := hψ.continuous.integrable_of_hasCompactSupport hψc
    have hm : ∫ x in (0 : ℝ)..l, ψ x = ∫ x, ψ x := intervalIntegral.integral_eq_integral_of_support_subset
      ((subset_tsupport _).trans (hψs.trans Ioo_subset_Ioc_self))
    obtain ⟨ξ, h1, h2, h3, h4⟩ := exists_primitive (ψ := fun x => ψ x - (∫ y, ψ y) * η x) hl (hψ.sub (contDiff_const.mul hη))
      (hψc.sub (hηc.mul_left)) ((closure_minimal (fun x hx => by
        by_contra hn
        simp only [mem_union, not_or] at hn
        exact hx (by simp [image_eq_zero_of_notMem_tsupport hn.1, image_eq_zero_of_notMem_tsupport hn.2]))
        ((isClosed_tsupport ψ).union (isClosed_tsupport η))).trans (union_subset hψs hηs))
      (by rw [integral_sub hi ((hη.continuous.integrable_of_hasCompactSupport hηc).const_mul _), integral_const_mul, hη1]; ring)
    have h5 := h ξ h1 h2 h3
    rw [h4] at h5
    have h6 : ∫ x in (0 : ℝ)..l, g x * (ψ x - (∫ y, ψ y) * η x) =
        (∫ x in (0 : ℝ)..l, g x * ψ x) - (∫ y, ψ y) * C := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
      · exact intervalIntegral.integral_congr fun x _ => by ring
      · exact (hg.mul hψ.continuous).intervalIntegrable _ _
      · exact (continuous_const.mul (hg.mul hη.continuous)).intervalIntegrable _ _
    have h7 : ∫ x, ψ x • (g x - C) = ∫ x in (0 : ℝ)..l, ψ x • (g x - C) :=
      (intervalIntegral.integral_eq_integral_of_support_subset fun x hx =>
        Ioo_subset_Ioc_self (hψs (subset_tsupport _ fun h0 => hx (by simp [h0])))).symm
    have h8 : ∫ x in (0 : ℝ)..l, ψ x • (g x - C) = (∫ x in (0 : ℝ)..l, g x * ψ x) - C * ∫ x in (0 : ℝ)..l, ψ x := by
      rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
      · exact intervalIntegral.integral_congr fun x _ => by simp only [smul_eq_mul]; ring
      · exact (hg.mul hψ.continuous).intervalIntegrable _ _
      · exact (continuous_const.mul hψ.continuous).intervalIntegrable _ _
    rw [h7, h8, hm]
    linarith
  have hoo : EqOn g (fun _ => C) (Ioo 0 l) := Measure.eqOn_open_of_ae_eq (μ := volume)
    ((ae_restrict_iff' measurableSet_Ioo).2 (hae.mono fun x hx hx' => sub_eq_zero.1 (hx hx'))) isOpen_Ioo hg.continuousOn continuousOn_const
  have := hoo.closure hg continuous_const
  rwa [closure_Ioo hl.ne] at this

/-- The variation of the free energy depends only on the values of `K` and `ν` on `[0, l]`. -/
private lemma freeEnergyVariation_congr {R T N l : ℝ} (hl : 0 < l) {K K' ν ν' : ℝ → ℝ} (hK : EqOn K' K (Icc 0 l))
    (hν : EqOn ν' ν (Icc 0 l)) (δx : ℝ → ℝ) : freeEnergyVariation R T N l K' ν' δx = freeEnergyVariation R T N l K ν δx := by
  rw [← uIcc_of_le hl.le] at hK hν
  have h1 : ∫ x in (0 : ℝ)..l, K' x * ν' x * δx x = ∫ x in (0 : ℝ)..l, K x * ν x * δx x :=
    intervalIntegral.integral_congr fun x hx => by simp only [hK hx, hν hx]
  have h2 : ∫ x in (0 : ℝ)..l, R * (ν' x / N) * deriv δx x = ∫ x in (0 : ℝ)..l, R * (ν x / N) * deriv δx x :=
    intervalIntegral.integral_congr fun x hx => by simp only [hν hx]
  rw [freeEnergyVariation, freeEnergyVariation, energyVariation, energyVariation, entropyVariation, entropyVariation, h1, h2]

/-- A smooth function with compact support between the planes is a virtual displacement. -/
private lemma virtualDisplacement_of_tsupport {l : ℝ} {ξ : ℝ → ℝ} (h : ContDiff ℝ ∞ ξ) (hs : tsupport ξ ⊆ Ioo 0 l) :
    VirtualDisplacement l ξ :=
  ⟨h.of_le (by exact_mod_cast le_top), image_eq_zero_of_notMem_tsupport fun h0 => (hs h0).1.false,
    image_eq_zero_of_notMem_tsupport fun h0 => (hs h0).2.false⟩

/-- If `δF = 0` for every smooth `δx` with compact support between the planes, `ν` is the exponential solution of (1). -/
private lemma eq_exp_of_variation {R T N l : ℝ} {K ν : ℝ → ℝ} (hR : 0 < R) (hT : 0 < T) (hN : 0 < N) (hl : 0 < l)
    (hK : ContinuousOn K (Icc 0 l)) (hν : ContinuousOn ν (Icc 0 l))
    (h : ∀ δx : ℝ → ℝ, ContDiff ℝ ∞ δx → HasCompactSupport δx → tsupport δx ⊆ Ioo 0 l → freeEnergyVariation R T N l K ν δx = 0) :
    ∀ x ∈ Icc 0 l, ν x = ν 0 * Real.exp (N / (R * T) * ∫ y in (0 : ℝ)..x, K y) := by
  obtain ⟨K', hK', hKe⟩ := exists_extension hl hK
  obtain ⟨ν', hν', hνe⟩ := exists_extension hl hν
  have hW : ∀ x, HasDerivAt (fun x => ∫ y in (0 : ℝ)..x, K' y * ν' y) (K' x * ν' x) x := fun x =>
    ((hK'.mul hν').integral_hasStrictDerivAt 0 x).hasDerivAt
  have hWc : Continuous fun x => ∫ y in (0 : ℝ)..x, K' y * ν' y :=
    continuous_iff_continuousAt.2 fun x => (hW x).continuousAt
  obtain ⟨C, hC⟩ := const_of_integral_mul_deriv (g := fun x => (∫ y in (0 : ℝ)..x, K' y * ν' y) - R * T / N * ν' x) hl
    (hWc.sub (continuous_const.mul hν')) fun ξ h1 h2 h3 => by
      have hξ := virtualDisplacement_of_tsupport h1 h3
      have hξ' : Continuous (deriv ξ) := hξ.1.continuous_deriv le_rfl
      have h4 := h ξ h1 h2 h3
      rw [← freeEnergyVariation_congr hl hKe hνe, freeEnergyVariation, energyVariation, entropyVariation] at h4
      have h5 := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := l) (u := fun x => ∫ y in (0 : ℝ)..x, K' y * ν' y)
        (v := ξ) (fun x _ => hW x) (fun x _ => (hξ.1.differentiable one_ne_zero x).hasDerivAt)
        ((hK'.mul hν').intervalIntegrable _ _) (hξ'.intervalIntegrable _ _)
      rw [hξ.2.1, hξ.2.2, mul_zero, mul_zero, sub_zero, zero_sub] at h5
      have h6 : ∫ x in (0 : ℝ)..l, ((∫ y in (0 : ℝ)..x, K' y * ν' y) - R * T / N * ν' x) * deriv ξ x =
          (∫ x in (0 : ℝ)..l, (∫ y in (0 : ℝ)..x, K' y * ν' y) * deriv ξ x) - T * ∫ x in (0 : ℝ)..l, R * (ν' x / N) * deriv ξ x := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub]
        · exact intervalIntegral.integral_congr fun x _ => by ring
        · exact (hWc.mul hξ').intervalIntegrable _ _
        · exact (continuous_const.mul ((continuous_const.mul (hν'.div_const _)).mul hξ')).intervalIntegrable _ _
      rw [h6, h5]
      exact h4
  have h0 : -(R * T / N * ν' 0) = C := by simpa using hC 0 (left_mem_Icc.2 hl.le)
  have hA : R * T / N ≠ 0 := by positivity
  have hm : ∀ x ∈ Icc 0 l, ν' x = ν' 0 + (∫ y in (0 : ℝ)..x, K' y * ν' y) * (N / (R * T)) := fun x hx => by
    have h1 := hC x hx
    simp only [← h0] at h1
    have h2 : (∫ y in (0 : ℝ)..x, K' y * ν' y) = R * T / N * (ν' x - ν' 0) := by linarith
    rw [h2]
    field_simp
    ring
  have hI : ∀ x, HasDerivAt (fun x => ∫ y in (0 : ℝ)..x, K' y) (K' x) x := fun x => (hK'.integral_hasStrictDerivAt 0 x).hasDerivAt
  have hf : ∀ x, HasDerivAt (fun x => (ν' 0 + (∫ y in (0 : ℝ)..x, K' y * ν' y) * (N / (R * T))) *
      Real.exp (-(N / (R * T) * ∫ y in (0 : ℝ)..x, K' y)))
      (K' x * ν' x * (N / (R * T)) * Real.exp (-(N / (R * T) * ∫ y in (0 : ℝ)..x, K' y)) +
        (ν' 0 + (∫ y in (0 : ℝ)..x, K' y * ν' y) * (N / (R * T))) *
          (Real.exp (-(N / (R * T) * ∫ y in (0 : ℝ)..x, K' y)) * -(N / (R * T) * K' x))) x := fun x =>
    (((hW x).mul_const _).const_add _).mul ((((hI x).const_mul _).neg).exp)
  intro x hx
  have h2 := constant_of_has_deriv_right_zero (a := 0) (b := l) (fun x _ => (hf x).continuousAt.continuousWithinAt)
    (fun x hx => by
      have h3 := hf x
      rw [← hm x (Ico_subset_Icc_self hx)] at h3
      convert h3.hasDerivWithinAt using 1
      ring) x hx
  simp only [← hm x hx, intervalIntegral.integral_same, mul_zero, neg_zero, Real.exp_zero, mul_one, zero_mul, add_zero] at h2
  rw [Real.exp_neg, ← div_eq_mul_inv, div_eq_iff (Real.exp_ne_zero _), hνe hx, hνe (left_mem_Icc.2 hl.le)] at h2
  rw [h2, intervalIntegral.integral_congr (g := K) fun y hy => hKe ?_]
  rw [uIcc_of_le hx.1] at hy
  exact ⟨hy.1, hy.2.trans hx.2⟩

/-- The exponential solution has the derivative `(N/(RT)) K ν` between the planes. -/
private lemma hasDerivAt_of_eq_exp {R T N l : ℝ} {K ν : ℝ → ℝ} (hl : 0 < l) (hK : ContinuousOn K (Icc 0 l))
    (h : ∀ x ∈ Icc 0 l, ν x = ν 0 * Real.exp (N / (R * T) * ∫ y in (0 : ℝ)..x, K y)) :
    ∀ x ∈ Ioo 0 l, HasDerivAt ν (N / (R * T) * (K x * ν x)) x := by
  obtain ⟨K', hK', hKe⟩ := exists_extension hl hK
  have he : ∀ x ∈ Icc 0 l, ν x = ν 0 * Real.exp (N / (R * T) * ∫ y in (0 : ℝ)..x, K' y) := fun x hx => by
    rw [h x hx, intervalIntegral.integral_congr (g := K) fun y hy => hKe ?_]
    rw [uIcc_of_le hx.1] at hy
    exact ⟨hy.1, hy.2.trans hx.2⟩
  intro x hx
  have h1 := ((((hK'.integral_hasStrictDerivAt 0 x).hasDerivAt.const_mul (N / (R * T))).exp).const_mul (ν 0)).congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hx) fun y hy => he y (Ioo_subset_Icc_self hy))
  convert h1 using 1
  rw [he x (Ioo_subset_Icc_self hx), hKe (Ioo_subset_Icc_self hx)]
  ring

/-- If (1) holds between the planes, `δF = 0` for every virtual displacement: integration by parts. -/
private lemma variation_eq_zero {R T N l : ℝ} {K ν : ℝ → ℝ} (hR : 0 < R) (hT : 0 < T) (hN : 0 < N) (hl : 0 < l)
    (hK : ContinuousOn K (Icc 0 l)) (hν : ContinuousOn ν (Icc 0 l))
    (h : ∀ x ∈ Ioo 0 l, HasDerivAt ν (N / (R * T) * (K x * ν x)) x) {δx : ℝ → ℝ} (hδ : VirtualDisplacement l δx) :
    freeEnergyVariation R T N l K ν δx = 0 := by
  have hu : uIcc 0 l = Icc 0 l := uIcc_of_le hl.le
  have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := 0) (b := l) (u := ν) (v := δx)
    (u' := fun x => N / (R * T) * (K x * ν x)) (hu ▸ hν) hδ.1.continuous.continuousOn (by rwa [min_eq_left hl.le, max_eq_right hl.le])
    (fun x _ => (hδ.1.differentiable one_ne_zero x).hasDerivAt)
    ((continuousOn_const.mul (hK.mul hν)).intervalIntegrable_of_Icc hl.le)
    ((hδ.1.continuous_deriv le_rfl).intervalIntegrable _ _)
  rw [hδ.2.1, hδ.2.2, mul_zero, mul_zero, sub_zero, zero_sub] at h1
  have h2 : ∫ x in (0 : ℝ)..l, R * (ν x / N) * deriv δx x = R / N * ∫ x in (0 : ℝ)..l, ν x * deriv δx x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by ring
  have h3 : ∫ x in (0 : ℝ)..l, N / (R * T) * (K x * ν x) * δx x = N / (R * T) * ∫ x in (0 : ℝ)..l, K x * ν x * δx x := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by ring
  rw [freeEnergyVariation, energyVariation, entropyVariation, h2, h1, h3]
  field_simp
  ring

/-- `δF = 0` for every virtual displacement if and only if `ν` is the exponential solution of (1). -/
private lemma variation_iff_exp {R T N l : ℝ} {K ν : ℝ → ℝ} (hR : 0 < R) (hT : 0 < T) (hN : 0 < N) (hl : 0 < l)
    (hK : ContinuousOn K (Icc 0 l)) (hν : ContinuousOn ν (Icc 0 l)) :
    (∀ δx : ℝ → ℝ, VirtualDisplacement l δx → freeEnergyVariation R T N l K ν δx = 0) ↔
      ∀ x ∈ Icc 0 l, ν x = ν 0 * Real.exp (N / (R * T) * ∫ y in (0 : ℝ)..x, K y) :=
  ⟨fun h => eq_exp_of_variation hR hT hN hl hK hν fun δx h1 _ h3 => h δx (virtualDisplacement_of_tsupport h1 h3),
    fun h _ hδ => variation_eq_zero hR hT hN hl hK hν (hasDerivAt_of_eq_exp hl hK h) hδ⟩

/-- `EqForceBalance1905` (p. 554). -/
theorem eqForceBalance1905 : EqForceBalance1905 := by
  intro R T N l K ν hR hT hN hl hK hν
  have hu : uIcc 0 l = Icc 0 l := uIcc_of_le hl.le
  have key : ∀ x, HasDerivAt ν (N / (R * T) * (K x * ν x)) x → DifferentiableAt ℝ ν x ∧ -(K x * ν x) + R * T / N * deriv ν x = 0 ∧
      K x * ν x - deriv (fun y => osmoticPressure R T N (ν y)) x = 0 := fun x hx => by
    have h1 : deriv (fun y => osmoticPressure R T N (ν y)) x = R * T / N * (N / (R * T) * (K x * ν x)) := (hx.const_mul _).deriv
    refine ⟨hx.differentiableAt, ?_, ?_⟩
    · rw [hx.deriv]; field_simp; ring
    · rw [h1]; field_simp; ring
  have hby : (∀ x ∈ Ioo 0 l, DifferentiableAt ℝ ν x) → IntervalIntegrable (deriv ν) volume 0 l → ∀ δx : ℝ → ℝ, ContDiff ℝ 1 δx →
      entropyVariation R N l ν δx = R / N * (ν l * δx l - ν 0 * δx 0) - R / N * ∫ x in (0 : ℝ)..l, deriv ν x * δx x := by
    intro hd hi δx hδ
    have h1 := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt (a := 0) (b := l) (u := ν) (v := δx) (hu ▸ hν)
      hδ.continuous.continuousOn (fun x hx => (hd x (by rwa [min_eq_left hl.le, max_eq_right hl.le] at hx)).hasDerivAt)
      (fun x _ => (hδ.differentiable one_ne_zero x).hasDerivAt) hi ((hδ.continuous_deriv le_rfl).intervalIntegrable _ _)
    have h2 : ∫ x in (0 : ℝ)..l, R * (ν x / N) * deriv δx x = R / N * ∫ x in (0 : ℝ)..l, ν x * deriv δx x := by
      rw [← intervalIntegral.integral_const_mul]
      exact intervalIntegral.integral_congr fun x _ => by ring
    rw [entropyVariation, h2, h1]
    ring
  refine ⟨fun hd hi => ⟨hby hd hi, fun δx hδ => ?_⟩, fun h x hx => ?_, fun h δx hδ => ?_, fun h => ?_, fun h δx _ => ?_⟩
  · rw [hby hd hi δx hδ.1, hδ.2.1, hδ.2.2]
    ring
  · exact key x (hasDerivAt_of_eq_exp hl hK (eq_exp_of_variation hR hT hN hl hK hν h) x hx)
  · refine variation_eq_zero hR hT hN hl hK hν (fun x hx => ?_) hδ
    obtain ⟨h1, h2⟩ := h x hx
    have h3 : N / (R * T) * (K x * ν x) = deriv ν x := by
      have h4 : K x * ν x = R * T / N * deriv ν x := by linarith
      rw [h4]
      field_simp
    exact h3 ▸ h1.hasDerivAt
  · have he := (variation_iff_exp hR hT hN hl hK hν).1 fun δx hδ => h δx hδ.1
    have hd := hasDerivAt_of_eq_exp hl hK he
    have hi : IntervalIntegrable (deriv ν) volume 0 l := by
      have h1 : IntervalIntegrable (fun x => N / (R * T) * (K x * ν x)) volume 0 l :=
        (continuousOn_const.mul (hK.mul hν)).intervalIntegrable_of_Icc hl.le
      refine h1.congr_ae ?_
      rw [uIoc_of_le hl.le, ← restrict_Ioo_eq_restrict_Ioc]
      exact (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun x hx => (hd x hx).deriv.symm)
    -- the displacement `x`, which is zero at the first plane and not at the second
    have hid : ContDiff ℝ 1 fun x : ℝ => x := contDiff_id
    have h1 := h _ hid
    have h2 := hby (fun x hx => (hd x hx).differentiableAt) hi _ hid
    have h3 : energyVariation l K ν (fun x => x) = -(R * T / N * ∫ x in (0 : ℝ)..l, deriv ν x * x) := by
      rw [energyVariation, ← intervalIntegral.integral_const_mul]
      congr 1
      rw [intervalIntegral.integral_of_le hl.le, intervalIntegral.integral_of_le hl.le, integral_Ioc_eq_integral_Ioo,
        integral_Ioc_eq_integral_Ioo]
      refine setIntegral_congr_fun measurableSet_Ioo fun x hx => ?_
      simp only [(hd x hx).deriv]
      field_simp
    rw [freeEnergyVariation, h2, h3] at h1
    have h4 : R * T / N * (ν l * l) = 0 := by linear_combination -h1
    have h5 : ν l = 0 := by
      rcases mul_eq_zero.1 h4 with h | h
      · exact absurd h (by positivity)
      · exact (mul_eq_zero.1 h).resolve_right hl.ne'
    have h6 : ν 0 = 0 := by
      have h7 := he l (right_mem_Icc.2 hl.le)
      rw [h5] at h7
      exact (mul_eq_zero.1 h7.symm).resolve_right (Real.exp_ne_zero _)
    intro x hx
    rw [he x hx, h6, zero_mul]
  · rw [← freeEnergyVariation_congr hl (K' := K) (ν' := fun _ => 0) (fun _ _ => rfl) fun x hx => (h x hx).symm]
    simp [freeEnergyVariation, energyVariation, entropyVariation]

/-- `EqDiffusionForce1905` (pp. 554–555). -/
theorem eqDiffusionForce1905 : EqDiffusionForce1905 := by
  intro R T N l k P D K ν hR hT hN hl hk hP hK hν ⟨x₀, hx₀, hK₀⟩ ⟨x₁, hx₁, hν₁⟩ h
  have he := (variation_iff_exp hR hT hN hl hK hν).1 h
  have hd := hasDerivAt_of_eq_exp hl hK he
  have hπ := Real.pi_pos
  have h0 : ν 0 ≠ 0 := fun h0 => hν₁ (by rw [he x₁ (Ioo_subset_Icc_self hx₁), h0, zero_mul])
  have hν₀ : ν x₀ ≠ 0 := by
    rw [he x₀ (Ioo_subset_Icc_self hx₀)]
    exact mul_ne_zero h0 (Real.exp_ne_zero _)
  have key : ∀ x ∈ Ioo 0 l, ν x * stokesVelocity (K x) k P - D * deriv ν x =
      N / (R * T) * (K x * ν x) * (stokesEinsteinD R T N k P - D) := fun x hx => by
    rw [(hd x hx).deriv, stokesVelocity, stokesEinsteinD]
    field_simp
  constructor
  · intro h2
    have h3 := h2 x₀ hx₀
    rw [key x₀ hx₀] at h3
    have h4 : N / (R * T) * (K x₀ * ν x₀) ≠ 0 := mul_ne_zero (by positivity) (mul_ne_zero hK₀ hν₀)
    linarith [(mul_eq_zero.1 h3).resolve_left h4]
  · intro hD x hx
    rw [key x hx, hD, sub_self, mul_zero]

/-- For small `ε` the factor `1 + ε ∂δx/∂x` is near 1 on `[0, l]`. -/
private lemma eventually_near_one {l : ℝ} {δx : ℝ → ℝ} (hδ : VirtualDisplacement l δx) :
    ∃ M > 0, (∀ x ∈ Icc 0 l, |deriv δx x| ≤ M) ∧ ∀ ε ∈ Metric.ball (0 : ℝ) (1 / (2 * M)), ∀ x ∈ Icc 0 l, 1 / 2 < 1 + ε * deriv δx x := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := l)).exists_bound_of_continuousOn (hδ.1.continuous_deriv le_rfl).continuousOn
  have hb : ∀ x ∈ Icc 0 l, |deriv δx x| ≤ |M| + 1 := fun x hx => ((hM x hx).trans (le_abs_self M)).trans (by linarith)
  have hp : 0 < |M| + 1 := by positivity
  refine ⟨|M| + 1, hp, hb, fun ε hε x hx => ?_⟩
  rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] at hε
  have h1 : |ε * deriv δx x| < 1 / 2 := by
    rw [abs_mul]
    calc |ε| * |deriv δx x| ≤ |ε| * (|M| + 1) := mul_le_mul_of_nonneg_left (hb x hx) (abs_nonneg _)
      _ < 1 / (2 * (|M| + 1)) * (|M| + 1) := mul_lt_mul_of_pos_right hε hp
      _ = 1 / 2 := by field_simp
  linarith [neg_abs_le (ε * deriv δx x)]

/-- The displaced position `x + ε δx(x)` has the derivative `1 + ε ∂δx/∂x`. -/
private lemma hasDerivAt_displaced {l : ℝ} {δx : ℝ → ℝ} (hδ : VirtualDisplacement l δx) (ε x : ℝ) :
    HasDerivAt (fun x => x + ε * δx x) (1 + ε * deriv δx x) x :=
  (hasDerivAt_id' x).add ((hδ.1.differentiable one_ne_zero x).hasDerivAt.const_mul ε)

/-- Where `1 + ε ∂δx/∂x` is positive on `[0, l]`, the displaced position grows with `x`. -/
private lemma strictMonoOn_displaced {l ε : ℝ} {δx : ℝ → ℝ} (hδ : VirtualDisplacement l δx)
    (h : ∀ x ∈ Icc 0 l, 0 < 1 + ε * deriv δx x) : StrictMonoOn (fun x => x + ε * δx x) (Icc 0 l) :=
  strictMonoOn_of_deriv_pos (convex_Icc 0 l) (fun x _ => (hasDerivAt_displaced hδ ε x).continuousAt.continuousWithinAt)
    fun x hx => by
      rw [(hasDerivAt_displaced hδ ε x).deriv]
      exact h x (interior_subset hx)

/-- The substance between two planes, before and after the displacement: change of variables, for any function `g`. -/
private lemma integral_displaced {l ε : ℝ} {δx : ℝ → ℝ} (hδ : VirtualDisplacement l δx)
    (h : ∀ x ∈ Icc 0 l, 0 < 1 + ε * deriv δx x) (g : ℝ → ℝ) {a b : ℝ} (ha : a ∈ Icc 0 l) (hb : b ∈ Icc 0 l) :
    ∫ y in (a + ε * δx a)..(b + ε * δx b), g y = ∫ x in a..b, (1 + ε * deriv δx x) * g (x + ε * δx x) := by
  have hm := strictMonoOn_displaced hδ h
  wlog hab : a ≤ b generalizing a b
  · rw [intervalIntegral.integral_symm, this hb ha (not_le.1 hab).le, ← intervalIntegral.integral_symm]
  have hs : Icc a b ⊆ Icc 0 l := Icc_subset_Icc ha.1 hb.2
  have himg : (fun x => x + ε * δx x) '' Icc a b = Icc (a + ε * δx a) (b + ε * δx b) := by
    refine Subset.antisymm (image_subset_iff.2 fun x hx => ⟨hm.monotoneOn ha (hs hx) hx.1, hm.monotoneOn (hs hx) hb hx.2⟩) ?_
    exact intermediate_value_Icc hab fun x _ => (hasDerivAt_displaced hδ ε x).continuousAt.continuousWithinAt
  rw [intervalIntegral.integral_of_le (hm.monotoneOn ha hb hab), ← integral_Icc_eq_integral_Ioc, ← himg,
    integral_image_eq_integral_abs_deriv_smul measurableSet_Icc (fun x _ => (hasDerivAt_displaced hδ ε x).hasDerivWithinAt)
      (hm.injOn.mono hs), intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  exact setIntegral_congr_fun measurableSet_Icc fun x hx => by simp only [smul_eq_mul, abs_of_pos (h x (hs hx))]

/-- `EqDisplacedColumn1905`. -/
theorem eqDisplacedColumn1905 : EqDisplacedColumn1905 := by
  intro R T N l K ν δx hR hT hN hl hK hν hδ
  have hu : uIcc 0 l = Icc 0 l := uIcc_of_le hl.le
  have h0l : (0 : ℝ) ∈ Icc 0 l := left_mem_Icc.2 hl.le
  have hll : l ∈ Icc 0 l := right_mem_Icc.2 hl.le
  obtain ⟨M, hM0, hM, hball⟩ := eventually_near_one hδ
  have hr : 0 < 1 / (2 * M) := by positivity
  have hsmall : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ Icc 0 l, 1 / 2 < 1 + ε * deriv δx x :=
    Filter.mem_of_superset (Metric.ball_mem_nhds 0 hr) hball
  have hdc : Continuous (deriv δx) := hδ.1.continuous_deriv le_rfl
  have hfac : ∀ ε, Continuous fun x => 1 + ε * deriv δx x := fun ε => continuous_const.add (continuous_const.mul hdc)
  refine ⟨⟨fun ε y => ν (Function.invFunOn (fun x => x + ε * δx x) (Icc 0 l) y) /
    (1 + ε * deriv δx (Function.invFunOn (fun x => x + ε * δx x) (Icc 0 l) y)), ?_⟩, ?_⟩
  · filter_upwards [hsmall] with ε hε x hx
    have hp : ∀ x ∈ Icc 0 l, 0 < 1 + ε * deriv δx x := fun x hx => by linarith [hε x hx]
    have h1 : Function.invFunOn (fun x => x + ε * δx x) (Icc 0 l) (x + ε * δx x) = x :=
      (strictMonoOn_displaced hδ hp).injOn.leftInvOn_invFunOn hx
    simp only [h1]
    exact div_mul_cancel₀ _ (hp x hx).ne'
  intro μ hμ
  -- the number of particles, the energy and the entropy of the displaced substance as integrals over the first positions
  have hnum : ∀ᶠ ε in 𝓝 0, ∀ a ∈ Icc 0 l, ∀ b ∈ Icc 0 l, ∫ y in (a + ε * δx a)..(b + ε * δx b), μ ε y = ∫ x in a..b, ν x := by
    filter_upwards [hsmall, hμ] with ε hε hμε a ha b hb
    rw [integral_displaced hδ (fun x hx => by linarith [hε x hx]) _ ha hb]
    refine intervalIntegral.integral_congr fun x hx => ?_
    have hx' : x ∈ Icc 0 l := uIcc_subset_Icc ha hb hx
    simp only [← hμε x hx', mul_comm]
  have hint : ∀ (g : ℝ → ℝ → ℝ), ∀ᶠ ε in 𝓝 0, ∫ y in (0 : ℝ)..l, g y (μ ε y) =
      ∫ x in (0 : ℝ)..l, (1 + ε * deriv δx x) * g (x + ε * δx x) (ν x / (1 + ε * deriv δx x)) := by
    intro g
    filter_upwards [hsmall, hμ] with ε hε hμε
    have hp : ∀ x ∈ Icc 0 l, 0 < 1 + ε * deriv δx x := fun x hx => by linarith [hε x hx]
    have h1 := integral_displaced hδ hp (fun y => g y (μ ε y)) h0l hll
    rw [hδ.2.1, hδ.2.2, mul_zero, add_zero, add_zero] at h1
    rw [h1]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [hu] at hx
    simp only [← hμε x hx, mul_div_cancel_right₀ _ (hp x hx).ne']
  have hνl : ContinuousOn (fun x => ν x * Real.log (ν x)) (Icc 0 l) := Real.continuous_mul_log.comp_continuousOn hν
  have hlog : ∀ ε ∈ Metric.ball (0 : ℝ) (1 / (2 * M)), ContinuousOn (fun x => ν x * Real.log (1 + ε * deriv δx x)) (Icc 0 l) := fun ε hε =>
    hν.mul ((hfac ε).continuousOn.log fun x hx => by linarith [hball ε hε x hx])
  have hS : ∀ᶠ ε in 𝓝 0, columnEntropy R N l (μ ε) - columnEntropy R N l ν =
      R / N * ∫ x in (0 : ℝ)..l, ν x * Real.log (1 + ε * deriv δx x) := by
    filter_upwards [hint fun _ m => m * Real.log m, Metric.ball_mem_nhds 0 hr] with ε hε hεb
    have h1 : ∫ x in (0 : ℝ)..l, (1 + ε * deriv δx x) * (ν x / (1 + ε * deriv δx x) * Real.log (ν x / (1 + ε * deriv δx x))) =
        (∫ x in (0 : ℝ)..l, ν x * Real.log (ν x)) - ∫ x in (0 : ℝ)..l, ν x * Real.log (1 + ε * deriv δx x) := by
      rw [← intervalIntegral.integral_sub (hνl.intervalIntegrable_of_Icc hl.le) ((hlog ε hεb).intervalIntegrable_of_Icc hl.le)]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [hu] at hx
      have hp : 1 + ε * deriv δx x ≠ 0 := by linarith [hball ε hεb x hx]
      rcases eq_or_ne (ν x) 0 with h0 | h0
      · simp [h0]
      · simp only [Real.log_div h0 hp]
        field_simp
    rw [columnEntropy, columnEntropy, hε, h1]
    ring
  have hSd : HasDerivAt (fun ε => columnEntropy R N l (μ ε)) (entropyVariation R N l ν δx) 0 := by
    have h1 := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0) (b := l)
      (F := fun ε x => ν x * Real.log (1 + ε * deriv δx x)) (F' := fun ε x => ν x * (deriv δx x / (1 + ε * deriv δx x)))
      (bound := fun x => |ν x| * (2 * M)) (Metric.ball_mem_nhds 0 hr)
      (Filter.mem_of_superset (Metric.ball_mem_nhds 0 hr) fun ε hε => by
        rw [mem_ofPred_eq, uIoc_of_le hl.le]
        exact ((hlog ε hε).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      ((hlog 0 (Metric.mem_ball_self hr)).intervalIntegrable_of_Icc hl.le)
      (by
        rw [uIoc_of_le hl.le]
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
        simp only [zero_mul, add_zero, div_one]
        exact (hν.mul hdc.continuousOn).mono Ioc_subset_Icc_self)
      (ae_of_all _ fun x hx ε hε => by
        rw [uIoc_of_le hl.le] at hx
        have h2 := hball ε hε x (Ioc_subset_Icc_self hx)
        rw [norm_mul, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < 1 + ε * deriv δx x)]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [div_le_iff₀ (by linarith)]
        nlinarith [hM x (Ioc_subset_Icc_self hx)])
      ((continuousOn_const.mul hν.abs).congr (fun x _ => mul_comm _ _) |>.intervalIntegrable_of_Icc hl.le)
      (ae_of_all _ fun x hx ε hε => by
        rw [uIoc_of_le hl.le] at hx
        have h2 := hball ε hε x (Ioc_subset_Icc_self hx)
        have h3 : HasDerivAt (fun ε => 1 + ε * deriv δx x) (deriv δx x) ε := by
          simpa using ((hasDerivAt_id' ε).mul_const (deriv δx x)).const_add 1
        exact (h3.log (by linarith)).const_mul _)).2
    have h2 := (h1.const_mul (R / N)).const_add (columnEntropy R N l ν)
    refine (h2.congr_of_eventuallyEq (hS.mono fun ε hε => by simp only [← hε]; ring)).congr_deriv ?_
    rw [entropyVariation, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ => by simp only [zero_mul, add_zero, div_one]; ring
  have hEd : HasDerivAt (fun ε => columnEnergy l K (μ ε)) (energyVariation l K ν δx) 0 := by
    obtain ⟨K', hK', hKe⟩ := exists_extension hl hK
    have hI : ∀ x, HasDerivAt (fun x => ∫ y in (0 : ℝ)..x, K' y) (K' x) x := fun x => (hK'.integral_hasStrictDerivAt 0 x).hasDerivAt
    have hIc : Continuous fun x => ∫ y in (0 : ℝ)..x, K' y := continuous_iff_continuousAt.2 fun x => (hI x).continuousAt
    have hKI : ∀ x ∈ Icc 0 l, ∫ y in (0 : ℝ)..x, K y = ∫ y in (0 : ℝ)..x, K' y := fun x hx =>
      intervalIntegral.integral_congr fun y hy => by
        rw [uIcc_of_le hx.1] at hy
        exact (hKe ⟨hy.1, hy.2.trans hx.2⟩).symm
    have hE : ∀ᶠ ε in 𝓝 0, columnEnergy l K (μ ε) = ∫ x in (0 : ℝ)..l, -(∫ y in (0 : ℝ)..(x + ε * δx x), K' y) * ν x := by
      filter_upwards [hint fun y m => -(∫ z in (0 : ℝ)..y, K' z) * m, hsmall] with ε hε hεs
      have h1 : columnEnergy l K (μ ε) = ∫ y in (0 : ℝ)..l, -(∫ z in (0 : ℝ)..y, K' z) * μ ε y :=
        intervalIntegral.integral_congr fun x hx => by
          rw [hu] at hx
          simp only [hKI x hx]
      rw [h1, hε]
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [hu] at hx
      have hp : 1 + ε * deriv δx x ≠ 0 := by linarith [hεs x hx]
      field_simp
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := l)).exists_bound_of_continuousOn hK'.continuousOn
    have hin : ∀ ε ∈ Metric.ball (0 : ℝ) (1 / (2 * M)), ∀ x ∈ Icc 0 l, x + ε * δx x ∈ Icc 0 l := fun ε hε x hx => by
      have hm := (strictMonoOn_displaced (ε := ε) hδ fun x hx => by linarith [hball ε hε x hx]).monotoneOn
      have h1 := hm h0l hx hx.1
      have h2 := hm hx hll hx.2
      simp only [hδ.2.1, hδ.2.2, mul_zero, add_zero] at h1 h2
      exact ⟨h1, h2⟩
    have hF : ∀ ε, ContinuousOn (fun x => -(∫ y in (0 : ℝ)..(x + ε * δx x), K' y) * ν x) (Icc 0 l) := fun ε =>
      (hIc.comp (continuous_id.add (continuous_const.mul hδ.1.continuous))).neg.continuousOn.mul hν
    have h1 := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume) (a := 0) (b := l)
      (F := fun ε x => -(∫ y in (0 : ℝ)..(x + ε * δx x), K' y) * ν x) (F' := fun ε x => -(K' (x + ε * δx x) * δx x) * ν x)
      (bound := fun x => B * |δx x| * |ν x|) (Metric.ball_mem_nhds 0 hr)
      (Filter.Eventually.of_forall fun ε => by
        rw [uIoc_of_le hl.le]
        exact ((hF ε).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
      ((hF 0).intervalIntegrable_of_Icc hl.le)
      (by
        rw [uIoc_of_le hl.le]
        refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioc
        exact ((((hK'.comp (continuous_id.add (continuous_const.mul hδ.1.continuous))).mul hδ.1.continuous).neg.continuousOn).mul hν).mono
          Ioc_subset_Icc_self)
      (ae_of_all _ fun x hx ε hε => by
        rw [uIoc_of_le hl.le] at hx
        rw [norm_mul, norm_neg, norm_mul, Real.norm_eq_abs (δx x), Real.norm_eq_abs (ν x)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hB _ (hin ε hε x (Ioc_subset_Icc_self hx))) (abs_nonneg _)) (abs_nonneg _))
      (((continuous_const.mul hδ.1.continuous.abs).continuousOn.mul hν.abs).intervalIntegrable_of_Icc hl.le)
      (ae_of_all _ fun x _ ε _ => by
        have h3 : HasDerivAt (fun ε => x + ε * δx x) (δx x) ε := by
          simpa using ((hasDerivAt_id' ε).mul_const (δx x)).const_add x
        exact (((hI (x + ε * δx x)).comp ε h3).neg).mul_const _)).2
    refine (h1.congr_of_eventuallyEq hE).congr_deriv ?_
    rw [energyVariation, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun x hx => ?_
    rw [hu] at hx
    simp only [zero_mul, add_zero, hKe hx]
    ring
  exact ⟨hnum, hS, hEd, hSd, hEd.sub (hSd.const_mul T)⟩

/-- `m lg m − m lg v − m + v ≥ 0` for `m ≥ 0`, `v > 0`, with equality only for `m = v`. -/
private lemma gap_nonneg {m v : ℝ} (hm : 0 ≤ m) (hv : 0 < v) :
    0 ≤ m * Real.log m - m * Real.log v - m + v ∧ (m * Real.log m - m * Real.log v - m + v = 0 → m = v) := by
  rcases hm.eq_or_lt with rfl | hm
  · simp only [zero_mul, sub_zero, zero_add]
    exact ⟨hv.le, fun h => h.symm⟩
  have h1 : m * Real.log m - m * Real.log v - m + v = m * (v / m - 1 - Real.log (v / m)) := by
    rw [Real.log_div hv.ne' hm.ne']
    field_simp
    ring
  rw [h1]
  refine ⟨mul_nonneg hm.le (sub_nonneg.2 (Real.log_le_sub_one_of_pos (div_pos hv hm))), fun h => ?_⟩
  by_contra hne
  have h2 := Real.log_lt_sub_one_of_pos (div_pos hv hm) fun h3 => hne ((div_eq_one_iff_eq hm.ne').1 h3).symm
  exact (mul_pos hm (sub_pos.2 h2)).ne' h

/-- A continuous function that is not negative on `[0, l]` and has the integral zero vanishes there. -/
private lemma eq_zero_of_integral {l : ℝ} (hl : 0 < l) {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 l)) (h0 : ∀ x ∈ Icc 0 l, 0 ≤ f x)
    (h : ∫ x in (0 : ℝ)..l, f x = 0) : ∀ x ∈ Icc 0 l, f x = 0 := by
  by_contra! hne
  obtain ⟨c, hc, hcne⟩ := hne
  have h1 := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (f := fun _ => 0) hl continuousOn_const hf
    (fun x hx => h0 x (Ioc_subset_Icc_self hx)) ⟨c, hc, (h0 c hc).lt_of_ne hcne.symm⟩
  rw [intervalIntegral.integral_zero, h] at h1
  exact h1.false

/-- The exponential solution of (1) has the least free energy for its number of particles, and is the only density that has it. -/
private lemma min_of_eq_exp {R T N l : ℝ} {K ν μ : ℝ → ℝ} (hR : 0 < R) (hT : 0 < T) (hN : 0 < N) (hl : 0 < l)
    (hK : ContinuousOn K (Icc 0 l)) (hν : ContinuousOn ν (Icc 0 l)) (hν0 : ∀ x ∈ Icc 0 l, 0 ≤ ν x)
    (he : ∀ x ∈ Icc 0 l, ν x = ν 0 * Real.exp (N / (R * T) * ∫ y in (0 : ℝ)..x, K y))
    (hμ : ContinuousOn μ (Icc 0 l)) (hμ0 : ∀ x ∈ Icc 0 l, 0 ≤ μ x) (hn : (∫ x in (0 : ℝ)..l, μ x) = ∫ x in (0 : ℝ)..l, ν x) :
    columnFreeEnergy R T N l K ν ≤ columnFreeEnergy R T N l K μ ∧
      (columnFreeEnergy R T N l K μ = columnFreeEnergy R T N l K ν → ∀ x ∈ Icc 0 l, μ x = ν x) := by
  have hu : uIcc 0 l = Icc 0 l := uIcc_of_le hl.le
  rcases (hν0 0 (left_mem_Icc.2 hl.le)).eq_or_lt with h0 | h0
  · have hνz : ∀ x ∈ Icc 0 l, ν x = 0 := fun x hx => by rw [he x hx, ← h0, zero_mul]
    have hμz := eq_zero_of_integral hl hμ hμ0 (hn.trans ((intervalIntegral.integral_congr (g := fun _ => 0) fun x hx =>
      hνz x (hu ▸ hx)).trans intervalIntegral.integral_zero))
    have h1 : columnFreeEnergy R T N l K ν = columnFreeEnergy R T N l K μ := by
      have hc : ∀ x ∈ uIcc 0 l, ν x = μ x := fun x hx => by rw [hνz x (hu ▸ hx), hμz x (hu ▸ hx)]
      rw [columnFreeEnergy, columnFreeEnergy, columnEnergy, columnEnergy, columnEntropy, columnEntropy,
        intervalIntegral.integral_congr (g := fun x => -(∫ y in (0 : ℝ)..x, K y) * μ x) fun x hx => by simp only [hc x hx],
        intervalIntegral.integral_congr (f := fun x => ν x * Real.log (ν x)) (g := fun x => μ x * Real.log (μ x))
          fun x hx => by simp only [hc x hx]]
    exact ⟨h1.le, fun _ x hx => by rw [hμz x hx, hνz x hx]⟩
  have hpos : ∀ x ∈ Icc 0 l, 0 < ν x := fun x hx => by rw [he x hx]; exact mul_pos h0 (Real.exp_pos _)
  have hW : ContinuousOn (fun x => ∫ y in (0 : ℝ)..x, K y) (Icc 0 l) :=
    hu ▸ intervalIntegral.continuousOn_primitive_interval (hu ▸ hK.integrableOn_Icc)
  have hml : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 l) → ContinuousOn (fun x => f x * Real.log (f x)) (Icc 0 l) := fun hf =>
    Real.continuous_mul_log.comp_continuousOn hf
  have hφ : ContinuousOn (fun x => μ x * Real.log (μ x) - μ x * Real.log (ν x) - μ x + ν x) (Icc 0 l) :=
    (((hml hμ).sub (hμ.mul (hν.log fun x hx => (hpos x hx).ne'))).sub hμ).add hν
  have hi : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 l) → IntervalIntegrable f volume 0 l := fun hf => hf.intervalIntegrable_of_Icc hl.le
  have hw : ∀ {f : ℝ → ℝ}, ContinuousOn f (Icc 0 l) → IntervalIntegrable (fun x => -(∫ y in (0 : ℝ)..x, K y) * f x) volume 0 l :=
    fun hf => hi (hW.neg.mul hf)
  have hgap : columnFreeEnergy R T N l K μ - columnFreeEnergy R T N l K ν =
      R * T / N * ∫ x in (0 : ℝ)..l, (μ x * Real.log (μ x) - μ x * Real.log (ν x) - μ x + ν x) := by
    have h1 : ∫ x in (0 : ℝ)..l, (μ x * Real.log (μ x) - μ x * Real.log (ν x) - μ x + ν x) =
        ∫ x in (0 : ℝ)..l, ((μ x * Real.log (μ x) - ν x * Real.log (ν x)) +
          N / (R * T) * (-(∫ y in (0 : ℝ)..x, K y) * μ x - -(∫ y in (0 : ℝ)..x, K y) * ν x) - (Real.log (ν 0) + 1) * (μ x - ν x)) := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      have h2 : Real.log (ν x) = Real.log (ν 0) + N / (R * T) * ∫ y in (0 : ℝ)..x, K y := by
        rw [he x (hu ▸ hx), Real.log_mul h0.ne' (Real.exp_ne_zero _), Real.log_exp]
      simp only [h2]
      ring
    rw [h1, intervalIntegral.integral_sub (((hi (hml hμ)).sub (hi (hml hν))).add (((hw hμ).sub (hw hν)).const_mul _))
        (((hi hμ).sub (hi hν)).const_mul _),
      intervalIntegral.integral_add ((hi (hml hμ)).sub (hi (hml hν))) (((hw hμ).sub (hw hν)).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_sub (hi (hml hμ)) (hi (hml hν)),
      intervalIntegral.integral_sub (hw hμ) (hw hν), intervalIntegral.integral_sub (hi hμ) (hi hν), hn,
      columnFreeEnergy, columnFreeEnergy, columnEnergy, columnEnergy, columnEntropy, columnEntropy]
    field_simp
    ring
  have hA : 0 < R * T / N := by positivity
  have hφ0 := fun x (hx : x ∈ Icc 0 l) => gap_nonneg (hμ0 x hx) (hpos x hx)
  refine ⟨sub_nonneg.1 (hgap ▸ mul_nonneg hA.le (intervalIntegral.integral_nonneg hl.le fun x hx => (hφ0 x hx).1)), fun h x hx => ?_⟩
  rw [h, sub_self, eq_comm, mul_eq_zero] at hgap
  exact (hφ0 x hx).2 (eq_zero_of_integral hl hφ (fun x hx => (hφ0 x hx).1) (hgap.resolve_left hA.ne') x hx)

/-- `EqColumnMinimum1905`. -/
theorem eqColumnMinimum1905 : EqColumnMinimum1905 := by
  intro R T N l K ν hR hT hN hl hK hν hν0
  have hu : uIcc 0 l = Icc 0 l := uIcc_of_le hl.le
  have hiff := variation_iff_exp hR hT hN hl hK hν
  refine ⟨hiff, ⟨fun h μ hμ hμ0 hn => (min_of_eq_exp hR hT hN hl hK hν hν0 (hiff.1 h) hμ hμ0 hn).1, fun h => hiff.2 ?_⟩,
    fun h μ hμ hμ0 hn => (min_of_eq_exp hR hT hN hl hK hν hν0 (hiff.1 h) hμ hμ0 hn).2⟩
  -- the exponential solution with the same number of particles
  have hW : ContinuousOn (fun x => Real.exp (N / (R * T) * ∫ y in (0 : ℝ)..x, K y)) (Icc 0 l) :=
    (continuousOn_const.mul (hu ▸ intervalIntegral.continuousOn_primitive_interval (hu ▸ hK.integrableOn_Icc))).rexp
  have hZ : 0 < ∫ x in (0 : ℝ)..l, Real.exp (N / (R * T) * ∫ y in (0 : ℝ)..x, K y) :=
    intervalIntegral.intervalIntegral_pos_of_pos (hW.intervalIntegrable_of_Icc hl.le) (fun x => Real.exp_pos _) hl
  set Z := ∫ x in (0 : ℝ)..l, Real.exp (N / (R * T) * ∫ y in (0 : ℝ)..x, K y)
  set c := (∫ x in (0 : ℝ)..l, ν x) / Z with hc
  have hc0 : 0 ≤ c := div_nonneg (intervalIntegral.integral_nonneg hl.le hν0) hZ.le
  have hsol : ContinuousOn (fun x => c * Real.exp (N / (R * T) * ∫ y in (0 : ℝ)..x, K y)) (Icc 0 l) := continuousOn_const.mul hW
  have hsol0 : ∀ x ∈ Icc 0 l, 0 ≤ c * Real.exp (N / (R * T) * ∫ y in (0 : ℝ)..x, K y) := fun x _ => mul_nonneg hc0 (Real.exp_pos _).le
  have hnum : (∫ x in (0 : ℝ)..l, c * Real.exp (N / (R * T) * ∫ y in (0 : ℝ)..x, K y)) = ∫ x in (0 : ℝ)..l, ν x := by
    rw [intervalIntegral.integral_const_mul, hc, div_mul_cancel₀ _ hZ.ne']
  have hmin := min_of_eq_exp hR hT hN hl hK hsol hsol0 (fun x _ => by simp) hν hν0 hnum.symm
  have heq := hmin.2 ((h _ hsol hsol0 hnum).antisymm hmin.1)
  intro x hx
  rw [heq x hx, heq 0 (left_mem_Icc.2 hl.le)]
  simp

end Einstein1905.Brownsche
