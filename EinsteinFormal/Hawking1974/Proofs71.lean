import EinsteinFormal.Hawking1974.Statements71
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Proofs for Kerr–Newman horizon identities (setting of black-hole mechanics, 1971–1973, and Hawking 1974), leg 71

Proves all three statements of `EinsteinFormal.Hawking1974.Statements71`:
* `eqSmarrAndChristodoulouRuffini`
* `eqFirstLawBlackHoleMechanics`
* `eqHawkingAreaTempAndLaws`
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Einstein1974.Hawking

open Einstein1963.Kerr (kerrOmegaH kerrIrreducibleMassSq)
open Einstein1916.ReissnerNordstrom (rnFactor)
open Filter Topology

/-! ## 1. Shared horizon algebraic helpers -/

private lemma bhRPlus_quad (M a Q : ℝ) (hsub : a ^ 2 + Q ^ 2 ≤ M ^ 2) :
    bhRPlus M a Q ^ 2 + a ^ 2 = 2 * M * bhRPlus M a Q - Q ^ 2 := by
  have hdisc : 0 ≤ M ^ 2 - a ^ 2 - Q ^ 2 := by linarith
  have hsq : Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2) ^ 2 = M ^ 2 - a ^ 2 - Q ^ 2 := Real.sq_sqrt hdisc
  unfold bhRPlus
  nlinarith [hsq]

private lemma bhRPlus_pos (M a Q : ℝ) (hM : 0 < M) :
    0 < bhRPlus M a Q := by
  unfold bhRPlus
  have : 0 ≤ Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2) := Real.sqrt_nonneg _
  linarith

private lemma bhRPlus_sq_add_a_sq_pos (M a Q : ℝ) (hM : 0 < M) :
    0 < bhRPlus M a Q ^ 2 + a ^ 2 := by
  have hr := bhRPlus_pos M a Q hM
  positivity

private lemma bhArea_pos (M a Q : ℝ) (hM : 0 < M) :
    0 < bhArea M a Q := by
  unfold bhArea
  have hden := bhRPlus_sq_add_a_sq_pos M a Q hM
  have hpi := Real.pi_pos
  positivity

private lemma bhSurfaceGravity_eq (M a Q : ℝ) :
    bhSurfaceGravity M a Q = Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2) / (bhRPlus M a Q ^ 2 + a ^ 2) := by
  unfold bhSurfaceGravity
  have hnum : bhRPlus M a Q - bhRMinus M a Q = 2 * Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2) := by
    unfold bhRPlus bhRMinus; ring
  rw [hnum, mul_div_mul_left _ _ two_ne_zero]

/-! ## 2. Christodoulou–Ruffini mass identity and Smarr (1973) formula -/

theorem eqSmarrAndChristodoulouRuffini : EqSmarrAndChristodoulouRuffini := by
  refine ⟨?_, ?_, ?_⟩
  · intro M a Q hM hsub
    have hdisc : 0 ≤ M ^ 2 - a ^ 2 - Q ^ 2 := by linarith
    have hsq : Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2) ^ 2 = M ^ 2 - a ^ 2 - Q ^ 2 := Real.sq_sqrt hdisc
    have hquad := bhRPlus_quad M a Q hsub
    have hden_pos := bhRPlus_sq_add_a_sq_pos M a Q hM
    have hA_pos := bhArea_pos M a Q hM
    have hpi := Real.pi_pos
    have hcr : crMass (bhArea M a Q) (M * a) Q = M := by
      unfold crMass bhArea
      have harg : ((4 * Real.pi * (bhRPlus M a Q ^ 2 + a ^ 2) + 4 * Real.pi * Q ^ 2) ^ 2 +
            64 * Real.pi ^ 2 * (M * a) ^ 2) /
          (16 * Real.pi * (4 * Real.pi * (bhRPlus M a Q ^ 2 + a ^ 2))) = M ^ 2 := by
        have hstep : 4 * Real.pi * (bhRPlus M a Q ^ 2 + a ^ 2) + 4 * Real.pi * Q ^ 2 =
            8 * Real.pi * M * bhRPlus M a Q := by
          rw [hquad]; ring
        rw [hstep]
        field_simp [hpi.ne', hden_pos.ne']
        ring
      rw [harg, Real.sqrt_sq hM.le]
    have hsmarr : bhSurfaceGravity M a Q * bhArea M a Q / (4 * Real.pi) +
        2 * bhOmegaH M a Q * (M * a) + bhPhiH M a Q * Q = M := by
      rw [bhSurfaceGravity_eq]
      unfold bhArea bhOmegaH bhPhiH
      have hdel : Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2) = bhRPlus M a Q - M := by
        unfold bhRPlus; ring
      rw [hdel]
      field_simp [hpi.ne', hden_pos.ne']
      nlinarith [hquad]
    have hA_le : bhArea M a Q ≤ 16 * Real.pi * M ^ 2 := by
      unfold bhArea
      have hsq_le : Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2) ≤ M := by
        have h1 : M ^ 2 - a ^ 2 - Q ^ 2 ≤ M ^ 2 := by nlinarith [sq_nonneg a, sq_nonneg Q]
        exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hM.le)
      have hrP_le : bhRPlus M a Q ≤ 2 * M := by unfold bhRPlus; linarith
      have hbound : bhRPlus M a Q ^ 2 + a ^ 2 ≤ 4 * M ^ 2 := by
        rw [hquad]
        nlinarith [sq_nonneg Q]
      nlinarith [hpi]
    have hA_eq_iff : bhArea M a Q = 16 * Real.pi * M ^ 2 ↔ a = 0 ∧ Q = 0 := by
      constructor
      · intro heq
        unfold bhArea at heq
        have hval : bhRPlus M a Q ^ 2 + a ^ 2 = 4 * M ^ 2 := by nlinarith [hpi]
        rw [hquad] at hval
        have hsq_le : Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2) ≤ M := by
          have h1 : M ^ 2 - a ^ 2 - Q ^ 2 ≤ M ^ 2 := by nlinarith [sq_nonneg a, sq_nonneg Q]
          exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hM.le)
        have hrP_le : bhRPlus M a Q ≤ 2 * M := by unfold bhRPlus; linarith
        have hQ0 : Q ^ 2 = 0 := by nlinarith [sq_nonneg Q]
        have hrP_eq : bhRPlus M a Q = 2 * M := by nlinarith [hQ0]
        have hsq_eq : Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2) = M := by unfold bhRPlus at hrP_eq; linarith
        have ha0 : a ^ 2 = 0 := by
          have : Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2) ^ 2 = M ^ 2 := by rw [hsq_eq]
          linarith [hsq, hQ0]
        exact ⟨sq_eq_zero_iff.mp ha0, sq_eq_zero_iff.mp hQ0⟩
      · rintro ⟨rfl, rfl⟩
        unfold bhArea bhRPlus
        simp [Real.sqrt_sq hM.le]
        ring
    exact ⟨hquad, hden_pos, hA_pos, hcr, hsmarr, hA_le, hA_eq_iff⟩
  · intro M a hM ha2
    have hsub : a ^ 2 + 0 ^ 2 ≤ M ^ 2 := by linarith
    have hquad := bhRPlus_quad M a 0 hsub
    have hrP_eq : bhRPlus M a 0 = M + Real.sqrt (M ^ 2 - a ^ 2) := by
      unfold bhRPlus; ring_nf
    refine ⟨?_, ?_, ?_⟩
    · unfold bhArea kerrIrreducibleMassSq
      rw [hquad, hrP_eq]
      ring
    · unfold bhOmegaH kerrOmegaH
      rw [hquad, hrP_eq]
      ring_nf
    · simp [bhPhiH]
  · intro M Q hM hQ2
    have hsub : 0 ^ 2 + Q ^ 2 ≤ M ^ 2 := by linarith
    have hquad := bhRPlus_quad M 0 Q hsub
    have hrP_pos := bhRPlus_pos M 0 Q hM
    refine ⟨?_, ?_, ?_⟩
    · unfold rnFactor
      field_simp [hrP_pos.ne']
      linarith [hquad]
    · simp [bhOmegaH]
    · unfold bhPhiH
      field_simp [hrP_pos.ne']
      ring

/-! ## 3. Differential of the Christodoulou–Ruffini mass formula (exact multivariate `HasFDerivAt`) -/

set_option maxHeartbeats 1000000 in
theorem eqFirstLawBlackHoleMechanics : EqFirstLawBlackHoleMechanics := by
  intro M a Q hM hsub
  have hpi := Real.pi_pos
  have hquad := bhRPlus_quad M a Q hsub
  have hden_pos := bhRPlus_sq_add_a_sq_pos M a Q hM
  have hA_pos := bhArea_pos M a Q hM
  set rP := bhRPlus M a Q
  set A := bhArea M a Q
  set J := M * a
  set v₀ : Fin 3 → ℝ := ![A, J, Q]
  have hv0 : v₀ 0 = A := rfl
  have hv1 : v₀ 1 = J := rfl
  have hv2 : v₀ 2 = Q := rfl
  have hA_eq : A = 4 * Real.pi * (rP ^ 2 + a ^ 2) := rfl
  have hA_plus_Q : A + 4 * Real.pi * Q ^ 2 = 8 * Real.pi * M * rP := by
    rw [hA_eq, hquad]; ring
  let g : (Fin 3 → ℝ) → ℝ := fun v =>
    ((v 0 + 4 * Real.pi * v 2 ^ 2) ^ 2 + 64 * Real.pi ^ 2 * v 1 ^ 2) / (16 * Real.pi * v 0)
  have hg_v0 : g v₀ = M ^ 2 := by
    dsimp only [g]
    rw [hv0, hv1, hv2, hA_plus_Q, hA_eq]
    field_simp [hpi.ne', hden_pos.ne']
    ring
  have hg_pos : 0 < g v₀ := by rw [hg_v0]; positivity
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (0 : Fin 3)
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (1 : Fin 3)
  let p2 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (2 : Fin 3)
  have h0 : HasFDerivAt (fun v : Fin 3 → ℝ => v 0) p0 v₀ := p0.hasFDerivAt
  have h1 : HasFDerivAt (fun v : Fin 3 → ℝ => v 1) p1 v₀ := p1.hasFDerivAt
  have h2 : HasFDerivAt (fun v : Fin 3 → ℝ => v 2) p2 v₀ := p2.hasFDerivAt
  have h2sq : HasFDerivAt (fun v : Fin 3 → ℝ => v 2 ^ 2) ((2 * Q) • p2) v₀ := by
    convert h2.pow 2 using 1
    rw [hv2]; ext δ; simp
  have h1sq : HasFDerivAt (fun v : Fin 3 → ℝ => v 1 ^ 2) ((2 * J) • p1) v₀ := by
    convert h1.pow 2 using 1
    rw [hv1]; ext δ; simp
  have hu : HasFDerivAt (fun v : Fin 3 → ℝ => v 0 + 4 * Real.pi * v 2 ^ 2)
      (p0 + (8 * Real.pi * Q) • p2) v₀ := by
    convert h0.add (h2sq.const_mul (4 * Real.pi)) using 1
    ext δ; simp; ring
  have husq : HasFDerivAt (fun v : Fin 3 → ℝ => (v 0 + 4 * Real.pi * v 2 ^ 2) ^ 2)
      ((2 * (A + 4 * Real.pi * Q ^ 2)) • (p0 + (8 * Real.pi * Q) • p2)) v₀ := by
    convert hu.pow 2 using 1
    rw [hv0, hv2]; ext δ; simp; ring
  have hnum : HasFDerivAt (fun v : Fin 3 → ℝ => (v 0 + 4 * Real.pi * v 2 ^ 2) ^ 2 + 64 * Real.pi ^ 2 * v 1 ^ 2)
      ((2 * (A + 4 * Real.pi * Q ^ 2)) • (p0 + (8 * Real.pi * Q) • p2) + (128 * Real.pi ^ 2 * J) • p1) v₀ := by
    convert husq.add (h1sq.const_mul (64 * Real.pi ^ 2)) using 1
    ext δ; simp; ring
  have hden : HasFDerivAt (fun v : Fin 3 → ℝ => 16 * Real.pi * v 0) ((16 * Real.pi) • p0) v₀ :=
    h0.const_mul (16 * Real.pi)
  have hden_ne : 16 * Real.pi * v₀ 0 ≠ 0 := by rw [hv0]; positivity
  have hinv_den : HasFDerivAt (fun v : Fin 3 → ℝ => (16 * Real.pi * v 0)⁻¹)
      ((-1 / (16 * Real.pi * v₀ 0) ^ 2) • ((16 * Real.pi) • p0)) v₀ :=
    ((hasDerivAt_id' (16 * Real.pi * v₀ 0)).inv hden_ne).comp_hasFDerivAt v₀ hden
  have hmul := hnum.mul hinv_den
  have hg_eq : g = (fun v => (v 0 + 4 * Real.pi * v 2 ^ 2) ^ 2 + 64 * Real.pi ^ 2 * v 1 ^ 2) *
      (fun v => (16 * Real.pi * v 0)⁻¹) := by
    funext v; simp [g, div_eq_mul_inv]
  rw [← hg_eq] at hmul
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt (g v₀))) (g v₀) :=
    Real.hasDerivAt_sqrt hg_pos.ne'
  have hcomp := hsqrt.comp_hasFDerivAt v₀ hmul
  have hfderiv : HasFDerivAt crMassVec (firstLawLinearMap M a Q) v₀ := by
    change HasFDerivAt (Real.sqrt ∘ g) (firstLawLinearMap M a Q) v₀
    convert hcomp using 1
    ext δ
    rw [hg_v0, Real.sqrt_sq hM.le]
    simp only [firstLawLinearMap, p0, p1, p2, _root_.add_apply, _root_.sub_apply,
      _root_.smul_apply, ContinuousLinearMap.proj_apply,
      smul_eq_mul, hv0, hv1, hv2]
    rw [bhSurfaceGravity_eq]
    have hdel : Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2) = rP - M := by
      dsimp only [rP]; unfold bhRPlus; ring
    rw [hdel, hA_plus_Q, hA_eq]
    unfold bhOmegaH bhPhiH
    dsimp only [J, rP]
    have hden_ne : bhRPlus M a Q ^ 2 + a ^ 2 ≠ 0 := hden_pos.ne'
    field_simp [hpi.ne', hM.ne', hden_ne]
    ring
  refine ⟨hfderiv, ?_, ?_, ?_⟩
  · intro δA δJ δQ
    simp [firstLawLinearMap]
  · intro hbar kB lP hhb hkB hlP
    unfold bhHawkingTemp
    rw [hlP]
    field_simp [hpi.ne', hkB.ne', hhb.ne']
    ring
  · intro hstrict
    have hκ_pos : 0 < bhSurfaceGravity M a Q := by
      rw [bhSurfaceGravity_eq]
      exact div_pos (Real.sqrt_pos.mpr (by linarith)) hden_pos
    have hcoeff_pos : 0 < bhSurfaceGravity M a Q / (8 * Real.pi) := by positivity
    refine ⟨hκ_pos, fun δA δJ δQ => ?_⟩
    have hdiff : firstLawLinearMap M a Q ![δA, δJ, δQ] - bhOmegaH M a Q * δJ - bhPhiH M a Q * δQ =
        (bhSurfaceGravity M a Q / (8 * Real.pi)) * δA := by
      simp [firstLawLinearMap]; ring
    dsimp only
    rw [hdiff]
    exact ⟨mul_nonneg_iff_of_pos_left hcoeff_pos,
      ⟨fun h0 => (mul_eq_zero.mp h0).resolve_left hcoeff_pos.ne', fun h0 => by rw [h0, mul_zero]⟩⟩

/-! ## 4. Hawking (1971) merger bound assuming area increase, Hawking (1974) temperature & extremal `κ = 0` -/

theorem eqHawkingAreaTempAndLaws : EqHawkingAreaTempAndLaws := by
  have hpi := Real.pi_pos
  have hA_schw : ∀ M : ℝ, 0 < M → bhArea M 0 0 = 16 * Real.pi * M ^ 2 := by
    intro M hM
    unfold bhArea bhRPlus
    simp [Real.sqrt_sq hM.le]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro M₁ M₂ Mf af Qf hM₁ hM₂ hMf hsub harea
    have hA1 := hA_schw M₁ hM₁
    have hA2 := hA_schw M₂ hM₂
    have hAf_le : bhArea Mf af Qf ≤ 16 * Real.pi * Mf ^ 2 :=
      (eqSmarrAndChristodoulouRuffini.1 Mf af Qf hMf hsub).2.2.2.2.2.1
    have hsq_le : M₁ ^ 2 + M₂ ^ 2 ≤ Mf ^ 2 := by nlinarith [hA1, hA2, hAf_le, harea, hpi]
    have hMf_ge : Real.sqrt (M₁ ^ 2 + M₂ ^ 2) ≤ Mf := by
      calc Real.sqrt (M₁ ^ 2 + M₂ ^ 2)
          ≤ Real.sqrt (Mf ^ 2) := Real.sqrt_le_sqrt hsq_le
        _ = Mf := Real.sqrt_sq hMf.le
    have hsum_pos : 0 < M₁ + M₂ := by linarith
    have heff1 : (M₁ + M₂ - Mf) / (M₁ + M₂) ≤ 1 - Real.sqrt (M₁ ^ 2 + M₂ ^ 2) / (M₁ + M₂) := by
      have hrew : (M₁ + M₂ - Mf) / (M₁ + M₂) = 1 - Mf / (M₁ + M₂) := by
        field_simp [hsum_pos.ne']
      rw [hrew]
      have hdiv : Real.sqrt (M₁ ^ 2 + M₂ ^ 2) / (M₁ + M₂) ≤ Mf / (M₁ + M₂) :=
        div_le_div_of_nonneg_right hMf_ge hsum_pos.le
      linarith
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr two_pos
    have hsqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hcs : 1 / Real.sqrt 2 ≤ Real.sqrt (M₁ ^ 2 + M₂ ^ 2) / (M₁ + M₂) := by
      rw [div_le_div_iff₀ hsqrt2_pos hsum_pos]
      have hsq_cs : (M₁ + M₂) ^ 2 ≤ (Real.sqrt 2 * Real.sqrt (M₁ ^ 2 + M₂ ^ 2)) ^ 2 := by
        have hrhs : (Real.sqrt 2 * Real.sqrt (M₁ ^ 2 + M₂ ^ 2)) ^ 2 = 2 * (M₁ ^ 2 + M₂ ^ 2) := by
          rw [mul_pow, hsqrt2_sq, Real.sq_sqrt (by positivity)]
        rw [hrhs]
        nlinarith [sq_nonneg (M₁ - M₂)]
      have hpos_prod : 0 < Real.sqrt 2 * Real.sqrt (M₁ ^ 2 + M₂ ^ 2) := by positivity
      nlinarith [hsq_cs, hpos_prod]
    have hnum : 1 - 1 / Real.sqrt 2 < 293 / 1000 := by
      have hlt : 707 / 1000 < 1 / Real.sqrt 2 := by
        rw [div_lt_div_iff₀ (by norm_num) hsqrt2_pos]
        nlinarith [hsqrt2_sq]
      linarith
    exact ⟨hMf_ge, heff1, by linarith, hnum⟩
  · intro hbar kB lP M hhb hkB hlP hM
    have hA := hA_schw M hM
    have hκ : bhSurfaceGravity M 0 0 = 1 / (4 * M) := by
      rw [bhSurfaceGravity_eq]
      unfold bhRPlus
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, add_zero,
        Real.sqrt_sq hM.le]
      field_simp [hM.ne']
      ring
    have hS : bhEntropy kB lP M 0 0 = 4 * Real.pi * kB * M ^ 2 / lP ^ 2 := by
      unfold bhEntropy
      rw [hA]
      field_simp [hlP.ne']
      ring
    have hT : bhHawkingTemp hbar kB M 0 0 = hbar / (8 * Real.pi * kB * M) := by
      unfold bhHawkingTemp
      rw [hκ]
      field_simp [hpi.ne', hkB.ne', hM.ne']
      ring
    have hT_pos : 0 < bhHawkingTemp hbar kB M 0 0 := by rw [hT]; positivity
    have hT_deriv : HasDerivAt (fun m => bhHawkingTemp hbar kB m 0 0)
        (-(hbar / (8 * Real.pi * kB * M ^ 2))) M := by
      have hrew : (fun m => bhHawkingTemp hbar kB m 0 0) =ᶠ[nhds M]
          fun m => (hbar / (8 * Real.pi * kB)) * m⁻¹ := by
        filter_upwards [Ioi_mem_nhds hM] with m hm
        change 0 < m at hm
        have hκm : bhSurfaceGravity m 0 0 = 1 / (4 * m) := by
          rw [bhSurfaceGravity_eq]
          unfold bhRPlus
          simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero, add_zero,
            Real.sqrt_sq hm.le]
          field_simp [hm.ne']
          ring
        unfold bhHawkingTemp
        rw [hκm]
        field_simp [hpi.ne', hkB.ne', hm.ne']
        ring
      refine HasDerivAt.congr_of_eventuallyEq ?_ hrew
      have hinv : HasDerivAt (fun m : ℝ => m⁻¹) (-1 / M ^ 2) M := (hasDerivAt_id' M).inv hM.ne'
      convert hinv.const_mul (hbar / (8 * Real.pi * kB)) using 1
      field_simp [hpi.ne', hkB.ne', hM.ne']
    have hneg : -(hbar / (8 * Real.pi * kB * M ^ 2)) < 0 := by
      have : 0 < hbar / (8 * Real.pi * kB * M ^ 2) := by positivity
      linarith
    exact ⟨hA, hκ, hS, hT, hT_pos, hT_deriv, hneg⟩
  · intro hbar kB M a Q hhb hkB hM
    have hden_pos := bhRPlus_sq_add_a_sq_pos M a Q hM
    constructor
    · intro hstrict
      have hκ_pos : 0 < bhSurfaceGravity M a Q := by
        rw [bhSurfaceGravity_eq]
        exact div_pos (Real.sqrt_pos.mpr (by linarith)) hden_pos
      have hT_pos : 0 < bhHawkingTemp hbar kB M a Q := by
        unfold bhHawkingTemp; positivity
      exact ⟨hκ_pos, hT_pos⟩
    · intro hext
      have hdisc0 : M ^ 2 - a ^ 2 - Q ^ 2 = 0 := by linarith
      have hκ0 : bhSurfaceGravity M a Q = 0 := by
        rw [bhSurfaceGravity_eq, hdisc0, Real.sqrt_zero, zero_div]
      have hT0 : bhHawkingTemp hbar kB M a Q = 0 := by
        unfold bhHawkingTemp; rw [hκ0]; ring
      have hA_ext : bhArea M a Q = 4 * Real.pi * (M ^ 2 + a ^ 2) := by
        unfold bhArea bhRPlus
        rw [hdisc0, Real.sqrt_zero, add_zero]
      exact ⟨hκ0, hT0, hA_ext, by rw [hA_ext]; positivity⟩

end Einstein1974.Hawking
