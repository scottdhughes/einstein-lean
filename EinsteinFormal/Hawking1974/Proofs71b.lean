import EinsteinFormal.Hawking1974.Statements71b
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Proofs for Kerr–Newman spin-charge area bound and Penrose functional monotonicity, leg 71b

Proves both statements of `EinsteinFormal.Hawking1974.Statements71b`:
* `eqKerrNewmanAreaSpinChargeIdentity`
* `eqKerrNewmanPenroseMonotonicityAndEMTailShift`
-/

set_option autoImplicit false

namespace Einstein1974.Hawking

/-! ## 1. Helper lemmas on Kerr–Newman horizon quantities and `knExtremalArea` -/

private lemma knExtremalArea_nonneg (J Q : ℝ) : 0 ≤ knExtremalArea J Q := by
  unfold knExtremalArea
  have hpi : 0 < Real.pi := Real.pi_pos
  positivity

private lemma knExtremalArea_sq (J Q : ℝ) :
    knExtremalArea J Q ^ 2 = 16 * Real.pi ^ 2 * (Q ^ 4 + 4 * J ^ 2) := by
  unfold knExtremalArea
  have hnn : 0 ≤ Q ^ 4 + 4 * J ^ 2 := by positivity
  calc (4 * Real.pi * Real.sqrt (Q ^ 4 + 4 * J ^ 2)) ^ 2
      = 16 * Real.pi ^ 2 * Real.sqrt (Q ^ 4 + 4 * J ^ 2) ^ 2 := by ring
    _ = 16 * Real.pi ^ 2 * (Q ^ 4 + 4 * J ^ 2) := by rw [Real.sq_sqrt hnn]

private lemma bhRPlus_pos' (M a Q : ℝ) (hM : 0 < M) : 0 < bhRPlus M a Q := by
  unfold bhRPlus
  have : 0 ≤ Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2) := Real.sqrt_nonneg _
  linarith

private lemma bhArea_pos' (M a Q : ℝ) (hM : 0 < M) : 0 < bhArea M a Q := by
  unfold bhArea
  have hr := bhRPlus_pos' M a Q hM
  have hpi := Real.pi_pos
  positivity

private lemma bhSurfaceGravity_eq' (M a Q : ℝ) :
    bhSurfaceGravity M a Q = Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2) / (bhRPlus M a Q ^ 2 + a ^ 2) := by
  unfold bhSurfaceGravity
  have hnum : bhRPlus M a Q - bhRMinus M a Q = 2 * Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2) := by
    unfold bhRPlus bhRMinus; ring
  rw [hnum, mul_div_mul_left _ _ two_ne_zero]

/-! ## 2. Proof of `EqKerrNewmanAreaSpinChargeIdentity` -/

theorem eqKerrNewmanAreaSpinChargeIdentity : EqKerrNewmanAreaSpinChargeIdentity := by
  intro M a Q hM hsub
  have hpi : 0 < Real.pi := Real.pi_pos
  have hdisc : 0 ≤ M ^ 2 - a ^ 2 - Q ^ 2 := by linarith
  set s := Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2) with hs_def
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = M ^ 2 - a ^ 2 - Q ^ 2 := Real.sq_sqrt hdisc
  have hQ_sq : Q ^ 2 = M ^ 2 - a ^ 2 - s ^ 2 := by linarith
  have hQ_pow4 : Q ^ 4 = (M ^ 2 - a ^ 2 - s ^ 2) ^ 2 := by
    calc Q ^ 4 = (Q ^ 2) ^ 2 := by ring
      _ = (M ^ 2 - a ^ 2 - s ^ 2) ^ 2 := by rw [hQ_sq]
  have hr_eq : bhRPlus M a Q = M + s := rfl
  have hden_pos : 0 < bhRPlus M a Q ^ 2 + a ^ 2 := by
    have hr := bhRPlus_pos' M a Q hM
    positivity
  have hA_pos : 0 < bhArea M a Q := bhArea_pos' M a Q hM
  have hfact_raw :
      bhArea M a Q ^ 2 - 16 * Real.pi ^ 2 * (Q ^ 4 + 4 * (M * a) ^ 2) =
        16 * Real.pi * M * s * bhArea M a Q := by
    unfold bhArea
    rw [hr_eq, hQ_pow4]
    ring
  have hfact1 :
      bhArea M a Q ^ 2 - knExtremalArea (M * a) Q ^ 2 =
        16 * Real.pi * M * s * bhArea M a Q := by
    rw [knExtremalArea_sq]
    exact hfact_raw
  have hfact2 :
      bhArea M a Q ^ 2 - 16 * Real.pi ^ 2 * (Q ^ 4 + 4 * (M * a) ^ 2) =
        4 * M * bhSurfaceGravity M a Q * bhArea M a Q ^ 2 := by
    rw [hfact_raw, bhSurfaceGravity_eq']
    unfold bhArea
    rw [← hs_def]
    field_simp [hden_pos.ne']
    ring
  have hExt_nn : 0 ≤ knExtremalArea (M * a) Q := knExtremalArea_nonneg (M * a) Q
  have hdiff_nn : 0 ≤ bhArea M a Q ^ 2 - knExtremalArea (M * a) Q ^ 2 := by
    rw [hfact1]
    positivity
  have hExt_le_A : knExtremalArea (M * a) Q ≤ bhArea M a Q := by
    nlinarith [hdiff_nn, hExt_nn, hA_pos]
  have hA_le_Schw : bhArea M a Q ≤ 16 * Real.pi * M ^ 2 := by
    unfold bhArea
    have hs_le_M : s ≤ M := by
      have h1 : M ^ 2 - a ^ 2 - Q ^ 2 ≤ M ^ 2 := by nlinarith [sq_nonneg a, sq_nonneg Q]
      exact (Real.sqrt_le_sqrt h1).trans_eq (Real.sqrt_sq hM.le)
    have hquad : (M + s) ^ 2 + a ^ 2 = 2 * M * (M + s) - Q ^ 2 := by linarith [hs_sq]
    have hbound : bhRPlus M a Q ^ 2 + a ^ 2 ≤ 4 * M ^ 2 := by
      rw [hr_eq, hquad]
      nlinarith [sq_nonneg Q, hs_le_M]
    nlinarith [hpi]
  have heq_iff : bhArea M a Q = knExtremalArea (M * a) Q ↔ a ^ 2 + Q ^ 2 = M ^ 2 := by
    constructor
    · intro hEq
      have hzero : 16 * Real.pi * M * s * bhArea M a Q = 0 := by
        rw [← hfact1, hEq, sub_self]
      have hcoeff_pos : 0 < 16 * Real.pi * M * bhArea M a Q := by positivity
      have hs0 : s = 0 := by nlinarith
      have hsq0 : M ^ 2 - a ^ 2 - Q ^ 2 = 0 := by
        rw [← hs_sq, hs0]; norm_num
      linarith
    · intro hExtEq
      have hs0 : s = 0 := by
        rw [hs_def]
        have : M ^ 2 - a ^ 2 - Q ^ 2 = 0 := by linarith
        rw [this, Real.sqrt_zero]
      have hsq_eq : bhArea M a Q ^ 2 = knExtremalArea (M * a) Q ^ 2 := by
        have : bhArea M a Q ^ 2 - knExtremalArea (M * a) Q ^ 2 = 0 := by
          rw [hfact1, hs0]; ring
        linarith
      nlinarith [hsq_eq, hExt_nn, hA_pos]
  have hlt_iff : knExtremalArea (M * a) Q < bhArea M a Q ↔ a ^ 2 + Q ^ 2 < M ^ 2 := by
    constructor
    · intro hlt
      have hne : bhArea M a Q ≠ knExtremalArea (M * a) Q := ne_of_gt hlt
      have hne_sub : a ^ 2 + Q ^ 2 ≠ M ^ 2 := mt heq_iff.mpr hne
      exact lt_of_le_of_ne hsub hne_sub
    · intro hlt
      have hne_sub : a ^ 2 + Q ^ 2 ≠ M ^ 2 := ne_of_lt hlt
      have hne : bhArea M a Q ≠ knExtremalArea (M * a) Q := mt heq_iff.mp hne_sub
      exact lt_of_le_of_ne hExt_le_A hne.symm
  exact ⟨hfact1, hfact2, hExt_le_A, hA_le_Schw, heq_iff, hlt_iff⟩

/-! ## 3. Proof of `EqKerrNewmanPenroseMonotonicityAndEMTailShift` -/

private lemma knPenroseRHS_eq_div (A J Q : ℝ) (hA : 0 < A) :
    knPenroseRHS A J Q =
      ((A + 4 * Real.pi * Q ^ 2) ^ 2 + 64 * Real.pi ^ 2 * J ^ 2) / (16 * Real.pi * A) := by
  unfold knPenroseRHS
  have hpi : 0 < Real.pi := Real.pi_pos
  field_simp [hpi.ne', hA.ne']
  ring

private lemma knPenroseRHS_sub_min (A J Q : ℝ) (hA : 0 < A) :
    knPenroseRHS A J Q - knPenroseMinMassSq J Q =
      (A - knExtremalArea J Q) ^ 2 / (16 * Real.pi * A) := by
  unfold knPenroseRHS knPenroseMinMassSq knExtremalArea
  have hpi : 0 < Real.pi := Real.pi_pos
  have hnn : 0 ≤ Q ^ 4 + 4 * J ^ 2 := by positivity
  set R := Real.sqrt (Q ^ 4 + 4 * J ^ 2)
  have hR_sq : R ^ 2 = Q ^ 4 + 4 * J ^ 2 := Real.sq_sqrt hnn
  field_simp [hpi.ne', hA.ne']
  rw [← hR_sq]
  ring

private lemma knPenroseRHS_diff (A₁ A₂ J Q : ℝ) (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) :
    knPenroseRHS A₂ J Q - knPenroseRHS A₁ J Q =
      (A₂ - A₁) * (A₁ * A₂ - knExtremalArea J Q ^ 2) / (16 * Real.pi * A₁ * A₂) := by
  rw [knExtremalArea_sq]
  unfold knPenroseRHS
  have hpi : 0 < Real.pi := Real.pi_pos
  field_simp [hpi.ne', hA₁.ne', hA₂.ne']
  ring

theorem eqKerrNewmanPenroseMonotonicityAndEMTailShift : EqKerrNewmanPenroseMonotonicityAndEMTailShift := by
  have hpi : 0 < Real.pi := Real.pi_pos
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part (1): nonnegativity, crMass^2 = knPenroseRHS, HasDerivAt, and global minimum
    intro A J Q hA
    have hnn : 0 ≤ knPenroseRHS A J Q := by
      rw [knPenroseRHS_eq_div A J Q hA]
      positivity
    have hcr_sq : crMass A J Q ^ 2 = knPenroseRHS A J Q := by
      unfold crMass
      rw [← knPenroseRHS_eq_div A J Q hA, Real.sq_sqrt hnn]
    have hd1 : HasDerivAt (fun α : ℝ => α / (16 * Real.pi)) (1 / (16 * Real.pi)) A := by
      simpa using (hasDerivAt_id A).div_const (16 * Real.pi)
    have hd2 : HasDerivAt (fun _ : ℝ => Q ^ 2 / 2) 0 A := hasDerivAt_const A (Q ^ 2 / 2)
    have hd3 : HasDerivAt (fun α : ℝ => Real.pi * (Q ^ 4 + 4 * J ^ 2) / α)
        (-(Real.pi * (Q ^ 4 + 4 * J ^ 2)) / A ^ 2) A := by
      have hinv : HasDerivAt (fun α : ℝ => α⁻¹) (-(A ^ 2)⁻¹) A := hasDerivAt_inv hA.ne'
      have hmul := hinv.const_mul (Real.pi * (Q ^ 4 + 4 * J ^ 2))
      convert hmul using 1
      · funext α; rw [div_eq_mul_inv]
      · ring
    have hderiv_raw := (hd1.add hd2).add hd3
    have hfn : (fun α => knPenroseRHS α J Q) =
        (((fun α => α / (16 * Real.pi)) + fun _ => Q ^ 2 / 2) +
          fun α => Real.pi * (Q ^ 4 + 4 * J ^ 2) / α) := by
      funext α; rfl
    have hval : 1 / (16 * Real.pi) + 0 + -(Real.pi * (Q ^ 4 + 4 * J ^ 2)) / A ^ 2 =
        (A ^ 2 - 16 * Real.pi ^ 2 * (Q ^ 4 + 4 * J ^ 2)) / (16 * Real.pi * A ^ 2) := by
      field_simp [hpi.ne', hA.ne']
      ring
    have hderiv : HasDerivAt (fun α => knPenroseRHS α J Q)
        ((A ^ 2 - 16 * Real.pi ^ 2 * (Q ^ 4 + 4 * J ^ 2)) / (16 * Real.pi * A ^ 2)) A := by
      rw [hfn, ← hval]
      exact hderiv_raw
    have hmin_le : knPenroseMinMassSq J Q ≤ knPenroseRHS A J Q := by
      have hsub := knPenroseRHS_sub_min A J Q hA
      have hquot_nn : 0 ≤ (A - knExtremalArea J Q) ^ 2 / (16 * Real.pi * A) := by positivity
      linarith
    exact ⟨hnn, hcr_sq, hderiv, hmin_le⟩
  · -- Part (2): attainment and uniqueness of the minimum when Q^4 + 4 J^2 > 0
    intro J Q hpos
    have hExt_pos : 0 < knExtremalArea J Q := by
      unfold knExtremalArea
      have : 0 < Real.sqrt (Q ^ 4 + 4 * J ^ 2) := Real.sqrt_pos.mpr hpos
      positivity
    have hExt_val : knPenroseRHS (knExtremalArea J Q) J Q = knPenroseMinMassSq J Q := by
      have hsub := knPenroseRHS_sub_min (knExtremalArea J Q) J Q hExt_pos
      rw [sub_self] at hsub
      norm_num at hsub
      linarith
    refine ⟨hExt_pos, hExt_val, ?_⟩
    intro A hA
    constructor
    · intro hEq
      have hsub := knPenroseRHS_sub_min A J Q hA
      rw [hEq, sub_self] at hsub
      have hden : 0 < 16 * Real.pi * A := by positivity
      have hnum0 : (A - knExtremalArea J Q) ^ 2 = 0 := by
        have := (div_eq_zero_iff.mp hsub.symm).resolve_right hden.ne'
        exact this
      linarith [sq_eq_zero_iff.mp hnum0]
    · rintro rfl
      exact hExt_val
  · -- Part (3): monotonicity & strict monotonicity of crMass on the physical branch A >= knExtremalArea J Q
    intro A₁ A₂ J Q hA₁ hbranch
    have hExt_nn : 0 ≤ knExtremalArea J Q := knExtremalArea_nonneg J Q
    have hmono_le : A₁ ≤ A₂ → crMass A₁ J Q ≤ crMass A₂ J Q := by
      intro hle
      have hA₂ : 0 < A₂ := lt_of_lt_of_le hA₁ hle
      have hprod : knExtremalArea J Q ^ 2 ≤ A₁ * A₂ := by
        nlinarith [hbranch, hle, hExt_nn, hA₁]
      have hdiff := knPenroseRHS_diff A₁ A₂ J Q hA₁ hA₂
      have hquot_nn : 0 ≤ (A₂ - A₁) * (A₁ * A₂ - knExtremalArea J Q ^ 2) / (16 * Real.pi * A₁ * A₂) := by
        have h1 : 0 ≤ A₂ - A₁ := sub_nonneg.mpr hle
        have h2 : 0 ≤ A₁ * A₂ - knExtremalArea J Q ^ 2 := sub_nonneg.mpr hprod
        positivity
      have hrhs_le : knPenroseRHS A₁ J Q ≤ knPenroseRHS A₂ J Q := by linarith
      unfold crMass
      rw [← knPenroseRHS_eq_div A₁ J Q hA₁, ← knPenroseRHS_eq_div A₂ J Q hA₂]
      exact Real.sqrt_le_sqrt hrhs_le
    have hmono_lt : A₁ < A₂ → crMass A₁ J Q < crMass A₂ J Q := by
      intro hlt
      have hA₂ : 0 < A₂ := lt_trans hA₁ hlt
      have hprod_lt : knExtremalArea J Q ^ 2 < A₁ * A₂ := by
        nlinarith [hbranch, hlt, hExt_nn, hA₁]
      have hdiff := knPenroseRHS_diff A₁ A₂ J Q hA₁ hA₂
      have hquot_pos : 0 < (A₂ - A₁) * (A₁ * A₂ - knExtremalArea J Q ^ 2) / (16 * Real.pi * A₁ * A₂) := by
        have h1 : 0 < A₂ - A₁ := sub_pos.mpr hlt
        have h2 : 0 < A₁ * A₂ - knExtremalArea J Q ^ 2 := sub_pos.mpr hprod_lt
        positivity
      have hrhs_lt : knPenroseRHS A₁ J Q < knPenroseRHS A₂ J Q := by linarith
      have hnn₁ : 0 ≤ knPenroseRHS A₁ J Q := by rw [knPenroseRHS_eq_div A₁ J Q hA₁]; positivity
      unfold crMass
      rw [← knPenroseRHS_eq_div A₁ J Q hA₁, ← knPenroseRHS_eq_div A₂ J Q hA₂]
      exact (Real.sqrt_lt_sqrt hnn₁ hrhs_lt)
    exact ⟨hmono_le, hmono_lt, fun m hle hm => (hmono_le hle).trans hm⟩
  · -- Part (4): additive parameter shift J ↦ J + δJ and interval violation
    intro A J δJ Q hA
    have hshift : knPenroseRHS A (J + δJ) Q - knPenroseRHS A J Q =
        4 * Real.pi * δJ * (2 * J + δJ) / A := by
      unfold knPenroseRHS
      field_simp [hpi.ne', hA.ne']
      ring
    refine ⟨hshift, ?_⟩
    intro hJ hδJ
    have hshift_pos : 0 < 4 * Real.pi * δJ * (2 * J + δJ) / A := by
      have : 0 < 2 * J + δJ := by linarith
      positivity
    have hrhs_lt : knPenroseRHS A J Q < knPenroseRHS A (J + δJ) Q := by linarith
    have hnn1 : 0 ≤ knPenroseRHS A J Q := by rw [knPenroseRHS_eq_div A J Q hA]; positivity
    have hnn2 : 0 ≤ knPenroseRHS A (J + δJ) Q := le_trans hnn1 hrhs_lt.le
    have hcr1_sq : crMass A J Q ^ 2 = knPenroseRHS A J Q := by
      unfold crMass; rw [← knPenroseRHS_eq_div A J Q hA, Real.sq_sqrt hnn1]
    have hcr2_sq : crMass A (J + δJ) Q ^ 2 = knPenroseRHS A (J + δJ) Q := by
      unfold crMass; rw [← knPenroseRHS_eq_div A (J + δJ) Q hA, Real.sq_sqrt hnn2]
    have hcr_lt : crMass A J Q < crMass A (J + δJ) Q := by
      unfold crMass
      rw [← knPenroseRHS_eq_div A J Q hA, ← knPenroseRHS_eq_div A (J + δJ) Q hA]
      exact Real.sqrt_lt_sqrt hnn1 hrhs_lt
    have hcr1_nn : 0 ≤ crMass A J Q := Real.sqrt_nonneg _
    have hm_all : ∀ m : ℝ, crMass A J Q ≤ m → m < crMass A (J + δJ) Q →
        knPenroseRHS A J Q ≤ m ^ 2 ∧ m ^ 2 < knPenroseRHS A (J + δJ) Q := by
      intro m hm_ge hm_lt
      have hm_nn : 0 ≤ m := le_trans hcr1_nn hm_ge
      have hm_sq_ge : knPenroseRHS A J Q ≤ m ^ 2 := by
        rw [← hcr1_sq]
        nlinarith [hm_ge, hcr1_nn]
      have hm_sq_lt : m ^ 2 < knPenroseRHS A (J + δJ) Q := by
        rw [← hcr2_sq]
        nlinarith [hm_lt, hm_nn, hcr_lt, hcr1_nn]
      exact ⟨hm_sq_ge, hm_sq_lt⟩
    refine ⟨hcr_lt, hm_all, (crMass A J Q + crMass A (J + δJ) Q) / 2, ?_⟩
    set m := (crMass A J Q + crMass A (J + δJ) Q) / 2
    have hm_pos : 0 < m := by
      change 0 < (crMass A J Q + crMass A (J + δJ) Q) / 2
      linarith
    have hm_ge : crMass A J Q ≤ m := by
      change crMass A J Q ≤ (crMass A J Q + crMass A (J + δJ) Q) / 2
      linarith
    have hm_lt : m < crMass A (J + δJ) Q := by
      change (crMass A J Q + crMass A (J + δJ) Q) / 2 < crMass A (J + δJ) Q
      linarith
    exact ⟨hm_pos, hm_ge, hm_lt, (hm_all m hm_ge hm_lt).1, (hm_all m hm_ge hm_lt).2⟩

end Einstein1974.Hawking
