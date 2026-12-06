import EinsteinFormal.Schwerkraft1911.Statements58
import EinsteinFormal.Nov1915.Proofs11

/-!
# Proofs of `Eq4Sun`, `Eq908Theta`, `Eq908Bridge11`, `Eq908Exact`, `Eq908Numbers` (leg 58, 1911)

The potential −kM/r is leg 11's `cOldFirst (2kM)` minus 1 (`phiN_eq`, also where r = 0), so its derivatives along the
ray are those of `cOldFirst (2kM)` (`pd_cOldFirst_pl`), and the integrals of (4) are leg 11's (`eqRayIntegrals`,
`eqDeflectionOld`). `e1` is `Pi.single 0 1`, so `dn _ e1` is `pd _ 0`, and `dn f (-n) = -dn f n` by linearity.
-/

namespace Einstein1911.Schwerkraft

open Einstein1915.Nov4 (Pt pd)
open Einstein1915.Nov18 (rr pl cOldFirst huygens)
open MeasureTheory

/-! ## Shared lemmas -/

private theorem e1_eq_single : e1 = Pi.single (0 : Fin 4) (1 : ℝ) := by
  funext i
  fin_cases i <;> simp [e1]

private theorem phiN_eq (kM : ℝ) : phiN kM = fun x => cOldFirst (2 * kM) x - 1 := by
  funext x
  simp only [phiN, cOldFirst]
  rw [mul_div_mul_left _ _ (two_ne_zero' ℝ)]
  ring

private theorem dn_neg (f : Pt → ℝ) (n x : Pt) : dn f (-n) x = -dn f n x := by
  simp [dn]

private theorem dn_phiN_e1 (kM : ℝ) (x : Pt) :
    dn (phiN kM) e1 x = pd (fun x => cOldFirst (2 * kM) x) 0 x := by
  rw [dn, phiN_eq, fderiv_sub_const, e1_eq_single]
  rfl

private theorem dn_phiN_e1_pl (kM Δ y : ℝ) (hΔ : 0 < Δ) :
    dn (phiN kM) e1 (pl Δ y) = kM * (Δ / Real.sqrt (Δ ^ 2 + y ^ 2) ^ 3) := by
  rw [dn_phiN_e1, Einstein1915.Nov18.pd_cOldFirst_pl (2 * kM) Δ y hΔ]
  ring

private theorem explicit_eq (kM Δ y : ℝ) (hΔ : 0 < Δ) :
    kM / (Δ ^ 2 + y ^ 2) * (Δ / Real.sqrt (Δ ^ 2 + y ^ 2))
      = kM * (Δ / Real.sqrt (Δ ^ 2 + y ^ 2) ^ 3) := by
  have hq : 0 < Δ ^ 2 + y ^ 2 := by positivity
  set s := Real.sqrt (Δ ^ 2 + y ^ 2) with hs_def
  have hs : 0 < s := Real.sqrt_pos.2 hq
  have hsq : s ^ 2 = Δ ^ 2 + y ^ 2 := Real.sq_sqrt hq.le
  rw [← hsq]
  field_simp

private theorem diff_phiN_pl (kM Δ y : ℝ) (hΔ : 0 < Δ) : DifferentiableAt ℝ (phiN kM) (pl Δ y) := by
  rw [phiN_eq]
  exact (Einstein1915.Nov18.diff_cOldFirst_pl (2 * kM) Δ y hΔ).sub_const 1

private theorem integrable_dn_phiN (kM Δ : ℝ) (hΔ : 0 < Δ) :
    Integrable (fun y : ℝ => dn (phiN kM) e1 (pl Δ y)) := by
  have hi := ((Einstein1915.Nov18.eqRayIntegrals Δ hΔ).1).const_mul kM
  refine hi.congr (Filter.Eventually.of_forall fun y => ?_)
  exact (dn_phiN_e1_pl kM Δ y hΔ).symm

private theorem integral_dn_phiN (kM Δ : ℝ) (hΔ : 0 < Δ) :
    ∫ y : ℝ, dn (phiN kM) e1 (pl Δ y) = 2 * kM / Δ := by
  have hfun : (fun y : ℝ => dn (phiN kM) e1 (pl Δ y))
      = fun y => kM * (Δ / Real.sqrt (Δ ^ 2 + y ^ 2) ^ 3) := by
    funext y
    exact dn_phiN_e1_pl kM Δ y hΔ
  rw [hfun, integral_const_mul, (Einstein1915.Nov18.eqRayIntegrals Δ hΔ).2.1]
  ring

/-! ## (4) for the sun -/

theorem eq4Sun : Eq4Sun := by
  intro kM w Δ hΔ
  have hint := integral_dn_phiN kM Δ hΔ
  have hneg : ∫ y : ℝ, dn (phiN kM) (-e1) (pl Δ y) = -(2 * kM / Δ) := by
    simp only [dn_neg]
    rw [integral_neg, hint]
  refine ⟨fun y => diff_phiN_pl kM Δ y hΔ, fun y => ?_, integrable_dn_phiN kM Δ hΔ, ?_, ?_, ?_⟩
  · rw [dn_phiN_e1_pl kM Δ y hΔ, explicit_eq kM Δ y hΔ]
  · rw [alpha4, hint]
    ring
  · rw [alpha4, hneg]
    ring
  · have hfun : (fun y : ℝ => kM / (Δ ^ 2 + y ^ 2) * (Δ / Real.sqrt (Δ ^ 2 + y ^ 2)))
        = fun y => dn (phiN kM) e1 (pl Δ y) := by
      funext y
      rw [dn_phiN_e1_pl kM Δ y hΔ, explicit_eq kM Δ y hΔ]
    rw [hfun, alpha4, hneg, hint]
    ring

/-! ## The limits ϑ = ∓π/2 -/

theorem eq908Theta : Eq908Theta := by
  intro kM Δ hΔ
  refine ⟨fun ϑ h1 h2 => ?_, ?_⟩
  · have hc : 0 < Real.cos ϑ := Real.cos_pos_of_mem_Ioo ⟨h1, h2⟩
    have hc0 : Real.cos ϑ ≠ 0 := hc.ne'
    have hsum : Δ ^ 2 + (Δ * Real.tan ϑ) ^ 2 = (Δ / Real.cos ϑ) ^ 2 := by
      rw [Real.tan_eq_sin_div_cos]
      field_simp
      nlinarith [Real.sin_sq_add_cos_sq ϑ]
    have hsqrt : Real.sqrt (Δ ^ 2 + (Δ * Real.tan ϑ) ^ 2) = Δ / Real.cos ϑ := by
      rw [hsum]
      exact Real.sqrt_sq (div_nonneg hΔ.le hc.le)
    refine ⟨hsqrt, ?_, ?_, ?_⟩
    · rw [hsqrt]
      field_simp
    · have h := (Real.hasDerivAt_tan hc0).const_mul Δ
      convert h using 1
      field_simp
    · rw [hsum]
      field_simp
  · rw [intervalIntegral.integral_const_mul, integral_cos, Real.sin_neg, Real.sin_pi_div_two]
    ring

/-! ## Cross-check against leg 11 -/

theorem eq908Bridge11 : Eq908Bridge11 := by
  intro kM Δ hΔ
  have hO := Einstein1915.Nov18.eqDeflectionOld (2 * kM) Δ hΔ
  refine ⟨fun x => ?_, ?_, ?_⟩
  · have h := congrFun (phiN_eq kM) x
    simp only [cFeld, c3]
    rw [h]
    ring
  · rw [alpha4, huygens]
    simp only [dn_neg, dn_phiN_e1]
    rw [integral_neg]
    ring
  · rw [hO.2.2]

/-! ## Beyond first order: the exact rule bends more -/

theorem eq908Exact : Eq908Exact := by
  intro kM c₀ Δ hΔ hc₀ hkM hlt y
  set s := Real.sqrt (Δ ^ 2 + y ^ 2) with hs_def
  have hq : 0 < Δ ^ 2 + y ^ 2 := by positivity
  have hs : 0 < s := Real.sqrt_pos.2 hq
  have hsΔ : Δ ≤ s := by
    have := Einstein1915.Nov18.rayRho_ge hΔ y
    simpa [Einstein1915.Nov18.rayRho] using this
  have hr : rr (pl Δ y) = s := Einstein1915.Nov18.rr_pl Δ y
  set P := kM * (Δ / s ^ 3) with hP_def
  have hP : 0 < P := by positivity
  have hdn : dn (phiN kM) e1 (pl Δ y) = P := dn_phiN_e1_pl kM Δ y hΔ
  have hdiff := diff_phiN_pl kM Δ y hΔ
  -- the velocity field of (3) as c₀ + (1/c₀) Φ
  have hcF : cFeld c₀ (phiN kM) = fun x => c₀ + (1 / c₀) * phiN kM x := by
    funext x
    simp only [cFeld, c3]
    field_simp
  have hdnF : dn (cFeld c₀ (phiN kM)) (-e1) (pl Δ y) = -((1 / c₀) * P) := by
    rw [dn_neg, hcF, dn, fderiv_const_add, fderiv_const_mul hdiff]
    simp only [smul_apply, smul_eq_mul]
    rw [← dn, hdn]
  have hval : cFeld c₀ (phiN kM) (pl Δ y) = c₀ - kM / (c₀ * s) := by
    rw [hcF]
    simp only [phiN, hr]
    field_simp
    ring
  -- 0 < kM/s ≤ kM/Δ < c₀²
  have hks : kM / s ≤ kM / Δ := div_le_div_of_nonneg_left hkM.le hΔ hsΔ
  have hkΔ : kM / Δ < c₀ ^ 2 := by rw [div_lt_iff₀ hΔ]; exact hlt
  have hks0 : 0 < kM / s := div_pos hkM hs
  have hD : 0 < c₀ ^ 2 - kM / s := by linarith
  have hD' : c₀ ^ 2 - kM / s < c₀ ^ 2 := by linarith
  have hLHS : -(1 / c₀ ^ 2) * dn (phiN kM) (-e1) (pl Δ y) = P / c₀ ^ 2 := by
    rw [dn_neg, hdn]
    ring
  have hRHS : kruemm (cFeld c₀ (phiN kM)) (-e1) (pl Δ y) = P / (c₀ ^ 2 - kM / s) := by
    rw [kruemm, hdnF, hval]
    have hne : c₀ - kM / (c₀ * s) ≠ 0 := by
      have : c₀ - kM / (c₀ * s) = (c₀ ^ 2 - kM / s) / c₀ := by
        field_simp
      rw [this]
      exact (div_pos hD hc₀).ne'
    field_simp
  rw [hLHS, hRHS]
  exact div_lt_div_of_pos_left hP hD hD'

/-! ## The numbers of p. 908 -/

theorem eq908Numbers : Eq908Numbers := by
  have hπ : 0 < Real.pi := Real.pi_pos
  have hform : (4 : ℝ) / 10 ^ 6 * (180 * 3600 / Real.pi) = 2592 / 1000 / Real.pi := by
    ring
  have h2 : ∀ (kM c : ℝ) (x : Pt), 2 * kM / (c ^ 2 * rr x) = 2 * (-(phiN kM x) / c ^ 2) := by
    intro kM c x
    simp only [phiN, neg_neg]
    ring
  refine ⟨⟨?_, ?_⟩, h2, ?_, ?_⟩
  · rw [hform, lt_div_iff₀ hπ]
    have := Real.pi_lt_d4
    norm_num at this ⊢
    linarith
  · rw [hform, div_lt_iff₀ hπ]
    have := Real.pi_gt_d2
    norm_num at this ⊢
    linarith
  · intro kM c x h
    rw [h2, h]
    norm_num
  · intro kMS kMJ RS RJ c hS hRS hRJ hc
    field_simp

end Einstein1911.Schwerkraft
