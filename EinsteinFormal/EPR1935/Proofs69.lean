import EinsteinFormal.EPR1935.Statements69
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Proofs for Einstein–Podolsky–Rosen (1935), Bell (1964), CHSH (1969), and Tsirelson (1980), leg 69

Proves all three statements of `EinsteinFormal.EPR1935.Statements69`:
* `eqEPRSingletCorrelations`
* `eqBellCHSHBound`
* `eqBellViolationAndTsirelson`
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Einstein1935.EPR

open Matrix Finset MeasureTheory

/-! ## 1. Spin-½ singlet correlations, rotational invariance & vanishing marginals -/

private lemma singletCorr_eq (a b : ℝ) : singletCorr a b = -Real.cos (a - b) := by
  unfold singletCorr singletExpect kron2 pauliDir psiSinglet
  simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
    Matrix.tail_cons, Matrix.empty_val', zero_mul, mul_zero, add_zero, zero_add]
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsne : Real.sqrt 2 ≠ 0 := by positivity
  rw [Real.cos_sub]
  field_simp [hsne]
  rw [hsq]
  ring

theorem eqEPRSingletCorrelations : EqEPRSingletCorrelations := by
  refine ⟨?_, ?_, singletCorr_eq, ?_, ?_, ?_⟩
  · unfold psiSinglet
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsne : Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hsne]
    linarith [hsq]
  · intro θ
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [pauliDir]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [pauliDir, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
      · nlinarith [Real.sin_sq_add_cos_sq θ]
      · ring
      · ring
      · nlinarith [Real.sin_sq_add_cos_sq θ]
  · intro a b φ
    rw [singletCorr_eq, singletCorr_eq]
    congr 2; ring
  · intro θ
    rw [singletCorr_eq, singletCorr_eq]
    refine ⟨by simp, ?_⟩
    have hsub : θ - (θ + Real.pi) = -Real.pi := by ring
    rw [hsub, Real.cos_neg, Real.cos_pi]; norm_num
  · intro a
    constructor
    · unfold singletExpect kron2 pauliDir id2 psiSinglet
      simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons, Matrix.empty_val', zero_mul, mul_zero, add_zero, zero_add]
      ring
    · unfold singletExpect kron2 pauliDir id2 psiSinglet
      simp only [Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons, Matrix.empty_val', zero_mul, mul_zero, add_zero, zero_add]
      ring

/-! ## 2. Measure-theoretic Bell (1964) and CHSH (1969) local hidden-variable bounds -/

private lemma pointwise_chsh (x x' y y' : ℝ)
    (hx : |x| ≤ 1) (hx' : |x'| ≤ 1) (hy : |y| ≤ 1) (hy' : |y'| ≤ 1) :
    |x * y - x * y' + x' * y + x' * y'| ≤ 2 := by
  have hx1 : -1 ≤ x ∧ x ≤ 1 := abs_le.mp hx
  have hx'1 : -1 ≤ x' ∧ x' ≤ 1 := abs_le.mp hx'
  have hy1 : -1 ≤ y ∧ y ≤ 1 := abs_le.mp hy
  have hy'1 : -1 ≤ y' ∧ y' ≤ 1 := abs_le.mp hy'
  have h1 : |x * (y - y')| ≤ |y - y'| := by
    rw [abs_mul]
    calc |x| * |y - y'| ≤ 1 * |y - y'| := mul_le_mul_of_nonneg_right hx (abs_nonneg _)
      _ = |y - y'| := one_mul _
  have h2 : |x' * (y + y')| ≤ |y + y'| := by
    rw [abs_mul]
    calc |x'| * |y + y'| ≤ 1 * |y + y'| := mul_le_mul_of_nonneg_right hx' (abs_nonneg _)
      _ = |y + y'| := one_mul _
  have h3 : |y - y'| + |y + y'| ≤ 2 := by
    rcases le_total y y' with hle | hle <;> rcases le_total (y + y') 0 with hsum | hsum
    · rw [abs_of_nonpos (by linarith), abs_of_nonpos hsum]; linarith
    · rw [abs_of_nonpos (by linarith), abs_of_nonneg hsum]; linarith
    · rw [abs_of_nonneg (by linarith), abs_of_nonpos hsum]; linarith
    · rw [abs_of_nonneg (by linarith), abs_of_nonneg hsum]; linarith
  have hsplit : x * y - x * y' + x' * y + x' * y' = x * (y - y') + x' * (y + y') := by ring
  rw [hsplit]
  exact (abs_add_le _ _).trans (by linarith)

private lemma pointwise_bell3 (x y z : ℝ)
    (hx : |x| ≤ 1) (hy : |y| ≤ 1) (hz : |z| ≤ 1) :
    |-(x * y) - -(x * z)| ≤ 1 - y * z := by
  have hy1 : -1 ≤ y ∧ y ≤ 1 := abs_le.mp hy
  have hz1 : -1 ≤ z ∧ z ≤ 1 := abs_le.mp hz
  have hstep : |-(x * y) - -(x * z)| ≤ |y - z| := by
    have heq : -(x * y) - -(x * z) = (-x) * (y - z) := by ring
    rw [heq, abs_mul, abs_neg]
    calc |x| * |y - z| ≤ 1 * |y - z| := mul_le_mul_of_nonneg_right hx (abs_nonneg _)
      _ = |y - z| := one_mul _
  have hbound : |y - z| ≤ 1 - y * z := by
    rcases le_total y z with hle | hle
    · rw [abs_of_nonpos (by linarith)]
      nlinarith [mul_nonneg (show 0 ≤ 1 + y by linarith) (show 0 ≤ 1 - z by linarith)]
    · rw [abs_of_nonneg (by linarith)]
      nlinarith [mul_nonneg (show 0 ≤ 1 - y by linarith) (show 0 ≤ 1 + z by linarith)]
  exact hstep.trans hbound

private lemma integrable_prod_lhv {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hfb : ∀ ω, |f ω| ≤ 1) (hgb : ∀ ω, |g ω| ≤ 1) :
    Integrable (fun ω => f ω * g ω) μ := by
  refine Integrable.of_bound (hf.mul hg).aestronglyMeasurable 1 (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_mul]
  calc |f ω| * |g ω| ≤ 1 * 1 := mul_le_mul (hfb ω) (hgb ω) (abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

theorem eqBellCHSHBound : EqBellCHSHBound := by
  refine ⟨pointwise_chsh, ?_⟩
  intro Ω _ μ _ A B hAm hBm hAb hBb
  have hInt : ∀ a b, Integrable (fun ω => A a ω * B b ω) μ :=
    fun a b => integrable_prod_lhv μ (hAm a) (hBm b) (hAb a) (hBb b)
  constructor
  · intro a a' b b'
    unfold chshVal lhvCorr
    have hcomb : (∫ ω, A a ω * B b ω ∂μ) - (∫ ω, A a ω * B b' ω ∂μ) +
        (∫ ω, A a' ω * B b ω ∂μ) + (∫ ω, A a' ω * B b' ω ∂μ) =
        ∫ ω, (A a ω * B b ω - A a ω * B b' ω + A a' ω * B b ω + A a' ω * B b' ω) ∂μ := by
      have h1 : (∫ ω, A a ω * B b ω ∂μ) - (∫ ω, A a ω * B b' ω ∂μ) =
          ∫ ω, (A a ω * B b ω - A a ω * B b' ω) ∂μ := (integral_sub (hInt a b) (hInt a b')).symm
      have h2 : (∫ ω, (A a ω * B b ω - A a ω * B b' ω) ∂μ) + (∫ ω, A a' ω * B b ω ∂μ) =
          ∫ ω, (A a ω * B b ω - A a ω * B b' ω + A a' ω * B b ω) ∂μ :=
        (integral_add ((hInt a b).sub (hInt a b')) (hInt a' b)).symm
      have h3 : (∫ ω, (A a ω * B b ω - A a ω * B b' ω + A a' ω * B b ω) ∂μ) +
            (∫ ω, A a' ω * B b' ω ∂μ) =
          ∫ ω, (A a ω * B b ω - A a ω * B b' ω + A a' ω * B b ω + A a' ω * B b' ω) ∂μ :=
        (integral_add (((hInt a b).sub (hInt a b')).add (hInt a' b)) (hInt a' b')).symm
      rw [h1, h2, h3]
    rw [hcomb]
    have hnorm : |∫ ω, (A a ω * B b ω - A a ω * B b' ω + A a' ω * B b ω + A a' ω * B b' ω) ∂μ| ≤
        ∫ ω, |A a ω * B b ω - A a ω * B b' ω + A a' ω * B b ω + A a' ω * B b' ω| ∂μ := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := μ)
          (fun ω => A a ω * B b ω - A a ω * B b' ω + A a' ω * B b ω + A a' ω * B b' ω)
    have hIntAbs : Integrable
        (fun ω => |A a ω * B b ω - A a ω * B b' ω + A a' ω * B b ω + A a' ω * B b' ω|) μ :=
      ((((hInt a b).sub (hInt a b')).add (hInt a' b)).add (hInt a' b')).abs
    have hmono : (∫ ω, |A a ω * B b ω - A a ω * B b' ω + A a' ω * B b ω + A a' ω * B b' ω| ∂μ) ≤
        ∫ _ : Ω, (2 : ℝ) ∂μ := by
      refine integral_mono hIntAbs (integrable_const (2 : ℝ)) (fun ω => ?_)
      exact pointwise_chsh (A a ω) (A a' ω) (B b ω) (B b' ω) (hAb a ω) (hAb a' ω) (hBb b ω) (hBb b' ω)
    have hconst : (∫ _ : Ω, (2 : ℝ) ∂μ) = 2 := by
      simp [integral_const]
    linarith
  · intro hanti a b c
    unfold lhvCorr
    have hsub : (∫ ω, A a ω * B b ω ∂μ) - (∫ ω, A a ω * B c ω ∂μ) =
        ∫ ω, (A a ω * B b ω - A a ω * B c ω) ∂μ :=
      (integral_sub (hInt a b) (hInt a c)).symm
    rw [hsub]
    have hnorm : |∫ ω, (A a ω * B b ω - A a ω * B c ω) ∂μ| ≤
        ∫ ω, |A a ω * B b ω - A a ω * B c ω| ∂μ := by
      simpa only [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (μ := μ) (fun ω => A a ω * B b ω - A a ω * B c ω)
    have hrhs : 1 + ∫ ω, A b ω * B c ω ∂μ = ∫ ω, (1 + A b ω * B c ω) ∂μ := by
      rw [integral_add (integrable_const (1 : ℝ)) (hInt b c)]
      simp [integral_const]
    rw [hrhs]
    have hmono : (∫ ω, |A a ω * B b ω - A a ω * B c ω| ∂μ) ≤ ∫ ω, (1 + A b ω * B c ω) ∂μ := by
      refine integral_mono ((hInt a b).sub (hInt a c)).abs
        ((integrable_const (1 : ℝ)).add (hInt b c)) (fun ω => ?_)
      rw [hanti b ω, hanti c ω]
      have h1 : A a ω * -A b ω - A a ω * -A c ω = -(A a ω * A b ω) - -(A a ω * A c ω) := by ring
      have h2 : 1 + A b ω * -A c ω = 1 - A b ω * A c ω := by ring
      rw [h1, h2]
      exact pointwise_bell3 (A a ω) (A b ω) (A c ω) (hAb a ω) (hAb b ω) (hAb c ω)
    exact hnorm.trans hmono

/-! ## 3. Bell's no-go theorem and the `2 √2` bound on the singlet's CHSH value -/

theorem eqBellViolationAndTsirelson : EqBellViolationAndTsirelson := by
  have hchsh_val : |chshVal singletCorr 0 (Real.pi / 2) (Real.pi / 4) (3 * Real.pi / 4)| = 2 * Real.sqrt 2 := by
    unfold chshVal
    rw [singletCorr_eq, singletCorr_eq, singletCorr_eq, singletCorr_eq]
    have h1 : Real.cos (0 - Real.pi / 4) = Real.sqrt 2 / 2 := by
      rw [zero_sub, Real.cos_neg, Real.cos_pi_div_four]
    have h2 : Real.cos (0 - 3 * Real.pi / 4) = -(Real.sqrt 2 / 2) := by
      rw [zero_sub, Real.cos_neg]
      have harg : 3 * Real.pi / 4 = Real.pi - Real.pi / 4 := by ring
      rw [harg, Real.cos_pi_sub, Real.cos_pi_div_four]
    have h3 : Real.cos (Real.pi / 2 - Real.pi / 4) = Real.sqrt 2 / 2 := by
      have harg : Real.pi / 2 - Real.pi / 4 = Real.pi / 4 := by ring
      rw [harg, Real.cos_pi_div_four]
    have h4 : Real.cos (Real.pi / 2 - 3 * Real.pi / 4) = Real.sqrt 2 / 2 := by
      have harg : Real.pi / 2 - 3 * Real.pi / 4 = -(Real.pi / 4) := by ring
      rw [harg, Real.cos_neg, Real.cos_pi_div_four]
    rw [h1, h2, h3, h4]
    have hsimp : -(Real.sqrt 2 / 2) - -(-(Real.sqrt 2 / 2)) + -(Real.sqrt 2 / 2) + -(Real.sqrt 2 / 2) =
        -(2 * Real.sqrt 2) := by ring
    rw [hsimp, abs_neg, abs_of_pos (by positivity)]
  have hgt2 : 2 < 2 * Real.sqrt 2 := by
    have hsq : (2 : ℝ) ^ 2 < (2 * Real.sqrt 2) ^ 2 := by
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith
    nlinarith [Real.sqrt_nonneg 2]
  refine ⟨hchsh_val, hgt2, ?_, ?_, ?_⟩
  · rw [singletCorr_eq, singletCorr_eq, singletCorr_eq]
    have h1 : Real.cos (Real.pi / 3 - 2 * Real.pi / 3) = 1 / 2 := by
      have harg : Real.pi / 3 - 2 * Real.pi / 3 = -(Real.pi / 3) := by ring
      rw [harg, Real.cos_neg, Real.cos_pi_div_three]
    have h2 : Real.cos (0 - Real.pi / 3) = 1 / 2 := by
      rw [zero_sub, Real.cos_neg, Real.cos_pi_div_three]
    have h3 : Real.cos (0 - 2 * Real.pi / 3) = -(1 / 2) := by
      rw [zero_sub, Real.cos_neg]
      have harg : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
      rw [harg, Real.cos_pi_sub, Real.cos_pi_div_three]
    rw [h1, h2, h3]
    norm_num
  · rintro ⟨Ω, _, μ, _, A, B, hAm, hBm, hAb, hBb, hrep⟩
    have hbound := (eqBellCHSHBound.2 Ω μ A B hAm hBm hAb hBb).1 0 (Real.pi / 2) (Real.pi / 4) (3 * Real.pi / 4)
    have heq : chshVal (lhvCorr μ A B) 0 (Real.pi / 2) (Real.pi / 4) (3 * Real.pi / 4) =
        chshVal singletCorr 0 (Real.pi / 2) (Real.pi / 4) (3 * Real.pi / 4) := by
      unfold chshVal
      rw [hrep, hrep, hrep, hrep]
    rw [heq, hchsh_val] at hbound
    linarith
  · intro a a' b b'
    unfold chshVal
    rw [singletCorr_eq, singletCorr_eq, singletCorr_eq, singletCorr_eq,
      Real.cos_sub, Real.cos_sub, Real.cos_sub, Real.cos_sub]
    set dx := Real.cos b - Real.cos b'
    set dy := Real.sin b - Real.sin b'
    set sx := Real.cos b + Real.cos b'
    set sy := Real.sin b + Real.sin b'
    have h1 : (Real.cos a * dx + Real.sin a * dy) ^ 2 ≤ dx ^ 2 + dy ^ 2 := by
      have hcs : (Real.cos a * dx + Real.sin a * dy) ^ 2 + (Real.cos a * dy - Real.sin a * dx) ^ 2 =
          (Real.cos a ^ 2 + Real.sin a ^ 2) * (dx ^ 2 + dy ^ 2) := by ring
      have hpy : Real.cos a ^ 2 + Real.sin a ^ 2 = 1 := Real.cos_sq_add_sin_sq a
      nlinarith [sq_nonneg (Real.cos a * dy - Real.sin a * dx)]
    have h2 : (Real.cos a' * sx + Real.sin a' * sy) ^ 2 ≤ sx ^ 2 + sy ^ 2 := by
      have hcs : (Real.cos a' * sx + Real.sin a' * sy) ^ 2 + (Real.cos a' * sy - Real.sin a' * sx) ^ 2 =
          (Real.cos a' ^ 2 + Real.sin a' ^ 2) * (sx ^ 2 + sy ^ 2) := by ring
      have hpy : Real.cos a' ^ 2 + Real.sin a' ^ 2 = 1 := Real.cos_sq_add_sin_sq a'
      nlinarith [sq_nonneg (Real.cos a' * sy - Real.sin a' * sx)]
    have hpar : (dx ^ 2 + dy ^ 2) + (sx ^ 2 + sy ^ 2) = 4 := by
      dsimp only [dx, dy, sx, sy]
      have hb : Real.cos b ^ 2 + Real.sin b ^ 2 = 1 := Real.cos_sq_add_sin_sq b
      have hb' : Real.cos b' ^ 2 + Real.sin b' ^ 2 = 1 := Real.cos_sq_add_sin_sq b'
      nlinarith
    have htot_eq : -(Real.cos a * Real.cos b + Real.sin a * Real.sin b) -
        -(Real.cos a * Real.cos b' + Real.sin a * Real.sin b') +
        -(Real.cos a' * Real.cos b + Real.sin a' * Real.sin b) +
        -(Real.cos a' * Real.cos b' + Real.sin a' * Real.sin b') =
        -((Real.cos a * dx + Real.sin a * dy) + (Real.cos a' * sx + Real.sin a' * sy)) := by
      dsimp only [dx, dy, sx, sy]; ring
    rw [htot_eq, abs_neg]
    have hsq_le : ((Real.cos a * dx + Real.sin a * dy) + (Real.cos a' * sx + Real.sin a' * sy)) ^ 2 ≤
        (2 * Real.sqrt 2) ^ 2 := by
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [sq_nonneg ((Real.cos a * dx + Real.sin a * dy) - (Real.cos a' * sx + Real.sin a' * sy))]
    exact abs_le.mpr ⟨by nlinarith [Real.sqrt_nonneg 2], by nlinarith [Real.sqrt_nonneg 2]⟩

end Einstein1935.EPR
