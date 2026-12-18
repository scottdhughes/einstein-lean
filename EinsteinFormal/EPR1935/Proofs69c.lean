import EinsteinFormal.EPR1935.Statements69c
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.Tactic.Module

/-!
# Proofs for Planar Half-Perimeter Width, Hand-Entered Matrices & Inner-Product Identities, leg 69c

Proves both statements of `EinsteinFormal.EPR1935.Statements69c`:
* `eqPlanarMeanWidthAndSharedBitTriangle`
* `eqSquareCutObstructionAndHadamardCAT0`
-/

set_option autoImplicit false

namespace Einstein1935.EPR

open Matrix Finset MeasureTheory Set

/-! ## 1. Elementary max-min and directional projection identities -/

private lemma max_sub_min_two (x y : ℝ) : max x y - min x y = |x - y| := by
  rw [abs_eq_max_neg]
  simp only [max_def, min_def]
  split_ifs <;> linarith

private lemma max_sub_min_three (x y z : ℝ) :
    max (max x y) z - min (min x y) z = (|x - y| + |y - z| + |z - x|) / 2 := by
  simp only [abs_eq_max_neg, max_def, min_def]
  split_ifs <;> linarith

private lemma convex_span4_eq_span3 (x y z t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let w := (1 - t) * x + t * y
    max (max (max x y) z) w - min (min (min x y) z) w =
      max (max x y) z - min (min x y) z := by
  intro w
  have hw_lo : min x y ≤ w := by
    rcases le_total x y with h | h
    · rw [min_eq_left h]
      have : 0 ≤ t * (y - x) := mul_nonneg ht0 (by linarith)
      linarith
    · rw [min_eq_right h]
      have : 0 ≤ (1 - t) * (x - y) := mul_nonneg (by linarith) (by linarith)
      linarith
  have hw_hi : w ≤ max x y := by
    rcases le_total x y with h | h
    · rw [max_eq_right h]
      have : 0 ≤ (1 - t) * (y - x) := mul_nonneg (by linarith) (by linarith)
      linarith
    · rw [max_eq_left h]
      have : 0 ≤ t * (x - y) := mul_nonneg ht0 (by linarith)
      linarith
  have hmax : max (max (max x y) z) w = max (max x y) z :=
    max_eq_left (le_trans hw_hi (le_max_left _ _))
  have hmin : min (min (min x y) z) w = min (min x y) z :=
    min_eq_left (le_trans (min_le_left _ _) hw_lo)
  rw [hmax, hmin]

private lemma dot2_sub (a b v : Site2) : dot2 a v - dot2 b v = (a 0 - b 0) * v 0 + (a 1 - b 1) * v 1 := by
  unfold dot2; ring

private lemma dot2_convex (a b v : Site2) (t : ℝ) :
    dot2 (fun i => (1 - t) * a i + t * b i) v = (1 - t) * dot2 a v + t * dot2 b v := by
  unfold dot2; ring

/-! ## 2. Exact angular average `∫_0^{2π} |dx cos θ + dy sin θ| dθ = 4 √(dx² + dy²)` -/

private lemma integral_abs_cos_two_pi :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ| = 4 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hcont : Continuous (fun θ : ℝ => |Real.cos θ|) := Real.continuous_cos.abs
  have hi1 : IntervalIntegrable (fun θ : ℝ => |Real.cos θ|) volume 0 (Real.pi / 2) :=
    hcont.intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun θ : ℝ => |Real.cos θ|) volume (Real.pi / 2) (3 * Real.pi / 2) :=
    hcont.intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun θ : ℝ => |Real.cos θ|) volume (3 * Real.pi / 2) (2 * Real.pi) :=
    hcont.intervalIntegrable _ _
  have hi12 : IntervalIntegrable (fun θ : ℝ => |Real.cos θ|) volume 0 (3 * Real.pi / 2) :=
    hcont.intervalIntegrable _ _
  have hsplit : ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos θ| =
      (∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ|) +
      (∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos θ|) +
      (∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos θ|) := by
    rw [intervalIntegral.integral_add_adjacent_intervals hi1 hi2,
        intervalIntegral.integral_add_adjacent_intervals hi12 hi3]
  have hI1 : ∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ| = 1 := by
    have hcongr : ∫ θ in (0 : ℝ)..(Real.pi / 2), |Real.cos θ| =
        ∫ θ in (0 : ℝ)..(Real.pi / 2), Real.cos θ := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le (by linarith)] at hθ
      exact abs_of_nonneg (Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], hθ.2⟩)
    rw [hcongr,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => Real.hasDerivAt_sin θ)
          (Real.continuous_cos.intervalIntegrable _ _),
        Real.sin_pi_div_two, Real.sin_zero]
    ring
  have hsin_3pi2 : Real.sin (3 * Real.pi / 2) = -1 := by
    have : (3 * Real.pi / 2 : ℝ) = Real.pi / 2 + Real.pi := by ring
    rw [this, Real.sin_add_pi, Real.sin_pi_div_two]
  have hI2 : ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos θ| = 2 := by
    have hcongr : ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), |Real.cos θ| =
        ∫ θ in (Real.pi / 2)..(3 * Real.pi / 2), -Real.cos θ := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le (by linarith)] at hθ
      have hshift : Real.cos θ = -Real.cos (θ - Real.pi) := by
        have : θ = (θ - Real.pi) + Real.pi := by ring
        conv_lhs => rw [this]
        exact Real.cos_add_pi (θ - Real.pi)
      have hnn : 0 ≤ Real.cos (θ - Real.pi) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      exact abs_of_nonpos (by linarith)
    rw [hcongr, intervalIntegral.integral_neg,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => Real.hasDerivAt_sin θ)
          (Real.continuous_cos.intervalIntegrable _ _),
        hsin_3pi2, Real.sin_pi_div_two]
    ring
  have hI3 : ∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos θ| = 1 := by
    have hcongr : ∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), |Real.cos θ| =
        ∫ θ in (3 * Real.pi / 2)..(2 * Real.pi), Real.cos θ := by
      refine intervalIntegral.integral_congr fun θ hθ => ?_
      rw [Set.uIcc_of_le (by linarith)] at hθ
      have hshift : Real.cos θ = Real.cos (θ - 2 * Real.pi) := by
        have : θ = (θ - 2 * Real.pi) + 2 * Real.pi := by ring
        conv_lhs => rw [this]
        exact Real.cos_add_two_pi (θ - 2 * Real.pi)
      have hnn : 0 ≤ Real.cos (θ - 2 * Real.pi) :=
        Real.cos_nonneg_of_mem_Icc ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      rw [hshift]
      exact abs_of_nonneg hnn
    rw [hcongr,
        intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => Real.hasDerivAt_sin θ)
          (Real.continuous_cos.intervalIntegrable _ _),
        Real.sin_two_pi, hsin_3pi2]
    ring
  rw [hsplit, hI1, hI2, hI3]
  norm_num

private lemma integral_abs_cos_sub (α : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |Real.cos (θ - α)| = 4 := by
  have hcomp := intervalIntegral.integral_comp_sub_right (fun u : ℝ => |Real.cos u|) α
    (a := (0 : ℝ)) (b := 2 * Real.pi)
  have hper : Function.Periodic (fun u : ℝ => |Real.cos u|) (2 * Real.pi) := by
    intro u
    simp [Real.cos_add_two_pi]
  have hshift := hper.intervalIntegral_add_eq (-α) 0
  have he1 : (0 : ℝ) - α = -α := by ring
  have he2 : 2 * Real.pi - α = -α + 2 * Real.pi := by ring
  have he3 : (0 : ℝ) + 2 * Real.pi = 2 * Real.pi := by ring
  rw [hcomp, he1, he2, hshift, he3]
  exact integral_abs_cos_two_pi

private lemma integral_abs_linear_trig_pos (dx dy : ℝ) (hdx : 0 < dx) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |dx * Real.cos θ + dy * Real.sin θ| =
      4 * Real.sqrt (dx ^ 2 + dy ^ 2) := by
  set r := Real.sqrt (dx ^ 2 + dy ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  set α := Real.arctan (dy / dx)
  have hrad : Real.sqrt (1 + (dy / dx) ^ 2) = r / dx := by
    have h1 : 1 + (dy / dx) ^ 2 = (dx ^ 2 + dy ^ 2) / dx ^ 2 := by
      field_simp [hdx.ne']
    rw [h1, Real.sqrt_div (by positivity), Real.sqrt_sq hdx.le]
  have hcos : Real.cos α = dx / r := by
    rw [Real.cos_arctan, hrad, one_div_div]
  have hsin : Real.sin α = dy / r := by
    rw [Real.sin_arctan, hrad]
    field_simp [hdx.ne', hr_pos.ne']
  have hcomb : ∀ θ : ℝ, |dx * Real.cos θ + dy * Real.sin θ| = r * |Real.cos (θ - α)| := by
    intro θ
    have hlin : dx * Real.cos θ + dy * Real.sin θ = r * Real.cos (θ - α) := by
      rw [Real.cos_sub, hcos, hsin]
      field_simp [hr_pos.ne']
    rw [hlin, abs_mul, abs_of_pos hr_pos]
  simp_rw [hcomb, intervalIntegral.integral_const_mul, integral_abs_cos_sub]
  ring

private lemma integral_abs_linear_trig (dx dy : ℝ) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), |dx * Real.cos θ + dy * Real.sin θ| =
      4 * Real.sqrt (dx ^ 2 + dy ^ 2) := by
  rcases lt_trichotomy dx 0 with hneg | rfl | hpos
  · have hpos' : 0 < -dx := by linarith
    have heq : ∀ θ : ℝ, |dx * Real.cos θ + dy * Real.sin θ| =
        |(-dx) * Real.cos θ + (-dy) * Real.sin θ| := by
      intro θ
      rw [← abs_neg]
      congr 1; ring
    simp_rw [heq]
    rw [integral_abs_linear_trig_pos (-dx) (-dy) hpos']
    have hsq : (-dx) ^ 2 + (-dy) ^ 2 = dx ^ 2 + dy ^ 2 := by ring
    rw [hsq]
  · have heq : ∀ θ : ℝ, |(0 : ℝ) * Real.cos θ + dy * Real.sin θ| =
        |dy| * |Real.cos (θ - Real.pi / 2)| := by
      intro θ
      have hsin : Real.cos (θ - Real.pi / 2) = Real.sin θ := by
        rw [Real.cos_sub, Real.cos_pi_div_two, Real.sin_pi_div_two]
        ring
      rw [zero_mul, zero_add, abs_mul, hsin]
    simp_rw [heq, intervalIntegral.integral_const_mul, integral_abs_cos_sub]
    have hsq : Real.sqrt ((0 : ℝ) ^ 2 + dy ^ 2) = |dy| := by
      simp [Real.sqrt_sq_eq_abs]
    rw [hsq]; ring
  · exact integral_abs_linear_trig_pos dx dy hpos

private lemma projSpan2_eq_abs (a b : Site2) (θ : ℝ) :
    projSpan2 a b θ = |(a 0 - b 0) * Real.cos θ + (a 1 - b 1) * Real.sin θ| := by
  unfold projSpan2
  rw [max_sub_min_two, dot2_sub]
  rfl

private lemma integral_projSpan2 (a b : Site2) :
    ∫ θ in (0 : ℝ)..(2 * Real.pi), projSpan2 a b θ = 4 * euclidDist2 a b := by
  simp_rw [projSpan2_eq_abs]
  exact integral_abs_linear_trig (a 0 - b 0) (a 1 - b 1)

private lemma projSpan2_continuous (a b : Site2) : Continuous (projSpan2 a b) := by
  have h : projSpan2 a b = fun θ => |(a 0 - b 0) * Real.cos θ + (a 1 - b 1) * Real.sin θ| := by
    funext θ; exact projSpan2_eq_abs a b θ
  rw [h]
  exact ((continuous_const.mul Real.continuous_cos).add (continuous_const.mul Real.continuous_sin)).abs

/-! ## 3. Proof of `EqPlanarMeanWidthAndSharedBitTriangle` -/

theorem eqPlanarMeanWidthAndSharedBitTriangle : EqPlanarMeanWidthAndSharedBitTriangle := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) 2-point Cauchy half-perimeter width: planarMeanWidth2 a b = euclidDist2 a b
    intro a b
    unfold planarMeanWidth2
    rw [integral_projSpan2 a b]
    ring
  · -- (2) 3-point triangle half-perimeter formula and strict saving over the perimeter
    intro a b c
    have hspan3 : ∀ θ : ℝ,
        projSpan3 a b c θ = (projSpan2 a b θ + projSpan2 b c θ + projSpan2 c a θ) / 2 := by
      intro θ
      unfold projSpan3 projSpan2
      rw [max_sub_min_three, max_sub_min_two, max_sub_min_two, max_sub_min_two]
    have hi_ab : IntervalIntegrable (projSpan2 a b) volume 0 (2 * Real.pi) :=
      (projSpan2_continuous a b).intervalIntegrable _ _
    have hi_bc : IntervalIntegrable (projSpan2 b c) volume 0 (2 * Real.pi) :=
      (projSpan2_continuous b c).intervalIntegrable _ _
    have hi_ca : IntervalIntegrable (projSpan2 c a) volume 0 (2 * Real.pi) :=
      (projSpan2_continuous c a).intervalIntegrable _ _
    have hmw3 : planarMeanWidth3 a b c =
        (euclidDist2 a b + euclidDist2 b c + euclidDist2 c a) / 2 := by
      unfold planarMeanWidth3
      simp_rw [hspan3, div_eq_inv_mul (a := _ + _ + _), intervalIntegral.integral_const_mul]
      rw [intervalIntegral.integral_add (hi_ab.add hi_bc) hi_ca,
          intervalIntegral.integral_add hi_ab hi_bc,
          integral_projSpan2 a b, integral_projSpan2 b c, integral_projSpan2 c a]
      ring
    refine ⟨hmw3, ?_⟩
    intro hab
    have hab_pos : 0 < euclidDist2 a b := by
      unfold euclidDist2
      apply Real.sqrt_pos.mpr
      by_contra hle
      have h0 : (a 0 - b 0) ^ 2 + (a 1 - b 1) ^ 2 = 0 :=
        le_antisymm (not_lt.mp hle) (by positivity)
      have hx0 : a 0 = b 0 := by
        have : (a 0 - b 0) ^ 2 = 0 := by nlinarith [sq_nonneg (a 0 - b 0), sq_nonneg (a 1 - b 1)]
        linarith [sq_eq_zero_iff.mp this]
      have hx1 : a 1 = b 1 := by
        have : (a 1 - b 1) ^ 2 = 0 := by nlinarith [sq_nonneg (a 0 - b 0), sq_nonneg (a 1 - b 1)]
        linarith [sq_eq_zero_iff.mp this]
      apply hab
      ext i; fin_cases i
      · exact hx0
      · exact hx1
    have hbc_nn : 0 ≤ euclidDist2 b c := Real.sqrt_nonneg _
    have hca_nn : 0 ≤ euclidDist2 c a := Real.sqrt_nonneg _
    rw [hmw3]
    linarith
  · -- (3) Zero-cost collinear copy insertion on [a, b]
    intro a b c t ht0 ht1
    set d : Site2 := fun i => (1 - t) * a i + t * b i
    have hpt : ∀ θ : ℝ, projSpan4 a b c d θ = projSpan3 a b c θ := by
      intro θ
      unfold projSpan4 projSpan3
      rw [dot2_convex a b (unitDir θ) t]
      exact convex_span4_eq_span3 (dot2 a (unitDir θ)) (dot2 b (unitDir θ))
        (dot2 c (unitDir θ)) t ht0 ht1
    refine ⟨hpt, ?_⟩
    unfold planarMeanWidth4 planarMeanWidth3
    simp_rw [hpt]
  · -- (4) Algebraic identities for hand-entered 2×4 and 4×4 matrices ghzFlatten3 and triWireFlatten3
    have hghz_mul : ghzFlatten3 * ghzFlatten3ᵀ = (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ghzFlatten3, Matrix.mul_apply, Fin.sum_univ_four]
    have hghz_tr : (ghzFlatten3 * ghzFlatten3ᵀ).trace = 2 := by
      rw [hghz_mul]
      simp [Matrix.trace]
    have htri_det : triWireFlatten3.det = 1 := by
      unfold triWireFlatten3
      exact Matrix.det_one
    have htri_tr : triWireFlatten3.trace = 4 := by
      unfold triWireFlatten3
      simp [Matrix.trace]
    exact ⟨hghz_mul, hghz_tr, htri_det, htri_tr⟩

/-! ## 4. Proof of `EqSquareCutObstructionAndHadamardCAT0` -/

theorem eqSquareCutObstructionAndHadamardCAT0 : EqSquareCutObstructionAndHadamardCAT0 := by
  refine ⟨?_, ?_, ?_⟩
  · -- (1) Real-number arithmetic comparison 2 √2 < 3
    have h1 : Real.sqrt (2 * 1) + Real.sqrt (1 * 2) = 2 * Real.sqrt 2 := by
      norm_num; ring
    have h2 : Real.sqrt ((2 + 1) * (1 + 2)) = 3 := by
      have : ((2 + 1) * (1 + 2) : ℝ) = 3 ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    have h3 : 2 * Real.sqrt 2 < 3 := by
      have hsq : (2 * Real.sqrt 2) ^ 2 < 3 ^ 2 := by
        calc (2 * Real.sqrt 2) ^ 2 = 4 * Real.sqrt 2 ^ 2 := by ring
          _ = 4 * 2 := by rw [Real.sq_sqrt (by norm_num)]
          _ < 3 ^ 2 := by norm_num
      have hpos : 0 ≤ (3 : ℝ) := by norm_num
      nlinarith [Real.sqrt_nonneg 2]
    exact ⟨h1, h2, h3⟩
  · -- (2) Planar ℓ¹ metric obeys full metric axioms yet violates 4-point CAT(0)
    refine ⟨?_, ?_⟩
    · intro p q r
      unfold hammingSquareDist
      have hself : |p 0 - p 0| + |p 1 - p 1| = 0 := by simp
      have hdef : |p 0 - q 0| + |p 1 - q 1| = 0 → p = q := by
        intro h0
        have hnn0 : 0 ≤ |p 0 - q 0| := abs_nonneg _
        have hnn1 : 0 ≤ |p 1 - q 1| := abs_nonneg _
        have ha0 : p 0 = q 0 := sub_eq_zero.mp (abs_eq_zero.mp (by linarith))
        have ha1 : p 1 = q 1 := sub_eq_zero.mp (abs_eq_zero.mp (by linarith))
        funext i
        fin_cases i <;> assumption
      have htri : |p 0 - r 0| + |p 1 - r 1| ≤ (|p 0 - q 0| + |p 1 - q 1|) + (|q 0 - r 0| + |q 1 - r 1|) := by
        have h0 := abs_sub_le (p 0) (q 0) (r 0)
        have h1 := abs_sub_le (p 1) (q 1) (r 1)
        linarith
      exact ⟨by positivity, hself, hdef, by rw [abs_sub_comm (p 0) (q 0), abs_sub_comm (p 1) (q 1)], htri⟩
    · dsimp only
      unfold hammingSquareDist
      norm_num
  · -- (3) Exact CAT(0) midpoint and 4-point parallelogram-defect identities in any InnerProductSpace
    intro E _ _
    refine ⟨?_, ?_⟩
    · intro x y z
      dsimp only
      set u : E := z - x
      set v : E := z - y
      have hzm : z - (1 / 2 : ℝ) • (x + y) = (1 / 2 : ℝ) • (u + v) := by
        dsimp [u, v]; module
      have hxy : x - y = v - u := by
        dsimp [u, v]; abel
      rw [hzm, hxy, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          mul_pow, norm_add_sq_real u v, norm_sub_sq_real v u, real_inner_comm v u]
      ring
    · intro A B C D
      set u : E := A - B
      set v : E := C - D
      set w : E := B - C
      have hCD : ‖C - D‖ = ‖v‖ := rfl
      have hDA : ‖D - A‖ = ‖(u + w) + v‖ := by
        have : A - D = (u + w) + v := by dsimp [u, v, w]; abel
        rw [norm_sub_rev D A, this]
      have hAC : A - C = u + w := by dsimp [u, w]; abel
      have hBD : B - D = w + v := by dsimp [v, w]; abel
      have hdiag : (A + C) - (B + D) = u + v := by dsimp [u, v]; abel
      have hdefect :
          ‖A - B‖ ^ 2 + ‖B - C‖ ^ 2 + ‖C - D‖ ^ 2 + ‖D - A‖ ^ 2 -
            (‖A - C‖ ^ 2 + ‖B - D‖ ^ 2) = ‖(A + C) - (B + D)‖ ^ 2 := by
        rw [hCD, hDA, hAC, hBD, hdiag]
        change ‖u‖ ^ 2 + ‖w‖ ^ 2 + ‖v‖ ^ 2 + ‖(u + w) + v‖ ^ 2 -
          (‖u + w‖ ^ 2 + ‖w + v‖ ^ 2) = ‖u + v‖ ^ 2
        rw [norm_add_sq_real (u + w) v, norm_add_sq_real u w, norm_add_sq_real w v,
            norm_add_sq_real u v, inner_add_left]
        ring
      have hle :
          ‖A - C‖ ^ 2 + ‖B - D‖ ^ 2 ≤
            ‖A - B‖ ^ 2 + ‖B - C‖ ^ 2 + ‖C - D‖ ^ 2 + ‖D - A‖ ^ 2 := by
        have hnn : 0 ≤ ‖(A + C) - (B + D)‖ ^ 2 := sq_nonneg _
        linarith [hdefect]
      have heq_iff :
          ‖A - C‖ ^ 2 + ‖B - D‖ ^ 2 =
            ‖A - B‖ ^ 2 + ‖B - C‖ ^ 2 + ‖C - D‖ ^ 2 + ‖D - A‖ ^ 2 ↔ A + C = B + D := by
        constructor
        · intro hEq
          have h0 : ‖(A + C) - (B + D)‖ ^ 2 = 0 := by linarith [hdefect]
          have hn0 : ‖(A + C) - (B + D)‖ = 0 := sq_eq_zero_iff.mp h0
          exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
        · intro hEq
          have h0 : ‖(A + C) - (B + D)‖ ^ 2 = 0 := by
            rw [sub_eq_zero.mpr hEq, norm_zero]; norm_num
          linarith [hdefect]
      exact ⟨hdefect, hle, heq_iff⟩

end Einstein1935.EPR
