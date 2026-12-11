import EinsteinFormal.Schwarzschild1916.Statements61b
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Proofs for Eddington–Finkelstein (1924) and Kruskal–Szekeres (1960) black-hole horizons, leg 61b

Proves all three statements of `EinsteinFormal.Schwarzschild1916.Statements61b`:
* `eqEddingtonFinkelsteinRegular`
* `eqHorizonTrappedSurface`
* `eqKruskalSzekeres`
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Einstein1916.Schwarzschild

open Matrix Finset Set Filter Topology
open EinsteinFormal.Core

/-! ## 1. Shared coordinate partial-derivative helpers -/

private lemma pderiv_coord61b (f : ℝ → ℝ) (i c : Fin 4) (x : Point 4) (hf : DifferentiableAt ℝ f (x i)) :
    pderiv (fun z : Point 4 => f (z i)) c x = if c = i then deriv f (x i) else 0 := by
  let pr : Point 4 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hcomp : HasFDerivAt (fun z : Point 4 => f (z i)) ((deriv f (x i)) • pr) x := by
    have h1 : HasFDerivAt (fun z : Point 4 => f (z i))
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f (x i))).comp pr) x :=
      hf.hasDerivAt.hasFDerivAt.comp x pr.hasFDerivAt
    convert h1 using 1
    ext v
    change deriv f (x i) * v i = v i * deriv f (x i)
    ring
  simp only [pderiv, hcomp.fderiv, _root_.smul_apply, smul_eq_mul, pr,
    ContinuousLinearMap.proj_apply, Pi.single_apply]
  by_cases h : c = i
  · subst h; simp
  · have hne : i ≠ c := fun heq => h heq.symm
    simp [h, hne]

private lemma pderiv_mul_at61b {f g : Point 4 → ℝ} {c : Fin 4} {x : Point 4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv (fun z => f z * g z) c x = pderiv f c x * g x + f x * pderiv g c x := by
  have h := (hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv
  simp only [pderiv, h, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

private lemma pderiv_add_at61b {f g : Point 4 → ℝ} {c : Fin 4} {x : Point 4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv (fun z => f z + g z) c x = pderiv f c x + pderiv g c x := by
  have h := (hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv
  simp only [pderiv, h, _root_.add_apply]

private lemma diff_coord61b (f : ℝ → ℝ) (i : Fin 4) (x : Point 4) (hf : DifferentiableAt ℝ f (x i)) :
    DifferentiableAt ℝ (fun z : Point 4 => f (z i)) x :=
  hf.comp x (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).differentiableAt

private lemma pderiv_eq_of_eventuallyEq61b {f g : Point 4 → ℝ} {c : Fin 4} {x : Point 4}
    (h : f =ᶠ[𝓝 x] g) : pderiv f c x = pderiv g c x := by
  unfold pderiv; rw [h.fderiv_eq]

private lemma isOpen_efChart : IsOpen {y : Point 4 | efChart y} := by
  have h1 : IsOpen {y : Point 4 | 0 < y 0} := isOpen_Ioi.preimage (continuous_apply 0)
  have h2 : IsOpen {y : Point 4 | Real.sin (y 1) ≠ 0} :=
    isOpen_ne_fun (Real.continuous_sin.comp (continuous_apply 1)) continuous_const
  exact h1.inter h2

/-! ## 2. Eddington–Finkelstein metric: determinant, inverse, Christoffel symbols & vacuum Ricci = 0 -/

private lemma det_gEF (α : ℝ) (y : Point 4) :
    (gEF α y).det = -(y 0 ^ 4 * Real.sin (y 1) ^ 2) := by
  have h31 : Fin.succAbove (3 : Fin 4) 1 = 1 := by decide
  have h32 : Fin.succAbove (3 : Fin 4) 2 = 2 := by decide
  rw [Matrix.det_succ_row_zero]
  simp [gEF, Fin.sum_univ_four, Matrix.submatrix_apply, Matrix.det_fin_three, h31, h32]
  ring

private lemma invMetric_gEF (α : ℝ) (y : Point 4) (hch : efChart y) :
    invMetric (gEF α) y = gEFInv α y := by
  rcases hch with ⟨hr, hs⟩
  unfold invMetric
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gEF, gEFInv, Matrix.mul_apply, Fin.sum_univ_four]
  all_goals try field_simp [hr.ne', hs]

private lemma pderiv_gEF (α : ℝ) (a b c : Fin 4) (y : Point 4) (hr : y 0 ≠ 0) :
    pderiv (fun z => gEF α z a b) c y =
      if a = 1 ∧ b = 1 ∧ c = 0 then -(2 * y 0)
      else if a = 2 ∧ b = 2 ∧ c = 0 then -(2 * y 0 * Real.sin (y 1) ^ 2)
      else if a = 2 ∧ b = 2 ∧ c = 1 then -(2 * y 0 ^ 2 * Real.sin (y 1) * Real.cos (y 1))
      else if a = 3 ∧ b = 3 ∧ c = 0 then α / y 0 ^ 2
      else 0 := by
  obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by fin_cases b <;> decide
  all_goals
    simp only [gEF, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Matrix.empty_val', Fin.reduceEq, and_self, and_false, false_and, and_true, true_and,
      ite_true, ite_false]
  all_goals
    first
    | exact pderiv_const _ c y
    | (have hd : HasDerivAt (fun t : ℝ => -(t ^ 2)) (-(2 * y 0)) (y 0) := by
         convert ((hasDerivAt_id' (y 0)).pow 2).neg using 1; ring
       exact (pderiv_coord61b (fun t : ℝ => -(t ^ 2)) 0 c y hd.differentiableAt).trans (by rw [hd.deriv]))
    | (have hfn : (fun z : Point 4 => -(z 0 ^ 2 * Real.sin (z 1) ^ 2)) =
           fun z => -((fun w : Point 4 => w 0 ^ 2) z * (fun w : Point 4 => Real.sin (w 1) ^ 2) z) := rfl
       have hd0 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * y 0) (y 0) := by
         convert (hasDerivAt_id' (y 0)).pow 2 using 1; ring
       have hd1 : HasDerivAt (fun t : ℝ => Real.sin t ^ 2) (2 * Real.sin (y 1) * Real.cos (y 1)) (y 1) := by
         convert (Real.hasDerivAt_sin (y 1)).pow 2 using 1; ring
       rw [hfn, pderiv_neg,
         pderiv_mul_at61b (diff_coord61b _ 0 y hd0.differentiableAt) (diff_coord61b _ 1 y hd1.differentiableAt),
         pderiv_coord61b _ 0 c y hd0.differentiableAt, pderiv_coord61b _ 1 c y hd1.differentiableAt,
         hd0.deriv, hd1.deriv]
       fin_cases c <;> (simp; try ring1))
    | (have hd : HasDerivAt (fun t : ℝ => 1 - α / t) (α / y 0 ^ 2) (y 0) := by
         have h1 : HasDerivAt (fun t : ℝ => α / t) (-(α / y 0 ^ 2)) (y 0) := by
           convert (hasDerivAt_const (y 0) α).div (hasDerivAt_id' (y 0)) hr using 1; ring
         convert (hasDerivAt_const (y 0) (1 : ℝ)).sub h1 using 1; ring
       exact (pderiv_coord61b (fun t : ℝ => 1 - α / t) 0 c y hd.differentiableAt).trans (by rw [hd.deriv]))

private noncomputable def efChr (α : ℝ) (μ ν σ : Fin 4) (y : Point 4) : ℝ :=
  if (μ = 0 ∧ ν = 3 ∧ σ = 0) ∨ (μ = 3 ∧ ν = 0 ∧ σ = 0) then -(α / (2 * y 0 ^ 2))
  else if μ = 3 ∧ ν = 3 ∧ σ = 0 then α * (y 0 - α) / (2 * y 0 ^ 3)
  else if μ = 1 ∧ ν = 1 ∧ σ = 0 then -(y 0 - α)
  else if μ = 2 ∧ ν = 2 ∧ σ = 0 then -(y 0 - α) * Real.sin (y 1) ^ 2
  else if (μ = 0 ∧ ν = 1 ∧ σ = 1) ∨ (μ = 1 ∧ ν = 0 ∧ σ = 1) then 1 / y 0
  else if μ = 2 ∧ ν = 2 ∧ σ = 1 then -Real.sin (y 1) * Real.cos (y 1)
  else if (μ = 0 ∧ ν = 2 ∧ σ = 2) ∨ (μ = 2 ∧ ν = 0 ∧ σ = 2) then 1 / y 0
  else if (μ = 1 ∧ ν = 2 ∧ σ = 2) ∨ (μ = 2 ∧ ν = 1 ∧ σ = 2) then Real.cos (y 1) / Real.sin (y 1)
  else if μ = 3 ∧ ν = 3 ∧ σ = 3 then α / (2 * y 0 ^ 2)
  else if μ = 1 ∧ ν = 1 ∧ σ = 3 then -y 0
  else if μ = 2 ∧ ν = 2 ∧ σ = 3 then -(y 0 * Real.sin (y 1) ^ 2)
  else 0

private lemma christoffel2_gEF_eq (α : ℝ) (y : Point 4) (hch : efChart y) (μ ν σ : Fin 4) :
    christoffel2 (gEF α) μ ν σ y = efChr α μ ν σ y := by
  have hinv := invMetric_gEF α y hch
  rcases hch with ⟨hr, hs⟩
  unfold christoffel2 christoffel1
  rw [hinv, Fin.sum_univ_four]
  simp_rw [pderiv_gEF α _ _ _ y hr.ne']
  obtain rfl | rfl | rfl | rfl : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3 := by fin_cases σ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
  all_goals
    simp only [efChr, gEFInv, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, Matrix.empty_val', Fin.reduceEq, and_self, and_false, false_and,
      and_true, true_and, or_false, false_or, true_or, or_true, ite_true, ite_false,
      zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
  all_goals try field_simp [hr.ne', hs]
  all_goals try ring

private lemma pderiv_christoffel2_gEF_eq (α : ℝ) (y : Point 4) (hch : efChart y) (μ ν σ c : Fin 4) :
    pderiv (christoffel2 (gEF α) μ ν σ) c y = pderiv (efChr α μ ν σ) c y := by
  refine pderiv_eq_of_eventuallyEq61b ?_
  filter_upwards [isOpen_efChart.mem_nhds hch] with z hz
  exact christoffel2_gEF_eq α z hz μ ν σ

private noncomputable def efChrDeriv (α : ℝ) (y : Point 4) (μ ν σ c : Fin 4) : ℝ :=
  if ((μ = 0 ∧ ν = 3 ∧ σ = 0) ∨ (μ = 3 ∧ ν = 0 ∧ σ = 0)) ∧ c = 0 then α / y 0 ^ 3
  else if μ = 3 ∧ ν = 3 ∧ σ = 0 ∧ c = 0 then α * (3 * α - 2 * y 0) / (2 * y 0 ^ 4)
  else if μ = 1 ∧ ν = 1 ∧ σ = 0 ∧ c = 0 then -1
  else if μ = 2 ∧ ν = 2 ∧ σ = 0 ∧ c = 0 then -(Real.sin (y 1) ^ 2)
  else if μ = 2 ∧ ν = 2 ∧ σ = 0 ∧ c = 1 then -(y 0 - α) * (2 * Real.sin (y 1) * Real.cos (y 1))
  else if ((μ = 0 ∧ ν = 1 ∧ σ = 1) ∨ (μ = 1 ∧ ν = 0 ∧ σ = 1) ∨
           (μ = 0 ∧ ν = 2 ∧ σ = 2) ∨ (μ = 2 ∧ ν = 0 ∧ σ = 2)) ∧ c = 0 then -(1 / y 0 ^ 2)
  else if μ = 2 ∧ ν = 2 ∧ σ = 1 ∧ c = 1 then Real.sin (y 1) ^ 2 - Real.cos (y 1) ^ 2
  else if ((μ = 1 ∧ ν = 2 ∧ σ = 2) ∨ (μ = 2 ∧ ν = 1 ∧ σ = 2)) ∧ c = 1 then -(1 / Real.sin (y 1) ^ 2)
  else if μ = 3 ∧ ν = 3 ∧ σ = 3 ∧ c = 0 then -(α / y 0 ^ 3)
  else if μ = 1 ∧ ν = 1 ∧ σ = 3 ∧ c = 0 then -1
  else if μ = 2 ∧ ν = 2 ∧ σ = 3 ∧ c = 0 then -(Real.sin (y 1) ^ 2)
  else if μ = 2 ∧ ν = 2 ∧ σ = 3 ∧ c = 1 then -(y 0 * (2 * Real.sin (y 1) * Real.cos (y 1)))
  else 0

private lemma pderiv_ef_neg_alpha_2r2 (α : ℝ) (c : Fin 4) (y : Point 4) (hr : y 0 ≠ 0) :
    pderiv (fun z : Point 4 => -(α / (2 * z 0 ^ 2))) c y = if c = 0 then α / y 0 ^ 3 else 0 := by
  have hd : HasDerivAt (fun t : ℝ => -(α / (2 * t ^ 2))) (α / y 0 ^ 3) (y 0) := by
    have hden : HasDerivAt (fun t : ℝ => 2 * t ^ 2) (4 * y 0) (y 0) := by
      convert ((hasDerivAt_id' (y 0)).pow 2).const_mul 2 using 1; ring
    convert ((hasDerivAt_const (y 0) α).div hden (mul_ne_zero two_ne_zero (pow_ne_zero 2 hr))).neg using 1
    field_simp [hr]; ring
  rw [pderiv_coord61b (fun t => -(α / (2 * t ^ 2))) 0 c y hd.differentiableAt, hd.deriv]

private lemma pderiv_ef_alpha_2r2 (α : ℝ) (c : Fin 4) (y : Point 4) (hr : y 0 ≠ 0) :
    pderiv (fun z : Point 4 => α / (2 * z 0 ^ 2)) c y = if c = 0 then -(α / y 0 ^ 3) else 0 := by
  have hd : HasDerivAt (fun t : ℝ => α / (2 * t ^ 2)) (-(α / y 0 ^ 3)) (y 0) := by
    have hden : HasDerivAt (fun t : ℝ => 2 * t ^ 2) (4 * y 0) (y 0) := by
      convert ((hasDerivAt_id' (y 0)).pow 2).const_mul 2 using 1; ring
    convert (hasDerivAt_const (y 0) α).div hden (mul_ne_zero two_ne_zero (pow_ne_zero 2 hr)) using 1
    field_simp [hr]; ring
  rw [pderiv_coord61b (fun t => α / (2 * t ^ 2)) 0 c y hd.differentiableAt, hd.deriv]

private lemma pderiv_ef_330 (α : ℝ) (c : Fin 4) (y : Point 4) (hr : y 0 ≠ 0) :
    pderiv (fun z : Point 4 => α * (z 0 - α) / (2 * z 0 ^ 3)) c y =
      if c = 0 then α * (3 * α - 2 * y 0) / (2 * y 0 ^ 4) else 0 := by
  have hd : HasDerivAt (fun t : ℝ => α * (t - α) / (2 * t ^ 3))
      (α * (3 * α - 2 * y 0) / (2 * y 0 ^ 4)) (y 0) := by
    have hnum : HasDerivAt (fun t : ℝ => α * (t - α)) α (y 0) := by
      convert ((hasDerivAt_id' (y 0)).sub (hasDerivAt_const (y 0) α)).const_mul α using 1; ring
    have hden : HasDerivAt (fun t : ℝ => 2 * t ^ 3) (6 * y 0 ^ 2) (y 0) := by
      convert ((hasDerivAt_id' (y 0)).pow 3).const_mul 2 using 1; ring
    convert hnum.div hden (mul_ne_zero two_ne_zero (pow_ne_zero 3 hr)) using 1
    field_simp [hr]; ring
  rw [pderiv_coord61b (fun t => α * (t - α) / (2 * t ^ 3)) 0 c y hd.differentiableAt, hd.deriv]

private lemma pderiv_ef_neg_sub (α : ℝ) (c : Fin 4) (y : Point 4) :
    pderiv (fun z : Point 4 => -(z 0 - α)) c y = if c = 0 then -1 else 0 := by
  have hd : HasDerivAt (fun t : ℝ => -(t - α)) (-1) (y 0) := by
    convert ((hasDerivAt_id' (y 0)).sub (hasDerivAt_const (y 0) α)).neg using 1; ring
  rw [pderiv_coord61b (fun t => -(t - α)) 0 c y hd.differentiableAt, hd.deriv]

private lemma pderiv_ef_220 (α : ℝ) (c : Fin 4) (y : Point 4) :
    pderiv (fun z : Point 4 => -(z 0 - α) * Real.sin (z 1) ^ 2) c y =
      if c = 0 then -(Real.sin (y 1) ^ 2)
      else if c = 1 then -(y 0 - α) * (2 * Real.sin (y 1) * Real.cos (y 1))
      else 0 := by
  have hd0 : HasDerivAt (fun t : ℝ => -(t - α)) (-1) (y 0) := by
    convert ((hasDerivAt_id' (y 0)).sub (hasDerivAt_const (y 0) α)).neg using 1; ring
  have hd1 : HasDerivAt (fun t : ℝ => Real.sin t ^ 2) (2 * Real.sin (y 1) * Real.cos (y 1)) (y 1) := by
    convert (Real.hasDerivAt_sin (y 1)).pow 2 using 1; ring
  rw [pderiv_mul_at61b (diff_coord61b (fun t => -(t - α)) 0 y hd0.differentiableAt)
        (diff_coord61b (fun t => Real.sin t ^ 2) 1 y hd1.differentiableAt),
    pderiv_coord61b (fun t => -(t - α)) 0 c y hd0.differentiableAt,
    pderiv_coord61b (fun t => Real.sin t ^ 2) 1 c y hd1.differentiableAt,
    hd0.deriv, hd1.deriv]
  fin_cases c <;> simp

private lemma pderiv_ef_invR (c : Fin 4) (y : Point 4) (hr : y 0 ≠ 0) :
    pderiv (fun z : Point 4 => 1 / z 0) c y = if c = 0 then -(1 / y 0 ^ 2) else 0 := by
  have hd : HasDerivAt (fun t : ℝ => 1 / t) (-(1 / y 0 ^ 2)) (y 0) := by
    convert (hasDerivAt_const (y 0) (1 : ℝ)).div (hasDerivAt_id' (y 0)) hr using 1; ring
  rw [pderiv_coord61b (fun t => 1 / t) 0 c y hd.differentiableAt, hd.deriv]

private lemma pderiv_ef_221 (c : Fin 4) (y : Point 4) :
    pderiv (fun z : Point 4 => -Real.sin (z 1) * Real.cos (z 1)) c y =
      if c = 1 then Real.sin (y 1) ^ 2 - Real.cos (y 1) ^ 2 else 0 := by
  have hd : HasDerivAt (fun t : ℝ => -Real.sin t * Real.cos t)
      (Real.sin (y 1) ^ 2 - Real.cos (y 1) ^ 2) (y 1) := by
    convert (Real.hasDerivAt_sin (y 1)).neg.mul (Real.hasDerivAt_cos (y 1)) using 1
    simp only [Pi.neg_apply]; ring
  rw [pderiv_coord61b (fun t => -Real.sin t * Real.cos t) 1 c y hd.differentiableAt, hd.deriv]

private lemma pderiv_ef_cot (c : Fin 4) (y : Point 4) (hs : Real.sin (y 1) ≠ 0) :
    pderiv (fun z : Point 4 => Real.cos (z 1) / Real.sin (z 1)) c y =
      if c = 1 then -(1 / Real.sin (y 1) ^ 2) else 0 := by
  have hd : HasDerivAt (fun t : ℝ => Real.cos t / Real.sin t) (-(1 / Real.sin (y 1) ^ 2)) (y 1) := by
    convert (Real.hasDerivAt_cos (y 1)).div (Real.hasDerivAt_sin (y 1)) hs using 1
    field_simp [hs]
    nlinarith [Real.sin_sq_add_cos_sq (y 1)]
  rw [pderiv_coord61b (fun t => Real.cos t / Real.sin t) 1 c y hd.differentiableAt, hd.deriv]

private lemma pderiv_ef_negR (c : Fin 4) (y : Point 4) :
    pderiv (fun z : Point 4 => -z 0) c y = if c = 0 then -1 else 0 := by
  have hd : HasDerivAt (fun t : ℝ => -t) (-1) (y 0) := (hasDerivAt_id' (y 0)).neg
  rw [pderiv_coord61b (fun t => -t) 0 c y hd.differentiableAt, hd.deriv]

private lemma pderiv_ef_223 (c : Fin 4) (y : Point 4) :
    pderiv (fun z : Point 4 => -(z 0 * Real.sin (z 1) ^ 2)) c y =
      if c = 0 then -(Real.sin (y 1) ^ 2)
      else if c = 1 then -(y 0 * (2 * Real.sin (y 1) * Real.cos (y 1)))
      else 0 := by
  have hd0 : HasDerivAt (fun t : ℝ => t) 1 (y 0) := hasDerivAt_id' (y 0)
  have hd1 : HasDerivAt (fun t : ℝ => Real.sin t ^ 2) (2 * Real.sin (y 1) * Real.cos (y 1)) (y 1) := by
    convert (Real.hasDerivAt_sin (y 1)).pow 2 using 1; ring
  rw [pderiv_neg,
    pderiv_mul_at61b (diff_coord61b (fun t => t) 0 y hd0.differentiableAt)
      (diff_coord61b (fun t => Real.sin t ^ 2) 1 y hd1.differentiableAt),
    pderiv_coord61b (fun t => t) 0 c y hd0.differentiableAt,
    pderiv_coord61b (fun t => Real.sin t ^ 2) 1 c y hd1.differentiableAt,
    hd0.deriv, hd1.deriv]
  fin_cases c <;> simp

private lemma pderiv_efChr_eval (α : ℝ) (y : Point 4) (hch : efChart y) (μ ν σ c : Fin 4) :
    pderiv (efChr α μ ν σ) c y = efChrDeriv α y μ ν σ c := by
  rcases hch with ⟨hr, hs⟩
  obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3 := by fin_cases σ <;> decide
  all_goals
    change pderiv (fun z : Point 4 => efChr α _ _ _ z) c y = _
    simp only [efChr, Fin.reduceEq, and_self, and_false, false_and, and_true, true_and,
      or_false, false_or, true_or, or_true, ite_true, ite_false]
    first
    | rw [pderiv_ef_neg_alpha_2r2 α c y hr.ne']
    | rw [pderiv_ef_alpha_2r2 α c y hr.ne']
    | rw [pderiv_ef_330 α c y hr.ne']
    | rw [pderiv_ef_neg_sub α c y]
    | rw [pderiv_ef_220 α c y]
    | rw [pderiv_ef_invR c y hr.ne']
    | rw [pderiv_ef_221 c y]
    | rw [pderiv_ef_cot c y hs]
    | rw [pderiv_ef_negR c y]
    | rw [pderiv_ef_223 c y]
    | rw [pderiv_const]
    obtain rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> decide
    all_goals simp [efChrDeriv]

private lemma ricci_gEF_zero (α : ℝ) (y : Point 4) (hch : efChart y) (μ ν : Fin 4) :
    ricci (gEF α) y μ ν = 0 := by
  have hch' := hch
  rcases hch with ⟨hr, hs⟩
  have hcos : Real.cos (y 1) ^ 2 = 1 - Real.sin (y 1) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (y 1)]
  unfold ricci riemann
  simp_rw [pderiv_christoffel2_gEF_eq α y hch', pderiv_efChr_eval α y hch',
    christoffel2_gEF_eq α y hch', Fin.sum_univ_four]
  obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
  all_goals
    simp only [efChr, efChrDeriv, Fin.reduceEq, and_self, and_false, false_and,
      and_true, true_and, or_false, false_or, true_or, or_true, ite_true, ite_false,
      zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
  all_goals try field_simp [hr.ne', hs]
  all_goals try simp only [hcos]
  all_goals try ring

theorem eqEddingtonFinkelsteinRegular : EqEddingtonFinkelsteinRegular := by
  constructor
  · intro α x hα hgt
    have hr : 0 < x 0 := lt_trans hα hgt
    have hpos : 0 < x 0 / α - 1 := by
      have h1 : 1 < x 0 / α := (one_lt_div hα).mpr hgt
      linarith
    have h1sub : 1 - α / x 0 ≠ 0 := by
      have : α / x 0 < 1 := (div_lt_one hr).mpr hgt
      linarith
    constructor
    · intro a μ
      have hd_v : HasDerivAt (fun r : ℝ => r + α * Real.log (r / α - 1)) ((1 - α / x 0)⁻¹) (x 0) := by
        have harg : HasDerivAt (fun r : ℝ => r / α - 1) (1 / α) (x 0) := by
          convert ((hasDerivAt_id' (x 0)).div_const α).sub (hasDerivAt_const (x 0) (1 : ℝ)) using 1; ring
        have hlog : HasDerivAt (fun r : ℝ => Real.log (r / α - 1))
            ((x 0 / α - 1)⁻¹ * (1 / α)) (x 0) := by
          simpa only [Function.comp_def] using (Real.hasDerivAt_log hpos.ne').comp (x 0) harg
        convert (hasDerivAt_id' (x 0)).add (hlog.const_mul α) using 1
        field_simp [hα.ne', hr.ne', hpos.ne', h1sub]
        ring
      obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> decide
      · have hfn : (fun z => efCoordMapExt α z 0) = fun z => (fun t : ℝ => t) (z 0) := rfl
        rw [hfn, pderiv_coord61b _ 0 μ x (hasDerivAt_id' (x 0)).differentiableAt, (hasDerivAt_id' (x 0)).deriv]
        fin_cases μ <;> simp [efJac]
      · have hfn : (fun z => efCoordMapExt α z 1) = fun z => (fun t : ℝ => t) (z 1) := rfl
        rw [hfn, pderiv_coord61b _ 1 μ x (hasDerivAt_id' (x 1)).differentiableAt, (hasDerivAt_id' (x 1)).deriv]
        fin_cases μ <;> simp [efJac]
      · have hfn : (fun z => efCoordMapExt α z 2) = fun z => (fun t : ℝ => t) (z 2) := rfl
        rw [hfn, pderiv_coord61b _ 2 μ x (hasDerivAt_id' (x 2)).differentiableAt, (hasDerivAt_id' (x 2)).deriv]
        fin_cases μ <;> simp [efJac]
      · have hfn : (fun z => efCoordMapExt α z 3) =
            fun z => (fun w : Point 4 => w 3) z + (fun w : Point 4 => w 0 + α * Real.log (w 0 / α - 1)) z := by
          funext z; simp [efCoordMapExt, add_assoc]
        rw [hfn,
          pderiv_add_at61b (diff_coord61b (fun t => t) 3 x (hasDerivAt_id' (x 3)).differentiableAt)
            (diff_coord61b (fun r => r + α * Real.log (r / α - 1)) 0 x hd_v.differentiableAt),
          pderiv_coord61b (fun t => t) 3 μ x (hasDerivAt_id' (x 3)).differentiableAt,
          pderiv_coord61b (fun r => r + α * Real.log (r / α - 1)) 0 μ x hd_v.differentiableAt,
          (hasDerivAt_id' (x 3)).deriv, hd_v.deriv]
        fin_cases μ <;> simp [efJac]
    · ext i j
      obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
      all_goals obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> decide
      all_goals
        simp only [efJac, gEF, efCoordMapExt, gSchw, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
          Matrix.tail_cons, Matrix.empty_val', Fin.sum_univ_four, Fin.reduceEq, ite_true, ite_false,
          zero_mul, mul_zero, add_zero, zero_add]
      all_goals try field_simp [hr.ne', h1sub]
      all_goals try ring
  · intro α y
    refine ⟨?_, det_gEF α y, ?_⟩
    · intro μ ν
      fin_cases μ <;> fin_cases ν <;> simp [gEF]
    · intro hch
      have hdet : (gEF α y).det ≠ 0 := by
        rw [det_gEF α y]
        exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 4 hch.1.ne') (pow_ne_zero 2 hch.2))
      have hric := ricci_gEF_zero α y hch
      have hscal : ricciScalar (gEF α) y = 0 := by
        unfold ricciScalar
        simp [hric]
      refine ⟨hdet, invMetric_gEF α y hch, hric, hscal, fun μ ν => ?_⟩
      unfold einsteinTensor
      rw [hric μ ν, hscal]
      ring

/-! ## 3. Radial null directions, causal-cone tilt at `r ≤ α`, and the supplied infall curve -/

private lemma efLineElem_expand (α : ℝ) (y : Point 4) (u : Fin 4 → ℝ) :
    efLineElem α y u =
      -2 * u 0 * u 3 - y 0 ^ 2 * u 1 ^ 2 - y 0 ^ 2 * Real.sin (y 1) ^ 2 * u 2 ^ 2 +
        (1 - α / y 0) * u 3 ^ 2 := by
  unfold efLineElem
  simp [gEF, Fin.sum_univ_four]
  ring

theorem eqHorizonTrappedSurface : EqHorizonTrappedSurface := by
  refine ⟨?_, ?_, ?_⟩
  · intro α y u hu1 hu2
    rw [efLineElem_expand, hu1, hu2]
    have hfac : -2 * u 0 * u 3 - y 0 ^ 2 * 0 ^ 2 - y 0 ^ 2 * Real.sin (y 1) ^ 2 * 0 ^ 2 +
        (1 - α / y 0) * u 3 ^ 2 = u 3 * ((1 - α / y 0) * u 3 - 2 * u 0) := by ring
    rw [hfac, mul_eq_zero, sub_eq_zero]
    constructor
    · rintro (h | h); exact Or.inl h; exact Or.inr h.symm
    · rintro (h | h); exact Or.inl h; exact Or.inr h.symm
  · intro α y u hα hr hu3 hcausal
    rw [efLineElem_expand] at hcausal
    have hang : 0 ≤ y 0 ^ 2 * u 1 ^ 2 + y 0 ^ 2 * Real.sin (y 1) ^ 2 * u 2 ^ 2 := by positivity
    constructor
    · intro heq
      have h1 : 1 - α / y 0 = 0 := by rw [heq, div_self hα.ne', sub_self]
      constructor
      · have hprod : 2 * u 0 * u 3 ≤ 0 := by
          rw [h1] at hcausal
          linarith
        nlinarith
      · intro htime
        rw [efLineElem_expand, h1] at htime
        have hprod : 2 * u 0 * u 3 < 0 := by linarith
        nlinarith
    · intro hlt
      have hneg : 1 - α / y 0 < 0 := by
        have h1 : 1 < α / y 0 := (one_lt_div hr).mpr hlt
        linarith
      have hterm : (1 - α / y 0) * u 3 ^ 2 < 0 := mul_neg_of_neg_of_pos hneg (sq_pos_of_pos hu3)
      have hprod : 2 * u 0 * u 3 < 0 := by linarith
      nlinarith
  · intro α τ₀ hα
    have h94 : 0 < 9 * α / 4 := by positivity
    refine ⟨?_, ?_, ?_⟩
    · unfold infallRadius
      have hsub : τ₀ - (τ₀ - (2 / 3 : ℝ) * α) = (2 / 3 : ℝ) * α := by ring
      rw [hsub]
      have hpow1 : ((2 / 3 : ℝ) * α) ^ ((2 : ℝ) / 3) = (((2 / 3 : ℝ) * α) ^ (2 : ℕ)) ^ ((1 : ℝ) / 3) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      rw [hpow1, ← Real.mul_rpow h94.le (by positivity)]
      have hprod : 9 * α / 4 * ((2 / 3 : ℝ) * α) ^ 2 = α ^ (3 : ℕ) := by ring
      rw [hprod, ← Real.rpow_natCast, ← Real.rpow_mul hα.le]
      norm_num
    · have hcont : Continuous (infallRadius α τ₀) := by
        unfold infallRadius
        exact continuous_const.mul ((continuous_const.sub continuous_id).rpow_const (fun _ => Or.inr (by norm_num)))
      have h0 : infallRadius α τ₀ τ₀ = 0 := by
        unfold infallRadius
        rw [sub_self, Real.zero_rpow (by norm_num), mul_zero]
      rw [← h0]
      exact hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    · intro τ hτ
      have hdt : 0 < τ₀ - τ := sub_pos.mpr hτ
      set r := infallRadius α τ₀ τ
      have hr : 0 < r := by
        dsimp only [r]; unfold infallRadius
        exact mul_pos (Real.rpow_pos_of_pos h94 _) (Real.rpow_pos_of_pos hdt _)
      have hr_cube : r ^ 3 = (9 * α / 4) * (τ₀ - τ) ^ 2 := by
        dsimp only [r]; unfold infallRadius
        have h1 : ((9 * α / 4) ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = 9 * α / 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h94.le]; norm_num
        have h2 : ((τ₀ - τ) ^ ((2 : ℝ) / 3)) ^ (3 : ℕ) = (τ₀ - τ) ^ (2 : ℕ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hdt.le]; norm_num
        rw [mul_pow, h1, h2]
      refine ⟨hr, ?_, ?_⟩
      · have hinner : HasDerivAt (fun s : ℝ => τ₀ - s) (-1) τ := by
          convert (hasDerivAt_const τ τ₀).sub (hasDerivAt_id' τ) using 1; ring
        have hpow : HasDerivAt (fun u : ℝ => u ^ ((2 : ℝ) / 3))
            (((2 : ℝ) / 3) * (τ₀ - τ) ^ ((2 : ℝ) / 3 - 1)) (τ₀ - τ) :=
          Real.hasDerivAt_rpow_const (Or.inl hdt.ne')
        have hcomp : HasDerivAt (infallRadius α τ₀)
            ((9 * α / 4) ^ ((1 : ℝ) / 3) * (((2 : ℝ) / 3) * (τ₀ - τ) ^ ((2 : ℝ) / 3 - 1) * (-1))) τ := by
          have h1 : HasDerivAt (fun s : ℝ => (τ₀ - s) ^ ((2 : ℝ) / 3))
              (((2 : ℝ) / 3) * (τ₀ - τ) ^ ((2 : ℝ) / 3 - 1) * (-1)) τ := by
            simpa only [Function.comp_def] using hpow.comp τ hinner
          exact h1.const_mul ((9 * α / 4) ^ ((1 : ℝ) / 3))
        convert hcomp using 1
        have hneg_l : 0 ≤ Real.sqrt (α / r) := Real.sqrt_nonneg _
        have hneg_r : 0 ≤ (9 * α / 4) ^ ((1 : ℝ) / 3) * ((2 / 3 : ℝ) * (τ₀ - τ) ^ ((2 : ℝ) / 3 - 1)) := by
          exact mul_nonneg (Real.rpow_nonneg h94.le _)
            (mul_nonneg (by norm_num) (Real.rpow_nonneg hdt.le _))
        suffices hpos_eq : Real.sqrt (α / r) =
            (9 * α / 4) ^ ((1 : ℝ) / 3) * ((2 / 3 : ℝ) * (τ₀ - τ) ^ ((2 : ℝ) / 3 - 1)) by
          linarith
        have hsq_eq : (Real.sqrt (α / r)) ^ 2 =
            ((9 * α / 4) ^ ((1 : ℝ) / 3) * ((2 / 3 : ℝ) * (τ₀ - τ) ^ ((2 : ℝ) / 3 - 1))) ^ 2 := by
          rw [Real.sq_sqrt (div_pos hα hr).le]
          have h3 : (((9 * α / 4) ^ ((1 : ℝ) / 3) * ((2 / 3 : ℝ) * (τ₀ - τ) ^ ((2 : ℝ) / 3 - 1))) ^ 2) * r = α := by
            have hcube_lhs : ((((9 * α / 4) ^ ((1 : ℝ) / 3) * ((2 / 3 : ℝ) * (τ₀ - τ) ^ ((2 : ℝ) / 3 - 1))) ^ 2) * r) ^ 3 = α ^ 3 := by
              rw [mul_pow, hr_cube]
              have hp1 : (((9 * α / 4) ^ ((1 : ℝ) / 3)) ^ (2 : ℕ)) ^ (3 : ℕ) = (9 * α / 4) ^ 2 := by
                rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul h94.le]; norm_num
              have hp2 : (((τ₀ - τ) ^ ((2 : ℝ) / 3 - 1)) ^ (2 : ℕ)) ^ (3 : ℕ) = ((τ₀ - τ) ^ 2)⁻¹ := by
                rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul hdt.le]
                have hexp : ((2 : ℝ) / 3 - 1) * (2 * 3 : ℕ) = (-2 : ℝ) := by norm_num
                rw [hexp, Real.rpow_neg hdt.le]
                norm_cast
              calc (((9 * α / 4) ^ ((1 : ℝ) / 3) * (2 / 3 * (τ₀ - τ) ^ ((2 : ℝ) / 3 - 1))) ^ 2) ^ 3 *
                      (9 * α / 4 * (τ₀ - τ) ^ 2)
                  = (((9 * α / 4) ^ ((1 : ℝ) / 3)) ^ 2) ^ 3 * ((2 / 3 : ℝ) ^ 2) ^ 3 *
                      (((τ₀ - τ) ^ ((2 : ℝ) / 3 - 1)) ^ 2) ^ 3 * (9 * α / 4 * (τ₀ - τ) ^ 2) := by ring
                _ = (9 * α / 4) ^ 2 * ((2 / 3 : ℝ) ^ 2) ^ 3 * ((τ₀ - τ) ^ 2)⁻¹ * (9 * α / 4 * (τ₀ - τ) ^ 2) := by
                    rw [hp1, hp2]
                _ = α ^ 3 := by field_simp [hdt.ne']; ring
            set a := (((9 * α / 4) ^ ((1 : ℝ) / 3) * (2 / 3 * (τ₀ - τ) ^ ((2 : ℝ) / 3 - 1))) ^ 2) * r
            have hnn_a : 0 ≤ a := by positivity
            have hfac : (a - α) * (a ^ 2 + a * α + α ^ 2) = 0 := by
              have : (a - α) * (a ^ 2 + a * α + α ^ 2) = a ^ 3 - α ^ 3 := by ring
              linarith
            have hpos_q : 0 < a ^ 2 + a * α + α ^ 2 := by nlinarith
            nlinarith
          rw [div_eq_iff hr.ne']
          exact h3.symm
        nlinarith [sq_nonneg (Real.sqrt (α / r) - (9 * α / 4) ^ ((1 : ℝ) / 3) * ((2 / 3 : ℝ) * (τ₀ - τ) ^ ((2 : ℝ) / 3 - 1)))]
      · intro θ φ v
        rw [efLineElem_expand]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        set s := Real.sqrt (α / r)
        have hs_nn : 0 ≤ s := Real.sqrt_nonneg _
        have hden : 1 + s ≠ 0 := by linarith
        have hsq : s ^ 2 = α / r := Real.sq_sqrt (div_pos hα hr).le
        have h1 : 1 - α / r = 1 - s ^ 2 := by rw [hsq]
        rw [h1]
        field_simp [hden]
        ring

/-! ## 4. Kruskal (1960) & Szekeres (1960) coordinates on Regions I and II -/

private lemma hasDerivAt_kruskalImplicit (α r : ℝ) (hα : 0 < α) :
    HasDerivAt (kruskalImplicit α) ((r / α ^ 2) * Real.exp (r / α)) r := by
  have h1 : HasDerivAt (fun u : ℝ => u / α - 1) (1 / α) r := by
    convert ((hasDerivAt_id' r).div_const α).sub (hasDerivAt_const r (1 : ℝ)) using 1; ring
  have h2 : HasDerivAt (fun u : ℝ => Real.exp (u / α)) (Real.exp (r / α) * (1 / α)) r := by
    simpa only [Function.comp_def] using (Real.hasDerivAt_exp (r / α)).comp r ((hasDerivAt_id' r).div_const α)
  have hfn : kruskalImplicit α = fun u : ℝ => (u / α - 1) * Real.exp (u / α) := rfl
  rw [hfn]
  convert h1.mul h2 using 1
  field_simp [hα.ne']
  ring

private lemma hasDerivAt_kruskalA (α r : ℝ) (hα : 0 < α) (hgt : α < r) :
    HasDerivAt (fun u : ℝ => Real.sqrt (u / α - 1) * Real.exp (u / (2 * α)))
      (r * Real.exp (r / (2 * α)) / (2 * α ^ 2 * Real.sqrt (r / α - 1))) r := by
  have hpos : 0 < r / α - 1 := by linarith [(one_lt_div hα).mpr hgt]
  have hs_pos : 0 < Real.sqrt (r / α - 1) := Real.sqrt_pos.mpr hpos
  have harg : HasDerivAt (fun u : ℝ => u / α - 1) (1 / α) r := by
    convert ((hasDerivAt_id' r).div_const α).sub (hasDerivAt_const r (1 : ℝ)) using 1; ring
  have hpow : HasDerivAt (fun v : ℝ => v ^ ((1 : ℝ) / 2))
      ((1 / 2 : ℝ) * (r / α - 1) ^ ((1 : ℝ) / 2 - 1)) (r / α - 1) :=
    Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
  have hsqrt : HasDerivAt (fun u : ℝ => Real.sqrt (u / α - 1))
      (1 / (2 * α * Real.sqrt (r / α - 1))) r := by
    have hcomp : HasDerivAt (fun u : ℝ => (u / α - 1) ^ ((1 : ℝ) / 2))
        ((1 / 2 : ℝ) * (r / α - 1) ^ ((1 : ℝ) / 2 - 1) * (1 / α)) r := by
      simpa only [Function.comp_def] using hpow.comp r harg
    have hfn : (fun u : ℝ => Real.sqrt (u / α - 1)) = fun u => (u / α - 1) ^ ((1 : ℝ) / 2) := by
      funext u; exact Real.sqrt_eq_rpow _
    have hcomp' : HasDerivAt (fun u : ℝ => Real.sqrt (u / α - 1))
        ((1 / 2 : ℝ) * (r / α - 1) ^ ((1 : ℝ) / 2 - 1) * (1 / α)) r := by rwa [hfn]
    convert hcomp' using 1
    have hneg : (r / α - 1) ^ ((1 : ℝ) / 2 - 1) = (Real.sqrt (r / α - 1))⁻¹ := by
      rw [Real.rpow_sub hpos, Real.rpow_one, ← Real.sqrt_eq_rpow, div_eq_iff hpos.ne',
        eq_inv_mul_iff_mul_eq₀ hs_pos.ne', Real.mul_self_sqrt hpos.le]
    rw [hneg]
    field_simp [hα.ne', hs_pos.ne']
  have hexp : HasDerivAt (fun u : ℝ => Real.exp (u / (2 * α)))
      (Real.exp (r / (2 * α)) / (2 * α)) r := by
    have hdiv : HasDerivAt (fun u : ℝ => u / (2 * α)) (1 / (2 * α)) r :=
      (hasDerivAt_id' r).div_const (2 * α)
    have h1 : HasDerivAt (fun u : ℝ => Real.exp (u / (2 * α)))
        (Real.exp (r / (2 * α)) * (1 / (2 * α))) r := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_exp _).comp r hdiv
    convert h1 using 1; ring
  convert hsqrt.mul hexp using 1
  set s := Real.sqrt (r / α - 1)
  have hsq : s ^ 2 = r / α - 1 := Real.sq_sqrt hpos.le
  have hs_ne : s ≠ 0 := hs_pos.ne'
  field_simp [hα.ne', hs_ne]
  rw [hsq]
  field_simp [hα.ne']
  ring

private lemma hasDerivAt_kruskalB (α r : ℝ) (hα : 0 < α) (_hr : 0 < r) (hlt : r < α) :
    HasDerivAt (fun u : ℝ => Real.sqrt (1 - u / α) * Real.exp (u / (2 * α)))
      (-(r * Real.exp (r / (2 * α)) / (2 * α ^ 2 * Real.sqrt (1 - r / α)))) r := by
  have hpos : 0 < 1 - r / α := by linarith [(div_lt_one hα).mpr hlt]
  have hs_pos : 0 < Real.sqrt (1 - r / α) := Real.sqrt_pos.mpr hpos
  have harg : HasDerivAt (fun u : ℝ => 1 - u / α) (-(1 / α)) r := by
    convert (hasDerivAt_const r (1 : ℝ)).sub ((hasDerivAt_id' r).div_const α) using 1; ring
  have hpow : HasDerivAt (fun v : ℝ => v ^ ((1 : ℝ) / 2))
      ((1 / 2 : ℝ) * (1 - r / α) ^ ((1 : ℝ) / 2 - 1)) (1 - r / α) :=
    Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
  have hsqrt : HasDerivAt (fun u : ℝ => Real.sqrt (1 - u / α))
      (-(1 / (2 * α * Real.sqrt (1 - r / α)))) r := by
    have hcomp : HasDerivAt (fun u : ℝ => (1 - u / α) ^ ((1 : ℝ) / 2))
        ((1 / 2 : ℝ) * (1 - r / α) ^ ((1 : ℝ) / 2 - 1) * (-(1 / α))) r := by
      simpa only [Function.comp_def] using hpow.comp r harg
    have hfn : (fun u : ℝ => Real.sqrt (1 - u / α)) = fun u => (1 - u / α) ^ ((1 : ℝ) / 2) := by
      funext u; exact Real.sqrt_eq_rpow _
    have hcomp' : HasDerivAt (fun u : ℝ => Real.sqrt (1 - u / α))
        ((1 / 2 : ℝ) * (1 - r / α) ^ ((1 : ℝ) / 2 - 1) * (-(1 / α))) r := by rwa [hfn]
    convert hcomp' using 1
    have hneg : (1 - r / α) ^ ((1 : ℝ) / 2 - 1) = (Real.sqrt (1 - r / α))⁻¹ := by
      rw [Real.rpow_sub hpos, Real.rpow_one, ← Real.sqrt_eq_rpow, div_eq_iff hpos.ne',
        eq_inv_mul_iff_mul_eq₀ hs_pos.ne', Real.mul_self_sqrt hpos.le]
    rw [hneg]
    field_simp [hα.ne', hs_pos.ne']
  have hexp : HasDerivAt (fun u : ℝ => Real.exp (u / (2 * α)))
      (Real.exp (r / (2 * α)) / (2 * α)) r := by
    have hdiv : HasDerivAt (fun u : ℝ => u / (2 * α)) (1 / (2 * α)) r :=
      (hasDerivAt_id' r).div_const (2 * α)
    have h1 : HasDerivAt (fun u : ℝ => Real.exp (u / (2 * α)))
        (Real.exp (r / (2 * α)) * (1 / (2 * α))) r := by
      simpa only [Function.comp_def] using (Real.hasDerivAt_exp _).comp r hdiv
    convert h1 using 1; ring
  convert hsqrt.mul hexp using 1
  set s := Real.sqrt (1 - r / α)
  have hsq : s ^ 2 = 1 - r / α := Real.sq_sqrt hpos.le
  have hs_ne : s ≠ 0 := hs_pos.ne'
  field_simp [hα.ne', hs_ne]
  rw [hsq]
  field_simp [hα.ne']
  ring

theorem eqKruskalSzekeres : EqKruskalSzekeres := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro α hα
    have hcont : Continuous (kruskalImplicit α) := by
      unfold kruskalImplicit; fun_prop
    have hmono : StrictMonoOn (kruskalImplicit α) (Set.Ioi 0) := by
      refine strictMonoOn_of_deriv_pos (convex_Ioi 0) hcont.continuousOn ?_
      intro r hr
      rw [interior_Ioi] at hr
      have hrpos : 0 < r := hr
      rw [(hasDerivAt_kruskalImplicit α r hα).deriv]
      positivity
    refine ⟨hmono, ?_, ?_⟩
    · unfold kruskalImplicit
      rw [div_self hα.ne', sub_self, zero_mul]
    · intro X T hdom
      set c := X ^ 2 - T ^ 2
      have hc : -1 < c := by dsimp only [c]; linarith
      set r₂ := α * (max c 0 + 2)
      have hr₂_pos : 0 < r₂ := mul_pos hα (by positivity)
      have h0_val : kruskalImplicit α 0 = -1 := by
        unfold kruskalImplicit; simp
      have hr₂_gt : c < kruskalImplicit α r₂ := by
        unfold kruskalImplicit
        have hdiv : r₂ / α = max c 0 + 2 := by dsimp only [r₂]; field_simp [hα.ne']
        rw [hdiv]
        have hexp : 1 ≤ Real.exp (max c 0 + 2) := by
          have hnn : 0 ≤ max c 0 + 2 := by positivity
          exact Real.one_le_exp hnn
        have hlin : c < max c 0 + 2 - 1 := by
          have : c ≤ max c 0 := le_max_left c 0
          linarith
        have hpos_lin : 0 < max c 0 + 2 - 1 := by
          have : 0 ≤ max c 0 := le_max_right c 0
          linarith
        nlinarith
      have hmem : c ∈ Set.Ioo (kruskalImplicit α 0) (kruskalImplicit α r₂) := by
        rw [h0_val]; exact ⟨hc, hr₂_gt⟩
      obtain ⟨r, ⟨hr0, _⟩, hreq⟩ := intermediate_value_Ioo hr₂_pos.le hcont.continuousOn hmem
      refine ⟨r, ⟨hr0, hreq⟩, ?_⟩
      rintro r' ⟨hr'0, hr'eq⟩
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := hmono hr'0 hr0 hlt; linarith
      · have := hmono hr0 hr'0 hgt; linarith
  · intro α r θ hα hr
    have hFpos : 0 < kruskalFactor α r := by unfold kruskalFactor; positivity
    have hFα : kruskalFactor α α = 4 * α ^ 2 * (Real.exp 1)⁻¹ := by
      unfold kruskalFactor
      rw [div_self hα.ne', Real.exp_neg]
      field_simp [hα.ne']
    have hdet : (gKruskal α r θ).det = -(kruskalFactor α r ^ 2 * r ^ 4 * Real.sin θ ^ 2) := by
      simp [gKruskal, Matrix.det_diagonal, Fin.prod_univ_four]
      ring
    refine ⟨hFpos, hFα, hdet, ?_⟩
    intro hs
    rw [hdet]
    exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hFpos.ne') (pow_ne_zero 4 hr.ne')) (pow_ne_zero 2 hs))
  · intro α x hα hgt
    have hr : 0 < x 0 := lt_trans hα hgt
    have hpos : 0 < x 0 / α - 1 := by linarith [(one_lt_div hα).mpr hgt]
    have h1sub : 1 - α / x 0 ≠ 0 := by
      have : α / x 0 < 1 := (div_lt_one hr).mpr hgt
      linarith
    have hs_pos : 0 < Real.sqrt (x 0 / α - 1) := Real.sqrt_pos.mpr hpos
    have hsq : Real.sqrt (x 0 / α - 1) ^ 2 = x 0 / α - 1 := Real.sq_sqrt hpos.le
    have hexp_sq : Real.exp (x 0 / (2 * α)) ^ 2 = Real.exp (x 0 / α) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hexp_cancel : Real.exp (-(x 0 / α)) * Real.exp (x 0 / α) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hcs : Real.cosh (x 3 / (2 * α)) ^ 2 = 1 + Real.sinh (x 3 / (2 * α)) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq (x 3 / (2 * α))]
    refine ⟨?_, ?_, ?_⟩
    · simp only [kruskalMapI, kruskalImplicit, Matrix.cons_val_zero, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      have hfac : (Real.sqrt (x 0 / α - 1) * Real.exp (x 0 / (2 * α)) * Real.cosh (x 3 / (2 * α))) ^ 2 -
          (Real.sqrt (x 0 / α - 1) * Real.exp (x 0 / (2 * α)) * Real.sinh (x 3 / (2 * α))) ^ 2 =
          Real.sqrt (x 0 / α - 1) ^ 2 * Real.exp (x 0 / (2 * α)) ^ 2 *
            (Real.cosh (x 3 / (2 * α)) ^ 2 - Real.sinh (x 3 / (2 * α)) ^ 2) := by ring
      rw [hfac, hsq, hexp_sq, Real.cosh_sq_sub_sinh_sq, mul_one]
    · intro a μ
      have hdA := hasDerivAt_kruskalA α (x 0) hα hgt
      have hdC : HasDerivAt (fun t : ℝ => Real.cosh (t / (2 * α)))
          (Real.sinh (x 3 / (2 * α)) / (2 * α)) (x 3) := by
        have h1 : HasDerivAt (fun t : ℝ => Real.cosh (t / (2 * α)))
            (Real.sinh (x 3 / (2 * α)) * (1 / (2 * α))) (x 3) := by
          simpa only [Function.comp_def] using
            (Real.hasDerivAt_cosh (x 3 / (2 * α))).comp (x 3) ((hasDerivAt_id' (x 3)).div_const (2 * α))
        convert h1 using 1; ring
      have hdS : HasDerivAt (fun t : ℝ => Real.sinh (t / (2 * α)))
          (Real.cosh (x 3 / (2 * α)) / (2 * α)) (x 3) := by
        have h1 : HasDerivAt (fun t : ℝ => Real.sinh (t / (2 * α)))
            (Real.cosh (x 3 / (2 * α)) * (1 / (2 * α))) (x 3) := by
          simpa only [Function.comp_def] using
            (Real.hasDerivAt_sinh (x 3 / (2 * α))).comp (x 3) ((hasDerivAt_id' (x 3)).div_const (2 * α))
        convert h1 using 1; ring
      obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> decide
      · have hfn : (fun z => kruskalMapI α z 0) =
            fun z => (fun w : Point 4 => Real.sqrt (w 0 / α - 1) * Real.exp (w 0 / (2 * α))) z *
              (fun w : Point 4 => Real.cosh (w 3 / (2 * α))) z := rfl
        rw [hfn,
          pderiv_mul_at61b (diff_coord61b _ 0 x hdA.differentiableAt) (diff_coord61b _ 3 x hdC.differentiableAt),
          pderiv_coord61b _ 0 μ x hdA.differentiableAt, pderiv_coord61b _ 3 μ x hdC.differentiableAt,
          hdA.deriv, hdC.deriv]
        fin_cases μ <;> (simp [kruskalJacI]; try ring)
      · have hfn : (fun z => kruskalMapI α z 1) = fun z => (fun t : ℝ => t) (z 1) := rfl
        rw [hfn, pderiv_coord61b _ 1 μ x (hasDerivAt_id' (x 1)).differentiableAt, (hasDerivAt_id' (x 1)).deriv]
        fin_cases μ <;> simp [kruskalJacI]
      · have hfn : (fun z => kruskalMapI α z 2) = fun z => (fun t : ℝ => t) (z 2) := rfl
        rw [hfn, pderiv_coord61b _ 2 μ x (hasDerivAt_id' (x 2)).differentiableAt, (hasDerivAt_id' (x 2)).deriv]
        fin_cases μ <;> simp [kruskalJacI]
      · have hfn : (fun z => kruskalMapI α z 3) =
            fun z => (fun w : Point 4 => Real.sqrt (w 0 / α - 1) * Real.exp (w 0 / (2 * α))) z *
              (fun w : Point 4 => Real.sinh (w 3 / (2 * α))) z := rfl
        rw [hfn,
          pderiv_mul_at61b (diff_coord61b _ 0 x hdA.differentiableAt) (diff_coord61b _ 3 x hdS.differentiableAt),
          pderiv_coord61b _ 0 μ x hdA.differentiableAt, pderiv_coord61b _ 3 μ x hdS.differentiableAt,
          hdA.deriv, hdS.deriv]
        fin_cases μ <;> (simp [kruskalJacI]; try ring)
    · ext i j
      obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
      all_goals obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> decide
      all_goals
        simp only [kruskalJacI, gKruskal, kruskalFactor, gSchw, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
          Matrix.tail_cons, Matrix.empty_val', Fin.sum_univ_four, Fin.reduceEq, ite_true, ite_false,
          zero_mul, mul_zero, add_zero, zero_add]
      all_goals try ring1
      all_goals
        set s := Real.sqrt (x 0 / α - 1)
        set E := Real.exp (x 0 / (2 * α))
        set Em := Real.exp (-(x 0 / α))
        set C := Real.cosh (x 3 / (2 * α))
        set S := Real.sinh (x 3 / (2 * α))
        have hE_ne : E ≠ 0 := Real.exp_ne_zero _
        have hs_ne : s ≠ 0 := hs_pos.ne'
        have hEm : Em = (E ^ 2)⁻¹ := by
          have h1 : Em * E ^ 2 = 1 := by rw [show E ^ 2 = Real.exp (x 0 / α) from hexp_sq]; exact hexp_cancel
          rw [← mul_one (E ^ 2)⁻¹, ← h1]; field_simp [hE_ne]
        have hC2 : C ^ 2 = 1 + S ^ 2 := hcs
        have hs2 : s ^ 2 = x 0 / α - 1 := hsq
        have hsub_ne : -α + x 0 ≠ 0 := by linarith
        rw [hEm]
        field_simp [hα.ne', hr.ne', hs_ne, h1sub, hE_ne]
        ring_nf
        repeat rw [hC2]
        ring_nf
        repeat rw [hs2]
        field_simp [hα.ne', hr.ne', hsub_ne]
        ring
  · intro α x hα hr hlt
    have hpos : 0 < 1 - x 0 / α := by linarith [(div_lt_one hα).mpr hlt]
    have h1sub : 1 - α / x 0 ≠ 0 := by
      have : 1 < α / x 0 := (one_lt_div hr).mpr hlt
      linarith
    have hs_pos : 0 < Real.sqrt (1 - x 0 / α) := Real.sqrt_pos.mpr hpos
    have hsq : Real.sqrt (1 - x 0 / α) ^ 2 = 1 - x 0 / α := Real.sq_sqrt hpos.le
    have hexp_sq : Real.exp (x 0 / (2 * α)) ^ 2 = Real.exp (x 0 / α) := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hexp_cancel : Real.exp (-(x 0 / α)) * Real.exp (x 0 / α) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hcs : Real.cosh (x 3 / (2 * α)) ^ 2 = 1 + Real.sinh (x 3 / (2 * α)) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq (x 3 / (2 * α))]
    refine ⟨?_, ?_, ?_⟩
    · simp only [kruskalMapII, kruskalImplicit, Matrix.cons_val_zero, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      have hfac : (Real.sqrt (1 - x 0 / α) * Real.exp (x 0 / (2 * α)) * Real.sinh (x 3 / (2 * α))) ^ 2 -
          (Real.sqrt (1 - x 0 / α) * Real.exp (x 0 / (2 * α)) * Real.cosh (x 3 / (2 * α))) ^ 2 =
          -(Real.sqrt (1 - x 0 / α) ^ 2 * Real.exp (x 0 / (2 * α)) ^ 2 *
            (Real.cosh (x 3 / (2 * α)) ^ 2 - Real.sinh (x 3 / (2 * α)) ^ 2)) := by ring
      rw [hfac, hsq, hexp_sq, Real.cosh_sq_sub_sinh_sq, mul_one]
      ring
    · intro a μ
      have hdB := hasDerivAt_kruskalB α (x 0) hα hr hlt
      have hdC : HasDerivAt (fun t : ℝ => Real.cosh (t / (2 * α)))
          (Real.sinh (x 3 / (2 * α)) / (2 * α)) (x 3) := by
        have h1 : HasDerivAt (fun t : ℝ => Real.cosh (t / (2 * α)))
            (Real.sinh (x 3 / (2 * α)) * (1 / (2 * α))) (x 3) := by
          simpa only [Function.comp_def] using
            (Real.hasDerivAt_cosh (x 3 / (2 * α))).comp (x 3) ((hasDerivAt_id' (x 3)).div_const (2 * α))
        convert h1 using 1; ring
      have hdS : HasDerivAt (fun t : ℝ => Real.sinh (t / (2 * α)))
          (Real.cosh (x 3 / (2 * α)) / (2 * α)) (x 3) := by
        have h1 : HasDerivAt (fun t : ℝ => Real.sinh (t / (2 * α)))
            (Real.cosh (x 3 / (2 * α)) * (1 / (2 * α))) (x 3) := by
          simpa only [Function.comp_def] using
            (Real.hasDerivAt_sinh (x 3 / (2 * α))).comp (x 3) ((hasDerivAt_id' (x 3)).div_const (2 * α))
        convert h1 using 1; ring
      obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> decide
      · have hfn : (fun z => kruskalMapII α z 0) =
            fun z => (fun w : Point 4 => Real.sqrt (1 - w 0 / α) * Real.exp (w 0 / (2 * α))) z *
              (fun w : Point 4 => Real.sinh (w 3 / (2 * α))) z := rfl
        rw [hfn,
          pderiv_mul_at61b (diff_coord61b _ 0 x hdB.differentiableAt) (diff_coord61b _ 3 x hdS.differentiableAt),
          pderiv_coord61b _ 0 μ x hdB.differentiableAt, pderiv_coord61b _ 3 μ x hdS.differentiableAt,
          hdB.deriv, hdS.deriv]
        fin_cases μ <;> (simp [kruskalJacII]; try ring)
      · have hfn : (fun z => kruskalMapII α z 1) = fun z => (fun t : ℝ => t) (z 1) := rfl
        rw [hfn, pderiv_coord61b _ 1 μ x (hasDerivAt_id' (x 1)).differentiableAt, (hasDerivAt_id' (x 1)).deriv]
        fin_cases μ <;> simp [kruskalJacII]
      · have hfn : (fun z => kruskalMapII α z 2) = fun z => (fun t : ℝ => t) (z 2) := rfl
        rw [hfn, pderiv_coord61b _ 2 μ x (hasDerivAt_id' (x 2)).differentiableAt, (hasDerivAt_id' (x 2)).deriv]
        fin_cases μ <;> simp [kruskalJacII]
      · have hfn : (fun z => kruskalMapII α z 3) =
            fun z => (fun w : Point 4 => Real.sqrt (1 - w 0 / α) * Real.exp (w 0 / (2 * α))) z *
              (fun w : Point 4 => Real.cosh (w 3 / (2 * α))) z := rfl
        rw [hfn,
          pderiv_mul_at61b (diff_coord61b _ 0 x hdB.differentiableAt) (diff_coord61b _ 3 x hdC.differentiableAt),
          pderiv_coord61b _ 0 μ x hdB.differentiableAt, pderiv_coord61b _ 3 μ x hdC.differentiableAt,
          hdB.deriv, hdC.deriv]
        fin_cases μ <;> (simp [kruskalJacII]; try ring)
    · ext i j
      obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
      all_goals obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> decide
      all_goals
        simp only [kruskalJacII, gKruskal, kruskalFactor, gSchw, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
          Matrix.tail_cons, Matrix.empty_val', Fin.sum_univ_four, Fin.reduceEq, ite_true, ite_false,
          zero_mul, mul_zero, add_zero, zero_add]
      all_goals try ring1
      all_goals
        set s := Real.sqrt (1 - x 0 / α)
        set E := Real.exp (x 0 / (2 * α))
        set Em := Real.exp (-(x 0 / α))
        set C := Real.cosh (x 3 / (2 * α))
        set S := Real.sinh (x 3 / (2 * α))
        have hE_ne : E ≠ 0 := Real.exp_ne_zero _
        have hs_ne : s ≠ 0 := hs_pos.ne'
        have hEm : Em = (E ^ 2)⁻¹ := by
          have h1 : Em * E ^ 2 = 1 := by rw [show E ^ 2 = Real.exp (x 0 / α) from hexp_sq]; exact hexp_cancel
          rw [← mul_one (E ^ 2)⁻¹, ← h1]; field_simp [hE_ne]
        have hC2 : C ^ 2 = 1 + S ^ 2 := hcs
        have hs2 : s ^ 2 = 1 - x 0 / α := hsq
        have hsub_ne : -α + x 0 ≠ 0 := by linarith
        rw [hEm]
        field_simp [hα.ne', hr.ne', hs_ne, h1sub, hE_ne]
        ring_nf
        repeat rw [hC2]
        ring_nf
        repeat rw [hs2]
        field_simp [hα.ne', hr.ne', hsub_ne]
        ring

end Einstein1916.Schwarzschild
