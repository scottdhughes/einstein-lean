import EinsteinFormal.FLRW1935.Statements74
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Proofs for Robertson (1935–1936), Walker (1937), and Etherington (1933): Unified FLRW Cosmology, leg 74

Proves all three statements of `EinsteinFormal.FLRW1935.Statements74`:
* `eqRWEinsteinEquations`
* `eqRWCurvaturePullbacks`
* `eqRWRedshiftAndEtherington`
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Einstein1935.FLRW

open Matrix Finset Set Filter Topology MeasureTheory
open EinsteinFormal.Core
open Einstein1922.Friedmann (gFLRW)
open Einstein1927.Lemaitre (comovingDist)

/-! ## 1. Coordinate partial derivatives and Christoffel symbols of `gRW k a` -/

private lemma fin4_val_three : ((3 : Fin 4) : ℕ) = 3 := rfl

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := by
  intro i; fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma isOpen_rwChart (k : ℝ) : IsOpen {x : Point 4 | rwChart k x} := by
  have h1 : IsOpen {x : Point 4 | x 0 ≠ 0} := isOpen_ne.preimage (continuous_apply 0)
  have h2 : IsOpen {x : Point 4 | 1 - k * x 0 ^ 2 ≠ 0} :=
    isOpen_ne.preimage (by fun_prop)
  have h3 : IsOpen {x : Point 4 | Real.sin (x 1) ≠ 0} :=
    isOpen_ne.preimage (Real.continuous_sin.comp (continuous_apply 1))
  exact h1.inter (h2.inter h3)

private lemma diffAt_deriv_of_contDiff2 {f : ℝ → ℝ} {t : ℝ} (hf2 : ContDiffAt ℝ 2 f t) :
    DifferentiableAt ℝ (deriv f) t := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) t :=
    (hf2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hclm : DifferentiableAt ℝ (fun s => fderiv ℝ f s 1) t :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp t hfd
  refine hclm.congr_of_eventuallyEq ?_
  filter_upwards [hf2.eventually (by simp)] with s hs
  exact (hs.differentiableAt (by norm_num)).hasFDerivAt.hasDerivAt.deriv

private lemma pderiv_coord4 (f : ℝ → ℝ) (i c : Fin 4) (x : Point 4) (hf : DifferentiableAt ℝ f (x i)) :
    pderiv (fun z : Point 4 => f (z i)) c x = if c = i then deriv f (x i) else 0 := by
  let pr : Point 4 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hcomp : HasFDerivAt (fun z : Point 4 => f (z i)) ((deriv f (x i)) • pr) x := by
    have h1 : HasFDerivAt (fun z : Point 4 => f (z i))
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f (x i))).comp pr) x :=
      hf.hasDerivAt.hasFDerivAt.comp x pr.hasFDerivAt
    convert h1 using 1
    ext v; change deriv f (x i) * v i = v i * deriv f (x i); ring
  simp only [pderiv, hcomp.fderiv, _root_.smul_apply, smul_eq_mul, pr,
    ContinuousLinearMap.proj_apply, Pi.single_apply]
  by_cases h : c = i
  · subst h; simp
  · have hne : i ≠ c := fun heq => h heq.symm
    simp [h, hne]

private lemma pderiv_mul4 {f g : Point 4 → ℝ} {c : Fin 4} {x : Point 4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv (fun z => f z * g z) c x = pderiv f c x * g x + f x * pderiv g c x := by
  have h := (hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv
  simp only [pderiv, h, _root_.add_apply, _root_.smul_apply, smul_eq_mul]; ring

private lemma diff_coord4 (f : ℝ → ℝ) (i : Fin 4) (x : Point 4) (hf : DifferentiableAt ℝ f (x i)) :
    DifferentiableAt ℝ (fun z : Point 4 => f (z i)) x :=
  hf.comp x (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).differentiableAt

private lemma invMetric_gRW {k : ℝ} {a : ℝ → ℝ} {x : Point 4}
    (ha : a (x 3) ≠ 0) (hch : rwChart k x) :
    invMetric (gRW k a) x = gRWInv k a x := by
  unfold invMetric
  apply Matrix.inv_eq_right_inv
  ext i j
  have hr : x 0 ≠ 0 := hch.1
  have hf : 1 - k * x 0 ^ 2 ≠ 0 := hch.2.1
  have hs : Real.sin (x 1) ≠ 0 := hch.2.2
  fin_cases i <;> fin_cases j <;>
    simp [gRW, gRWInv, Matrix.mul_apply, Fin.sum_univ_four] <;>
    field_simp [ha, hr, hf, hs]

private lemma pderiv_gRW_00 (k : ℝ) (a : ℝ → ℝ) (c : Fin 4) (x : Point 4)
    (ha : DifferentiableAt ℝ a (x 3)) (hf : 1 - k * x 0 ^ 2 ≠ 0) :
    pderiv (fun z => gRW k a z 0 0) c x =
      if c = 0 then -(2 * k * x 0 * a (x 3) ^ 2 / (1 - k * x 0 ^ 2) ^ 2)
      else if c = 3 then -(2 * a (x 3) * deriv a (x 3) / (1 - k * x 0 ^ 2))
      else 0 := by
  have hfn : (fun z => gRW k a z 0 0) =
      fun z => -((fun w => a (w 3) ^ 2) z * (fun w => (1 - k * w 0 ^ 2)⁻¹) z) := by
    funext z; simp [gRW, div_eq_mul_inv]
  have hd_inv : HasDerivAt (fun r : ℝ => (1 - k * r ^ 2)⁻¹)
      (2 * k * x 0 / (1 - k * x 0 ^ 2) ^ 2) (x 0) := by
    have hinner : HasDerivAt (fun r : ℝ => 1 - k * r ^ 2) (-(2 * k * x 0)) (x 0) := by
      have h1 : HasDerivAt (fun r : ℝ => k * r ^ 2) (2 * k * x 0) (x 0) := by
        convert ((hasDerivAt_id' (x 0)).pow 2).const_mul k using 1; ring
      convert (hasDerivAt_const (x 0) (1 : ℝ)).sub h1 using 1; ring
    convert hinner.inv hf using 1; ring
  have hd_a2 : HasDerivAt (fun t : ℝ => a t ^ 2) (2 * a (x 3) * deriv a (x 3)) (x 3) := by
    convert ha.hasDerivAt.fun_pow 2 using 1; ring
  rw [hfn, pderiv_neg,
      pderiv_mul4 (diff_coord4 _ 3 x hd_a2.differentiableAt)
        (diff_coord4 _ 0 x hd_inv.differentiableAt),
      pderiv_coord4 _ 3 c x hd_a2.differentiableAt,
      pderiv_coord4 _ 0 c x hd_inv.differentiableAt,
      hd_a2.deriv, hd_inv.deriv]
  fin_cases c <;> simp <;> ring

private lemma pderiv_gRW_11 (k : ℝ) (a : ℝ → ℝ) (c : Fin 4) (x : Point 4)
    (ha : DifferentiableAt ℝ a (x 3)) :
    pderiv (fun z => gRW k a z 1 1) c x =
      if c = 0 then -(2 * a (x 3) ^ 2 * x 0)
      else if c = 3 then -(2 * a (x 3) * deriv a (x 3) * x 0 ^ 2)
      else 0 := by
  have hfn : (fun z => gRW k a z 1 1) =
      fun z => -((fun w => a (w 3) ^ 2) z * (fun w => w 0 ^ 2) z) := by
    funext z; simp [gRW]
  have hd_a2 : HasDerivAt (fun t : ℝ => a t ^ 2) (2 * a (x 3) * deriv a (x 3)) (x 3) := by
    convert ha.hasDerivAt.fun_pow 2 using 1; ring
  have hd_r2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * x 0) (x 0) := by
    convert (hasDerivAt_id' (x 0)).pow 2 using 1; ring
  rw [hfn, pderiv_neg,
      pderiv_mul4 (diff_coord4 _ 3 x hd_a2.differentiableAt)
        (diff_coord4 _ 0 x hd_r2.differentiableAt),
      pderiv_coord4 _ 3 c x hd_a2.differentiableAt,
      pderiv_coord4 _ 0 c x hd_r2.differentiableAt,
      hd_a2.deriv, hd_r2.deriv]
  fin_cases c <;> simp
  ring

private lemma pderiv_gRW_22 (k : ℝ) (a : ℝ → ℝ) (c : Fin 4) (x : Point 4)
    (ha : DifferentiableAt ℝ a (x 3)) :
    pderiv (fun z => gRW k a z 2 2) c x =
      if c = 0 then -(2 * a (x 3) ^ 2 * x 0 * Real.sin (x 1) ^ 2)
      else if c = 1 then -(a (x 3) ^ 2 * x 0 ^ 2 * (2 * Real.sin (x 1) * Real.cos (x 1)))
      else if c = 3 then -(2 * a (x 3) * deriv a (x 3) * x 0 ^ 2 * Real.sin (x 1) ^ 2)
      else 0 := by
  have hfn : (fun z => gRW k a z 2 2) =
      fun z => (fun w => gRW k a w 1 1) z * (fun w => Real.sin (w 1) ^ 2) z := by
    funext z; simp [gRW]
  have hd_g11 : DifferentiableAt ℝ (fun w => gRW k a w 1 1) x := by
    have h1 : (fun w => gRW k a w 1 1) = fun w => -(a (w 3) ^ 2 * w 0 ^ 2) := by
      funext w; simp [gRW]
    rw [h1]
    exact ((diff_coord4 (fun t => a t ^ 2) 3 x (ha.pow 2)).mul
      (diff_coord4 (fun r => r ^ 2) 0 x (differentiableAt_id.pow 2))).neg
  have hd_s2 : HasDerivAt (fun θ : ℝ => Real.sin θ ^ 2) (2 * Real.sin (x 1) * Real.cos (x 1)) (x 1) := by
    convert (Real.hasDerivAt_sin (x 1)).fun_pow 2 using 1; ring
  rw [hfn, pderiv_mul4 hd_g11 (diff_coord4 _ 1 x hd_s2.differentiableAt),
      pderiv_gRW_11 k a c x ha,
      pderiv_coord4 _ 1 c x hd_s2.differentiableAt, hd_s2.deriv]
  simp only [gRW, Matrix.diagonal_apply_eq, Matrix.cons_val_one, Matrix.head_cons]
  fin_cases c <;> simp

private lemma pderiv_gRW_off (k : ℝ) (a : ℝ → ℝ) {μ ν : Fin 4} (hne : μ ≠ ν) (c : Fin 4) (x : Point 4) :
    pderiv (fun z => gRW k a z μ ν) c x = 0 := by
  have hfn : (fun z => gRW k a z μ ν) = fun _ => (0 : ℝ) := by
    funext z; simp [gRW, Matrix.diagonal_apply_ne _ hne]
  rw [hfn, pderiv_const]

private lemma pderiv_gRW_33 (k : ℝ) (a : ℝ → ℝ) (c : Fin 4) (x : Point 4) :
    pderiv (fun z => gRW k a z 3 3) c x = 0 := by
  have hfn : (fun z => gRW k a z 3 3) = fun _ => (1 : ℝ) := by
    funext z; simp [gRW]
  rw [hfn, pderiv_const]

/-- Exact closed-form Christoffel symbols `Γ^σ_{μν}` of `gRW k a`. -/
private noncomputable def chrRW (k : ℝ) (a : ℝ → ℝ) (μ ν σ : Fin 4) (x : Point 4) : ℝ :=
  match σ.val, μ.val, ν.val with
  | 0, 0, 0 => k * x 0 / (1 - k * x 0 ^ 2)
  | 0, 1, 1 => -(x 0 * (1 - k * x 0 ^ 2))
  | 0, 2, 2 => -(x 0 * (1 - k * x 0 ^ 2) * Real.sin (x 1) ^ 2)
  | 0, 0, 3 => deriv a (x 3) / a (x 3)
  | 0, 3, 0 => deriv a (x 3) / a (x 3)
  | 1, 0, 1 => (x 0)⁻¹
  | 1, 1, 0 => (x 0)⁻¹
  | 1, 1, 3 => deriv a (x 3) / a (x 3)
  | 1, 3, 1 => deriv a (x 3) / a (x 3)
  | 1, 2, 2 => -(Real.sin (x 1) * Real.cos (x 1))
  | 2, 0, 2 => (x 0)⁻¹
  | 2, 2, 0 => (x 0)⁻¹
  | 2, 1, 2 => Real.cos (x 1) / Real.sin (x 1)
  | 2, 2, 1 => Real.cos (x 1) / Real.sin (x 1)
  | 2, 2, 3 => deriv a (x 3) / a (x 3)
  | 2, 3, 2 => deriv a (x 3) / a (x 3)
  | 3, 0, 0 => a (x 3) * deriv a (x 3) / (1 - k * x 0 ^ 2)
  | 3, 1, 1 => a (x 3) * deriv a (x 3) * x 0 ^ 2
  | 3, 2, 2 => a (x 3) * deriv a (x 3) * x 0 ^ 2 * Real.sin (x 1) ^ 2
  | _, _, _ => 0

private lemma christoffel2_gRW_eq (k : ℝ) (a : ℝ → ℝ) (x : Point 4)
    (ha_diff : DifferentiableAt ℝ a (x 3)) (ha : a (x 3) ≠ 0) (hch : rwChart k x)
    (μ ν σ : Fin 4) :
    christoffel2 (gRW k a) μ ν σ x = chrRW k a μ ν σ x := by
  have hr : x 0 ≠ 0 := hch.1
  have hf : 1 - k * x 0 ^ 2 ≠ 0 := hch.2.1
  have hs : Real.sin (x 1) ≠ 0 := hch.2.2
  unfold christoffel2 christoffel1
  rw [invMetric_gRW ha hch, Fin.sum_univ_four]
  induction σ using fin4_cases <;> induction μ using fin4_cases <;> induction ν using fin4_cases <;>
    simp only [gRWInv, chrRW, Matrix.diagonal_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.reduceEq, ne_eq, not_false_eq_true, reduceCtorEq,
      zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub,
      pderiv_gRW_00 k a _ x ha_diff hf, pderiv_gRW_11 k a _ x ha_diff,
      pderiv_gRW_22 k a _ x ha_diff, pderiv_gRW_33 k a _ x,
      pderiv_gRW_off k a (by decide : (0 : Fin 4) ≠ 1) _ x,
      pderiv_gRW_off k a (by decide : (0 : Fin 4) ≠ 2) _ x,
      pderiv_gRW_off k a (by decide : (0 : Fin 4) ≠ 3) _ x,
      pderiv_gRW_off k a (by decide : (1 : Fin 4) ≠ 0) _ x,
      pderiv_gRW_off k a (by decide : (1 : Fin 4) ≠ 2) _ x,
      pderiv_gRW_off k a (by decide : (1 : Fin 4) ≠ 3) _ x,
      pderiv_gRW_off k a (by decide : (2 : Fin 4) ≠ 0) _ x,
      pderiv_gRW_off k a (by decide : (2 : Fin 4) ≠ 1) _ x,
      pderiv_gRW_off k a (by decide : (2 : Fin 4) ≠ 3) _ x,
      pderiv_gRW_off k a (by decide : (3 : Fin 4) ≠ 0) _ x,
      pderiv_gRW_off k a (by decide : (3 : Fin 4) ≠ 1) _ x,
      pderiv_gRW_off k a (by decide : (3 : Fin 4) ≠ 2) _ x,
      ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three] <;>
    (field_simp [ha, hr, hf, hs]; try ring)

private lemma christoffel2_gRW_eventuallyEq (k : ℝ) (a : ℝ → ℝ) (x : Point 4)
    (ha2 : ContDiffAt ℝ 2 a (x 3)) (ha : a (x 3) ≠ 0) (hch : rwChart k x) (μ ν σ : Fin 4) :
    christoffel2 (gRW k a) μ ν σ =ᶠ[𝓝 x] chrRW k a μ ν σ := by
  have h1 : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 a (z 3) :=
    (continuous_apply 3).continuousAt.eventually (ha2.eventually (by simp))
  have h2 : ∀ᶠ z in 𝓝 x, a (z 3) ≠ 0 :=
    ((ha2.continuousAt.comp (x := x) (continuous_apply 3).continuousAt).eventually_ne ha)
  have h3 : ∀ᶠ z in 𝓝 x, rwChart k z := (isOpen_rwChart k).mem_nhds hch
  filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
  exact christoffel2_gRW_eq k a z (hz1.differentiableAt (by norm_num)) hz2 hz3 μ ν σ

/-! ## 2. Exact derivatives of `chrRW` and 16-component Ricci / Einstein tensors -/

private lemma pderiv_chrRW_val (k : ℝ) (a : ℝ → ℝ) (x : Point 4)
    (ha2 : ContDiffAt ℝ 2 a (x 3)) (ha : a (x 3) ≠ 0) (hch : rwChart k x) :
    let r := x 0; let f := 1 - k * r ^ 2; let s := Real.sin (x 1); let c := Real.cos (x 1)
    let av := a (x 3); let ad := deriv a (x 3); let add := deriv (deriv a) (x 3)
    pderiv (chrRW k a 0 0 0) 0 x = k * (1 + k * r ^ 2) / f ^ 2 ∧
    pderiv (chrRW k a 0 0 0) 3 x = 0 ∧
    pderiv (chrRW k a 1 1 0) 0 x = -(1 - 3 * k * r ^ 2) ∧
    pderiv (chrRW k a 2 2 0) 0 x = -(1 - 3 * k * r ^ 2) * s ^ 2 ∧
    pderiv (chrRW k a 2 2 0) 1 x = -2 * r * f * s * c ∧
    pderiv (chrRW k a 0 3 0) 0 x = 0 ∧
    pderiv (chrRW k a 0 3 0) 3 x = (add * av - ad ^ 2) / av ^ 2 ∧
    pderiv (chrRW k a 0 1 1) 0 x = -(r ^ 2)⁻¹ ∧
    pderiv (chrRW k a 0 1 1) 3 x = 0 ∧
    pderiv (chrRW k a 1 3 1) 1 x = 0 ∧
    pderiv (chrRW k a 1 3 1) 3 x = (add * av - ad ^ 2) / av ^ 2 ∧
    pderiv (chrRW k a 2 2 1) 1 x = -(c ^ 2 - s ^ 2) ∧
    pderiv (chrRW k a 0 2 2) 0 x = -(r ^ 2)⁻¹ ∧
    pderiv (chrRW k a 0 2 2) 3 x = 0 ∧
    pderiv (chrRW k a 1 2 2) 1 x = -(s ^ 2)⁻¹ ∧
    pderiv (chrRW k a 2 3 2) 2 x = 0 ∧
    pderiv (chrRW k a 2 3 2) 3 x = (add * av - ad ^ 2) / av ^ 2 ∧
    pderiv (chrRW k a 0 0 3) 3 x = (ad ^ 2 + av * add) / f ∧
    pderiv (chrRW k a 1 1 3) 3 x = (ad ^ 2 + av * add) * r ^ 2 ∧
    pderiv (chrRW k a 2 2 3) 3 x = (ad ^ 2 + av * add) * r ^ 2 * s ^ 2 := by
  have ha1 : DifferentiableAt ℝ a (x 3) := ha2.differentiableAt (by norm_num)
  have ha'1 : DifferentiableAt ℝ (deriv a) (x 3) := diffAt_deriv_of_contDiff2 ha2
  have hr : x 0 ≠ 0 := hch.1
  have hf : 1 - k * x 0 ^ 2 ≠ 0 := hch.2.1
  have hs : Real.sin (x 1) ≠ 0 := hch.2.2
  have hd_ratio : HasDerivAt (fun t => deriv a t / a t)
      ((deriv (deriv a) (x 3) * a (x 3) - deriv a (x 3) ^ 2) / a (x 3) ^ 2) (x 3) := by
    convert ha'1.hasDerivAt.div ha1.hasDerivAt ha using 1; ring
  have hd_prod : HasDerivAt (fun t => a t * deriv a t)
      (deriv a (x 3) ^ 2 + a (x 3) * deriv (deriv a) (x 3)) (x 3) := by
    convert ha1.hasDerivAt.mul ha'1.hasDerivAt using 1; ring
  have hd_kr : HasDerivAt (fun r : ℝ => k * r / (1 - k * r ^ 2))
      (k * (1 + k * x 0 ^ 2) / (1 - k * x 0 ^ 2) ^ 2) (x 0) := by
    have hnum : HasDerivAt (fun r : ℝ => k * r) k (x 0) := by
      simpa using (hasDerivAt_id' (x 0)).const_mul k
    have hden : HasDerivAt (fun r : ℝ => 1 - k * r ^ 2) (-(2 * k * x 0)) (x 0) := by
      have h1 : HasDerivAt (fun r : ℝ => k * r ^ 2) (2 * k * x 0) (x 0) := by
        convert ((hasDerivAt_id' (x 0)).pow 2).const_mul k using 1; ring
      convert (hasDerivAt_const (x 0) (1 : ℝ)).sub h1 using 1; ring
    convert hnum.div hden hf using 1; ring
  have hd_rf : HasDerivAt (fun r : ℝ => -(r * (1 - k * r ^ 2))) (-(1 - 3 * k * x 0 ^ 2)) (x 0) := by
    have h1 : HasDerivAt (fun r : ℝ => r - k * r ^ 3) (1 - 3 * k * x 0 ^ 2) (x 0) := by
      have h3 : HasDerivAt (fun r : ℝ => k * r ^ 3) (3 * k * x 0 ^ 2) (x 0) := by
        convert ((hasDerivAt_id' (x 0)).pow 3).const_mul k using 1; ring
      exact (hasDerivAt_id' (x 0)).sub h3
    have heq : (fun r : ℝ => -(r * (1 - k * r ^ 2))) = fun r => -(r - k * r ^ 3) := by
      funext r; ring
    rw [heq]; exact h1.neg
  have hd_rinv : HasDerivAt (fun r : ℝ => r⁻¹) (-(x 0 ^ 2)⁻¹) (x 0) := by
    convert (hasDerivAt_id' (x 0)).fun_inv hr using 1
    rw [neg_div, one_div]
  have hd_cot : HasDerivAt (fun θ : ℝ => Real.cos θ / Real.sin θ) (-(Real.sin (x 1) ^ 2)⁻¹) (x 1) := by
    convert (Real.hasDerivAt_cos (x 1)).div (Real.hasDerivAt_sin (x 1)) hs using 1
    have hpyth := Real.sin_sq_add_cos_sq (x 1)
    field_simp [hs]; linarith
  have hd_sc : HasDerivAt (fun θ : ℝ => -(Real.sin θ * Real.cos θ))
      (-(Real.cos (x 1) ^ 2 - Real.sin (x 1) ^ 2)) (x 1) := by
    convert ((Real.hasDerivAt_sin (x 1)).mul (Real.hasDerivAt_cos (x 1))).neg using 1; ring
  have hd_s2 : HasDerivAt (fun θ : ℝ => Real.sin θ ^ 2) (2 * Real.sin (x 1) * Real.cos (x 1)) (x 1) := by
    convert (Real.hasDerivAt_sin (x 1)).fun_pow 2 using 1; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change pderiv (fun z => (fun r => k * r / (1 - k * r ^ 2)) (z 0)) 0 x = _
    rw [pderiv_coord4 _ 0 0 x hd_kr.differentiableAt, hd_kr.deriv]; simp
  · change pderiv (fun z => (fun r => k * r / (1 - k * r ^ 2)) (z 0)) 3 x = _
    rw [pderiv_coord4 _ 0 3 x hd_kr.differentiableAt]; simp
  · change pderiv (fun z => (fun r => -(r * (1 - k * r ^ 2))) (z 0)) 0 x = _
    rw [pderiv_coord4 _ 0 0 x hd_rf.differentiableAt, hd_rf.deriv]; simp
  · have hfn : chrRW k a 2 2 0 =
        fun z => (fun w => -(w 0 * (1 - k * w 0 ^ 2))) z * (fun w => Real.sin (w 1) ^ 2) z := by
      funext z; simp [chrRW]
    rw [hfn, pderiv_mul4 (diff_coord4 _ 0 x hd_rf.differentiableAt)
          (diff_coord4 _ 1 x hd_s2.differentiableAt),
        pderiv_coord4 _ 0 0 x hd_rf.differentiableAt,
        pderiv_coord4 _ 1 0 x hd_s2.differentiableAt, hd_rf.deriv]
    simp
  · have hfn : chrRW k a 2 2 0 =
        fun z => (fun w => -(w 0 * (1 - k * w 0 ^ 2))) z * (fun w => Real.sin (w 1) ^ 2) z := by
      funext z; simp [chrRW]
    rw [hfn, pderiv_mul4 (diff_coord4 _ 0 x hd_rf.differentiableAt)
          (diff_coord4 _ 1 x hd_s2.differentiableAt),
        pderiv_coord4 _ 0 1 x hd_rf.differentiableAt,
        pderiv_coord4 _ 1 1 x hd_s2.differentiableAt, hd_s2.deriv]
    simp; ring
  · change pderiv (fun z => (fun t => deriv a t / a t) (z 3)) 0 x = _
    rw [pderiv_coord4 _ 3 0 x hd_ratio.differentiableAt]; simp
  · change pderiv (fun z => (fun t => deriv a t / a t) (z 3)) 3 x = _
    rw [pderiv_coord4 _ 3 3 x hd_ratio.differentiableAt, hd_ratio.deriv]; simp
  · change pderiv (fun z => (fun r => r⁻¹) (z 0)) 0 x = _
    rw [pderiv_coord4 _ 0 0 x hd_rinv.differentiableAt, hd_rinv.deriv]; simp
  · change pderiv (fun z => (fun r => r⁻¹) (z 0)) 3 x = _
    rw [pderiv_coord4 _ 0 3 x hd_rinv.differentiableAt]; simp
  · change pderiv (fun z => (fun t => deriv a t / a t) (z 3)) 1 x = _
    rw [pderiv_coord4 _ 3 1 x hd_ratio.differentiableAt]; simp
  · change pderiv (fun z => (fun t => deriv a t / a t) (z 3)) 3 x = _
    rw [pderiv_coord4 _ 3 3 x hd_ratio.differentiableAt, hd_ratio.deriv]; simp
  · change pderiv (fun z => (fun θ => -(Real.sin θ * Real.cos θ)) (z 1)) 1 x = _
    rw [pderiv_coord4 _ 1 1 x hd_sc.differentiableAt, hd_sc.deriv]; simp
  · change pderiv (fun z => (fun r => r⁻¹) (z 0)) 0 x = _
    rw [pderiv_coord4 _ 0 0 x hd_rinv.differentiableAt, hd_rinv.deriv]; simp
  · change pderiv (fun z => (fun r => r⁻¹) (z 0)) 3 x = _
    rw [pderiv_coord4 _ 0 3 x hd_rinv.differentiableAt]; simp
  · change pderiv (fun z => (fun θ => Real.cos θ / Real.sin θ) (z 1)) 1 x = _
    rw [pderiv_coord4 _ 1 1 x hd_cot.differentiableAt, hd_cot.deriv]; simp
  · change pderiv (fun z => (fun t => deriv a t / a t) (z 3)) 2 x = _
    rw [pderiv_coord4 _ 3 2 x hd_ratio.differentiableAt]; simp
  · change pderiv (fun z => (fun t => deriv a t / a t) (z 3)) 3 x = _
    rw [pderiv_coord4 _ 3 3 x hd_ratio.differentiableAt, hd_ratio.deriv]; simp
  · have hfn : chrRW k a 0 0 3 =
        fun z => (fun w => a (w 3) * deriv a (w 3)) z * (fun w => (1 - k * w 0 ^ 2)⁻¹) z := by
      funext z; simp [chrRW, div_eq_mul_inv]
    have hd_inv : DifferentiableAt ℝ (fun r : ℝ => (1 - k * r ^ 2)⁻¹) (x 0) := by
      have : DifferentiableAt ℝ (fun r : ℝ => 1 - k * r ^ 2) (x 0) := by fun_prop
      exact this.inv hf
    rw [hfn, pderiv_mul4 (diff_coord4 _ 3 x hd_prod.differentiableAt) (diff_coord4 _ 0 x hd_inv),
        pderiv_coord4 _ 3 3 x hd_prod.differentiableAt, pderiv_coord4 _ 0 3 x hd_inv, hd_prod.deriv]
    simp; ring
  · have hfn : chrRW k a 1 1 3 =
        fun z => (fun w => a (w 3) * deriv a (w 3)) z * (fun w => w 0 ^ 2) z := by
      funext z; simp [chrRW]
    rw [hfn, pderiv_mul4 (diff_coord4 _ 3 x hd_prod.differentiableAt)
          (diff_coord4 (fun r => r ^ 2) 0 x (differentiableAt_id.pow 2)),
        pderiv_coord4 _ 3 3 x hd_prod.differentiableAt,
        pderiv_coord4 (fun r => r ^ 2) 0 3 x (differentiableAt_id.pow 2), hd_prod.deriv]
    simp
  · have hfn : chrRW k a 2 2 3 =
        fun z => (fun w => a (w 3) * deriv a (w 3)) z * (fun w => w 0 ^ 2 * Real.sin (w 1) ^ 2) z := by
      funext z; simp [chrRW]; ring
    have hd_rs : DifferentiableAt ℝ (fun w : Point 4 => w 0 ^ 2 * Real.sin (w 1) ^ 2) x :=
      (diff_coord4 (fun r => r ^ 2) 0 x (differentiableAt_id.pow 2)).mul
        (diff_coord4 (fun θ => Real.sin θ ^ 2) 1 x (Real.differentiableAt_sin.pow 2))
    have hp_rs : pderiv (fun w : Point 4 => w 0 ^ 2 * Real.sin (w 1) ^ 2) 3 x = 0 := by
      rw [pderiv_mul4 (diff_coord4 (fun r => r ^ 2) 0 x (differentiableAt_id.pow 2))
            (diff_coord4 (fun θ => Real.sin θ ^ 2) 1 x (Real.differentiableAt_sin.pow 2)),
          pderiv_coord4 (fun r => r ^ 2) 0 3 x (differentiableAt_id.pow 2),
          pderiv_coord4 (fun θ => Real.sin θ ^ 2) 1 3 x (Real.differentiableAt_sin.pow 2)]
      simp
    rw [hfn, pderiv_mul4 (diff_coord4 _ 3 x hd_prod.differentiableAt) hd_rs,
        pderiv_coord4 _ 3 3 x hd_prod.differentiableAt, hp_rs, hd_prod.deriv]
    simp; ring

private lemma pderiv_chrRW_zero_const (k : ℝ) (a : ℝ → ℝ) {μ ν σ : Fin 4}
    (h0 : ∀ z, chrRW k a μ ν σ z = 0) (c : Fin 4) (x : Point 4) :
    pderiv (chrRW k a μ ν σ) c x = 0 := by
  have : chrRW k a μ ν σ = fun _ => (0 : ℝ) := funext h0
  rw [this, pderiv_const]

private lemma pderiv_chrRW_indep (k : ℝ) (a : ℝ → ℝ) (x : Point 4)
    (ha2 : ContDiffAt ℝ 2 a (x 3)) (ha : a (x 3) ≠ 0) (hch : rwChart k x) :
    pderiv (chrRW k a 0 0 0) 1 x = 0 ∧ pderiv (chrRW k a 0 0 0) 2 x = 0 ∧
    pderiv (chrRW k a 0 1 1) 1 x = 0 ∧ pderiv (chrRW k a 0 1 1) 2 x = 0 ∧
    pderiv (chrRW k a 0 2 2) 1 x = 0 ∧ pderiv (chrRW k a 0 2 2) 2 x = 0 ∧
    pderiv (chrRW k a 1 2 2) 0 x = 0 ∧ pderiv (chrRW k a 1 2 2) 2 x = 0 ∧
    pderiv (chrRW k a 1 2 2) 3 x = 0 ∧
    pderiv (chrRW k a 0 3 0) 1 x = 0 ∧ pderiv (chrRW k a 0 3 0) 2 x = 0 ∧
    pderiv (chrRW k a 1 3 1) 0 x = 0 ∧ pderiv (chrRW k a 1 3 1) 2 x = 0 ∧
    pderiv (chrRW k a 2 3 2) 0 x = 0 ∧ pderiv (chrRW k a 2 3 2) 1 x = 0 ∧
    pderiv (chrRW k a 3 0 0) 0 x = 0 ∧ pderiv (chrRW k a 3 0 0) 1 x = 0 ∧
    pderiv (chrRW k a 3 0 0) 2 x = 0 ∧ pderiv (chrRW k a 3 1 1) 0 x = 0 ∧
    pderiv (chrRW k a 3 1 1) 1 x = 0 ∧ pderiv (chrRW k a 3 1 1) 2 x = 0 ∧
    pderiv (chrRW k a 3 2 2) 0 x = 0 ∧ pderiv (chrRW k a 3 2 2) 1 x = 0 ∧
    pderiv (chrRW k a 3 2 2) 2 x = 0 ∧
    pderiv (chrRW k a 1 0 1) 0 x = -(x 0 ^ 2)⁻¹ ∧ pderiv (chrRW k a 1 0 1) 1 x = 0 ∧
    pderiv (chrRW k a 1 0 1) 2 x = 0 ∧ pderiv (chrRW k a 1 0 1) 3 x = 0 ∧
    pderiv (chrRW k a 2 0 2) 0 x = -(x 0 ^ 2)⁻¹ ∧ pderiv (chrRW k a 2 0 2) 1 x = 0 ∧
    pderiv (chrRW k a 2 0 2) 2 x = 0 ∧ pderiv (chrRW k a 2 0 2) 3 x = 0 ∧
    pderiv (chrRW k a 2 1 2) 0 x = 0 ∧ pderiv (chrRW k a 2 1 2) 1 x = -(Real.sin (x 1) ^ 2)⁻¹ ∧
    pderiv (chrRW k a 2 1 2) 2 x = 0 ∧ pderiv (chrRW k a 2 1 2) 3 x = 0 := by
  have ha1 : DifferentiableAt ℝ a (x 3) := ha2.differentiableAt (by norm_num)
  have ha'1 : DifferentiableAt ℝ (deriv a) (x 3) := diffAt_deriv_of_contDiff2 ha2
  have hr : x 0 ≠ 0 := hch.1
  have hf : 1 - k * x 0 ^ 2 ≠ 0 := hch.2.1
  have hs : Real.sin (x 1) ≠ 0 := hch.2.2
  have hd_ratio : DifferentiableAt ℝ (fun t => deriv a t / a t) (x 3) := ha'1.div ha1 ha
  have hd_kr : DifferentiableAt ℝ (fun r : ℝ => k * r / (1 - k * r ^ 2)) (x 0) :=
    (differentiableAt_const k |>.mul differentiableAt_id).div (by fun_prop) hf
  have hd_rinv : HasDerivAt (fun r : ℝ => r⁻¹) (-(x 0 ^ 2)⁻¹) (x 0) := by
    convert (hasDerivAt_id' (x 0)).fun_inv hr using 1
    rw [neg_div, one_div]
  have hd_cot : HasDerivAt (fun θ : ℝ => Real.cos θ / Real.sin θ) (-(Real.sin (x 1) ^ 2)⁻¹) (x 1) := by
    convert (Real.hasDerivAt_cos (x 1)).div (Real.hasDerivAt_sin (x 1)) hs using 1
    have hpyth := Real.sin_sq_add_cos_sq (x 1)
    field_simp [hs]; linarith
  have h01 : chrRW k a 1 0 1 = fun z => (z 0)⁻¹ := rfl
  have h02 : chrRW k a 2 0 2 = fun z => (z 0)⁻¹ := rfl
  have h12 : chrRW k a 2 1 2 = fun z => Real.cos (z 1) / Real.sin (z 1) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  first
  | (change pderiv (fun z => (fun r => k * r / (1 - k * r ^ 2)) (z 0)) _ x = _;
     rw [pderiv_coord4 _ 0 _ x hd_kr]; simp)
  | (change pderiv (fun z => (fun r => r⁻¹) (z 0)) _ x = _;
     rw [pderiv_coord4 _ 0 _ x hd_rinv.differentiableAt]; simp [hd_rinv.deriv])
  | (change pderiv (fun z => (fun θ => Real.cos θ / Real.sin θ) (z 1)) _ x = _;
     rw [pderiv_coord4 _ 1 _ x hd_cot.differentiableAt]; simp [hd_cot.deriv])
  | (change pderiv (fun z => (fun t => deriv a t / a t) (z 3)) _ x = _;
     rw [pderiv_coord4 _ 3 _ x hd_ratio]; simp)

/-- Closed-form trace derivative `∂_ν Γ^ρ_{μρ}` for `gRW k a`. -/
private noncomputable def pchrRW_tr (k : ℝ) (a : ℝ → ℝ) (μ ν ρ : Fin 4) (x : Point 4) : ℝ :=
  let r := x 0; let f := 1 - k * r ^ 2; let s := Real.sin (x 1)
  let av := a (x 3); let ad := deriv a (x 3); let add := deriv (deriv a) (x 3)
  if ρ = 0 ∧ μ = 0 ∧ ν = 0 then k * (1 + k * r ^ 2) / f ^ 2
  else if (ρ = 0 ∨ ρ = 1 ∨ ρ = 2) ∧ μ = 3 ∧ ν = 3 then (add * av - ad ^ 2) / av ^ 2
  else if (ρ = 1 ∨ ρ = 2) ∧ μ = 0 ∧ ν = 0 then -(r ^ 2)⁻¹
  else if ρ = 2 ∧ μ = 1 ∧ ν = 1 then -(s ^ 2)⁻¹
  else 0

/-- Closed-form divergence derivative `∂_ρ Γ^ρ_{μν}` for `gRW k a`. -/
private noncomputable def pchrRW_div (k : ℝ) (a : ℝ → ℝ) (μ ν ρ : Fin 4) (x : Point 4) : ℝ :=
  let r := x 0; let f := 1 - k * r ^ 2; let s := Real.sin (x 1); let co := Real.cos (x 1)
  let av := a (x 3); let ad := deriv a (x 3); let add := deriv (deriv a) (x 3)
  if ρ = 0 ∧ μ = 0 ∧ ν = 0 then k * (1 + k * r ^ 2) / f ^ 2
  else if ρ = 0 ∧ μ = 1 ∧ ν = 1 then -(1 - 3 * k * r ^ 2)
  else if ρ = 0 ∧ μ = 2 ∧ ν = 2 then -(1 - 3 * k * r ^ 2) * s ^ 2
  else if ρ = 1 ∧ μ = 2 ∧ ν = 2 then -(co ^ 2 - s ^ 2)
  else if ρ = 3 ∧ μ = 0 ∧ ν = 0 then (ad ^ 2 + av * add) / f
  else if ρ = 3 ∧ μ = 1 ∧ ν = 1 then (ad ^ 2 + av * add) * r ^ 2
  else if ρ = 3 ∧ μ = 2 ∧ ν = 2 then (ad ^ 2 + av * add) * r ^ 2 * s ^ 2
  else 0

private lemma pderiv_chrRW_tr_eq (k : ℝ) (a : ℝ → ℝ) (x : Point 4)
    (ha2 : ContDiffAt ℝ 2 a (x 3)) (ha : a (x 3) ≠ 0) (hch : rwChart k x)
    (μ ν ρ : Fin 4) :
    pderiv (chrRW k a μ ρ ρ) ν x = pchrRW_tr k a μ ν ρ x := by
  have hv := pderiv_chrRW_val k a x ha2 ha hch
  have hi := pderiv_chrRW_indep k a x ha2 ha hch
  have h30 : chrRW k a 3 0 0 = chrRW k a 0 3 0 := by funext z; rfl
  have h31 : chrRW k a 3 1 1 = chrRW k a 1 3 1 := by funext z; rfl
  have h32 : chrRW k a 3 2 2 = chrRW k a 2 3 2 := by funext z; rfl
  induction ρ using fin4_cases <;> induction μ using fin4_cases <;> induction ν using fin4_cases <;>
    simp only [pchrRW_tr, Fin.reduceEq, and_self, and_false, false_and, or_self, or_false, false_or,
      true_or, or_true, ↓reduceIte,
      h30, h31, h32,
      hv.1, hv.2.1, hv.2.2.2.2.2.1, hv.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.1,
      hv.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.1,
      hv.2.2.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hi.1, hi.2.1, hi.2.2.1, hi.2.2.2.1, hi.2.2.2.2.1, hi.2.2.2.2.2.1,
      hi.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.1,
      hi.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.2.1,
      hi.2.2.2.2.2.2.2.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hi.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1] <;>
    try exact pderiv_chrRW_zero_const k a (fun _ => rfl) _ x

private lemma pderiv_chrRW_div_eq (k : ℝ) (a : ℝ → ℝ) (x : Point 4)
    (ha2 : ContDiffAt ℝ 2 a (x 3)) (ha : a (x 3) ≠ 0) (hch : rwChart k x)
    (μ ν ρ : Fin 4) :
    pderiv (chrRW k a μ ν ρ) ρ x = pchrRW_div k a μ ν ρ x := by
  have hv := pderiv_chrRW_val k a x ha2 ha hch
  have hi := pderiv_chrRW_indep k a x ha2 ha hch
  have h30 : chrRW k a 3 0 0 = chrRW k a 0 3 0 := by funext z; rfl
  have h31 : chrRW k a 3 1 1 = chrRW k a 1 3 1 := by funext z; rfl
  have h32 : chrRW k a 3 2 2 = chrRW k a 2 3 2 := by funext z; rfl
  have h10 : chrRW k a 1 0 1 = chrRW k a 0 1 1 := by funext z; rfl
  have h20 : chrRW k a 2 0 2 = chrRW k a 0 2 2 := by funext z; rfl
  have h21 : chrRW k a 2 1 2 = chrRW k a 1 2 2 := by funext z; rfl
  induction ρ using fin4_cases <;> induction μ using fin4_cases <;> induction ν using fin4_cases <;>
    simp only [pchrRW_div, Fin.reduceEq, and_self, and_false, false_and, ↓reduceIte,
      h30, h31, h32, h10, h20, h21,
      hv.1, hv.2.2.1, hv.2.2.2.1, hv.2.2.2.2.2.1,
      hv.2.2.2.2.2.2.2.2.2.1, hv.2.2.2.2.2.2.2.2.2.2.2.1,
      hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
      hv.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
      hi.2.2.1, hi.2.2.2.2.2.1, hi.2.2.2.2.2.2.2.1] <;>
    try exact pderiv_chrRW_zero_const k a (fun _ => rfl) _ x

/-- Flat `if`-chain form of `chrRW` for fast simplification inside Ricci sums. -/
private noncomputable def chrRW_if (k : ℝ) (a : ℝ → ℝ) (μ ν σ : Fin 4) (x : Point 4) : ℝ :=
  if σ = 0 ∧ μ = 0 ∧ ν = 0 then k * x 0 / (1 - k * x 0 ^ 2)
  else if σ = 0 ∧ μ = 1 ∧ ν = 1 then -(x 0 * (1 - k * x 0 ^ 2))
  else if σ = 0 ∧ μ = 2 ∧ ν = 2 then -(x 0 * (1 - k * x 0 ^ 2) * Real.sin (x 1) ^ 2)
  else if (σ = 0 ∧ ((μ = 0 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 0))) ∨
          (σ = 1 ∧ ((μ = 1 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 1))) ∨
          (σ = 2 ∧ ((μ = 2 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 2))) then deriv a (x 3) / a (x 3)
  else if (σ = 1 ∧ ((μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0))) ∨
          (σ = 2 ∧ ((μ = 0 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 0))) then (x 0)⁻¹
  else if σ = 1 ∧ μ = 2 ∧ ν = 2 then -(Real.sin (x 1) * Real.cos (x 1))
  else if σ = 2 ∧ ((μ = 1 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 1)) then Real.cos (x 1) / Real.sin (x 1)
  else if σ = 3 ∧ μ = 0 ∧ ν = 0 then a (x 3) * deriv a (x 3) / (1 - k * x 0 ^ 2)
  else if σ = 3 ∧ μ = 1 ∧ ν = 1 then a (x 3) * deriv a (x 3) * x 0 ^ 2
  else if σ = 3 ∧ μ = 2 ∧ ν = 2 then a (x 3) * deriv a (x 3) * x 0 ^ 2 * Real.sin (x 1) ^ 2
  else 0

private lemma chrRW_eq_if (k : ℝ) (a : ℝ → ℝ) (μ ν σ : Fin 4) (x : Point 4) :
    chrRW k a μ ν σ x = chrRW_if k a μ ν σ x := by
  induction σ using fin4_cases <;> induction μ using fin4_cases <;> induction ν using fin4_cases <;>
    simp [chrRW, chrRW_if]

private lemma ricci_gRW_row (k : ℝ) (a : ℝ → ℝ) (x : Point 4) (μ ν : Fin 4)
    (hce : ∀ u v s, christoffel2 (gRW k a) u v s x = chrRW k a u v s x)
    (htr : ∀ u v s, pderiv (christoffel2 (gRW k a) u s s) v x = pchrRW_tr k a u v s x)
    (hdv : ∀ u v s, pderiv (christoffel2 (gRW k a) u v s) s x = pchrRW_div k a u v s x) :
    ricci (gRW k a) x μ ν =
      ∑ ρ : Fin 4,
        (-pchrRW_div k a μ ν ρ x + pchrRW_tr k a μ ν ρ x +
          ∑ α : Fin 4, chrRW_if k a μ ρ α x * chrRW_if k a α ν ρ x -
          ∑ α : Fin 4, chrRW_if k a μ ν α x * chrRW_if k a α ρ ρ x) := by
  unfold ricci riemann
  refine Finset.sum_congr rfl fun ρ _ => ?_
  simp only [hce, htr, hdv, chrRW_eq_if]

private lemma ricci_gRW_0 (k : ℝ) (a : ℝ → ℝ) (x : Point 4)
    (ha2 : ContDiffAt ℝ 2 a (x 3)) (ha : a (x 3) ≠ 0) (hch : rwChart k x) (ν : Fin 4) :
    ricci (gRW k a) x 0 ν =
      if ν = 0 then
        -(a (x 3) * deriv (deriv a) (x 3) + 2 * (deriv a (x 3)) ^ 2 + 2 * k) / (1 - k * x 0 ^ 2)
      else 0 := by
  have ha1 : DifferentiableAt ℝ a (x 3) := ha2.differentiableAt (by norm_num)
  have hr : x 0 ≠ 0 := hch.1; have hf : 1 - k * x 0 ^ 2 ≠ 0 := hch.2.1; have hs : Real.sin (x 1) ≠ 0 := hch.2.2
  rw [ricci_gRW_row k a x 0 ν
    (fun u v s => christoffel2_gRW_eq k a x ha1 ha hch u v s)
    (fun u v s => by rw [pderiv_congr_nhds (christoffel2_gRW_eventuallyEq k a x ha2 ha hch u s s),
      pderiv_chrRW_tr_eq k a x ha2 ha hch u v s])
    (fun u v s => by rw [pderiv_congr_nhds (christoffel2_gRW_eventuallyEq k a x ha2 ha hch u v s),
      pderiv_chrRW_div_eq k a x ha2 ha hch u v s])]
  induction ν using fin4_cases <;>
    simp only [Fin.sum_univ_four, chrRW_if, pchrRW_tr, pchrRW_div,
      Fin.isValue, Fin.reduceEq,
      and_self, and_false, false_and, or_self, or_false, false_or, true_or, or_true, ↓reduceIte,
      zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero, neg_add_cancel, add_neg_cancel, sub_self]
  · generalize hf_eq : 1 - k * x 0 ^ 2 = f at hf ⊢
    field_simp [ha, hr, hf]; ring
  · ring

private lemma ricci_gRW_1 (k : ℝ) (a : ℝ → ℝ) (x : Point 4)
    (ha2 : ContDiffAt ℝ 2 a (x 3)) (ha : a (x 3) ≠ 0) (hch : rwChart k x) (ν : Fin 4) :
    ricci (gRW k a) x 1 ν =
      if ν = 1 then
        -(x 0 ^ 2 * (a (x 3) * deriv (deriv a) (x 3) + 2 * (deriv a (x 3)) ^ 2 + 2 * k))
      else 0 := by
  have ha1 : DifferentiableAt ℝ a (x 3) := ha2.differentiableAt (by norm_num)
  have hr : x 0 ≠ 0 := hch.1; have hf : 1 - k * x 0 ^ 2 ≠ 0 := hch.2.1; have hs : Real.sin (x 1) ≠ 0 := hch.2.2
  rw [ricci_gRW_row k a x 1 ν
    (fun u v s => christoffel2_gRW_eq k a x ha1 ha hch u v s)
    (fun u v s => by rw [pderiv_congr_nhds (christoffel2_gRW_eventuallyEq k a x ha2 ha hch u s s),
      pderiv_chrRW_tr_eq k a x ha2 ha hch u v s])
    (fun u v s => by rw [pderiv_congr_nhds (christoffel2_gRW_eventuallyEq k a x ha2 ha hch u v s),
      pderiv_chrRW_div_eq k a x ha2 ha hch u v s])]
  induction ν using fin4_cases <;>
    simp only [Fin.sum_univ_four, chrRW_if, pchrRW_tr, pchrRW_div,
      Fin.isValue, Fin.reduceEq,
      and_self, and_false, false_and, or_self, or_false, false_or, true_or, or_true, ↓reduceIte,
      zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero, neg_add_cancel, add_neg_cancel, sub_self] <;>
    (field_simp [ha, hr, hf, hs]; (try rw [Real.cos_sq']); ring)

private lemma ricci_gRW_2 (k : ℝ) (a : ℝ → ℝ) (x : Point 4)
    (ha2 : ContDiffAt ℝ 2 a (x 3)) (ha : a (x 3) ≠ 0) (hch : rwChart k x) (ν : Fin 4) :
    ricci (gRW k a) x 2 ν =
      if ν = 2 then
        -(x 0 ^ 2 * Real.sin (x 1) ^ 2 *
          (a (x 3) * deriv (deriv a) (x 3) + 2 * (deriv a (x 3)) ^ 2 + 2 * k))
      else 0 := by
  have ha1 : DifferentiableAt ℝ a (x 3) := ha2.differentiableAt (by norm_num)
  have hr : x 0 ≠ 0 := hch.1; have hf : 1 - k * x 0 ^ 2 ≠ 0 := hch.2.1; have hs : Real.sin (x 1) ≠ 0 := hch.2.2
  rw [ricci_gRW_row k a x 2 ν
    (fun u v s => christoffel2_gRW_eq k a x ha1 ha hch u v s)
    (fun u v s => by rw [pderiv_congr_nhds (christoffel2_gRW_eventuallyEq k a x ha2 ha hch u s s),
      pderiv_chrRW_tr_eq k a x ha2 ha hch u v s])
    (fun u v s => by rw [pderiv_congr_nhds (christoffel2_gRW_eventuallyEq k a x ha2 ha hch u v s),
      pderiv_chrRW_div_eq k a x ha2 ha hch u v s])]
  induction ν using fin4_cases <;>
    simp only [Fin.sum_univ_four, chrRW_if, pchrRW_tr, pchrRW_div,
      Fin.isValue, Fin.reduceEq,
      and_self, and_false, false_and, or_self, or_false, false_or, true_or, or_true, ↓reduceIte,
      zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero, neg_add_cancel, add_neg_cancel, sub_self]
  field_simp [ha, hr, hf, hs]; rw [Real.cos_sq']; ring

private lemma ricci_gRW_3 (k : ℝ) (a : ℝ → ℝ) (x : Point 4)
    (ha2 : ContDiffAt ℝ 2 a (x 3)) (ha : a (x 3) ≠ 0) (hch : rwChart k x) (ν : Fin 4) :
    ricci (gRW k a) x 3 ν =
      if ν = 3 then 3 * deriv (deriv a) (x 3) / a (x 3) else 0 := by
  have ha1 : DifferentiableAt ℝ a (x 3) := ha2.differentiableAt (by norm_num)
  have hr : x 0 ≠ 0 := hch.1; have hf : 1 - k * x 0 ^ 2 ≠ 0 := hch.2.1; have hs : Real.sin (x 1) ≠ 0 := hch.2.2
  rw [ricci_gRW_row k a x 3 ν
    (fun u v s => christoffel2_gRW_eq k a x ha1 ha hch u v s)
    (fun u v s => by rw [pderiv_congr_nhds (christoffel2_gRW_eventuallyEq k a x ha2 ha hch u s s),
      pderiv_chrRW_tr_eq k a x ha2 ha hch u v s])
    (fun u v s => by rw [pderiv_congr_nhds (christoffel2_gRW_eventuallyEq k a x ha2 ha hch u v s),
      pderiv_chrRW_div_eq k a x ha2 ha hch u v s])]
  induction ν using fin4_cases <;>
    simp only [Fin.sum_univ_four, chrRW_if, pchrRW_tr, pchrRW_div,
      Fin.isValue, Fin.reduceEq,
      and_self, and_false, false_and, or_self, or_false, false_or, true_or, or_true, ↓reduceIte,
      zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero, sub_self]
  field_simp [ha, hr, hf, hs]; ring

private lemma ricci_gRW (k : ℝ) (a : ℝ → ℝ) (x : Point 4)
    (ha2 : ContDiffAt ℝ 2 a (x 3)) (ha : a (x 3) ≠ 0) (hch : rwChart k x) (μ ν : Fin 4) :
    ricci (gRW k a) x μ ν =
      if μ = 0 ∧ ν = 0 then
        -(a (x 3) * deriv (deriv a) (x 3) + 2 * (deriv a (x 3)) ^ 2 + 2 * k) / (1 - k * x 0 ^ 2)
      else if μ = 1 ∧ ν = 1 then
        -(x 0 ^ 2 * (a (x 3) * deriv (deriv a) (x 3) + 2 * (deriv a (x 3)) ^ 2 + 2 * k))
      else if μ = 2 ∧ ν = 2 then
        -(x 0 ^ 2 * Real.sin (x 1) ^ 2 *
          (a (x 3) * deriv (deriv a) (x 3) + 2 * (deriv a (x 3)) ^ 2 + 2 * k))
      else if μ = 3 ∧ ν = 3 then
        3 * deriv (deriv a) (x 3) / a (x 3)
      else 0 := by
  induction μ using fin4_cases
  · rw [ricci_gRW_0 k a x ha2 ha hch ν]; simp
  · rw [ricci_gRW_1 k a x ha2 ha hch ν]; simp
  · rw [ricci_gRW_2 k a x ha2 ha hch ν]; simp
  · rw [ricci_gRW_3 k a x ha2 ha hch ν]; simp

private lemma ricciScalar_gRW (k : ℝ) (a : ℝ → ℝ) (x : Point 4)
    (ha2 : ContDiffAt ℝ 2 a (x 3)) (ha : a (x 3) ≠ 0) (hch : rwChart k x) :
    ricciScalar (gRW k a) x =
      6 * (deriv (deriv a) (x 3) / a (x 3) + ((deriv a (x 3)) ^ 2 + k) / a (x 3) ^ 2) := by
  have hr : x 0 ≠ 0 := hch.1
  have hf : 1 - k * x 0 ^ 2 ≠ 0 := hch.2.1
  have hs : Real.sin (x 1) ≠ 0 := hch.2.2
  unfold ricciScalar
  rw [invMetric_gRW ha hch]
  simp only [Fin.sum_univ_four, gRWInv, Matrix.diagonal_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.reduceEq, ↓reduceIte,
    zero_mul, mul_zero, add_zero, zero_add]
  rw [ricci_gRW k a x ha2 ha hch 0 0, ricci_gRW k a x ha2 ha hch 1 1,
      ricci_gRW k a x ha2 ha hch 2 2, ricci_gRW k a x ha2 ha hch 3 3]
  simp only [Fin.isValue, Fin.reduceEq, and_self, ↓reduceIte, reduceCtorEq, and_false, false_and]
  field_simp [ha, hr, hf, hs]
  ring

theorem eqRWEinsteinEquations : EqRWEinsteinEquations := by
  refine ⟨?_, ?_, ?_⟩
  · intro k κ lam a ρ p x ha2 ha hch
    have hr : x 0 ≠ 0 := hch.1
    have hf : 1 - k * x 0 ^ 2 ≠ 0 := hch.2.1
    have hs : Real.sin (x 1) ≠ 0 := hch.2.2
    refine ⟨invMetric_gRW ha hch, ricciScalar_gRW k a x ha2 ha hch, ?_⟩
    have hE : ∀ μ ν : Fin 4,
        einsteinWithLambda lam (gRW k a) x μ ν + κ * TfluidRW k a ρ p x μ ν =
        if μ = 0 ∧ ν = 0 then
          (a (x 3) ^ 2 / (1 - k * x 0 ^ 2)) *
            (2 * deriv (deriv a) (x 3) / a (x 3) + ((deriv a (x 3)) ^ 2 + k) / a (x 3) ^ 2 - lam + κ * p (x 3))
        else if μ = 1 ∧ ν = 1 then
          (a (x 3) ^ 2 * x 0 ^ 2) *
            (2 * deriv (deriv a) (x 3) / a (x 3) + ((deriv a (x 3)) ^ 2 + k) / a (x 3) ^ 2 - lam + κ * p (x 3))
        else if μ = 2 ∧ ν = 2 then
          (a (x 3) ^ 2 * x 0 ^ 2 * Real.sin (x 1) ^ 2) *
            (2 * deriv (deriv a) (x 3) / a (x 3) + ((deriv a (x 3)) ^ 2 + k) / a (x 3) ^ 2 - lam + κ * p (x 3))
        else if μ = 3 ∧ ν = 3 then
          -(3 * ((deriv a (x 3)) ^ 2 + k) / a (x 3) ^ 2 - lam - κ * ρ (x 3))
        else 0 := by
      intro μ ν
      unfold einsteinWithLambda einsteinTensor
      rw [ricci_gRW k a x ha2 ha hch μ ν, ricciScalar_gRW k a x ha2 ha hch]
      fin_cases μ <;> fin_cases ν <;>
        simp [gRW, TfluidRW] <;>
        (field_simp [ha, hr, hf, hs]; ring)
    constructor
    · intro hfeq
      have h33 := hE 3 3
      have h00 := hE 0 0
      rw [hfeq 3 3] at h33
      rw [hfeq 0 0] at h00
      simp only [Fin.isValue, Fin.reduceEq, and_self, ↓reduceIte, reduceCtorEq, and_false, false_and,
        neg_mul, neg_add_cancel] at h33 h00
      have heq1 : RWEq1 κ lam k a ρ (x 3) := by unfold RWEq1; linarith
      have hcoef : a (x 3) ^ 2 / (1 - k * x 0 ^ 2) ≠ 0 := div_ne_zero (pow_ne_zero 2 ha) hf
      have heq2 : RWEq2 κ lam k a p (x 3) := by
        unfold RWEq2
        have hfac : 2 * deriv (deriv a) (x 3) / a (x 3) +
            ((deriv a (x 3)) ^ 2 + k) / a (x 3) ^ 2 - lam + κ * p (x 3) = 0 :=
          (mul_eq_zero.mp h00.symm).resolve_left hcoef
        linarith
      exact ⟨heq1, heq2⟩
    · rintro ⟨h1, h2⟩ μ ν
      have hdiff := hE μ ν
      unfold RWEq1 at h1; unfold RWEq2 at h2
      have hz1 : 3 * ((deriv a (x 3)) ^ 2 + k) / a (x 3) ^ 2 - lam - κ * ρ (x 3) = 0 := by linarith
      have hz2 : 2 * deriv (deriv a) (x 3) / a (x 3) +
          ((deriv a (x 3)) ^ 2 + k) / a (x 3) ^ 2 - lam + κ * p (x 3) = 0 := by linarith
      rw [hz1, hz2] at hdiff
      revert hdiff
      induction μ using fin4_cases <;> induction ν using fin4_cases <;>
        intro hdiff <;> simp at hdiff <;> linarith
  · intro κ lam k a ρ p t _ha h1 h2
    unfold RWEq1 at h1; unfold RWEq2 at h2
    linear_combination (1 / 2 : ℝ) * h2 - (1 / 6 : ℝ) * h1
  · intro κ lam k a ρ p t hκ ha ha3 hρ1 h1ev h2
    have ha2 : ContDiffAt ℝ 2 a t := ha3.of_le (by norm_num)
    have ha1 : DifferentiableAt ℝ a t := ha2.differentiableAt (by norm_num)
    have ha'1 : DifferentiableAt ℝ (deriv a) t := diffAt_deriv_of_contDiff2 ha2
    have heq_ev : (fun s => κ * (ρ s * a s ^ 3)) =ᶠ[𝓝 t]
        fun s => 3 * (deriv a s ^ 2 + k) * a s - lam * a s ^ 3 := by
      have hne_ev : ∀ᶠ s in 𝓝 t, a s ≠ 0 := ha1.continuousAt.eventually_ne ha
      filter_upwards [h1ev, hne_ev] with s hs hane
      unfold RWEq1 at hs
      have hmul : (3 * (deriv a s ^ 2 + k) / a s ^ 2 - lam) * a s ^ 3 = (κ * ρ s) * a s ^ 3 :=
        congrArg (· * a s ^ 3) hs
      calc κ * (ρ s * a s ^ 3) = (κ * ρ s) * a s ^ 3 := by ring
        _ = (3 * (deriv a s ^ 2 + k) / a s ^ 2 - lam) * a s ^ 3 := hmul.symm
        _ = 3 * (deriv a s ^ 2 + k) * a s - lam * a s ^ 3 := by field_simp [hane]
    have hd_lhs : HasDerivAt (fun s => κ * (ρ s * a s ^ 3))
        (κ * deriv (fun s => ρ s * a s ^ 3) t) t := by
      have hprod : DifferentiableAt ℝ (fun s => ρ s * a s ^ 3) t := hρ1.mul (ha1.pow 3)
      exact hprod.hasDerivAt.const_mul κ
    have hd_rhs : HasDerivAt (fun s => 3 * (deriv a s ^ 2 + k) * a s - lam * a s ^ 3)
        (3 * (2 * deriv a t * deriv (deriv a) t) * a t +
          3 * (deriv a t ^ 2 + k) * deriv a t - 3 * lam * a t ^ 2 * deriv a t) t := by
      have hterm1 : HasDerivAt (fun s => 3 * (deriv a s ^ 2 + k))
          (3 * (2 * deriv a t * deriv (deriv a) t)) t := by
        have hsq : HasDerivAt (fun s => deriv a s ^ 2) (2 * deriv a t * deriv (deriv a) t) t := by
          convert ha'1.hasDerivAt.fun_pow 2 using 1; ring
        convert (hsq.add (hasDerivAt_const t k)).const_mul 3 using 1; ring
      have hterm2 : HasDerivAt (fun s => lam * a s ^ 3) (3 * lam * a t ^ 2 * deriv a t) t := by
        convert (ha1.hasDerivAt.fun_pow 3).const_mul lam using 1; ring
      exact (hterm1.mul ha1.hasDerivAt).sub hterm2
    have hderiv_eq := (hd_lhs.congr_of_eventuallyEq heq_ev.symm).unique hd_rhs
    have hd_a3 : deriv (fun s => a s ^ 3) t = 3 * a t ^ 2 * deriv a t := by
      rw [(ha1.hasDerivAt.fun_pow 3).deriv]; ring
    rw [hd_a3]
    unfold RWEq2 at h2
    have h2' : 2 * deriv (deriv a) t * a t + deriv a t ^ 2 + k - lam * a t ^ 2 = -κ * p t * a t ^ 2 := by
      have hmul : (2 * deriv (deriv a) t / a t + (deriv a t ^ 2 + k) / a t ^ 2 - lam) * a t ^ 2 =
          (-κ * p t) * a t ^ 2 := congrArg (· * a t ^ 2) h2
      have hsimp : (2 * deriv (deriv a) t / a t + (deriv a t ^ 2 + k) / a t ^ 2 - lam) * a t ^ 2 =
          2 * deriv (deriv a) t * a t + deriv a t ^ 2 + k - lam * a t ^ 2 := by
        field_simp [ha]; ring
      linarith
    have hκmul : κ * (deriv (fun s => ρ s * a s ^ 3) t + p t * (3 * a t ^ 2 * deriv a t)) = 0 := by
      calc κ * (deriv (fun s => ρ s * a s ^ 3) t + p t * (3 * a t ^ 2 * deriv a t))
          = κ * deriv (fun s => ρ s * a s ^ 3) t + 3 * deriv a t * (κ * p t * a t ^ 2) := by ring
        _ = 3 * deriv a t * (2 * deriv (deriv a) t * a t + deriv a t ^ 2 + k - lam * a t ^ 2 +
              κ * p t * a t ^ 2) := by linear_combination hderiv_eq
        _ = 0 := by linear_combination 3 * deriv a t * h2'
    exact (mul_eq_zero.mp hκmul).resolve_left hκ

/-! ## 3. `Jᵀ g J` identities with supplied Jacobians and benchmark FLRW universes -/

theorem eqRWCurvaturePullbacks : EqRWCurvaturePullbacks := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a x hcos
    have h1 : 1 - Real.sin (x 0) ^ 2 = Real.cos (x 0) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (x 0)]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rwClosedJac, rwClosedMap, gRW, gFLRW, Matrix.mul_apply, Fin.sum_univ_four]
    rw [h1]; field_simp [hcos]
  · intro a x
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gRW, gRWFlat]
  · intro a₀ t₀ κ t ha₀ ht₀ hκ ht
    set a : ℝ → ℝ := fun s => a₀ * (s / t₀) ^ ((2 : ℝ) / 3)
    set ρ : ℝ → ℝ := fun s => 4 / (3 * κ * s ^ 2)
    have hq : 0 < t / t₀ := div_pos ht ht₀
    have ha_pos : 0 < a t := mul_pos ha₀ (Real.rpow_pos_of_pos hq _)
    have hd1_fn : ∀ s : ℝ, 0 < s →
        HasDerivAt a ((2 / 3 : ℝ) * a₀ / t₀ * (s / t₀) ^ (-(1 / 3 : ℝ))) s := by
      intro s hs
      have hsq : 0 < s / t₀ := div_pos hs ht₀
      have hin : HasDerivAt (fun u : ℝ => u / t₀) (1 / t₀) s := by
        simpa using (hasDerivAt_id' s).div_const t₀
      have hcomp := (hin.rpow_const (p := (2 : ℝ) / 3) (Or.inl hsq.ne')).const_mul a₀
      convert hcomp using 1
      have hexp : (2 : ℝ) / 3 - 1 = -(1 / 3 : ℝ) := by norm_num
      rw [hexp]; ring
    have hd1 : deriv a t = (2 / 3 : ℝ) * a t / t := by
      rw [(hd1_fn t ht).deriv]
      have hcomb : (t / t₀) ^ (-(1 / 3 : ℝ)) * (t / t₀) = (t / t₀) ^ ((2 : ℝ) / 3) := by
        conv_lhs => arg 2; rw [← Real.rpow_one (t / t₀)]
        rw [← Real.rpow_add hq]; norm_num
      have hmul : (2 / 3 : ℝ) * a₀ / t₀ * (t / t₀) ^ (-(1 / 3 : ℝ)) * t = (2 / 3 : ℝ) * a t := by
        dsimp only [a]
        calc (2 / 3 : ℝ) * a₀ / t₀ * (t / t₀) ^ (-(1 / 3 : ℝ)) * t
            = (2 / 3 : ℝ) * a₀ * ((t / t₀) ^ (-(1 / 3 : ℝ)) * (t / t₀)) := by ring
          _ = (2 / 3 : ℝ) * a₀ * (t / t₀) ^ ((2 : ℝ) / 3) := by rw [hcomb]
          _ = (2 / 3 : ℝ) * (a₀ * (t / t₀) ^ ((2 : ℝ) / 3)) := by ring
      calc (2 / 3 : ℝ) * a₀ / t₀ * (t / t₀) ^ (-(1 / 3 : ℝ))
          = ((2 / 3 : ℝ) * a₀ / t₀ * (t / t₀) ^ (-(1 / 3 : ℝ)) * t) / t := by field_simp [ht.ne']
        _ = (2 / 3 : ℝ) * a t / t := by rw [hmul]
    have hd2_ev : deriv a =ᶠ[𝓝 t] fun s => (2 / 3 : ℝ) * a₀ / t₀ * (s / t₀) ^ (-(1 / 3 : ℝ)) := by
      filter_upwards [Ioi_mem_nhds ht] with s hs
      exact (hd1_fn s hs).deriv
    have hd2_has : HasDerivAt (fun s => (2 / 3 : ℝ) * a₀ / t₀ * (s / t₀) ^ (-(1 / 3 : ℝ)))
        (-(2 / 9 : ℝ) * a₀ / t₀ ^ 2 * (t / t₀) ^ (-(4 / 3 : ℝ))) t := by
      have hin : HasDerivAt (fun u : ℝ => u / t₀) (1 / t₀) t := by
        simpa using (hasDerivAt_id' t).div_const t₀
      have hcomp := (hin.rpow_const (p := -(1 / 3 : ℝ)) (Or.inl hq.ne')).const_mul ((2 / 3 : ℝ) * a₀ / t₀)
      convert hcomp using 1
      have hexp : -(1 / 3 : ℝ) - 1 = -(4 / 3 : ℝ) := by norm_num
      rw [hexp]; ring
    have hd2 : deriv (deriv a) t = -(2 / 9 : ℝ) * a t / t ^ 2 := by
      rw [(hd2_has.congr_of_eventuallyEq hd2_ev).deriv]
      have hcomb : (t / t₀) ^ (-(4 / 3 : ℝ)) * (t / t₀) ^ 2 = (t / t₀) ^ ((2 : ℝ) / 3) := by
        rw [← Real.rpow_natCast (t / t₀) 2, ← Real.rpow_add hq]; norm_num
      have hmul : -(2 / 9 : ℝ) * a₀ / t₀ ^ 2 * (t / t₀) ^ (-(4 / 3 : ℝ)) * t ^ 2 = -(2 / 9 : ℝ) * a t := by
        dsimp only [a]
        calc -(2 / 9 : ℝ) * a₀ / t₀ ^ 2 * (t / t₀) ^ (-(4 / 3 : ℝ)) * t ^ 2
            = -(2 / 9 : ℝ) * a₀ * ((t / t₀) ^ (-(4 / 3 : ℝ)) * (t / t₀) ^ 2) := by ring
          _ = -(2 / 9 : ℝ) * a₀ * (t / t₀) ^ ((2 : ℝ) / 3) := by rw [hcomb]
          _ = -(2 / 9 : ℝ) * (a₀ * (t / t₀) ^ ((2 : ℝ) / 3)) := by ring
      calc -(2 / 9 : ℝ) * a₀ / t₀ ^ 2 * (t / t₀) ^ (-(4 / 3 : ℝ))
          = (-(2 / 9 : ℝ) * a₀ / t₀ ^ 2 * (t / t₀) ^ (-(4 / 3 : ℝ)) * t ^ 2) / t ^ 2 := by
            field_simp [ht.ne']
        _ = -(2 / 9 : ℝ) * a t / t ^ 2 := by rw [hmul]
    refine ⟨?_, ?_⟩
    · unfold RWEq1; rw [hd1]; dsimp only [ρ]
      field_simp [ha_pos.ne', ht.ne', hκ]; ring
    · unfold RWEq2; rw [hd1, hd2]
      field_simp [ha_pos.ne', ht.ne']; ring
  · intro a x
    have h1 : 1 + Real.sinh (x 0) ^ 2 = Real.cosh (x 0) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq (x 0)]
    have hcosh : Real.cosh (x 0) ≠ 0 := (Real.cosh_pos (x 0)).ne'
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rwOpenJac, rwOpenMap, gRW, gRWOpen, Matrix.mul_apply, Fin.sum_univ_four]
    rw [h1]; field_simp [hcosh]
  · intro κ t ht
    have hd1 : deriv (id : ℝ → ℝ) t = 1 := by rw [deriv_id']
    have hd2 : deriv (deriv (id : ℝ → ℝ)) t = 0 := by
      rw [deriv_id']; exact deriv_const t (1 : ℝ)
    refine ⟨?_, ?_⟩
    · unfold RWEq1; rw [hd1]; simp [ht]
    · unfold RWEq2; rw [hd1, hd2]; simp [ht]

/-! ## 4. `d_L = (1 + z)² d_A` for the FLRW closed forms, redshift at fixed `∫ dt / a`, Hubble–deceleration expansion -/

private lemma hasDerivAt_transverseDist (k : ℝ) (χ : ℝ) :
    HasDerivAt (transverseDist k)
      (if 0 < k then Real.cos (Real.sqrt k * χ)
       else if k < 0 then Real.cosh (Real.sqrt (-k) * χ)
       else 1) χ := by
  unfold transverseDist
  by_cases hk : 0 < k
  · simp only [hk, ↓reduceIte]
    have hsq : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
    have hin : HasDerivAt (fun u : ℝ => Real.sqrt k * u) (Real.sqrt k) χ := by
      simpa using (hasDerivAt_id' χ).const_mul (Real.sqrt k)
    have hsin : HasDerivAt (fun u : ℝ => Real.sin (Real.sqrt k * u) / Real.sqrt k)
        (Real.cos (Real.sqrt k * χ) * Real.sqrt k / Real.sqrt k) χ :=
      (Real.hasDerivAt_sin (Real.sqrt k * χ)).comp χ hin |>.div_const (Real.sqrt k)
    convert hsin using 1; field_simp [hsq]
  · by_cases hkn : k < 0
    · simp only [hk, hkn, ↓reduceIte]
      have hsq : Real.sqrt (-k) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hkn)).ne'
      have hin : HasDerivAt (fun u : ℝ => Real.sqrt (-k) * u) (Real.sqrt (-k)) χ := by
        simpa using (hasDerivAt_id' χ).const_mul (Real.sqrt (-k))
      have hsinh : HasDerivAt (fun u : ℝ => Real.sinh (Real.sqrt (-k) * u) / Real.sqrt (-k))
          (Real.cosh (Real.sqrt (-k) * χ) * Real.sqrt (-k) / Real.sqrt (-k)) χ :=
        (Real.hasDerivAt_sinh (Real.sqrt (-k) * χ)).comp χ hin |>.div_const (Real.sqrt (-k))
      convert hsinh using 1; field_simp [hsq]
    · simp only [hk, hkn, ↓reduceIte]
      exact hasDerivAt_id' χ

private lemma hasDerivAt_transverseDist_deriv (k : ℝ) (χ : ℝ) :
    HasDerivAt (deriv (transverseDist k)) (-k * transverseDist k χ) χ := by
  have hfn : deriv (transverseDist k) = fun u =>
      if 0 < k then Real.cos (Real.sqrt k * u)
      else if k < 0 then Real.cosh (Real.sqrt (-k) * u)
      else 1 := funext fun u => (hasDerivAt_transverseDist k u).deriv
  rw [hfn]
  unfold transverseDist
  by_cases hk : 0 < k
  · simp only [hk, ↓reduceIte]
    have hsq : Real.sqrt k ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
    have hsq2 : Real.sqrt k ^ 2 = k := Real.sq_sqrt hk.le
    have hin : HasDerivAt (fun u : ℝ => Real.sqrt k * u) (Real.sqrt k) χ := by
      simpa using (hasDerivAt_id' χ).const_mul (Real.sqrt k)
    convert hin.cos using 1
    field_simp [hsq]; rw [hsq2]
  · by_cases hkn : k < 0
    · simp only [hk, hkn, ↓reduceIte]
      have hsq : Real.sqrt (-k) ≠ 0 := (Real.sqrt_pos.mpr (neg_pos.mpr hkn)).ne'
      have hsq2 : Real.sqrt (-k) ^ 2 = -k := Real.sq_sqrt (neg_pos.mpr hkn).le
      have hin : HasDerivAt (fun u : ℝ => Real.sqrt (-k) * u) (Real.sqrt (-k)) χ := by
        simpa using (hasDerivAt_id' χ).const_mul (Real.sqrt (-k))
      convert hin.cosh using 1
      field_simp [hsq]; rw [hsq2]; ring
    · have hk0 : k = 0 := le_antisymm (not_lt.mp hk) (not_lt.mp hkn)
      simp only [hk, hkn, ↓reduceIte]
      rw [hk0, neg_zero, zero_mul]
      exact hasDerivAt_const χ (1 : ℝ)

private lemma transverseDist_zero (k : ℝ) : transverseDist k 0 = 0 := by
  unfold transverseDist; split_ifs <;> simp

private lemma deriv_transverseDist_zero (k : ℝ) : deriv (transverseDist k) 0 = 1 := by
  rw [(hasDerivAt_transverseDist k 0).deriv]; split_ifs <;> simp

theorem eqRWRedshiftAndEtherington : EqRWRedshiftAndEtherington := by
  refine ⟨?_, ?_, ?_⟩
  · intro k a tₑ t₀ hae _hao
    unfold luminosityDist angularDiamDist cosmoRedshift
    have h1z : 1 + (a t₀ / a tₑ - 1) = a t₀ / a tₑ := by ring
    rw [h1z]
    field_simp [hae]
  · intro a t₀ tₑ χ₀ hcont hane ht₀ hev
    have hinv_cont : Continuous (fun u => (a u)⁻¹) := hcont.inv₀ hane
    set F : ℝ → ℝ := fun u => ∫ s in (0 : ℝ)..u, (a s)⁻¹
    have hF : ∀ u : ℝ, HasDerivAt F (a u)⁻¹ u := fun u =>
      intervalIntegral.integral_hasDerivAt_right (hinv_cont.intervalIntegrable 0 u)
        (hinv_cont.stronglyMeasurableAtFilter volume (𝓝 u)) hinv_cont.continuousAt
    have hsplit : ∀ s : ℝ, comovingDist a s (t₀ s) = F (t₀ s) - F s := by
      intro s
      unfold comovingDist
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hinv_cont.intervalIntegrable (μ := volume) 0 s)
        (hinv_cont.intervalIntegrable (μ := volume) s (t₀ s))
      dsimp only [F]; linarith
    have hd_comp : HasDerivAt (fun s => F (t₀ s) - F s)
        ((a (t₀ tₑ))⁻¹ * deriv t₀ tₑ - (a tₑ)⁻¹) tₑ :=
      ((hF (t₀ tₑ)).comp tₑ ht₀.hasDerivAt).sub (hF tₑ)
    have hzero : (a (t₀ tₑ))⁻¹ * deriv t₀ tₑ - (a tₑ)⁻¹ = 0 := by
      have hcongr : (fun s => F (t₀ s) - F s) =ᶠ[𝓝 tₑ] fun _ => χ₀ := by
        filter_upwards [hev] with s hs
        rw [← hsplit s, hs]
      exact (hd_comp.congr_of_eventuallyEq hcongr.symm).unique (hasDerivAt_const tₑ χ₀)
    have hdt : deriv t₀ tₑ = a (t₀ tₑ) / a tₑ := by
      have ha0 : a (t₀ tₑ) ≠ 0 := hane (t₀ tₑ)
      have hae : a tₑ ≠ 0 := hane tₑ
      have h1 : (a (t₀ tₑ))⁻¹ * deriv t₀ tₑ = (a tₑ)⁻¹ := by linarith
      calc deriv t₀ tₑ = a (t₀ tₑ) * ((a (t₀ tₑ))⁻¹ * deriv t₀ tₑ) := by field_simp [ha0]
        _ = a (t₀ tₑ) * (a tₑ)⁻¹ := by rw [h1]
        _ = a (t₀ tₑ) / a tₑ := by rw [div_eq_mul_inv]
    refine ⟨hdt, ?_⟩
    unfold cosmoRedshift; rw [hdt]; ring
  · intro k a t₀ ha2 hapos ha'pos
    have ha_cont : Continuous a := ha2.continuous
    have ha_ne : ∀ s, a s ≠ 0 := fun s => (hapos s).ne'
    have ha_diff : ∀ s, DifferentiableAt ℝ a s := fun s =>
      (ha2.contDiffAt.differentiableAt (by norm_num))
    have ha'_diff : DifferentiableAt ℝ (deriv a) t₀ := diffAt_deriv_of_contDiff2 ha2.contDiffAt
    have ha0 : a t₀ ≠ 0 := (hapos t₀).ne'
    have hinv_cont : Continuous (fun u => (a u)⁻¹) := ha_cont.inv₀ ha_ne
    set χ : ℝ → ℝ := fun t => comovingDist a t t₀
    have hχ_deriv : ∀ t : ℝ, HasDerivAt χ (-(a t)⁻¹) t := by
      intro t
      have h1 : χ = fun s => -(∫ u in t₀..s, (a u)⁻¹) := by
        funext s; unfold χ comovingDist; rw [intervalIntegral.integral_symm]
      rw [h1]
      exact (intervalIntegral.integral_hasDerivAt_right (hinv_cont.intervalIntegrable t₀ t)
        (hinv_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hinv_cont.continuousAt).neg
    have hχ0 : χ t₀ = 0 := by unfold χ comovingDist; exact intervalIntegral.integral_same
    have hd_z_all : ∀ t : ℝ,
        HasDerivAt (fun s => cosmoRedshift a s t₀) (-(a t₀ * deriv a t / a t ^ 2)) t := by
      intro t
      unfold cosmoRedshift
      have h1 : HasDerivAt (fun s => a t₀ / a s) (-(a t₀ * deriv a t / a t ^ 2)) t := by
        convert (hasDerivAt_const t (a t₀)).div (ha_diff t).hasDerivAt (ha_ne t) using 1; ring
      convert h1.sub (hasDerivAt_const t (1 : ℝ)) using 1; ring
    have hd_z0 : deriv (fun t => cosmoRedshift a t t₀) t₀ = -(deriv a t₀ / a t₀) := by
      rw [(hd_z_all t₀).deriv]
      field_simp [ha0]
    have hd2_z0 : deriv (deriv (fun t => cosmoRedshift a t t₀)) t₀ =
        (2 + -(deriv (deriv a) t₀ * a t₀) / (deriv a t₀) ^ 2) * (deriv a t₀ / a t₀) ^ 2 := by
      have heq : deriv (fun t => cosmoRedshift a t t₀) =
          fun t => -(a t₀ * deriv a t / a t ^ 2) := funext fun t => (hd_z_all t).deriv
      rw [heq]
      have hnum : HasDerivAt (fun t => a t₀ * deriv a t) (a t₀ * deriv (deriv a) t₀) t₀ :=
        ha'_diff.hasDerivAt.const_mul (a t₀)
      have hden : HasDerivAt (fun t => a t ^ 2) (2 * a t₀ * deriv a t₀) t₀ := by
        convert (ha_diff t₀).hasDerivAt.fun_pow 2 using 1; ring
      have htot := (hnum.div hden (pow_ne_zero 2 ha0)).neg
      change HasDerivAt (fun t => -(a t₀ * deriv a t / a t ^ 2)) _ t₀ at htot
      rw [htot.deriv]
      field_simp [ha0, ha'pos.ne']
      ring
    have hd_dL_all : ∀ t : ℝ,
        HasDerivAt (fun s => luminosityDist k a s t₀)
          (-(a t₀ ^ 2 * deriv a t / a t ^ 2) * transverseDist k (χ t) -
            (a t₀ ^ 2 / a t ^ 2) * deriv (transverseDist k) (χ t)) t := by
      intro t
      have hfn : (fun s => luminosityDist k a s t₀) =
          fun s => (a t₀ ^ 2 / a s) * transverseDist k (χ s) := by
        funext s; unfold luminosityDist cosmoRedshift χ; ring
      rw [hfn]
      have hfac : HasDerivAt (fun s => a t₀ ^ 2 / a s) (-(a t₀ ^ 2 * deriv a t / a t ^ 2)) t := by
        convert (hasDerivAt_const t (a t₀ ^ 2)).div (ha_diff t).hasDerivAt (ha_ne t) using 1; ring
      have hS : HasDerivAt (fun s => transverseDist k (χ s))
          (deriv (transverseDist k) (χ t) * (-(a t)⁻¹)) t := by
        have hSt := hasDerivAt_transverseDist k (χ t)
        rw [← hSt.deriv] at hSt
        exact hSt.comp t (hχ_deriv t)
      convert hfac.mul hS using 1
      field_simp [ha_ne t]; ring
    have hd_dL0 : deriv (fun t => luminosityDist k a t t₀) t₀ = -1 := by
      rw [(hd_dL_all t₀).deriv, hχ0, transverseDist_zero k, deriv_transverseDist_zero k]
      field_simp [ha0]; ring
    have hd2_dL0 : deriv (deriv (fun t => luminosityDist k a t t₀)) t₀ =
        3 * (deriv a t₀ / a t₀) := by
      have heq : deriv (fun t => luminosityDist k a t t₀) =
          fun t => -(a t₀ ^ 2 * deriv a t / a t ^ 2) * transverseDist k (χ t) -
            (a t₀ ^ 2 / a t ^ 2) * deriv (transverseDist k) (χ t) :=
        funext fun t => (hd_dL_all t).deriv
      rw [heq]
      have hf1 : HasDerivAt (fun t => -(a t₀ ^ 2 * deriv a t / a t ^ 2))
          (-(a t₀ ^ 2 * (deriv (deriv a) t₀ * a t₀ ^ 2 - deriv a t₀ * (2 * a t₀ * deriv a t₀)) /
            (a t₀ ^ 2) ^ 2)) t₀ := by
        have hnum : HasDerivAt (fun t => a t₀ ^ 2 * deriv a t) (a t₀ ^ 2 * deriv (deriv a) t₀) t₀ :=
          ha'_diff.hasDerivAt.const_mul (a t₀ ^ 2)
        have hden : HasDerivAt (fun t => a t ^ 2) (2 * a t₀ * deriv a t₀) t₀ := by
          convert (ha_diff t₀).hasDerivAt.fun_pow 2 using 1; ring
        convert (hnum.div hden (pow_ne_zero 2 ha0)).neg using 1; ring
      have hS0 : HasDerivAt (fun t => transverseDist k (χ t)) (-(a t₀)⁻¹) t₀ := by
        have hSt := hasDerivAt_transverseDist k (χ t₀)
        rw [← hSt.deriv] at hSt
        have hc := hSt.comp t₀ (hχ_deriv t₀)
        change HasDerivAt (fun t => transverseDist k (χ t)) _ t₀ at hc
        convert hc using 1
        rw [hχ0, deriv_transverseDist_zero k]; ring
      have hf2 : HasDerivAt (fun t => a t₀ ^ 2 / a t ^ 2) (-(2 * deriv a t₀ / a t₀)) t₀ := by
        have hden : HasDerivAt (fun t => a t ^ 2) (2 * a t₀ * deriv a t₀) t₀ := by
          convert (ha_diff t₀).hasDerivAt.fun_pow 2 using 1; ring
        convert (hasDerivAt_const t₀ (a t₀ ^ 2)).div hden (pow_ne_zero 2 ha0) using 1
        field_simp [ha0]; ring
      have hS'0 : HasDerivAt (fun t => deriv (transverseDist k) (χ t)) 0 t₀ := by
        have hc := (hasDerivAt_transverseDist_deriv k (χ t₀)).comp t₀ (hχ_deriv t₀)
        change HasDerivAt (fun t => deriv (transverseDist k) (χ t)) _ t₀ at hc
        convert hc using 1
        rw [hχ0, transverseDist_zero k]; ring
      have htot := (hf1.mul hS0).sub (hf2.mul hS'0)
      change HasDerivAt
        (fun t => -(a t₀ ^ 2 * deriv a t / a t ^ 2) * transverseDist k (χ t) -
          (a t₀ ^ 2 / a t ^ 2) * deriv (transverseDist k) (χ t)) _ t₀ at htot
      rw [htot.deriv, hχ0, transverseDist_zero k, deriv_transverseDist_zero k]
      field_simp [ha0]
      ring
    refine ⟨hd_z0, hd2_z0, hd_dL0, hd2_dL0, ?_, ?_⟩
    · rw [hd_dL0, hd_z0]
      field_simp [ha0, ha'pos.ne']
    · rw [hd_dL0, hd2_dL0, hd_z0, hd2_z0]
      field_simp [ha0, ha'pos.ne']
      ring

end Einstein1935.FLRW
