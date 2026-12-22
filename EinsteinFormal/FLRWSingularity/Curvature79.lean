import EinsteinFormal.FLRW1935.Defs74
import EinsteinFormal.Schwarzschild1916.Defs61
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Connection, Riemann tensor and Kretschmann scalar of the Robertson–Walker metric

For `gRW k a` with any `k : ℝ` and a scale factor that is `C²` and nonzero at the time considered:
* `christoffel2_gRW_eq'`: all Christoffel symbols; `riemann_gRW_eq`: all components of the Riemann tensor;
* `kretschmann_gRW`: `R_{abcd} R^{abcd} = 12 ((a''/a)² + ((a'² + k)/a²)²)`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace EinsteinFormal.FLRWSingularity

open Matrix Finset Set Filter Topology
open EinsteinFormal.Core
open Einstein1916.Schwarzschild (kretschmann)
open Einstein1935.FLRW

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := by
  intro i; fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma diff_coord4 (f : ℝ → ℝ) (i : Fin 4) (x : Point 4) (hf : DifferentiableAt ℝ f (x i)) :
    DifferentiableAt ℝ (fun z : Point 4 => f (z i)) x :=
  hf.comp x (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).differentiableAt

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

private lemma pderiv_congr_nhds {f g : Point 4 → ℝ} {c : Fin 4} {x : Point 4}
    (h : f =ᶠ[𝓝 x] g) : pderiv f c x = pderiv g c x := by
  unfold pderiv; rw [h.fderiv_eq]

private lemma diffAt_deriv_of_contDiff2 {f : ℝ → ℝ} {t : ℝ} (hf2 : ContDiffAt ℝ 2 f t) :
    DifferentiableAt ℝ (deriv f) t := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) t :=
    (hf2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hclm : DifferentiableAt ℝ (fun s => fderiv ℝ f s 1) t :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp t hfd
  refine hclm.congr_of_eventuallyEq ?_
  filter_upwards [hf2.eventually (by simp)] with s hs
  exact (hs.differentiableAt (by norm_num)).hasFDerivAt.hasDerivAt.deriv

/-! ## 2. General 4D Weyl tensor skew-symmetry, trace-freeness, and Ricci-flat reduction -/

private lemma isOpen_rwChart (k : ℝ) : IsOpen {x : Point 4 | rwChart k x} := by
  have h1 : IsOpen {x : Point 4 | x 0 ≠ 0} := isOpen_ne.preimage (continuous_apply 0)
  have h2 : IsOpen {x : Point 4 | 1 - k * x 0 ^ 2 ≠ 0} := isOpen_ne.preimage (by fun_prop)
  have h3 : IsOpen {x : Point 4 | Real.sin (x 1) ≠ 0} :=
    isOpen_ne.preimage (Real.continuous_sin.comp (continuous_apply 1))
  exact h1.inter (h2.inter h3)

lemma invMetric_gRW_eq {k : ℝ} {a : ℝ → ℝ} {x : Point 4}
    (ha : a (x 3) ≠ 0) (hch : rwChart k x) :
    invMetric (gRW k a) x = gRWInv k a x := by
  unfold invMetric
  apply Matrix.inv_eq_right_inv
  ext i j
  have hr : x 0 ≠ 0 := hch.1
  have hf : 1 - k * x 0 ^ 2 ≠ 0 := hch.2.1
  have hs : Real.sin (x 1) ≠ 0 := hch.2.2
  induction i using fin4_cases <;> induction j using fin4_cases <;>
    simp [gRW, gRWInv, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.tail_cons, Fin.sum_univ_four] <;>
    field_simp [ha, hr, hf, hs]

private lemma pderiv_gRW_diag (k : ℝ) (a : ℝ → ℝ) (i c : Fin 4) (x : Point 4)
    (ha : DifferentiableAt ℝ a (x 3)) (hf : 1 - k * x 0 ^ 2 ≠ 0) :
    pderiv (fun z => gRW k a z i i) c x =
      if i = 0 then
        (if c = 0 then -(2 * k * x 0 * a (x 3) ^ 2 / (1 - k * x 0 ^ 2) ^ 2)
         else if c = 3 then -(2 * a (x 3) * deriv a (x 3) / (1 - k * x 0 ^ 2))
         else 0)
      else if i = 1 then
        (if c = 0 then -(2 * a (x 3) ^ 2 * x 0)
         else if c = 3 then -(2 * a (x 3) * deriv a (x 3) * x 0 ^ 2)
         else 0)
      else if i = 2 then
        (if c = 0 then -(2 * a (x 3) ^ 2 * x 0 * Real.sin (x 1) ^ 2)
         else if c = 1 then -(a (x 3) ^ 2 * x 0 ^ 2 * (2 * Real.sin (x 1) * Real.cos (x 1)))
         else if c = 3 then -(2 * a (x 3) * deriv a (x 3) * x 0 ^ 2 * Real.sin (x 1) ^ 2)
         else 0)
      else 0 := by
  have hd_a2 : HasDerivAt (fun t : ℝ => a t ^ 2) (2 * a (x 3) * deriv a (x 3)) (x 3) := by
    convert ha.hasDerivAt.fun_pow 2 using 1; ring
  have hd_r2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * x 0) (x 0) := by
    convert (hasDerivAt_id' (x 0)).pow 2 using 1; ring
  induction i using fin4_cases
  · have hfn : (fun z => gRW k a z 0 0) =
        fun z => -((fun w => a (w 3) ^ 2) z * (fun w => (1 - k * w 0 ^ 2)⁻¹) z) := by
      funext z; simp [gRW, div_eq_mul_inv]
    have hd_inv : HasDerivAt (fun r : ℝ => (1 - k * r ^ 2)⁻¹)
        (2 * k * x 0 / (1 - k * x 0 ^ 2) ^ 2) (x 0) := by
      have hinner : HasDerivAt (fun r : ℝ => 1 - k * r ^ 2) (-(2 * k * x 0)) (x 0) := by
        have h1 : HasDerivAt (fun r : ℝ => k * r ^ 2) (2 * k * x 0) (x 0) := by
          convert ((hasDerivAt_id' (x 0)).pow 2).const_mul k using 1; ring
        convert (hasDerivAt_const (x 0) (1 : ℝ)).sub h1 using 1; ring
      convert hinner.inv hf using 1; ring
    rw [hfn, pderiv_neg,
      pderiv_mul4 (diff_coord4 _ 3 x hd_a2.differentiableAt) (diff_coord4 _ 0 x hd_inv.differentiableAt),
      pderiv_coord4 _ 3 c x hd_a2.differentiableAt, pderiv_coord4 _ 0 c x hd_inv.differentiableAt,
      hd_a2.deriv, hd_inv.deriv]
    induction c using fin4_cases <;> simp <;> ring
  · have hfn : (fun z => gRW k a z 1 1) =
        fun z => -((fun w => a (w 3) ^ 2) z * (fun w => w 0 ^ 2) z) := by
      funext z; simp [gRW]
    rw [hfn, pderiv_neg,
      pderiv_mul4 (diff_coord4 _ 3 x hd_a2.differentiableAt) (diff_coord4 _ 0 x hd_r2.differentiableAt),
      pderiv_coord4 _ 3 c x hd_a2.differentiableAt, pderiv_coord4 _ 0 c x hd_r2.differentiableAt,
      hd_a2.deriv, hd_r2.deriv]
    induction c using fin4_cases <;> simp <;> ring
  · have hfn : (fun z => gRW k a z 2 2) =
        fun z => (fun w => -((fun u => a (u 3) ^ 2) w * (fun u => u 0 ^ 2) w)) z *
          (fun w => Real.sin (w 1) ^ 2) z := by
      funext z; simp [gRW]
    have hd_g11_diff : DifferentiableAt ℝ
        (fun w : Point 4 => -((fun u : Point 4 => a (u 3) ^ 2) w * (fun u : Point 4 => u 0 ^ 2) w)) x :=
      ((diff_coord4 _ 3 x hd_a2.differentiableAt).mul (diff_coord4 _ 0 x hd_r2.differentiableAt)).neg
    have hd_s2 : HasDerivAt (fun θ : ℝ => Real.sin θ ^ 2) (2 * Real.sin (x 1) * Real.cos (x 1)) (x 1) := by
      convert (Real.hasDerivAt_sin (x 1)).pow 2 using 1; ring
    have hg11_pd : pderiv (fun w : Point 4 => -((fun u : Point 4 => a (u 3) ^ 2) w * (fun u : Point 4 => u 0 ^ 2) w)) c x =
        if c = 0 then -(2 * a (x 3) ^ 2 * x 0)
        else if c = 3 then -(2 * a (x 3) * deriv a (x 3) * x 0 ^ 2)
        else 0 := by
      rw [pderiv_neg,
        pderiv_mul4 (diff_coord4 _ 3 x hd_a2.differentiableAt) (diff_coord4 _ 0 x hd_r2.differentiableAt),
        pderiv_coord4 _ 3 c x hd_a2.differentiableAt, pderiv_coord4 _ 0 c x hd_r2.differentiableAt,
        hd_a2.deriv, hd_r2.deriv]
      induction c using fin4_cases <;> simp <;> ring
    rw [hfn, pderiv_mul4 hd_g11_diff (diff_coord4 _ 1 x hd_s2.differentiableAt),
      hg11_pd, pderiv_coord4 _ 1 c x hd_s2.differentiableAt, hd_s2.deriv]
    induction c using fin4_cases <;> simp <;> ring
  · have hfn : (fun z => gRW k a z 3 3) = fun _ => (1 : ℝ) := by
      funext z; simp [gRW]
    rw [hfn, pderiv_const]; simp

private lemma pderiv_gRW_off (k : ℝ) (a : ℝ → ℝ) {μ ν : Fin 4} (hne : μ ≠ ν) (c : Fin 4) (x : Point 4) :
    pderiv (fun z => gRW k a z μ ν) c x = 0 := by
  have hfn : (fun z => gRW k a z μ ν) = fun _ => (0 : ℝ) := by
    funext z; simp [gRW, Matrix.diagonal_apply_ne _ hne]
  rw [hfn, pderiv_const]

noncomputable def rwChr (k : ℝ) (a : ℝ → ℝ) (μ ν σ : Fin 4) (x : Point 4) : ℝ :=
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

lemma christoffel2_gRW_eq' (k : ℝ) (a : ℝ → ℝ) (x : Point 4)
    (ha_diff : DifferentiableAt ℝ a (x 3)) (ha : a (x 3) ≠ 0) (hch : rwChart k x) (μ ν σ : Fin 4) :
    christoffel2 (gRW k a) μ ν σ x = rwChr k a μ ν σ x := by
  have hr : x 0 ≠ 0 := hch.1; have hf : 1 - k * x 0 ^ 2 ≠ 0 := hch.2.1; have hs : Real.sin (x 1) ≠ 0 := hch.2.2
  unfold christoffel2 christoffel1
  rw [invMetric_gRW_eq ha hch, Fin.sum_univ_four]
  induction σ using fin4_cases <;> induction μ using fin4_cases <;> induction ν using fin4_cases <;>
    (simp only [gRWInv, rwChr, Matrix.diagonal_apply,
       Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
       Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.reduceEq, ne_eq, not_false_eq_true, reduceCtorEq,
       and_self, and_false, false_and, and_true, true_and, or_self, or_false, false_or, true_or, or_true,
       ite_true, ite_false,
       zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub,
       pderiv_gRW_diag k a _ _ x ha_diff hf,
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
       pderiv_gRW_off k a (by decide : (3 : Fin 4) ≠ 2) _ x];
     try (field_simp [ha, hr, hf, hs]; try ring1))

private lemma christoffel2_gRW_eventuallyEq' (k : ℝ) (a : ℝ → ℝ) (x : Point 4)
    (ha2 : ContDiffAt ℝ 2 a (x 3)) (ha : a (x 3) ≠ 0) (hch : rwChart k x) (μ ν σ : Fin 4) :
    christoffel2 (gRW k a) μ ν σ =ᶠ[𝓝 x] rwChr k a μ ν σ := by
  have h1 : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 a (z 3) :=
    (continuous_apply 3).continuousAt.eventually (ha2.eventually (by simp))
  have h2 : ∀ᶠ z in 𝓝 x, a (z 3) ≠ 0 :=
    ((ha2.continuousAt.comp (x := x) (continuous_apply 3).continuousAt).eventually_ne ha)
  have h3 : ∀ᶠ z in 𝓝 x, rwChart k z := (isOpen_rwChart k).mem_nhds hch
  filter_upwards [h1, h2, h3] with z hz1 hz2 hz3
  exact christoffel2_gRW_eq' k a z (hz1.differentiableAt (by norm_num)) hz2 hz3 μ ν σ

private noncomputable def pchrRW (k : ℝ) (a : ℝ → ℝ) (u v s c : Fin 4) (x : Point 4) : ℝ :=
  let r := x 0; let f := 1 - k * r ^ 2; let s1 := Real.sin (x 1); let c1 := Real.cos (x 1)
  let av := a (x 3); let ad := deriv a (x 3); let add := deriv (deriv a) (x 3)
  if s = 0 ∧ u = 0 ∧ v = 0 then (if c = 0 then k * (1 + k * r ^ 2) / f ^ 2 else 0)
  else if s = 0 ∧ u = 1 ∧ v = 1 then (if c = 0 then -(1 - 3 * k * r ^ 2) else 0)
  else if s = 0 ∧ u = 2 ∧ v = 2 then
    (if c = 0 then -(1 - 3 * k * r ^ 2) * s1 ^ 2 else if c = 1 then -2 * r * f * s1 * c1 else 0)
  else if (s = 0 ∧ ((u = 0 ∧ v = 3) ∨ (u = 3 ∧ v = 0))) ∨
          (s = 1 ∧ ((u = 1 ∧ v = 3) ∨ (u = 3 ∧ v = 1))) ∨
          (s = 2 ∧ ((u = 2 ∧ v = 3) ∨ (u = 3 ∧ v = 2))) then
    (if c = 3 then (add * av - ad ^ 2) / av ^ 2 else 0)
  else if (s = 1 ∧ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0))) ∨
          (s = 2 ∧ ((u = 0 ∧ v = 2) ∨ (u = 2 ∧ v = 0))) then
    (if c = 0 then -(r ^ 2)⁻¹ else 0)
  else if s = 1 ∧ u = 2 ∧ v = 2 then (if c = 1 then s1 ^ 2 - c1 ^ 2 else 0)
  else if s = 2 ∧ ((u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)) then (if c = 1 then -(1 / s1 ^ 2) else 0)
  else if s = 3 ∧ u = 0 ∧ v = 0 then
    (if c = 0 then 2 * k * r * av * ad / f ^ 2 else if c = 3 then (ad ^ 2 + av * add) / f else 0)
  else if s = 3 ∧ u = 1 ∧ v = 1 then
    (if c = 0 then 2 * r * av * ad else if c = 3 then (ad ^ 2 + av * add) * r ^ 2 else 0)
  else if s = 3 ∧ u = 2 ∧ v = 2 then
    (if c = 0 then 2 * r * av * ad * s1 ^ 2
     else if c = 1 then 2 * av * ad * r ^ 2 * s1 * c1
     else if c = 3 then (ad ^ 2 + av * add) * r ^ 2 * s1 ^ 2 else 0)
  else 0

private lemma pderiv_rwChr_eq (k : ℝ) (a : ℝ → ℝ) (x : Point 4)
    (ha2 : ContDiffAt ℝ 2 a (x 3)) (ha : a (x 3) ≠ 0) (hch : rwChart k x) (u v s c : Fin 4) :
    pderiv (rwChr k a u v s) c x = pchrRW k a u v s c x := by
  have hr : x 0 ≠ 0 := hch.1; have hf : 1 - k * x 0 ^ 2 ≠ 0 := hch.2.1; have hs : Real.sin (x 1) ≠ 0 := hch.2.2
  have ha1 : DifferentiableAt ℝ a (x 3) := ha2.differentiableAt (by norm_num)
  have ha'1 : DifferentiableAt ℝ (deriv a) (x 3) := diffAt_deriv_of_contDiff2 ha2
  have hd_f : HasDerivAt (fun r : ℝ => 1 - k * r ^ 2) (-(2 * k * x 0)) (x 0) := by
    have h1 : HasDerivAt (fun r : ℝ => k * r ^ 2) (2 * k * x 0) (x 0) := by
      convert (hasDerivAt_pow 2 (x 0)).const_mul k using 1; ring
    convert (hasDerivAt_const (x 0) (1 : ℝ)).sub h1 using 1; ring
  have hd_rf : HasDerivAt (fun r : ℝ => -(r * (1 - k * r ^ 2))) (-(1 - 3 * k * x 0 ^ 2)) (x 0) := by
    convert ((hasDerivAt_id' (x 0)).mul hd_f).neg using 1; ring
  have hd_s2 : HasDerivAt (fun θ : ℝ => Real.sin θ ^ 2) (2 * Real.sin (x 1) * Real.cos (x 1)) (x 1) := by
    convert (Real.hasDerivAt_sin (x 1)).pow 2 using 1; ring
  have hd_aad : HasDerivAt (fun t : ℝ => a t * deriv a t)
      (deriv a (x 3) ^ 2 + a (x 3) * deriv (deriv a) (x 3)) (x 3) := by
    convert ha1.hasDerivAt.mul ha'1.hasDerivAt using 1; ring
  have hd_invR : HasDerivAt (fun r : ℝ => r⁻¹) (-(x 0 ^ 2)⁻¹) (x 0) := by
    convert (hasDerivAt_id' (x 0)).inv hr using 1; ring
  have hd_H : HasDerivAt (fun t : ℝ => deriv a t / a t)
      ((deriv (deriv a) (x 3) * a (x 3) - deriv a (x 3) ^ 2) / a (x 3) ^ 2) (x 3) := by
    convert ha'1.hasDerivAt.div ha1.hasDerivAt ha using 1; ring
  have hd_cot : HasDerivAt (fun θ : ℝ => Real.cos θ / Real.sin θ) (-(1 / Real.sin (x 1) ^ 2)) (x 1) := by
    convert (Real.hasDerivAt_cos (x 1)).div (Real.hasDerivAt_sin (x 1)) hs using 1
    field_simp [hs]; (try rw [Real.cos_sq']); ring
  have hd_000 : HasDerivAt (fun r : ℝ => k * r / (1 - k * r ^ 2))
      (k * (1 + k * x 0 ^ 2) / (1 - k * x 0 ^ 2) ^ 2) (x 0) := by
    have hnum : HasDerivAt (fun r : ℝ => k * r) k (x 0) := by
      simpa using (hasDerivAt_id' (x 0)).const_mul k
    convert hnum.div hd_f hf using 1; field_simp [hf]; ring
  have hd_122 : HasDerivAt (fun θ : ℝ => -(Real.sin θ * Real.cos θ))
      (Real.sin (x 1) ^ 2 - Real.cos (x 1) ^ 2) (x 1) := by
    convert ((Real.hasDerivAt_sin (x 1)).mul (Real.hasDerivAt_cos (x 1))).neg using 1; ring
  have hd_r2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * x 0) (x 0) := by
    convert hasDerivAt_pow 2 (x 0) using 1; ring
  have hd_finv : HasDerivAt (fun r : ℝ => (1 - k * r ^ 2)⁻¹)
      (2 * k * x 0 / (1 - k * x 0 ^ 2) ^ 2) (x 0) := by
    convert hd_f.inv hf using 1; ring
  induction s using fin4_cases <;> induction u using fin4_cases <;> induction v using fin4_cases
  all_goals
    change pderiv (fun z : Point 4 => rwChr k a _ _ _ z) c x = _
    simp only [rwChr, pchrRW, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      and_true, true_and, or_self, or_false, false_or, true_or, or_true, ite_true, ite_false, pderiv_const]
  all_goals
    first
    | (refine (pderiv_coord4 (fun r : ℝ => k * r / (1 - k * r ^ 2)) 0 c x hd_000.differentiableAt).trans ?_
       rw [hd_000.deriv])
    | (refine (pderiv_coord4 (fun r : ℝ => -(r * (1 - k * r ^ 2))) 0 c x hd_rf.differentiableAt).trans ?_
       rw [hd_rf.deriv])
    | (have hfn : (fun z : Point 4 => -(z 0 * (1 - k * z 0 ^ 2) * Real.sin (z 1) ^ 2)) =
          fun z => (fun w : Point 4 => -(w 0 * (1 - k * w 0 ^ 2))) z * (fun w : Point 4 => Real.sin (w 1) ^ 2) z := by
        funext z; ring
       rw [hfn, pderiv_mul4 (diff_coord4 _ 0 x hd_rf.differentiableAt) (diff_coord4 _ 1 x hd_s2.differentiableAt),
         pderiv_coord4 _ 0 c x hd_rf.differentiableAt, pderiv_coord4 _ 1 c x hd_s2.differentiableAt,
         hd_rf.deriv, hd_s2.deriv]
       induction c using fin4_cases <;> (simp; try ring1))
    | (refine (pderiv_coord4 (fun t : ℝ => deriv a t / a t) 3 c x hd_H.differentiableAt).trans ?_
       rw [hd_H.deriv])
    | (refine (pderiv_coord4 (fun r : ℝ => r⁻¹) 0 c x hd_invR.differentiableAt).trans ?_
       rw [hd_invR.deriv])
    | (refine (pderiv_coord4 (fun θ : ℝ => -(Real.sin θ * Real.cos θ)) 1 c x hd_122.differentiableAt).trans ?_
       rw [hd_122.deriv])
    | (refine (pderiv_coord4 (fun θ : ℝ => Real.cos θ / Real.sin θ) 1 c x hd_cot.differentiableAt).trans ?_
       rw [hd_cot.deriv])
    | (have hfn : (fun z : Point 4 => a (z 3) * deriv a (z 3) / (1 - k * z 0 ^ 2)) =
          fun z => (fun w : Point 4 => a (w 3) * deriv a (w 3)) z * (fun w : Point 4 => (1 - k * w 0 ^ 2)⁻¹) z := by
        funext z; simp [div_eq_mul_inv]
       rw [hfn, pderiv_mul4 (diff_coord4 _ 3 x hd_aad.differentiableAt) (diff_coord4 _ 0 x hd_finv.differentiableAt),
         pderiv_coord4 _ 3 c x hd_aad.differentiableAt, pderiv_coord4 _ 0 c x hd_finv.differentiableAt,
         hd_aad.deriv, hd_finv.deriv]
       induction c using fin4_cases <;> (simp; try (field_simp [hf]; try ring1)))
    | (have hfn : (fun z : Point 4 => a (z 3) * deriv a (z 3) * z 0 ^ 2) =
          fun z => (fun w : Point 4 => a (w 3) * deriv a (w 3)) z * (fun w : Point 4 => w 0 ^ 2) z := rfl
       rw [hfn, pderiv_mul4 (diff_coord4 _ 3 x hd_aad.differentiableAt) (diff_coord4 _ 0 x hd_r2.differentiableAt),
         pderiv_coord4 _ 3 c x hd_aad.differentiableAt, pderiv_coord4 _ 0 c x hd_r2.differentiableAt,
         hd_aad.deriv, hd_r2.deriv]
       induction c using fin4_cases <;> (simp; try ring1))
    | (have hfn : (fun z : Point 4 => a (z 3) * deriv a (z 3) * z 0 ^ 2 * Real.sin (z 1) ^ 2) =
          fun z => (fun w : Point 4 => (fun u => a (u 3) * deriv a (u 3)) w * (fun u => u 0 ^ 2) w) z *
            (fun w : Point 4 => Real.sin (w 1) ^ 2) z := rfl
       have h31_diff : DifferentiableAt ℝ
           (fun w : Point 4 => (fun u : Point 4 => a (u 3) * deriv a (u 3)) w * (fun u : Point 4 => u 0 ^ 2) w) x :=
         (diff_coord4 _ 3 x hd_aad.differentiableAt).mul (diff_coord4 _ 0 x hd_r2.differentiableAt)
       have h31_pd : pderiv
           (fun w : Point 4 => (fun u : Point 4 => a (u 3) * deriv a (u 3)) w * (fun u : Point 4 => u 0 ^ 2) w) c x =
           if c = 0 then 2 * x 0 * a (x 3) * deriv a (x 3)
           else if c = 3 then (deriv a (x 3) ^ 2 + a (x 3) * deriv (deriv a) (x 3)) * x 0 ^ 2
           else 0 := by
         rw [pderiv_mul4 (diff_coord4 _ 3 x hd_aad.differentiableAt) (diff_coord4 _ 0 x hd_r2.differentiableAt),
           pderiv_coord4 _ 3 c x hd_aad.differentiableAt, pderiv_coord4 _ 0 c x hd_r2.differentiableAt,
           hd_aad.deriv, hd_r2.deriv]
         induction c using fin4_cases <;> (simp; try ring1)
       rw [hfn, pderiv_mul4 h31_diff (diff_coord4 _ 1 x hd_s2.differentiableAt),
         h31_pd, pderiv_coord4 _ 1 c x hd_s2.differentiableAt, hd_s2.deriv]
       induction c using fin4_cases <;> (simp; try ring1))
    | rfl

noncomputable def rwRiem (k : ℝ) (a : ℝ → ℝ) (x : Point 4) (ρ σ μ ν : Fin 4) : ℝ :=
  let r := x 0; let f := 1 - k * r ^ 2; let s1 := Real.sin (x 1)
  let av := a (x 3); let ad := deriv a (x 3); let add := deriv (deriv a) (x 3)
  let Kp := ad ^ 2 + k
  if ρ = 0 ∧ σ = 1 ∧ μ = 0 ∧ ν = 1 then r ^ 2 * Kp
  else if ρ = 0 ∧ σ = 1 ∧ μ = 1 ∧ ν = 0 then -(r ^ 2 * Kp)
  else if ρ = 1 ∧ σ = 0 ∧ μ = 0 ∧ ν = 1 then -(Kp / f)
  else if ρ = 1 ∧ σ = 0 ∧ μ = 1 ∧ ν = 0 then Kp / f
  else if ρ = 0 ∧ σ = 2 ∧ μ = 0 ∧ ν = 2 then r ^ 2 * s1 ^ 2 * Kp
  else if ρ = 0 ∧ σ = 2 ∧ μ = 2 ∧ ν = 0 then -(r ^ 2 * s1 ^ 2 * Kp)
  else if ρ = 2 ∧ σ = 0 ∧ μ = 0 ∧ ν = 2 then -(Kp / f)
  else if ρ = 2 ∧ σ = 0 ∧ μ = 2 ∧ ν = 0 then Kp / f
  else if ρ = 1 ∧ σ = 2 ∧ μ = 1 ∧ ν = 2 then r ^ 2 * s1 ^ 2 * Kp
  else if ρ = 1 ∧ σ = 2 ∧ μ = 2 ∧ ν = 1 then -(r ^ 2 * s1 ^ 2 * Kp)
  else if ρ = 2 ∧ σ = 1 ∧ μ = 1 ∧ ν = 2 then -(r ^ 2 * Kp)
  else if ρ = 2 ∧ σ = 1 ∧ μ = 2 ∧ ν = 1 then r ^ 2 * Kp
  else if ρ = 0 ∧ σ = 3 ∧ μ = 0 ∧ ν = 3 then -(add / av)
  else if ρ = 0 ∧ σ = 3 ∧ μ = 3 ∧ ν = 0 then add / av
  else if ρ = 3 ∧ σ = 0 ∧ μ = 0 ∧ ν = 3 then -(av * add / f)
  else if ρ = 3 ∧ σ = 0 ∧ μ = 3 ∧ ν = 0 then av * add / f
  else if ρ = 1 ∧ σ = 3 ∧ μ = 1 ∧ ν = 3 then -(add / av)
  else if ρ = 1 ∧ σ = 3 ∧ μ = 3 ∧ ν = 1 then add / av
  else if ρ = 3 ∧ σ = 1 ∧ μ = 1 ∧ ν = 3 then -(av * add * r ^ 2)
  else if ρ = 3 ∧ σ = 1 ∧ μ = 3 ∧ ν = 1 then av * add * r ^ 2
  else if ρ = 2 ∧ σ = 3 ∧ μ = 2 ∧ ν = 3 then -(add / av)
  else if ρ = 2 ∧ σ = 3 ∧ μ = 3 ∧ ν = 2 then add / av
  else if ρ = 3 ∧ σ = 2 ∧ μ = 2 ∧ ν = 3 then -(av * add * r ^ 2 * s1 ^ 2)
  else if ρ = 3 ∧ σ = 2 ∧ μ = 3 ∧ ν = 2 then av * add * r ^ 2 * s1 ^ 2
  else 0

private lemma riemann_gRW_row (k : ℝ) (a : ℝ → ℝ) (x : Point 4)
    (ha2 : ContDiffAt ℝ 2 a (x 3)) (ha : a (x 3) ≠ 0) (hch : rwChart k x) (ρ σ μ ν : Fin 4) :
    riemann (gRW k a) x ρ σ μ ν =
      -pchrRW k a σ μ ρ ν x + pchrRW k a σ ν ρ μ x +
        (∑ α : Fin 4, rwChr k a σ ν α x * rwChr k a α μ ρ x) -
        (∑ α : Fin 4, rwChr k a σ μ α x * rwChr k a α ν ρ x) := by
  have ha1 : DifferentiableAt ℝ a (x 3) := ha2.differentiableAt (by norm_num)
  unfold riemann
  rw [pderiv_congr_nhds (christoffel2_gRW_eventuallyEq' k a x ha2 ha hch σ μ ρ),
      pderiv_congr_nhds (christoffel2_gRW_eventuallyEq' k a x ha2 ha hch σ ν ρ),
      pderiv_rwChr_eq k a x ha2 ha hch σ μ ρ ν,
      pderiv_rwChr_eq k a x ha2 ha hch σ ν ρ μ]
  simp only [christoffel2_gRW_eq' k a x ha1 ha hch]

private lemma riemann_gRW_0 (k : ℝ) (a : ℝ → ℝ) (x : Point 4)
    (ha2 : ContDiffAt ℝ 2 a (x 3)) (ha : a (x 3) ≠ 0) (hch : rwChart k x) (σ μ ν : Fin 4) :
    riemann (gRW k a) x 0 σ μ ν = rwRiem k a x 0 σ μ ν := by
  have hr := hch.1; have hf := hch.2.1; have hs := hch.2.2
  have hf' : 1 - x 0 ^ 2 * k ≠ 0 := by rwa [mul_comm]
  rw [riemann_gRW_row k a x ha2 ha hch 0 σ μ ν]
  induction σ using fin4_cases <;> induction μ using fin4_cases <;> induction ν using fin4_cases <;>
    (simp only [Fin.sum_univ_four, rwChr, pchrRW, rwRiem, Fin.isValue, Fin.reduceEq,
       and_self, and_false, false_and, or_self, or_false, false_or, true_or, or_true, ite_true, ite_false,
       zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero];
     try (field_simp [ha, hr, hf, hf', hs]; (try rw [Real.cos_sq']); ring1))

private lemma riemann_gRW_1 (k : ℝ) (a : ℝ → ℝ) (x : Point 4)
    (ha2 : ContDiffAt ℝ 2 a (x 3)) (ha : a (x 3) ≠ 0) (hch : rwChart k x) (σ μ ν : Fin 4) :
    riemann (gRW k a) x 1 σ μ ν = rwRiem k a x 1 σ μ ν := by
  have hr := hch.1; have hf := hch.2.1; have hs := hch.2.2
  have hf' : 1 - x 0 ^ 2 * k ≠ 0 := by rwa [mul_comm]
  rw [riemann_gRW_row k a x ha2 ha hch 1 σ μ ν]
  induction σ using fin4_cases <;> induction μ using fin4_cases <;> induction ν using fin4_cases <;>
    (simp only [Fin.sum_univ_four, rwChr, pchrRW, rwRiem, Fin.isValue, Fin.reduceEq,
       and_self, and_false, false_and, or_self, or_false, false_or, true_or, or_true, ite_true, ite_false,
       zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero];
     try (field_simp [ha, hr, hf, hf', hs]; (try rw [Real.cos_sq']); ring1))

private lemma riemann_gRW_2 (k : ℝ) (a : ℝ → ℝ) (x : Point 4)
    (ha2 : ContDiffAt ℝ 2 a (x 3)) (ha : a (x 3) ≠ 0) (hch : rwChart k x) (σ μ ν : Fin 4) :
    riemann (gRW k a) x 2 σ μ ν = rwRiem k a x 2 σ μ ν := by
  have hr := hch.1; have hf := hch.2.1; have hs := hch.2.2
  have hf' : 1 - x 0 ^ 2 * k ≠ 0 := by rwa [mul_comm]
  rw [riemann_gRW_row k a x ha2 ha hch 2 σ μ ν]
  induction σ using fin4_cases <;> induction μ using fin4_cases <;> induction ν using fin4_cases <;>
    (simp only [Fin.sum_univ_four, rwChr, pchrRW, rwRiem, Fin.isValue, Fin.reduceEq,
       and_self, and_false, false_and, or_self, or_false, false_or, true_or, or_true, ite_true, ite_false,
       zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero];
     try (field_simp [ha, hr, hf, hf', hs]; (try rw [Real.cos_sq']); ring1))

private lemma riemann_gRW_3 (k : ℝ) (a : ℝ → ℝ) (x : Point 4)
    (ha2 : ContDiffAt ℝ 2 a (x 3)) (ha : a (x 3) ≠ 0) (hch : rwChart k x) (σ μ ν : Fin 4) :
    riemann (gRW k a) x 3 σ μ ν = rwRiem k a x 3 σ μ ν := by
  have hr := hch.1; have hf := hch.2.1; have hs := hch.2.2
  have hf' : 1 - x 0 ^ 2 * k ≠ 0 := by rwa [mul_comm]
  rw [riemann_gRW_row k a x ha2 ha hch 3 σ μ ν]
  induction σ using fin4_cases <;> induction μ using fin4_cases <;> induction ν using fin4_cases <;>
    (simp only [Fin.sum_univ_four, rwChr, pchrRW, rwRiem, Fin.isValue, Fin.reduceEq,
       and_self, and_false, false_and, or_self, or_false, false_or, true_or, or_true, ite_true, ite_false,
       zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero];
     try (field_simp [ha, hr, hf, hf', hs]; (try rw [Real.cos_sq']); ring1))

lemma riemann_gRW_eq (k : ℝ) (a : ℝ → ℝ) (x : Point 4)
    (ha2 : ContDiffAt ℝ 2 a (x 3)) (ha : a (x 3) ≠ 0) (hch : rwChart k x) (ρ σ μ ν : Fin 4) :
    riemann (gRW k a) x ρ σ μ ν = rwRiem k a x ρ σ μ ν := by
  induction ρ using fin4_cases
  · exact riemann_gRW_0 k a x ha2 ha hch σ μ ν
  · exact riemann_gRW_1 k a x ha2 ha hch σ μ ν
  · exact riemann_gRW_2 k a x ha2 ha hch σ μ ν
  · exact riemann_gRW_3 k a x ha2 ha hch σ μ ν

/-- The Kretschmann scalar of a metric that is diagonal at `x`, with diagonal inverse. -/
private lemma kretschmann_of_diagonal (g : MetricField 4) (x : Point 4) (d i : Fin 4 → ℝ)
    (hg : g x = Matrix.diagonal d) (hi : invMetric g x = Matrix.diagonal i) :
    kretschmann g x = ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ e : Fin 4,
      d a * i b * i c * i e * riemann g x a b c e ^ 2 := by
  unfold kretschmann
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
    Finset.sum_congr rfl fun e _ => ?_
  rw [hg, hi]
  rw [Finset.sum_eq_single a (fun y _ h => by simp [Matrix.diagonal_apply_ne _ h.symm]) (by simp),
    Finset.sum_eq_single b (fun y _ h => by simp [Matrix.diagonal_apply_ne _ h.symm]) (by simp),
    Finset.sum_eq_single c (fun y _ h => by simp [Matrix.diagonal_apply_ne _ h.symm]) (by simp),
    Finset.sum_eq_single e (fun y _ h => by simp [Matrix.diagonal_apply_ne _ h.symm]) (by simp)]
  simp only [Matrix.diagonal_apply_eq]; ring

/-- `R_{abcd} R^{abcd} = 12 ((a''/a)² + ((a'² + k)/a²)²)` for the Robertson–Walker metric, any `k`. -/
theorem kretschmann_gRW (k : ℝ) (a : ℝ → ℝ) (x : Point 4)
    (ha2 : ContDiffAt ℝ 2 a (x 3)) (ha : a (x 3) ≠ 0) (hch : rwChart k x) :
    kretschmann (gRW k a) x =
      12 * ((deriv (deriv a) (x 3) / a (x 3)) ^ 2 + ((deriv a (x 3) ^ 2 + k) / a (x 3) ^ 2) ^ 2) := by
  have hr := hch.1; have hf := hch.2.1; have hs := hch.2.2
  have hf' : 1 - x 0 ^ 2 * k ≠ 0 := by rwa [mul_comm]
  rw [kretschmann_of_diagonal (gRW k a) x _ _ rfl (invMetric_gRW_eq ha hch)]
  simp only [riemann_gRW_eq k a x ha2 ha hch, Fin.sum_univ_four, rwRiem, Fin.isValue, Fin.reduceEq,
    and_self, and_false, false_and, ite_true, ite_false, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, add_zero, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  field_simp
  ring

end EinsteinFormal.FLRWSingularity
