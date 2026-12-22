import EinsteinFormal.Schwarzschild1916.Statements62
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Proofs for Schwarzschild (1916) interior incompressible-fluid solution, leg 62

Proves all three statements of `EinsteinFormal.Schwarzschild1916.Statements62`:
* `eqSchwarzschildInterior`
* `eqSchwarzschildJunction`
* `eqBuchdahlBound`
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Einstein1916.Schwarzschild

open Matrix Finset Set Filter Topology
open EinsteinFormal.Core

/-! ## 1. Elementary helpers for `schwIntS`, `schwIntB`, and coordinate derivatives -/

private lemma one_sub_sq_div_pos {Rc r : ℝ} (hRc : 0 < Rc) (hr0 : 0 ≤ r) (hr : r < Rc) :
    0 < 1 - r ^ 2 / Rc ^ 2 := by
  have hsq : r ^ 2 < Rc ^ 2 := sq_lt_sq' (by linarith) hr
  have hdiv : r ^ 2 / Rc ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hRc)).mpr hsq
  linarith

private lemma schwIntS_pos {Rc r : ℝ} (hRc : 0 < Rc) (hr0 : 0 ≤ r) (hr : r < Rc) :
    0 < schwIntS Rc r :=
  Real.sqrt_pos.mpr (one_sub_sq_div_pos hRc hr0 hr)

private lemma schwIntS_sq {Rc r : ℝ} (hRc : 0 < Rc) (hr0 : 0 ≤ r) (hr : r < Rc) :
    schwIntS Rc r ^ 2 = 1 - r ^ 2 / Rc ^ 2 :=
  Real.sq_sqrt (one_sub_sq_div_pos hRc hr0 hr).le

private lemma hasDerivAt_schwIntS {Rc r : ℝ} (hRc : 0 < Rc) (hr0 : 0 ≤ r) (hr : r < Rc) :
    HasDerivAt (schwIntS Rc) (-r / (Rc ^ 2 * schwIntS Rc r)) r := by
  have hpos := one_sub_sq_div_pos hRc hr0 hr
  have hs := (schwIntS_pos hRc hr0 hr).ne'
  have hinner : HasDerivAt (fun t : ℝ => 1 - t ^ 2 / Rc ^ 2) (-(2 * r / Rc ^ 2)) r := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / Rc ^ 2) (2 * r / Rc ^ 2) r := by
      convert ((hasDerivAt_id' r).pow 2).div_const (Rc ^ 2) using 1; ring
    convert (hasDerivAt_const r (1 : ℝ)).sub h1 using 1; ring
  have hpow : HasDerivAt (fun u : ℝ => u ^ ((1 : ℝ) / 2))
      ((1 / 2 : ℝ) * (1 - r ^ 2 / Rc ^ 2) ^ ((1 : ℝ) / 2 - 1)) (1 - r ^ 2 / Rc ^ 2) :=
    Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
  have hcomp : HasDerivAt (fun t : ℝ => (1 - t ^ 2 / Rc ^ 2) ^ ((1 : ℝ) / 2))
      ((1 / 2 : ℝ) * (1 - r ^ 2 / Rc ^ 2) ^ ((1 : ℝ) / 2 - 1) * (-(2 * r / Rc ^ 2))) r := by
    simpa only [Function.comp_def] using hpow.comp r hinner
  have hneg : (1 - r ^ 2 / Rc ^ 2) ^ ((1 : ℝ) / 2 - 1) = (schwIntS Rc r)⁻¹ := by
    set u := 1 - r ^ 2 / Rc ^ 2
    have hu : 0 < u := hpos
    have hsu : 0 < Real.sqrt u := Real.sqrt_pos.mpr hu
    rw [Real.rpow_sub hu, Real.rpow_one, ← Real.sqrt_eq_rpow]
    change Real.sqrt u / u = (Real.sqrt u)⁻¹
    rw [div_eq_iff hu.ne', eq_inv_mul_iff_mul_eq₀ hsu.ne', Real.mul_self_sqrt hu.le]
  have hfn : schwIntS Rc = fun t : ℝ => (1 - t ^ 2 / Rc ^ 2) ^ ((1 : ℝ) / 2) := by
    funext t; unfold schwIntS; exact Real.sqrt_eq_rpow _
  have hcomp' : HasDerivAt (schwIntS Rc)
      ((1 / 2 : ℝ) * (1 - r ^ 2 / Rc ^ 2) ^ ((1 : ℝ) / 2 - 1) * (-(2 * r / Rc ^ 2))) r := by
    rwa [hfn]
  convert hcomp' using 1
  rw [hneg]
  field_simp

private lemma hasDerivAt_schwIntB {Rc Ra r : ℝ} (hRc : 0 < Rc) (hr0 : 0 ≤ r) (hr : r < Rc) :
    HasDerivAt (schwIntB Rc Ra) (r / (2 * Rc ^ 2 * schwIntS Rc r)) r := by
  have hS := hasDerivAt_schwIntS hRc hr0 hr
  have hB : HasDerivAt (fun t : ℝ => (3 / 2 : ℝ) * schwIntS Rc Ra - (1 / 2 : ℝ) * schwIntS Rc t)
      (0 - (1 / 2 : ℝ) * (-r / (Rc ^ 2 * schwIntS Rc r))) r :=
    (hasDerivAt_const r ((3 / 2 : ℝ) * schwIntS Rc Ra)).sub (hS.const_mul (1 / 2 : ℝ))
  have hfn : schwIntB Rc Ra = fun t : ℝ => (3 / 2 : ℝ) * schwIntS Rc Ra - (1 / 2 : ℝ) * schwIntS Rc t := rfl
  rw [hfn]
  convert hB using 1
  ring

private lemma pderiv_coord2 (f : ℝ → ℝ) (i c : Fin 4) (x : Point 4) (hf : DifferentiableAt ℝ f (x i)) :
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

private lemma pderiv_mul_at2 {f g : Point 4 → ℝ} {c : Fin 4} {x : Point 4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv (fun z => f z * g z) c x = pderiv f c x * g x + f x * pderiv g c x := by
  have h := (hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv
  simp only [pderiv, h, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

private lemma diff_coord2 (f : ℝ → ℝ) (i : Fin 4) (x : Point 4) (hf : DifferentiableAt ℝ f (x i)) :
    DifferentiableAt ℝ (fun z : Point 4 => f (z i)) x :=
  hf.comp x (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).differentiableAt

private lemma pderiv_eq_of_eventuallyEq2 {f g : Point 4 → ℝ} {c : Fin 4} {x : Point 4}
    (h : f =ᶠ[𝓝 x] g) : pderiv f c x = pderiv g c x := by
  unfold pderiv; rw [h.fderiv_eq]

private lemma isOpen_schwIntChart (Rc Ra : ℝ) : IsOpen {x : Point 4 | schwIntChart Rc Ra x} := by
  have h1 : IsOpen {x : Point 4 | 0 < Rc} := isOpen_const
  have h2 : IsOpen {x : Point 4 | 0 < x 0} := isOpen_lt continuous_const (continuous_apply 0)
  have h3 : IsOpen {x : Point 4 | x 0 < Rc} := isOpen_lt (continuous_apply 0) continuous_const
  have h4 : IsOpen {x : Point 4 | 0 < Ra} := isOpen_const
  have h5 : IsOpen {x : Point 4 | Ra < Rc} := isOpen_const
  have hBcont : Continuous (fun x : Point 4 => schwIntB Rc Ra (x 0)) := by
    unfold schwIntB schwIntS
    fun_prop
  have h6 : IsOpen {x : Point 4 | 0 < schwIntB Rc Ra (x 0)} := isOpen_lt continuous_const hBcont
  have h7 : IsOpen {x : Point 4 | Real.sin (x 1) ≠ 0} :=
    isOpen_ne_fun (Real.continuous_sin.comp (continuous_apply 1)) continuous_const
  exact h1.inter (h2.inter (h3.inter (h4.inter (h5.inter (h6.inter h7)))))

/-! ## 2. Inverse metric and partial derivatives of `gSchwInt` -/

private lemma invMetric_gSchwInt (Rc Ra : ℝ) (x : Point 4) (hch : schwIntChart Rc Ra x) :
    invMetric (gSchwInt Rc Ra) x = gSchwIntInv Rc Ra x := by
  rcases hch with ⟨hRc, hr, hr_lt, _, _, hB, hs⟩
  have _hf := (one_sub_sq_div_pos hRc hr.le hr_lt).ne'
  have _hRsub : Rc ^ 2 - x 0 ^ 2 ≠ 0 := by nlinarith
  have _hRsub' : -x 0 ^ 2 + Rc ^ 2 ≠ 0 := by nlinarith
  unfold invMetric
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gSchwInt, gSchwIntInv, Matrix.mul_apply, Fin.sum_univ_four]
  all_goals try field_simp
  all_goals try ring

private lemma pderiv_gSchwInt_00 (Rc Ra : ℝ) (c : Fin 4) (x : Point 4)
    (hRc : 0 < Rc) (hr0 : 0 ≤ x 0) (hr : x 0 < Rc) :
    pderiv (fun z => gSchwInt Rc Ra z 0 0) c x =
      if c = 0 then -(2 * x 0 / (Rc ^ 2 * (1 - x 0 ^ 2 / Rc ^ 2) ^ 2)) else 0 := by
  have hf := (one_sub_sq_div_pos hRc hr0 hr).ne'
  have hfn : (fun z => gSchwInt Rc Ra z 0 0) = fun z => (fun t : ℝ => -((1 - t ^ 2 / Rc ^ 2)⁻¹)) (z 0) := by
    funext z; simp [gSchwInt]
  have hinner : HasDerivAt (fun t : ℝ => 1 - t ^ 2 / Rc ^ 2) (-(2 * x 0 / Rc ^ 2)) (x 0) := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / Rc ^ 2) (2 * x 0 / Rc ^ 2) (x 0) := by
      convert ((hasDerivAt_id' (x 0)).pow 2).div_const (Rc ^ 2) using 1; ring
    convert (hasDerivAt_const (x 0) (1 : ℝ)).sub h1 using 1; ring
  have hd : HasDerivAt (fun t : ℝ => -((1 - t ^ 2 / Rc ^ 2)⁻¹))
      (-(2 * x 0 / (Rc ^ 2 * (1 - x 0 ^ 2 / Rc ^ 2) ^ 2))) (x 0) := by
    convert (hinner.inv hf).neg using 1
    field_simp [hRc.ne', hf]
  rw [hfn, pderiv_coord2 _ 0 c x hd.differentiableAt, hd.deriv]

private lemma pderiv_gSchwInt_11 (Rc Ra : ℝ) (c : Fin 4) (x : Point 4) :
    pderiv (fun z => gSchwInt Rc Ra z 1 1) c x = if c = 0 then -(2 * x 0) else 0 := by
  have hfn : (fun z => gSchwInt Rc Ra z 1 1) = fun z => (fun t : ℝ => -(t ^ 2)) (z 0) := by
    funext z; simp [gSchwInt]
  have hd : HasDerivAt (fun t : ℝ => -(t ^ 2)) (-(2 * x 0)) (x 0) := by
    convert ((hasDerivAt_id' (x 0)).pow 2).neg using 1; ring
  rw [hfn, pderiv_coord2 _ 0 c x hd.differentiableAt, hd.deriv]

private lemma pderiv_gSchwInt_22 (Rc Ra : ℝ) (c : Fin 4) (x : Point 4) :
    pderiv (fun z => gSchwInt Rc Ra z 2 2) c x =
      if c = 0 then -(2 * x 0 * Real.sin (x 1) ^ 2)
      else if c = 1 then -(2 * x 0 ^ 2 * Real.sin (x 1) * Real.cos (x 1))
      else 0 := by
  have hfn : (fun z => gSchwInt Rc Ra z 2 2) =
      fun z => -((fun w : Point 4 => w 0 ^ 2) z * (fun w : Point 4 => Real.sin (w 1) ^ 2) z) := by
    funext z; simp [gSchwInt]
  have hd0 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x 0) (x 0) := by
    convert (hasDerivAt_id' (x 0)).pow 2 using 1; ring
  have hd1 : HasDerivAt (fun t : ℝ => Real.sin t ^ 2) (2 * Real.sin (x 1) * Real.cos (x 1)) (x 1) := by
    convert (Real.hasDerivAt_sin (x 1)).pow 2 using 1; ring
  rw [hfn, pderiv_neg,
    pderiv_mul_at2 (diff_coord2 _ 0 x hd0.differentiableAt) (diff_coord2 _ 1 x hd1.differentiableAt),
    pderiv_coord2 _ 0 c x hd0.differentiableAt, pderiv_coord2 _ 1 c x hd1.differentiableAt,
    hd0.deriv, hd1.deriv]
  fin_cases c <;> (simp; try ring)

private lemma pderiv_gSchwInt_33 (Rc Ra : ℝ) (c : Fin 4) (x : Point 4)
    (hRc : 0 < Rc) (hr0 : 0 ≤ x 0) (hr : x 0 < Rc) :
    pderiv (fun z => gSchwInt Rc Ra z 3 3) c x =
      if c = 0 then schwIntB Rc Ra (x 0) * x 0 / (Rc ^ 2 * schwIntS Rc (x 0)) else 0 := by
  have hSpos := (schwIntS_pos hRc hr0 hr).ne'
  have hfn : (fun z => gSchwInt Rc Ra z 3 3) = fun z => (fun t : ℝ => schwIntB Rc Ra t ^ 2) (z 0) := by
    funext z; simp [gSchwInt]
  have hd : HasDerivAt (fun t : ℝ => schwIntB Rc Ra t ^ 2)
      (schwIntB Rc Ra (x 0) * x 0 / (Rc ^ 2 * schwIntS Rc (x 0))) (x 0) := by
    convert (hasDerivAt_schwIntB (Ra := Ra) hRc hr0 hr).pow 2 using 1
    field_simp [hRc.ne', hSpos]; ring
  rw [hfn, pderiv_coord2 _ 0 c x hd.differentiableAt, hd.deriv]

private lemma pderiv_gSchwInt_offdiag (Rc Ra : ℝ) {μ ν : Fin 4} (h : μ ≠ ν) (c : Fin 4) (x : Point 4) :
    pderiv (fun z => gSchwInt Rc Ra z μ ν) c x = 0 := by
  have hfn : (fun z => gSchwInt Rc Ra z μ ν) = fun _ => (0 : ℝ) := by
    funext z; simp [gSchwInt, Matrix.diagonal_apply_ne _ h]
  rw [hfn, pderiv_const]

private lemma pderiv_gSchwInt (Rc Ra : ℝ) (a b c : Fin 4) (x : Point 4)
    (hRc : 0 < Rc) (hr0 : 0 ≤ x 0) (hr : x 0 < Rc) :
    pderiv (fun z => gSchwInt Rc Ra z a b) c x =
      if a = 0 ∧ b = 0 ∧ c = 0 then -(2 * x 0 / (Rc ^ 2 * (1 - x 0 ^ 2 / Rc ^ 2) ^ 2))
      else if a = 1 ∧ b = 1 ∧ c = 0 then -(2 * x 0)
      else if a = 2 ∧ b = 2 ∧ c = 0 then -(2 * x 0 * Real.sin (x 1) ^ 2)
      else if a = 2 ∧ b = 2 ∧ c = 1 then -(2 * x 0 ^ 2 * Real.sin (x 1) * Real.cos (x 1))
      else if a = 3 ∧ b = 3 ∧ c = 0 then schwIntB Rc Ra (x 0) * x 0 / (Rc ^ 2 * schwIntS Rc (x 0))
      else 0 := by
  by_cases hab : a = b
  · subst hab
    obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> decide
    · rw [pderiv_gSchwInt_00 Rc Ra c x hRc hr0 hr]; fin_cases c <;> simp
    · rw [pderiv_gSchwInt_11 Rc Ra c x]; fin_cases c <;> simp
    · rw [pderiv_gSchwInt_22 Rc Ra c x]; fin_cases c <;> simp
    · rw [pderiv_gSchwInt_33 Rc Ra c x hRc hr0 hr]; fin_cases c <;> simp
  · rw [pderiv_gSchwInt_offdiag Rc Ra hab c x]
    obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> decide
    all_goals obtain rfl | rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by fin_cases b <;> decide
    all_goals first | exact absurd rfl hab | (fin_cases c <;> simp)

/-! ## 3. Closed-form Christoffel symbols and Ricci/Einstein tensors -/

private noncomputable def intChr (Rc Ra : ℝ) (μ ν σ : Fin 4) (x : Point 4) : ℝ :=
  if μ = 0 ∧ ν = 0 ∧ σ = 0 then x 0 / (Rc ^ 2 * (1 - x 0 ^ 2 / Rc ^ 2))
  else if μ = 1 ∧ ν = 1 ∧ σ = 0 then -(x 0 * (1 - x 0 ^ 2 / Rc ^ 2))
  else if μ = 2 ∧ ν = 2 ∧ σ = 0 then -(x 0 * (1 - x 0 ^ 2 / Rc ^ 2) * Real.sin (x 1) ^ 2)
  else if μ = 3 ∧ ν = 3 ∧ σ = 0 then schwIntB Rc Ra (x 0) * x 0 * schwIntS Rc (x 0) / (2 * Rc ^ 2)
  else if (μ = 0 ∧ ν = 1 ∧ σ = 1) ∨ (μ = 1 ∧ ν = 0 ∧ σ = 1) then 1 / x 0
  else if μ = 2 ∧ ν = 2 ∧ σ = 1 then -Real.sin (x 1) * Real.cos (x 1)
  else if (μ = 0 ∧ ν = 2 ∧ σ = 2) ∨ (μ = 2 ∧ ν = 0 ∧ σ = 2) then 1 / x 0
  else if (μ = 1 ∧ ν = 2 ∧ σ = 2) ∨ (μ = 2 ∧ ν = 1 ∧ σ = 2) then Real.cos (x 1) / Real.sin (x 1)
  else if (μ = 0 ∧ ν = 3 ∧ σ = 3) ∨ (μ = 3 ∧ ν = 0 ∧ σ = 3) then
    x 0 / (2 * Rc ^ 2 * schwIntS Rc (x 0) * schwIntB Rc Ra (x 0))
  else 0

private lemma christoffel2_gSchwInt_diag (Rc Ra : ℝ) (x : Point 4) (hch : schwIntChart Rc Ra x)
    (μ ν σ : Fin 4) :
    christoffel2 (gSchwInt Rc Ra) μ ν σ x = gSchwIntInv Rc Ra x σ σ * christoffel1 (gSchwInt Rc Ra) μ ν σ x := by
  have hinv := invMetric_gSchwInt Rc Ra x hch
  unfold christoffel2
  rw [hinv, Finset.sum_eq_single σ]
  · intro a _ hne; simp [gSchwIntInv, Matrix.diagonal_apply_ne _ hne.symm]
  · intro h; exact absurd (Finset.mem_univ σ) h

private lemma christoffel2_gSchwInt_eq (Rc Ra : ℝ) (x : Point 4) (hch : schwIntChart Rc Ra x)
    (μ ν σ : Fin 4) :
    christoffel2 (gSchwInt Rc Ra) μ ν σ x = intChr Rc Ra μ ν σ x := by
  rw [christoffel2_gSchwInt_diag Rc Ra x hch μ ν σ]
  rcases hch with ⟨hRc, hr, hr_lt, _, _, hB, hs⟩
  have _hf := (one_sub_sq_div_pos hRc hr.le hr_lt).ne'
  have _hRsub : Rc ^ 2 - x 0 ^ 2 ≠ 0 := by nlinarith
  have _hRsub' : -x 0 ^ 2 + Rc ^ 2 ≠ 0 := by nlinarith
  have _hS := (schwIntS_pos hRc hr.le hr_lt).ne'
  have hSsq := schwIntS_sq hRc hr.le hr_lt
  have hSsq' : schwIntS Rc (x 0) ^ 2 * Rc ^ 2 = Rc ^ 2 - x 0 ^ 2 := by
    rw [hSsq]; field_simp
  unfold christoffel1
  rw [pderiv_gSchwInt Rc Ra μ σ ν x hRc hr.le hr_lt,
    pderiv_gSchwInt Rc Ra ν σ μ x hRc hr.le hr_lt,
    pderiv_gSchwInt Rc Ra μ ν σ x hRc hr.le hr_lt]
  obtain rfl | rfl | rfl | rfl : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3 := by fin_cases σ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
  all_goals
    simp only [intChr, gSchwIntInv, Matrix.diagonal_apply_eq,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.reduceEq, and_self, and_false, false_and,
      and_true, true_and, or_false, false_or, true_or, or_true, ite_true, ite_false,
      zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
  all_goals try field_simp
  all_goals try simp only [hSsq]
  all_goals try field_simp
  all_goals try ring

private lemma pderiv_christoffel2_gSchwInt_eq (Rc Ra : ℝ) (x : Point 4) (hch : schwIntChart Rc Ra x)
    (μ ν σ c : Fin 4) :
    pderiv (christoffel2 (gSchwInt Rc Ra) μ ν σ) c x = pderiv (intChr Rc Ra μ ν σ) c x := by
  refine pderiv_eq_of_eventuallyEq2 ?_
  filter_upwards [(isOpen_schwIntChart Rc Ra).mem_nhds hch] with z hz
  exact christoffel2_gSchwInt_eq Rc Ra z hz μ ν σ

/-! ## 4. Derivatives of the 9 nonzero interior Christoffel functions -/

private lemma pderiv_intChr_000 (Rc Ra : ℝ) (c : Fin 4) (x : Point 4)
    (hRc : 0 < Rc) (hr0 : 0 ≤ x 0) (hr : x 0 < Rc) :
    pderiv (intChr Rc Ra 0 0 0) c x =
      if c = 0 then (1 + x 0 ^ 2 / Rc ^ 2) / (Rc ^ 2 * (1 - x 0 ^ 2 / Rc ^ 2) ^ 2) else 0 := by
  have hf := (one_sub_sq_div_pos hRc hr0 hr).ne'
  have hfn : intChr Rc Ra 0 0 0 = fun z => (fun t : ℝ => t / (Rc ^ 2 * (1 - t ^ 2 / Rc ^ 2))) (z 0) := rfl
  have hden : HasDerivAt (fun t : ℝ => Rc ^ 2 * (1 - t ^ 2 / Rc ^ 2)) (-(2 * x 0)) (x 0) := by
    have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2 / Rc ^ 2) (-(2 * x 0 / Rc ^ 2)) (x 0) := by
      have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / Rc ^ 2) (2 * x 0 / Rc ^ 2) (x 0) := by
        convert ((hasDerivAt_id' (x 0)).pow 2).div_const (Rc ^ 2) using 1; ring
      convert (hasDerivAt_const (x 0) (1 : ℝ)).sub h2 using 1; ring
    convert h1.const_mul (Rc ^ 2) using 1
    field_simp [hRc.ne']
  have hd : HasDerivAt (fun t : ℝ => t / (Rc ^ 2 * (1 - t ^ 2 / Rc ^ 2)))
      ((1 + x 0 ^ 2 / Rc ^ 2) / (Rc ^ 2 * (1 - x 0 ^ 2 / Rc ^ 2) ^ 2)) (x 0) := by
    convert (hasDerivAt_id' (x 0)).div hden (mul_ne_zero (pow_ne_zero 2 hRc.ne') hf) using 1
    field_simp [hRc.ne', hf]; ring
  rw [hfn, pderiv_coord2 _ 0 c x hd.differentiableAt, hd.deriv]

private lemma pderiv_intChr_110 (Rc Ra : ℝ) (c : Fin 4) (x : Point 4) (hRc : 0 < Rc) :
    pderiv (intChr Rc Ra 1 1 0) c x =
      if c = 0 then -(1 - 3 * x 0 ^ 2 / Rc ^ 2) else 0 := by
  have hfn : intChr Rc Ra 1 1 0 = fun z => (fun t : ℝ => -(t * (1 - t ^ 2 / Rc ^ 2))) (z 0) := rfl
  have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2 / Rc ^ 2) (-(2 * x 0 / Rc ^ 2)) (x 0) := by
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / Rc ^ 2) (2 * x 0 / Rc ^ 2) (x 0) := by
      convert ((hasDerivAt_id' (x 0)).pow 2).div_const (Rc ^ 2) using 1; ring
    convert (hasDerivAt_const (x 0) (1 : ℝ)).sub h2 using 1; ring
  have hd : HasDerivAt (fun t : ℝ => -(t * (1 - t ^ 2 / Rc ^ 2))) (-(1 - 3 * x 0 ^ 2 / Rc ^ 2)) (x 0) := by
    convert ((hasDerivAt_id' (x 0)).mul h1).neg using 1
    field_simp
    try ring
  rw [hfn, pderiv_coord2 _ 0 c x hd.differentiableAt, hd.deriv]

private lemma pderiv_intChr_220 (Rc Ra : ℝ) (c : Fin 4) (x : Point 4) (hRc : 0 < Rc) :
    pderiv (intChr Rc Ra 2 2 0) c x =
      if c = 0 then -(1 - 3 * x 0 ^ 2 / Rc ^ 2) * Real.sin (x 1) ^ 2
      else if c = 1 then -(x 0 * (1 - x 0 ^ 2 / Rc ^ 2) * (2 * Real.sin (x 1) * Real.cos (x 1)))
      else 0 := by
  have hfn : intChr Rc Ra 2 2 0 =
      fun z => (fun w : Point 4 => -(w 0 * (1 - w 0 ^ 2 / Rc ^ 2))) z *
        (fun w : Point 4 => Real.sin (w 1) ^ 2) z := by
    funext z; simp [intChr]
  have h1 : HasDerivAt (fun t : ℝ => 1 - t ^ 2 / Rc ^ 2) (-(2 * x 0 / Rc ^ 2)) (x 0) := by
    have h2 : HasDerivAt (fun t : ℝ => t ^ 2 / Rc ^ 2) (2 * x 0 / Rc ^ 2) (x 0) := by
      convert ((hasDerivAt_id' (x 0)).pow 2).div_const (Rc ^ 2) using 1; ring
    convert (hasDerivAt_const (x 0) (1 : ℝ)).sub h2 using 1; ring
  have hd0 : HasDerivAt (fun t : ℝ => -(t * (1 - t ^ 2 / Rc ^ 2))) (-(1 - 3 * x 0 ^ 2 / Rc ^ 2)) (x 0) := by
    convert ((hasDerivAt_id' (x 0)).mul h1).neg using 1
    field_simp
    ring
  have hd1 : HasDerivAt (fun t : ℝ => Real.sin t ^ 2) (2 * Real.sin (x 1) * Real.cos (x 1)) (x 1) := by
    convert (Real.hasDerivAt_sin (x 1)).pow 2 using 1; ring
  rw [hfn, pderiv_mul_at2 (diff_coord2 _ 0 x hd0.differentiableAt) (diff_coord2 _ 1 x hd1.differentiableAt),
    pderiv_coord2 _ 0 c x hd0.differentiableAt, pderiv_coord2 _ 1 c x hd1.differentiableAt,
    hd0.deriv, hd1.deriv]
  fin_cases c <;> (simp; try ring)

private lemma pderiv_intChr_330 (Rc Ra : ℝ) (c : Fin 4) (x : Point 4)
    (hRc : 0 < Rc) (hr0 : 0 ≤ x 0) (hr : x 0 < Rc) :
    pderiv (intChr Rc Ra 3 3 0) c x =
      if c = 0 then (x 0 ^ 2 / (2 * Rc ^ 2) + schwIntB Rc Ra (x 0) * schwIntS Rc (x 0)
        - schwIntB Rc Ra (x 0) * x 0 ^ 2 / (Rc ^ 2 * schwIntS Rc (x 0))) / (2 * Rc ^ 2)
      else 0 := by
  have hS := (schwIntS_pos hRc hr0 hr).ne'
  have hfn : intChr Rc Ra 3 3 0 =
      fun z => (fun t : ℝ => schwIntB Rc Ra t * t * schwIntS Rc t / (2 * Rc ^ 2)) (z 0) := by
    funext z; simp [intChr]
  have hdS := hasDerivAt_schwIntS hRc hr0 hr
  have hdB := hasDerivAt_schwIntB (Ra := Ra) hRc hr0 hr
  have hd : HasDerivAt (fun t : ℝ => schwIntB Rc Ra t * t * schwIntS Rc t / (2 * Rc ^ 2))
      ((x 0 ^ 2 / (2 * Rc ^ 2) + schwIntB Rc Ra (x 0) * schwIntS Rc (x 0)
        - schwIntB Rc Ra (x 0) * x 0 ^ 2 / (Rc ^ 2 * schwIntS Rc (x 0))) / (2 * Rc ^ 2)) (x 0) := by
    have hmul := ((hdB.fun_mul (hasDerivAt_id' (x 0))).fun_mul hdS).div_const (2 * Rc ^ 2)
    convert hmul using 1
    field_simp; ring
  rw [hfn, pderiv_coord2 _ 0 c x hd.differentiableAt, hd.deriv]

private lemma pderiv_intChr_033 (Rc Ra : ℝ) (c : Fin 4) (x : Point 4)
    (hRc : 0 < Rc) (hr0 : 0 ≤ x 0) (hr : x 0 < Rc) (hB : 0 < schwIntB Rc Ra (x 0)) :
    pderiv (fun z : Point 4 => z 0 / (2 * Rc ^ 2 * schwIntS Rc (z 0) * schwIntB Rc Ra (z 0))) c x =
      if c = 0 then (schwIntB Rc Ra (x 0) - x 0 ^ 2 * schwIntS Rc (x 0) / (2 * Rc ^ 2)) /
        (2 * Rc ^ 2 * schwIntS Rc (x 0) ^ 3 * schwIntB Rc Ra (x 0) ^ 2)
      else 0 := by
  have hS := (schwIntS_pos hRc hr0 hr).ne'
  have hSsq := schwIntS_sq hRc hr0 hr
  have hdS := hasDerivAt_schwIntS hRc hr0 hr
  have hdB := hasDerivAt_schwIntB (Ra := Ra) hRc hr0 hr
  have hden_ne : 2 * Rc ^ 2 * schwIntS Rc (x 0) * schwIntB Rc Ra (x 0) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hRc.ne')) hS) hB.ne'
  have hden : HasDerivAt (fun t : ℝ => 2 * Rc ^ 2 * schwIntS Rc t * schwIntB Rc Ra t)
      (2 * Rc ^ 2 * ((-x 0 / (Rc ^ 2 * schwIntS Rc (x 0))) * schwIntB Rc Ra (x 0) +
        schwIntS Rc (x 0) * (x 0 / (2 * Rc ^ 2 * schwIntS Rc (x 0))))) (x 0) := by
    have h1 := (hdS.const_mul (2 * Rc ^ 2)).mul hdB
    convert h1 using 1; ring
  have hd : HasDerivAt (fun t : ℝ => t / (2 * Rc ^ 2 * schwIntS Rc t * schwIntB Rc Ra t))
      ((schwIntB Rc Ra (x 0) - x 0 ^ 2 * schwIntS Rc (x 0) / (2 * Rc ^ 2)) /
        (2 * Rc ^ 2 * schwIntS Rc (x 0) ^ 3 * schwIntB Rc Ra (x 0) ^ 2)) (x 0) := by
    convert (hasDerivAt_id' (x 0)).div hden hden_ne using 1
    have hSsq' : schwIntS Rc (x 0) ^ 2 * Rc ^ 2 = Rc ^ 2 - x 0 ^ 2 := by
      rw [hSsq]; field_simp
    field_simp
    nlinarith [hSsq']
  rw [pderiv_coord2 (fun t => t / (2 * Rc ^ 2 * schwIntS Rc t * schwIntB Rc Ra t)) 0 c x hd.differentiableAt, hd.deriv]

private lemma pderiv_intChr_invR (c : Fin 4) (x : Point 4) (hr : x 0 ≠ 0) :
    pderiv (fun z : Point 4 => 1 / z 0) c x = if c = 0 then -(1 / x 0 ^ 2) else 0 := by
  have hd : HasDerivAt (fun t : ℝ => 1 / t) (-(1 / x 0 ^ 2)) (x 0) := by
    convert (hasDerivAt_const (x 0) (1 : ℝ)).div (hasDerivAt_id' (x 0)) hr using 1; ring
  rw [pderiv_coord2 (fun t => 1 / t) 0 c x hd.differentiableAt, hd.deriv]

private lemma pderiv_intChr_221 (c : Fin 4) (x : Point 4) :
    pderiv (fun z : Point 4 => -Real.sin (z 1) * Real.cos (z 1)) c x =
      if c = 1 then Real.sin (x 1) ^ 2 - Real.cos (x 1) ^ 2 else 0 := by
  have hd : HasDerivAt (fun t : ℝ => -Real.sin t * Real.cos t)
      (Real.sin (x 1) ^ 2 - Real.cos (x 1) ^ 2) (x 1) := by
    convert (Real.hasDerivAt_sin (x 1)).neg.mul (Real.hasDerivAt_cos (x 1)) using 1
    simp only [Pi.neg_apply]; ring
  rw [pderiv_coord2 (fun t => -Real.sin t * Real.cos t) 1 c x hd.differentiableAt, hd.deriv]

private lemma pderiv_intChr_cot (c : Fin 4) (x : Point 4) (hs : Real.sin (x 1) ≠ 0) :
    pderiv (fun z : Point 4 => Real.cos (z 1) / Real.sin (z 1)) c x =
      if c = 1 then -(1 / Real.sin (x 1) ^ 2) else 0 := by
  have hd : HasDerivAt (fun t : ℝ => Real.cos t / Real.sin t) (-(1 / Real.sin (x 1) ^ 2)) (x 1) := by
    have hq := (Real.hasDerivAt_cos (x 1)).div (Real.hasDerivAt_sin (x 1)) hs
    convert hq using 1
    field_simp [hs]
    nlinarith [Real.sin_sq_add_cos_sq (x 1)]
  rw [pderiv_coord2 (fun t => Real.cos t / Real.sin t) 1 c x hd.differentiableAt, hd.deriv]

private noncomputable def intChrDeriv (Rc Ra : ℝ) (x : Point 4) (μ ν σ c : Fin 4) : ℝ :=
  if μ = 0 ∧ ν = 0 ∧ σ = 0 ∧ c = 0 then (1 + x 0 ^ 2 / Rc ^ 2) / (Rc ^ 2 * (1 - x 0 ^ 2 / Rc ^ 2) ^ 2)
  else if μ = 1 ∧ ν = 1 ∧ σ = 0 ∧ c = 0 then -(1 - 3 * x 0 ^ 2 / Rc ^ 2)
  else if μ = 2 ∧ ν = 2 ∧ σ = 0 ∧ c = 0 then -(1 - 3 * x 0 ^ 2 / Rc ^ 2) * Real.sin (x 1) ^ 2
  else if μ = 2 ∧ ν = 2 ∧ σ = 0 ∧ c = 1 then -(x 0 * (1 - x 0 ^ 2 / Rc ^ 2) * (2 * Real.sin (x 1) * Real.cos (x 1)))
  else if μ = 3 ∧ ν = 3 ∧ σ = 0 ∧ c = 0 then
    (x 0 ^ 2 / (2 * Rc ^ 2) + schwIntB Rc Ra (x 0) * schwIntS Rc (x 0)
      - schwIntB Rc Ra (x 0) * x 0 ^ 2 / (Rc ^ 2 * schwIntS Rc (x 0))) / (2 * Rc ^ 2)
  else if ((μ = 0 ∧ ν = 1 ∧ σ = 1) ∨ (μ = 1 ∧ ν = 0 ∧ σ = 1) ∨
           (μ = 0 ∧ ν = 2 ∧ σ = 2) ∨ (μ = 2 ∧ ν = 0 ∧ σ = 2)) ∧ c = 0 then -(1 / x 0 ^ 2)
  else if μ = 2 ∧ ν = 2 ∧ σ = 1 ∧ c = 1 then Real.sin (x 1) ^ 2 - Real.cos (x 1) ^ 2
  else if ((μ = 1 ∧ ν = 2 ∧ σ = 2) ∨ (μ = 2 ∧ ν = 1 ∧ σ = 2)) ∧ c = 1 then -(1 / Real.sin (x 1) ^ 2)
  else if ((μ = 0 ∧ ν = 3 ∧ σ = 3) ∨ (μ = 3 ∧ ν = 0 ∧ σ = 3)) ∧ c = 0 then
    (schwIntB Rc Ra (x 0) - x 0 ^ 2 * schwIntS Rc (x 0) / (2 * Rc ^ 2)) /
      (2 * Rc ^ 2 * schwIntS Rc (x 0) ^ 3 * schwIntB Rc Ra (x 0) ^ 2)
  else 0

private lemma pderiv_intChr_eval (Rc Ra : ℝ) (x : Point 4) (hch : schwIntChart Rc Ra x)
    (μ ν σ c : Fin 4) :
    pderiv (intChr Rc Ra μ ν σ) c x = intChrDeriv Rc Ra x μ ν σ c := by
  rcases hch with ⟨hRc, hr, hr_lt, _, _, hB, hs⟩
  obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3 := by fin_cases σ <;> decide
  all_goals
    first
    | (rw [pderiv_intChr_000 Rc Ra c x hRc hr.le hr_lt];
       obtain rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> decide
       all_goals simp [intChrDeriv])
    | (rw [pderiv_intChr_110 Rc Ra c x hRc];
       obtain rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> decide
       all_goals simp [intChrDeriv])
    | (rw [pderiv_intChr_220 Rc Ra c x hRc];
       obtain rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> decide
       all_goals simp [intChrDeriv])
    | (rw [pderiv_intChr_330 Rc Ra c x hRc hr.le hr_lt];
       obtain rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> decide
       all_goals simp [intChrDeriv])
    | (change pderiv (fun z : Point 4 => intChr Rc Ra _ _ _ z) c x = _
       simp only [intChr, Fin.reduceEq, and_self, and_false, false_and, and_true, true_and,
         or_false, false_or, true_or, or_true, ite_true, ite_false]
       first
       | (rw [pderiv_intChr_invR c x hr.ne'];
          obtain rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> decide
          all_goals simp [intChrDeriv])
       | (rw [pderiv_intChr_221 c x];
          obtain rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> decide
          all_goals simp [intChrDeriv])
       | (rw [pderiv_intChr_cot c x hs];
          obtain rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> decide
          all_goals simp [intChrDeriv])
       | (rw [pderiv_intChr_033 Rc Ra c x hRc hr.le hr_lt hB];
          obtain rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> decide
          all_goals simp [intChrDeriv])
       | (rw [pderiv_const];
          obtain rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> decide
          all_goals simp [intChrDeriv]))

private noncomputable def intRicci (Rc Ra : ℝ) (x : Point 4) (μ ν : Fin 4) : ℝ :=
  if μ = 0 ∧ ν = 0 then (schwIntS Rc (x 0) / (2 * schwIntB Rc Ra (x 0)) - 2) / (Rc ^ 2 * (1 - x 0 ^ 2 / Rc ^ 2))
  else if μ = 1 ∧ ν = 1 then x 0 ^ 2 / Rc ^ 2 * (schwIntS Rc (x 0) / (2 * schwIntB Rc Ra (x 0)) - 2)
  else if μ = 2 ∧ ν = 2 then x 0 ^ 2 * Real.sin (x 1) ^ 2 / Rc ^ 2 * (schwIntS Rc (x 0) / (2 * schwIntB Rc Ra (x 0)) - 2)
  else if μ = 3 ∧ ν = 3 then -(3 * schwIntB Rc Ra (x 0) * schwIntS Rc (x 0) / (2 * Rc ^ 2))
  else 0

private lemma ricci_gSchwInt_eq (Rc Ra : ℝ) (x : Point 4) (hch : schwIntChart Rc Ra x) (μ ν : Fin 4) :
    ricci (gSchwInt Rc Ra) x μ ν = intRicci Rc Ra x μ ν := by
  have hch' := hch
  rcases hch with ⟨hRc, hr, hr_lt, _, _, hB, hs⟩
  have _hf := (one_sub_sq_div_pos hRc hr.le hr_lt).ne'
  have _hRsub : Rc ^ 2 - x 0 ^ 2 ≠ 0 := by nlinarith
  have _hRsub' : -x 0 ^ 2 + Rc ^ 2 ≠ 0 := by nlinarith
  have _hS := (schwIntS_pos hRc hr.le hr_lt).ne'
  have hSsq := schwIntS_sq hRc hr.le hr_lt
  have hS3 : schwIntS Rc (x 0) ^ 3 = schwIntS Rc (x 0) * (1 - x 0 ^ 2 / Rc ^ 2) := by
    calc schwIntS Rc (x 0) ^ 3 = schwIntS Rc (x 0) * schwIntS Rc (x 0) ^ 2 := by ring
      _ = schwIntS Rc (x 0) * (1 - x 0 ^ 2 / Rc ^ 2) := by rw [hSsq]
  have hS4 : schwIntS Rc (x 0) ^ 4 = (1 - x 0 ^ 2 / Rc ^ 2) ^ 2 := by
    calc schwIntS Rc (x 0) ^ 4 = (schwIntS Rc (x 0) ^ 2) ^ 2 := by ring
      _ = (1 - x 0 ^ 2 / Rc ^ 2) ^ 2 := by rw [hSsq]
  have hcos : Real.cos (x 1) ^ 2 = 1 - Real.sin (x 1) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 1)]
  unfold ricci riemann
  simp_rw [pderiv_christoffel2_gSchwInt_eq Rc Ra x hch', pderiv_intChr_eval Rc Ra x hch',
    christoffel2_gSchwInt_eq Rc Ra x hch', Fin.sum_univ_four]
  obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
  all_goals
    simp only [intChr, intChrDeriv, intRicci, Fin.reduceEq, and_self, and_false, false_and,
      and_true, true_and, or_false, false_or, true_or, or_true, ite_true, ite_false,
      zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
  all_goals try field_simp
  all_goals try ring_nf
  all_goals repeat rw [hS4]
  all_goals repeat rw [hS3]
  all_goals repeat rw [hSsq]
  all_goals repeat rw [hcos]
  all_goals try field_simp
  all_goals try ring

private lemma ricciScalar_gSchwInt_eq (Rc Ra : ℝ) (x : Point 4) (hch : schwIntChart Rc Ra x) :
    ricciScalar (gSchwInt Rc Ra) x =
      6 / Rc ^ 2 - 3 * schwIntS Rc (x 0) / (Rc ^ 2 * schwIntB Rc Ra (x 0)) := by
  have hinv := invMetric_gSchwInt Rc Ra x hch
  have hric := ricci_gSchwInt_eq Rc Ra x hch
  rcases hch with ⟨hRc, hr, hr_lt, _, _, hB, hs⟩
  have _hf := (one_sub_sq_div_pos hRc hr.le hr_lt).ne'
  have _hRsub : Rc ^ 2 - x 0 ^ 2 ≠ 0 := by nlinarith
  have _hRsub' : -x 0 ^ 2 + Rc ^ 2 ≠ 0 := by nlinarith
  unfold ricciScalar
  rw [hinv]
  simp_rw [hric, Fin.sum_univ_four]
  simp only [gSchwIntInv, intRicci, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons, Fin.reduceEq, and_self, and_false, false_and,
    ite_true, ite_false, not_false_eq_true, zero_mul, mul_zero, add_zero, zero_add]
  field_simp
  ring

theorem eqSchwarzschildInterior : EqSchwarzschildInterior := by
  intro κ ρ₀ Rc Ra x hch hκρ μ ν
  have hric := ricci_gSchwInt_eq Rc Ra x hch μ ν
  have hscal := ricciScalar_gSchwInt_eq Rc Ra x hch
  rcases hch with ⟨hRc, hr, hr_lt, _, _, hB, _⟩
  have _hf := (one_sub_sq_div_pos hRc hr.le hr_lt).ne'
  have _hRsub : Rc ^ 2 - x 0 ^ 2 ≠ 0 := by nlinarith
  have _hRsub' : -x 0 ^ 2 + Rc ^ 2 ≠ 0 := by nlinarith
  have _hden : 3 * schwIntS Rc Ra - schwIntS Rc (x 0) ≠ 0 := by
    have h2B : 3 * schwIntS Rc Ra - schwIntS Rc (x 0) = 2 * schwIntB Rc Ra (x 0) := by
      unfold schwIntB; ring
    rw [h2B]; exact mul_ne_zero two_ne_zero hB.ne'
  have hκ : κ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hκρ
    have hpos : (0 : ℝ) < 3 / Rc ^ 2 := by positivity
    linarith
  have hkp : κ * ρ₀ * Rc ^ 2 = 3 := by
    rw [hκρ]; field_simp
  have hρ₀ : ρ₀ = 3 / (κ * Rc ^ 2) := by
    rw [eq_div_iff (mul_ne_zero hκ (pow_ne_zero 2 hRc.ne'))]
    linarith
  unfold einsteinTensor
  rw [hric, hscal]
  obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
  all_goals
    simp only [intRicci, gSchwInt, TfluidStatic, pSchwInt, Matrix.diagonal_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, Fin.reduceEq, and_self,
      and_false, false_and, ite_true, ite_false, zero_mul, mul_zero,
      add_zero, zero_add, sub_zero, neg_zero]
  all_goals try simp only [schwIntB, hρ₀]
  all_goals try field_simp
  all_goals try ring

/-! ## 5. Matching identities at `r = Ra` -/

theorem eqSchwarzschildJunction : EqSchwarzschildJunction := by
  intro ρ₀ Rc Ra x hRc hRa hRa_lt hx0
  set α := Ra ^ 3 / Rc ^ 2
  have hdiv : α / Ra = Ra ^ 2 / Rc ^ 2 := by
    dsimp only [α]; field_simp [hRc.ne', hRa.ne']
  have hB_Ra : schwIntB Rc Ra Ra = schwIntS Rc Ra := by
    unfold schwIntB; ring
  have hB_sq : schwIntB Rc Ra Ra ^ 2 = 1 - α / Ra := by
    rw [hB_Ra, schwIntS_sq hRc hRa.le hRa_lt, hdiv]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gSchwInt, gSchw, hx0, hdiv, hB_sq]
  · unfold pSchwInt
    simp
  · rw [pderiv_gSchwInt_33 Rc Ra 0 x hRc (by linarith) (by linarith)]
    simp only [ite_true, hx0, hB_Ra]
    have hS := (schwIntS_pos hRc hRa.le hRa_lt).ne'
    dsimp only [α]
    field_simp [hRc.ne', hRa.ne', hS]
  · have hfn : (fun z => gSchw α z 3 3) = fun z => (fun t : ℝ => 1 - α / t) (z 0) := by
      funext z; simp [gSchw]
    have hd : HasDerivAt (fun t : ℝ => 1 - α / t) (α / x 0 ^ 2) (x 0) := by
      have h1 : HasDerivAt (fun t : ℝ => α / t) (-(α / x 0 ^ 2)) (x 0) := by
        convert (hasDerivAt_const (x 0) α).div (hasDerivAt_id' (x 0)) (by linarith) using 1; ring
      convert (hasDerivAt_const (x 0) (1 : ℝ)).sub h1 using 1; ring
    rw [hfn, pderiv_coord2 _ 0 0 x hd.differentiableAt, hd.deriv]
    simp [hx0]

/-! ## 6. Schwarzschild (1916) uniform-density 9/8 limit `Ra > (9/8) α` (generalized by Buchdahl 1959) -/

theorem eqBuchdahlBound : EqBuchdahlBound := by
  refine ⟨?_, ?_, ?_⟩
  · intro Rc Ra hRc hRa hRa_lt
    have hS0 : schwIntS Rc 0 = 1 := by unfold schwIntS; norm_num
    have hSa_nn : 0 ≤ schwIntS Rc Ra := Real.sqrt_nonneg _
    have hSa_sq : schwIntS Rc Ra ^ 2 = 1 - Ra ^ 2 / Rc ^ 2 := schwIntS_sq hRc hRa.le hRa_lt
    unfold schwIntB
    rw [hS0]
    constructor
    · intro hpos
      have hgt : (1 / 3 : ℝ) < schwIntS Rc Ra := by linarith
      have hsq : (1 / 9 : ℝ) < schwIntS Rc Ra ^ 2 := by nlinarith
      rw [hSa_sq] at hsq
      have hu : Ra ^ 2 / Rc ^ 2 < 8 / 9 := by linarith
      have hmul : (9 / 8 : ℝ) * (Ra ^ 2 / Rc ^ 2) < 1 := by linarith
      have := mul_lt_mul_of_pos_right hmul hRa
      have heq : (9 / 8 : ℝ) * (Ra ^ 3 / Rc ^ 2) = (9 / 8 : ℝ) * (Ra ^ 2 / Rc ^ 2) * Ra := by ring
      linarith
    · intro hlt
      have hmul : (9 / 8 : ℝ) * (Ra ^ 2 / Rc ^ 2) < 1 := by
        have h1 : (9 / 8 : ℝ) * (Ra ^ 2 / Rc ^ 2) * Ra < 1 * Ra := by
          have heq : (9 / 8 : ℝ) * (Ra ^ 2 / Rc ^ 2) * Ra = (9 / 8 : ℝ) * (Ra ^ 3 / Rc ^ 2) := by ring
          linarith
        exact lt_of_mul_lt_mul_right h1 hRa.le
      have hsq : (1 / 9 : ℝ) < schwIntS Rc Ra ^ 2 := by rw [hSa_sq]; linarith
      have hgt : (1 / 3 : ℝ) < schwIntS Rc Ra := by nlinarith
      linarith
  · intro ρ₀ Rc Ra hρ₀ hRc hRa hRa_lt hcomp
    have hSa_gt : (1 / 3 : ℝ) < schwIntS Rc Ra := by
      have hmul : (9 / 8 : ℝ) * (Ra ^ 2 / Rc ^ 2) < 1 := by
        have h1 : (9 / 8 : ℝ) * (Ra ^ 2 / Rc ^ 2) * Ra < 1 * Ra := by
          have heq : (9 / 8 : ℝ) * (Ra ^ 2 / Rc ^ 2) * Ra = (9 / 8 : ℝ) * (Ra ^ 3 / Rc ^ 2) := by ring
          linarith
        exact lt_of_mul_lt_mul_right h1 hRa.le
      have hsq : (1 / 9 : ℝ) < schwIntS Rc Ra ^ 2 := by
        rw [schwIntS_sq hRc hRa.le hRa_lt]; linarith
      have hnn : 0 ≤ schwIntS Rc Ra := Real.sqrt_nonneg _
      nlinarith
    have hS_le_one : ∀ r : ℝ, schwIntS Rc r ≤ 1 := fun r => by
      unfold schwIntS
      have h1 : 1 - r ^ 2 / Rc ^ 2 ≤ 1 := by
        have : 0 ≤ r ^ 2 / Rc ^ 2 := div_nonneg (sq_nonneg r) (sq_nonneg Rc)
        linarith
      exact (Real.sqrt_le_sqrt h1).trans (by norm_num)
    have hden_pos : ∀ r : ℝ, 0 < 3 * schwIntS Rc Ra - schwIntS Rc r := fun r => by
      linarith [hS_le_one r]
    have hS_anti : ∀ r₁ r₂ : ℝ, 0 ≤ r₁ → r₁ < r₂ → r₂ ≤ Ra → schwIntS Rc r₂ < schwIntS Rc r₁ := by
      intro r₁ r₂ hr1 h12 hr2
      have hsq : r₁ ^ 2 < r₂ ^ 2 := sq_lt_sq' (by linarith) h12
      have hdiv : r₁ ^ 2 / Rc ^ 2 < r₂ ^ 2 / Rc ^ 2 := div_lt_div_of_pos_right hsq (sq_pos_of_pos hRc)
      have hpos2 : 0 < 1 - r₂ ^ 2 / Rc ^ 2 := one_sub_sq_div_pos hRc (by linarith) (by linarith)
      exact Real.sqrt_lt_sqrt hpos2.le (by linarith)
    constructor
    · intro r hr
      unfold pSchwInt
      have hge : schwIntS Rc Ra ≤ schwIntS Rc r := by
        rcases eq_or_lt_of_le hr.2 with rfl | hlt
        · exact le_rfl
        · exact (hS_anti r Ra hr.1 hlt le_rfl).le
      exact div_nonneg (mul_nonneg hρ₀.le (by linarith)) (hden_pos r).le
    · intro r₁ r₂ hr1 h12 hr2
      unfold pSchwInt
      have hd1 := hden_pos r₁
      have hd2 := hden_pos r₂
      have hS12 := hS_anti r₁ r₂ hr1 h12 hr2
      have hSa_pos : 0 < schwIntS Rc Ra := by linarith
      have hdiff : ρ₀ * (schwIntS Rc r₁ - schwIntS Rc Ra) / (3 * schwIntS Rc Ra - schwIntS Rc r₁) -
          ρ₀ * (schwIntS Rc r₂ - schwIntS Rc Ra) / (3 * schwIntS Rc Ra - schwIntS Rc r₂) =
          2 * ρ₀ * schwIntS Rc Ra * (schwIntS Rc r₁ - schwIntS Rc r₂) /
            ((3 * schwIntS Rc Ra - schwIntS Rc r₁) * (3 * schwIntS Rc Ra - schwIntS Rc r₂)) := by
        rw [div_sub_div _ _ hd1.ne' hd2.ne']; ring
      have hpos_diff : 0 < 2 * ρ₀ * schwIntS Rc Ra * (schwIntS Rc r₁ - schwIntS Rc r₂) /
          ((3 * schwIntS Rc Ra - schwIntS Rc r₁) * (3 * schwIntS Rc Ra - schwIntS Rc r₂)) :=
        div_pos (mul_pos (mul_pos (mul_pos two_pos hρ₀) hSa_pos) (by linarith)) (mul_pos hd1 hd2)
      linarith
  · intro ρ₀ hρ₀
    have hsqrt_lim : Tendsto (fun u : ℝ => Real.sqrt (1 - u)) (𝓝[<] (8 / 9 : ℝ)) (𝓝 (1 / 3 : ℝ)) := by
      have h1 : Tendsto (fun u : ℝ => Real.sqrt (1 - u)) (𝓝 (8 / 9 : ℝ)) (𝓝 (Real.sqrt (1 - 8 / 9 : ℝ))) :=
        (Real.continuous_sqrt.comp (continuous_const.sub continuous_id)).continuousAt
      have hval : Real.sqrt (1 - 8 / 9 : ℝ) = 1 / 3 := by
        rw [show (1 - 8 / 9 : ℝ) = (1 / 3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hval] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    have hnum : Tendsto (fun u : ℝ => ρ₀ * (1 - Real.sqrt (1 - u))) (𝓝[<] (8 / 9 : ℝ)) (𝓝 ((2 / 3 : ℝ) * ρ₀)) := by
      have h := ((tendsto_const_nhds (x := (1 : ℝ))).sub hsqrt_lim).const_mul ρ₀
      convert h using 2; ring
    have hden_lim : Tendsto (fun u : ℝ => 3 * Real.sqrt (1 - u) - 1) (𝓝[<] (8 / 9 : ℝ)) (𝓝 0) := by
      have h := (hsqrt_lim.const_mul (3 : ℝ)).sub (tendsto_const_nhds (x := (1 : ℝ)))
      convert h using 2; norm_num
    have hden_pos : ∀ᶠ u : ℝ in 𝓝[<] (8 / 9 : ℝ), 0 < 3 * Real.sqrt (1 - u) - 1 := by
      filter_upwards [self_mem_nhdsWithin] with u hu
      change u < 8 / 9 at hu
      have h1 : (1 / 9 : ℝ) < 1 - u := by linarith
      have hsq : (1 / 3 : ℝ) < Real.sqrt (1 - u) := by
        rw [show (1 / 3 : ℝ) = Real.sqrt (1 / 9) by
          rw [show (1 / 9 : ℝ) = (1 / 3 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_lt_sqrt (by norm_num) h1
      linarith
    have hden_gt : Tendsto (fun u : ℝ => 3 * Real.sqrt (1 - u) - 1) (𝓝[<] (8 / 9 : ℝ)) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden_lim hden_pos
    have hinv : Tendsto (fun u : ℝ => (3 * Real.sqrt (1 - u) - 1)⁻¹) (𝓝[<] (8 / 9 : ℝ)) atTop :=
      tendsto_inv_nhdsGT_zero.comp hden_gt
    have hprod := hnum.pos_mul_atTop (by positivity) hinv
    simpa only [div_eq_mul_inv] using hprod

end Einstein1916.Schwarzschild
