import EinsteinFormal.Schwarzschild1916.Statements61
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Proofs for Schwarzschild (1916) exterior solution, leg 61

Proves all four statements of `EinsteinFormal.Schwarzschild1916.Statements61`:
* `eqSchwarzschildMetric`
* `eqSchwarzschildVacuum`
* `eqSchwarzschildAuxCoord`
* `eqSchwarzschildKretschmann`
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Einstein1916.Schwarzschild

open Matrix Finset Set Filter Topology
open EinsteinFormal.Core

/-! ## 1. Metric symmetry, determinant, and inverse -/

private lemma one_sub_div_ne_zero {α r : ℝ} (hr : r ≠ 0) (hra : r ≠ α) : 1 - α / r ≠ 0 := by
  intro h
  have h1 : α / r = 1 := by linarith
  have h2 : α = r := (div_eq_iff hr).mp h1 |>.trans (one_mul r)
  exact hra h2.symm

private lemma sub_ne_zero_of_ne {a b : ℝ} (h : a ≠ b) : a - b ≠ 0 := sub_ne_zero.mpr h

theorem eqSchwarzschildMetric : EqSchwarzschildMetric := by
  intro α x
  refine ⟨?_, ?_, ?_⟩
  · intro μ ν
    fin_cases μ <;> fin_cases ν <;> simp [gSchw]
  · intro hr hra
    have hf : 1 - α / x 0 ≠ 0 := one_sub_div_ne_zero hr hra
    simp [gSchw, Matrix.det_diagonal, Fin.prod_univ_four]
    field_simp [hf]
  · intro hch
    have hr : x 0 ≠ 0 := hch.1
    have hra : x 0 ≠ α := hch.2.1
    have hs : Real.sin (x 1) ≠ 0 := hch.2.2
    have hf : 1 - α / x 0 ≠ 0 := one_sub_div_ne_zero hr hra
    have hdet : (gSchw α x).det ≠ 0 := by
      have hd : (gSchw α x).det = -(x 0 ^ 4 * Real.sin (x 1) ^ 2) := by
        simp [gSchw, Matrix.det_diagonal, Fin.prod_univ_four]
        field_simp [hf]
      rw [hd]
      exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 4 hr) (pow_ne_zero 2 hs))
    refine ⟨hdet, ?_⟩
    unfold invMetric
    apply Matrix.inv_eq_right_inv
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gSchw, gSchwInv, Matrix.mul_apply, Fin.sum_univ_four] <;>
      (try field_simp; try ring)

/-! ## 2. Coordinate partial-derivative helpers -/

private lemma pderiv_coord (f : ℝ → ℝ) (i c : Fin 4) (x : Point 4) (hf : DifferentiableAt ℝ f (x i)) :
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

private lemma pderiv_mul_at {f g : Point 4 → ℝ} {c : Fin 4} {x : Point 4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv (fun z => f z * g z) c x = pderiv f c x * g x + f x * pderiv g c x := by
  have h := (hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv
  simp only [pderiv, h, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

private lemma diff_coord (f : ℝ → ℝ) (i : Fin 4) (x : Point 4) (hf : DifferentiableAt ℝ f (x i)) :
    DifferentiableAt ℝ (fun z : Point 4 => f (z i)) x :=
  hf.comp x (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).differentiableAt

private lemma pderiv_eq_of_eventuallyEq {f g : Point 4 → ℝ} {c : Fin 4} {x : Point 4}
    (h : f =ᶠ[𝓝 x] g) : pderiv f c x = pderiv g c x := by
  unfold pderiv
  rw [h.fderiv_eq]

private lemma isOpen_schwChart (α : ℝ) : IsOpen {x : Point 4 | schwChart α x} := by
  have h1 : IsOpen {x : Point 4 | x 0 ≠ 0} :=
    isOpen_ne_fun (continuous_apply 0) continuous_const
  have h2 : IsOpen {x : Point 4 | x 0 ≠ α} :=
    isOpen_ne_fun (continuous_apply 0) continuous_const
  have h3 : IsOpen {x : Point 4 | Real.sin (x 1) ≠ 0} :=
    isOpen_ne_fun (Real.continuous_sin.comp (continuous_apply 1)) continuous_const
  exact h1.inter (h2.inter h3)

/-! ## 3. Exact partial derivatives of `gSchw` and Christoffel table -/

private lemma hasDerivAt_one_sub_div (α r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (fun t : ℝ => 1 - α / t) (α / r ^ 2) r := by
  have h1 : HasDerivAt (fun t : ℝ => α / t) (-(α / r ^ 2)) r := by
    have := (hasDerivAt_const r α).div (hasDerivAt_id' r) hr
    convert this using 1; ring
  have h2 := (hasDerivAt_const r (1 : ℝ)).sub h1
  convert h2 using 1; ring

private lemma pderiv_gSchw_00 (α : ℝ) (c : Fin 4) (x : Point 4) (hr : x 0 ≠ 0) (hra : x 0 ≠ α) :
    pderiv (fun z => gSchw α z 0 0) c x =
      if c = 0 then α / (x 0 - α) ^ 2 else 0 := by
  have hf : 1 - α / x 0 ≠ 0 := one_sub_div_ne_zero hr hra
  have hfn : (fun z => gSchw α z 0 0) = fun z => (fun t : ℝ => -((1 - α / t)⁻¹)) (z 0) := by
    funext z; simp [gSchw]
  have hd : HasDerivAt (fun t : ℝ => -((1 - α / t)⁻¹)) (α / (x 0 - α) ^ 2) (x 0) := by
    have h1 := ((hasDerivAt_one_sub_div α (x 0) hr).inv hf).neg
    convert h1 using 1
    have hsub : x 0 - α ≠ 0 := sub_ne_zero_of_ne hra
    field_simp [hr, hf, hsub]
  rw [hfn, pderiv_coord _ 0 c x hd.differentiableAt, hd.deriv]

private lemma pderiv_gSchw_11 (α : ℝ) (c : Fin 4) (x : Point 4) :
    pderiv (fun z => gSchw α z 1 1) c x = if c = 0 then -(2 * x 0) else 0 := by
  have hfn : (fun z => gSchw α z 1 1) = fun z => (fun t : ℝ => -(t ^ 2)) (z 0) := by
    funext z; simp [gSchw]
  have hd : HasDerivAt (fun t : ℝ => -(t ^ 2)) (-(2 * x 0)) (x 0) := by
    have := ((hasDerivAt_id' (x 0)).pow 2).neg
    convert this using 1; ring
  rw [hfn, pderiv_coord _ 0 c x hd.differentiableAt, hd.deriv]

private lemma pderiv_gSchw_22 (α : ℝ) (c : Fin 4) (x : Point 4) :
    pderiv (fun z => gSchw α z 2 2) c x =
      if c = 0 then -(2 * x 0 * Real.sin (x 1) ^ 2)
      else if c = 1 then -(2 * x 0 ^ 2 * Real.sin (x 1) * Real.cos (x 1))
      else 0 := by
  have hfn : (fun z => gSchw α z 2 2) =
      fun z => -((fun w : Point 4 => w 0 ^ 2) z * (fun w : Point 4 => Real.sin (w 1) ^ 2) z) := by
    funext z; simp [gSchw]
  have hd0 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x 0) (x 0) := by
    convert (hasDerivAt_id' (x 0)).pow 2 using 1; ring
  have hd1 : HasDerivAt (fun t : ℝ => Real.sin t ^ 2) (2 * Real.sin (x 1) * Real.cos (x 1)) (x 1) := by
    convert (Real.hasDerivAt_sin (x 1)).pow 2 using 1; ring
  rw [hfn, pderiv_neg,
    pderiv_mul_at (diff_coord _ 0 x hd0.differentiableAt) (diff_coord _ 1 x hd1.differentiableAt),
    pderiv_coord _ 0 c x hd0.differentiableAt, pderiv_coord _ 1 c x hd1.differentiableAt,
    hd0.deriv, hd1.deriv]
  fin_cases c <;> simp <;> ring

private lemma pderiv_gSchw_33 (α : ℝ) (c : Fin 4) (x : Point 4) (hr : x 0 ≠ 0) :
    pderiv (fun z => gSchw α z 3 3) c x = if c = 0 then α / x 0 ^ 2 else 0 := by
  have hfn : (fun z => gSchw α z 3 3) = fun z => (fun t : ℝ => 1 - α / t) (z 0) := by
    funext z; simp [gSchw]
  have hd := hasDerivAt_one_sub_div α (x 0) hr
  rw [hfn, pderiv_coord _ 0 c x hd.differentiableAt, hd.deriv]

private lemma pderiv_gSchw_offdiag (α : ℝ) {μ ν : Fin 4} (h : μ ≠ ν) (c : Fin 4) (x : Point 4) :
    pderiv (fun z => gSchw α z μ ν) c x = 0 := by
  have hfn : (fun z => gSchw α z μ ν) = fun _ => (0 : ℝ) := by
    funext z; simp [gSchw, Matrix.diagonal_apply_ne _ h]
  rw [hfn, pderiv_const]

private lemma pderiv_gSchw (α : ℝ) (a b c : Fin 4) (x : Point 4) (hr : x 0 ≠ 0) (hra : x 0 ≠ α) :
    pderiv (fun z => gSchw α z a b) c x =
      match a.val, b.val, c.val with
      | 0, 0, 0 => α / (x 0 - α) ^ 2
      | 1, 1, 0 => -(2 * x 0)
      | 2, 2, 0 => -(2 * x 0 * Real.sin (x 1) ^ 2)
      | 2, 2, 1 => -(2 * x 0 ^ 2 * Real.sin (x 1) * Real.cos (x 1))
      | 3, 3, 0 => α / x 0 ^ 2
      | _, _, _ => 0 := by
  by_cases hab : a = b
  · subst hab
    obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> decide
    · rw [pderiv_gSchw_00 α c x hr hra]; fin_cases c <;> simp
    · rw [pderiv_gSchw_11 α c x]; fin_cases c <;> simp
    · rw [pderiv_gSchw_22 α c x]; fin_cases c <;> simp
    · rw [pderiv_gSchw_33 α c x hr]; fin_cases c <;> simp
  · rw [pderiv_gSchw_offdiag α hab c x]
    obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> decide
    all_goals obtain rfl | rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by fin_cases b <;> decide
    all_goals first | exact absurd rfl hab | (fin_cases c <;> rfl)

/-- Explicit closed-form Christoffel symbols `Γ^σ_{μν}` of `gSchw α`. -/
private noncomputable def schwChr (α : ℝ) (μ ν σ : Fin 4) (x : Point 4) : ℝ :=
  if μ = 0 ∧ ν = 0 ∧ σ = 0 then -α / (2 * x 0 * (x 0 - α))
  else if μ = 1 ∧ ν = 1 ∧ σ = 0 then -(x 0 - α)
  else if μ = 2 ∧ ν = 2 ∧ σ = 0 then -(x 0 - α) * Real.sin (x 1) ^ 2
  else if μ = 3 ∧ ν = 3 ∧ σ = 0 then α * (x 0 - α) / (2 * x 0 ^ 3)
  else if (μ = 0 ∧ ν = 1 ∧ σ = 1) ∨ (μ = 1 ∧ ν = 0 ∧ σ = 1) then 1 / x 0
  else if μ = 2 ∧ ν = 2 ∧ σ = 1 then -Real.sin (x 1) * Real.cos (x 1)
  else if (μ = 0 ∧ ν = 2 ∧ σ = 2) ∨ (μ = 2 ∧ ν = 0 ∧ σ = 2) then 1 / x 0
  else if (μ = 1 ∧ ν = 2 ∧ σ = 2) ∨ (μ = 2 ∧ ν = 1 ∧ σ = 2) then Real.cos (x 1) / Real.sin (x 1)
  else if (μ = 0 ∧ ν = 3 ∧ σ = 3) ∨ (μ = 3 ∧ ν = 0 ∧ σ = 3) then α / (2 * x 0 * (x 0 - α))
  else 0

private lemma christoffel2_gSchw_diag (α : ℝ) (x : Point 4) (hch : schwChart α x) (μ ν σ : Fin 4) :
    christoffel2 (gSchw α) μ ν σ x = gSchwInv α x σ σ * christoffel1 (gSchw α) μ ν σ x := by
  have hinv : invMetric (gSchw α) x = gSchwInv α x := ((eqSchwarzschildMetric α x).2.2 hch).2
  unfold christoffel2
  rw [hinv]
  rw [Finset.sum_eq_single σ]
  · intro a _ hne; simp [gSchwInv, Matrix.diagonal_apply_ne _ hne.symm]
  · intro h; exact absurd (Finset.mem_univ σ) h

private lemma christoffel2_gSchw_eq (α : ℝ) (x : Point 4) (hch : schwChart α x) (μ ν σ : Fin 4) :
    christoffel2 (gSchw α) μ ν σ x = schwChr α μ ν σ x := by
  have hr : x 0 ≠ 0 := hch.1
  have hra : x 0 ≠ α := hch.2.1
  have hsub : x 0 - α ≠ 0 := sub_ne_zero_of_ne hra
  have hs : Real.sin (x 1) ≠ 0 := hch.2.2
  rw [christoffel2_gSchw_diag α x hch μ ν σ]
  unfold christoffel1
  rw [pderiv_gSchw α μ σ ν x hr hra, pderiv_gSchw α ν σ μ x hr hra, pderiv_gSchw α μ ν σ x hr hra]
  obtain rfl | rfl | rfl | rfl : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3 := by fin_cases σ <;> decide
  · obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
    all_goals obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
    all_goals simp [schwChr, gSchwInv] <;> field_simp [hr, hsub, hs] <;> ring
  · obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
    all_goals obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
    all_goals simp [schwChr, gSchwInv] <;> field_simp [hr, hsub, hs] <;> ring
  · obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
    all_goals obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
    all_goals simp [schwChr, gSchwInv] <;> field_simp [hr, hsub, hs] <;> ring
  · obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
    all_goals obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
    all_goals simp [schwChr, gSchwInv] <;> field_simp [hr, hsub, hs] <;> ring

private lemma pderiv_christoffel2_gSchw_eq (α : ℝ) (x : Point 4) (hch : schwChart α x)
    (μ ν σ c : Fin 4) :
    pderiv (christoffel2 (gSchw α) μ ν σ) c x = pderiv (schwChr α μ ν σ) c x := by
  refine pderiv_eq_of_eventuallyEq ?_
  filter_upwards [(isOpen_schwChart α).mem_nhds hch] with z hz
  exact christoffel2_gSchw_eq α z hz μ ν σ

/-! ## 4. Exact derivatives of the 9 nonzero Christoffel functions -/

private lemma pderiv_schwChr_000 (α : ℝ) (c : Fin 4) (x : Point 4) (hr : x 0 ≠ 0) (hra : x 0 ≠ α) :
    pderiv (schwChr α 0 0 0) c x =
      if c = 0 then α * (2 * x 0 - α) / (2 * x 0 ^ 2 * (x 0 - α) ^ 2) else 0 := by
  have hsub : x 0 - α ≠ 0 := sub_ne_zero_of_ne hra
  have hfn : schwChr α 0 0 0 = fun z => (fun t : ℝ => -α / (2 * t * (t - α))) (z 0) := rfl
  have hd : HasDerivAt (fun t : ℝ => -α / (2 * t * (t - α)))
      (α * (2 * x 0 - α) / (2 * x 0 ^ 2 * (x 0 - α) ^ 2)) (x 0) := by
    have hden : HasDerivAt (fun t : ℝ => 2 * t * (t - α)) (2 * (2 * x 0 - α)) (x 0) := by
      have h1 : HasDerivAt (fun t : ℝ => 2 * t) 2 (x 0) := by
        simpa using (hasDerivAt_id' (x 0)).const_mul 2
      have h2 : HasDerivAt (fun t : ℝ => t - α) 1 (x 0) := (hasDerivAt_id' (x 0)).sub_const α
      convert h1.mul h2 using 1; ring
    have hq := (hasDerivAt_const (x 0) (-α)).div hden (mul_ne_zero (mul_ne_zero two_ne_zero hr) hsub)
    convert hq using 1
    field_simp [hr, hsub]; ring
  rw [hfn, pderiv_coord _ 0 c x hd.differentiableAt, hd.deriv]

private lemma pderiv_schwChr_110 (α : ℝ) (c : Fin 4) (x : Point 4) :
    pderiv (schwChr α 1 1 0) c x = if c = 0 then -1 else 0 := by
  have hfn : schwChr α 1 1 0 = fun z => (fun t : ℝ => -(t - α)) (z 0) := rfl
  have hd : HasDerivAt (fun t : ℝ => -(t - α)) (-1) (x 0) := ((hasDerivAt_id' (x 0)).sub_const α).neg
  rw [hfn, pderiv_coord _ 0 c x hd.differentiableAt, hd.deriv]

private lemma pderiv_schwChr_220 (α : ℝ) (c : Fin 4) (x : Point 4) :
    pderiv (schwChr α 2 2 0) c x =
      if c = 0 then -(Real.sin (x 1) ^ 2)
      else if c = 1 then -(2 * (x 0 - α) * Real.sin (x 1) * Real.cos (x 1))
      else 0 := by
  have hfn : schwChr α 2 2 0 =
      fun z => (fun w : Point 4 => -(w 0 - α)) z * (fun w : Point 4 => Real.sin (w 1) ^ 2) z := rfl
  have hd0 : HasDerivAt (fun t : ℝ => -(t - α)) (-1) (x 0) := ((hasDerivAt_id' (x 0)).sub_const α).neg
  have hd1 : HasDerivAt (fun t : ℝ => Real.sin t ^ 2) (2 * Real.sin (x 1) * Real.cos (x 1)) (x 1) := by
    convert (Real.hasDerivAt_sin (x 1)).pow 2 using 1; ring
  rw [hfn, pderiv_mul_at (diff_coord _ 0 x hd0.differentiableAt) (diff_coord _ 1 x hd1.differentiableAt),
    pderiv_coord _ 0 c x hd0.differentiableAt, pderiv_coord _ 1 c x hd1.differentiableAt,
    hd0.deriv, hd1.deriv]
  fin_cases c <;> simp <;> ring

private lemma pderiv_schwChr_330 (α : ℝ) (c : Fin 4) (x : Point 4) (hr : x 0 ≠ 0) :
    pderiv (schwChr α 3 3 0) c x =
      if c = 0 then α * (3 * α - 2 * x 0) / (2 * x 0 ^ 4) else 0 := by
  have hfn : schwChr α 3 3 0 = fun z => (fun t : ℝ => α * (t - α) / (2 * t ^ 3)) (z 0) := rfl
  have hd : HasDerivAt (fun t : ℝ => α * (t - α) / (2 * t ^ 3))
      (α * (3 * α - 2 * x 0) / (2 * x 0 ^ 4)) (x 0) := by
    have hnum : HasDerivAt (fun t : ℝ => α * (t - α)) α (x 0) := by
      simpa using ((hasDerivAt_id' (x 0)).sub_const α).const_mul α
    have hden : HasDerivAt (fun t : ℝ => 2 * t ^ 3) (6 * x 0 ^ 2) (x 0) := by
      convert ((hasDerivAt_id' (x 0)).pow 3).const_mul 2 using 1; ring
    have hq := hnum.div hden (mul_ne_zero two_ne_zero (pow_ne_zero 3 hr))
    convert hq using 1
    field_simp [hr]; ring
  rw [hfn, pderiv_coord _ 0 c x hd.differentiableAt, hd.deriv]

private lemma pderiv_schwChr_invR (c : Fin 4) (x : Point 4) (hr : x 0 ≠ 0) :
    pderiv (fun z : Point 4 => 1 / z 0) c x = if c = 0 then -(1 / x 0 ^ 2) else 0 := by
  have hd : HasDerivAt (fun t : ℝ => 1 / t) (-(1 / x 0 ^ 2)) (x 0) := by
    convert (hasDerivAt_const (x 0) (1 : ℝ)).div (hasDerivAt_id' (x 0)) hr using 1; ring
  rw [pderiv_coord (fun t => 1 / t) 0 c x hd.differentiableAt, hd.deriv]

private lemma pderiv_schwChr_221 (α : ℝ) (c : Fin 4) (x : Point 4) :
    pderiv (schwChr α 2 2 1) c x =
      if c = 1 then Real.sin (x 1) ^ 2 - Real.cos (x 1) ^ 2 else 0 := by
  have hfn : schwChr α 2 2 1 = fun z => (fun t : ℝ => -Real.sin t * Real.cos t) (z 1) := rfl
  have hd : HasDerivAt (fun t : ℝ => -Real.sin t * Real.cos t)
      (Real.sin (x 1) ^ 2 - Real.cos (x 1) ^ 2) (x 1) := by
    convert (Real.hasDerivAt_sin (x 1)).neg.mul (Real.hasDerivAt_cos (x 1)) using 1
    simp only [Pi.neg_apply]; ring
  rw [hfn, pderiv_coord _ 1 c x hd.differentiableAt, hd.deriv]

private lemma pderiv_schwChr_cot (c : Fin 4) (x : Point 4) (hs : Real.sin (x 1) ≠ 0) :
    pderiv (fun z : Point 4 => Real.cos (z 1) / Real.sin (z 1)) c x =
      if c = 1 then -(1 / Real.sin (x 1) ^ 2) else 0 := by
  have hd : HasDerivAt (fun t : ℝ => Real.cos t / Real.sin t) (-(1 / Real.sin (x 1) ^ 2)) (x 1) := by
    have hq := (Real.hasDerivAt_cos (x 1)).div (Real.hasDerivAt_sin (x 1)) hs
    have hpyth := Real.sin_sq_add_cos_sq (x 1)
    convert hq using 1
    field_simp [hs]
    nlinarith [hpyth]
  rw [pderiv_coord (fun t => Real.cos t / Real.sin t) 1 c x hd.differentiableAt, hd.deriv]

private lemma pderiv_schwChr_033 (α : ℝ) (c : Fin 4) (x : Point 4) (hr : x 0 ≠ 0) (hra : x 0 ≠ α) :
    pderiv (fun z : Point 4 => α / (2 * z 0 * (z 0 - α))) c x =
      if c = 0 then -(α * (2 * x 0 - α) / (2 * x 0 ^ 2 * (x 0 - α) ^ 2)) else 0 := by
  have hneg : (fun z : Point 4 => α / (2 * z 0 * (z 0 - α))) = fun z => -(schwChr α 0 0 0 z) := by
    funext z; simp [schwChr]; ring
  rw [hneg, pderiv_neg, pderiv_schwChr_000 α c x hr hra]
  split_ifs <;> simp

private lemma pderiv_schwChr_zero (c : Fin 4) (x : Point 4) :
    pderiv (fun _ : Point 4 => (0 : ℝ)) c x = 0 := pderiv_const 0 c x

/-! ## 5. Exact Riemann tensor table, Ricci flatness, and Kretschmann scalar -/

private noncomputable def schwChrDeriv (α : ℝ) (x : Point 4) (μ ν σ c : Fin 4) : ℝ :=
  if μ = 0 ∧ ν = 0 ∧ σ = 0 ∧ c = 0 then α * (2 * x 0 - α) / (2 * x 0 ^ 2 * (x 0 - α) ^ 2)
  else if μ = 1 ∧ ν = 1 ∧ σ = 0 ∧ c = 0 then -1
  else if μ = 2 ∧ ν = 2 ∧ σ = 0 ∧ c = 0 then -(Real.sin (x 1) ^ 2)
  else if μ = 2 ∧ ν = 2 ∧ σ = 0 ∧ c = 1 then -(2 * (x 0 - α) * Real.sin (x 1) * Real.cos (x 1))
  else if μ = 3 ∧ ν = 3 ∧ σ = 0 ∧ c = 0 then α * (3 * α - 2 * x 0) / (2 * x 0 ^ 4)
  else if ((μ = 0 ∧ ν = 1 ∧ σ = 1) ∨ (μ = 1 ∧ ν = 0 ∧ σ = 1) ∨
           (μ = 0 ∧ ν = 2 ∧ σ = 2) ∨ (μ = 2 ∧ ν = 0 ∧ σ = 2)) ∧ c = 0 then -(1 / x 0 ^ 2)
  else if μ = 2 ∧ ν = 2 ∧ σ = 1 ∧ c = 1 then Real.sin (x 1) ^ 2 - Real.cos (x 1) ^ 2
  else if ((μ = 1 ∧ ν = 2 ∧ σ = 2) ∨ (μ = 2 ∧ ν = 1 ∧ σ = 2)) ∧ c = 1 then -(1 / Real.sin (x 1) ^ 2)
  else if ((μ = 0 ∧ ν = 3 ∧ σ = 3) ∨ (μ = 3 ∧ ν = 0 ∧ σ = 3)) ∧ c = 0 then
    -(α * (2 * x 0 - α) / (2 * x 0 ^ 2 * (x 0 - α) ^ 2))
  else 0

private lemma pderiv_schwChr_eval (α : ℝ) (x : Point 4) (hch : schwChart α x) (μ ν σ c : Fin 4) :
    pderiv (schwChr α μ ν σ) c x = schwChrDeriv α x μ ν σ c := by
  have hr : x 0 ≠ 0 := hch.1
  have hra : x 0 ≠ α := hch.2.1
  have hs : Real.sin (x 1) ≠ 0 := hch.2.2
  obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3 := by fin_cases σ <;> decide
  all_goals
    first
    | (rw [pderiv_schwChr_000 α c x hr hra];
       obtain rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> decide
       all_goals simp [schwChrDeriv])
    | (rw [pderiv_schwChr_110 α c x];
       obtain rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> decide
       all_goals simp [schwChrDeriv])
    | (rw [pderiv_schwChr_220 α c x];
       obtain rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> decide
       all_goals simp [schwChrDeriv])
    | (rw [pderiv_schwChr_330 α c x hr];
       obtain rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> decide
       all_goals simp [schwChrDeriv])
    | (rw [pderiv_schwChr_221 α c x];
       obtain rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> decide
       all_goals simp [schwChrDeriv])
    | (change pderiv (fun z : Point 4 => schwChr α _ _ _ z) c x = _
       simp only [schwChr, Fin.reduceEq, and_self, and_false, false_and, and_true, true_and,
         or_false, false_or, true_or, or_true, ite_true, ite_false]
       first
       | (rw [pderiv_schwChr_invR c x hr])
       | (rw [pderiv_schwChr_cot c x hs])
       | (rw [pderiv_schwChr_033 α c x hr hra])
       | (rw [pderiv_schwChr_zero c x])
       obtain rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> decide
       all_goals simp [schwChrDeriv])

/-- Explicit closed-form Riemann curvature tensor `R^ρ_{μστ}` of `gSchw α`. -/
private noncomputable def schwRiem (α : ℝ) (x : Point 4) (ρ μ σ τ : Fin 4) : ℝ :=
  if ρ = 0 ∧ μ = 3 ∧ σ = 0 ∧ τ = 3 then -(α * (x 0 - α) / x 0 ^ 4)
  else if ρ = 0 ∧ μ = 3 ∧ σ = 3 ∧ τ = 0 then α * (x 0 - α) / x 0 ^ 4
  else if ρ = 3 ∧ μ = 0 ∧ σ = 0 ∧ τ = 3 then -(α / (x 0 ^ 2 * (x 0 - α)))
  else if ρ = 3 ∧ μ = 0 ∧ σ = 3 ∧ τ = 0 then α / (x 0 ^ 2 * (x 0 - α))
  else if ρ = 0 ∧ μ = 1 ∧ σ = 0 ∧ τ = 1 then -(α / (2 * x 0))
  else if ρ = 0 ∧ μ = 1 ∧ σ = 1 ∧ τ = 0 then α / (2 * x 0)
  else if ρ = 1 ∧ μ = 0 ∧ σ = 0 ∧ τ = 1 then α / (2 * x 0 ^ 2 * (x 0 - α))
  else if ρ = 1 ∧ μ = 0 ∧ σ = 1 ∧ τ = 0 then -(α / (2 * x 0 ^ 2 * (x 0 - α)))
  else if ρ = 0 ∧ μ = 2 ∧ σ = 0 ∧ τ = 2 then -(α * Real.sin (x 1) ^ 2 / (2 * x 0))
  else if ρ = 0 ∧ μ = 2 ∧ σ = 2 ∧ τ = 0 then α * Real.sin (x 1) ^ 2 / (2 * x 0)
  else if ρ = 2 ∧ μ = 0 ∧ σ = 0 ∧ τ = 2 then α / (2 * x 0 ^ 2 * (x 0 - α))
  else if ρ = 2 ∧ μ = 0 ∧ σ = 2 ∧ τ = 0 then -(α / (2 * x 0 ^ 2 * (x 0 - α)))
  else if ρ = 3 ∧ μ = 1 ∧ σ = 3 ∧ τ = 1 then -(α / (2 * x 0))
  else if ρ = 3 ∧ μ = 1 ∧ σ = 1 ∧ τ = 3 then α / (2 * x 0)
  else if ρ = 1 ∧ μ = 3 ∧ σ = 3 ∧ τ = 1 then -(α * (x 0 - α) / (2 * x 0 ^ 4))
  else if ρ = 1 ∧ μ = 3 ∧ σ = 1 ∧ τ = 3 then α * (x 0 - α) / (2 * x 0 ^ 4)
  else if ρ = 3 ∧ μ = 2 ∧ σ = 3 ∧ τ = 2 then -(α * Real.sin (x 1) ^ 2 / (2 * x 0))
  else if ρ = 3 ∧ μ = 2 ∧ σ = 2 ∧ τ = 3 then α * Real.sin (x 1) ^ 2 / (2 * x 0)
  else if ρ = 2 ∧ μ = 3 ∧ σ = 3 ∧ τ = 2 then -(α * (x 0 - α) / (2 * x 0 ^ 4))
  else if ρ = 2 ∧ μ = 3 ∧ σ = 2 ∧ τ = 3 then α * (x 0 - α) / (2 * x 0 ^ 4)
  else if ρ = 1 ∧ μ = 2 ∧ σ = 1 ∧ τ = 2 then α * Real.sin (x 1) ^ 2 / x 0
  else if ρ = 1 ∧ μ = 2 ∧ σ = 2 ∧ τ = 1 then -(α * Real.sin (x 1) ^ 2 / x 0)
  else if ρ = 2 ∧ μ = 1 ∧ σ = 1 ∧ τ = 2 then -(α / x 0)
  else if ρ = 2 ∧ μ = 1 ∧ σ = 2 ∧ τ = 1 then α / x 0
  else 0

private lemma riemann_gSchw_rho0 (α : ℝ) (x : Point 4) (hch : schwChart α x) (μ σ τ : Fin 4) :
    riemann (gSchw α) x 0 μ σ τ = schwRiem α x 0 μ σ τ := by
  have _hr := hch.1; have _hsub := sub_ne_zero_of_ne hch.2.1; have _hs := hch.2.2
  unfold riemann
  simp_rw [pderiv_christoffel2_gSchw_eq α x hch, pderiv_schwChr_eval α x hch,
    christoffel2_gSchw_eq α x hch, Fin.sum_univ_four]
  obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3 := by fin_cases σ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : τ = 0 ∨ τ = 1 ∨ τ = 2 ∨ τ = 3 := by fin_cases τ <;> decide
  all_goals simp only [schwChr, schwChrDeriv, schwRiem, Fin.reduceEq, and_self, and_false, false_and,
    and_true, true_and, or_false, false_or, true_or, or_true, ite_true, ite_false,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
  all_goals try field_simp
  all_goals try ring

private lemma riemann_gSchw_rho1 (α : ℝ) (x : Point 4) (hch : schwChart α x) (μ σ τ : Fin 4) :
    riemann (gSchw α) x 1 μ σ τ = schwRiem α x 1 μ σ τ := by
  have _hr := hch.1; have _hsub := sub_ne_zero_of_ne hch.2.1; have _hs := hch.2.2
  unfold riemann
  simp_rw [pderiv_christoffel2_gSchw_eq α x hch, pderiv_schwChr_eval α x hch,
    christoffel2_gSchw_eq α x hch, Fin.sum_univ_four]
  obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3 := by fin_cases σ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : τ = 0 ∨ τ = 1 ∨ τ = 2 ∨ τ = 3 := by fin_cases τ <;> decide
  all_goals simp only [schwChr, schwChrDeriv, schwRiem, Fin.reduceEq, and_self, and_false, false_and,
    and_true, true_and, or_false, false_or, true_or, or_true, ite_true, ite_false,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
  all_goals try field_simp
  all_goals try ring

private lemma riemann_gSchw_rho2 (α : ℝ) (x : Point 4) (hch : schwChart α x) (μ σ τ : Fin 4) :
    riemann (gSchw α) x 2 μ σ τ = schwRiem α x 2 μ σ τ := by
  have _hr := hch.1; have _hsub := sub_ne_zero_of_ne hch.2.1; have _hs := hch.2.2
  have hcos : Real.cos (x 1) ^ 2 = 1 - Real.sin (x 1) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 1)]
  unfold riemann
  simp_rw [pderiv_christoffel2_gSchw_eq α x hch, pderiv_schwChr_eval α x hch,
    christoffel2_gSchw_eq α x hch, Fin.sum_univ_four]
  obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3 := by fin_cases σ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : τ = 0 ∨ τ = 1 ∨ τ = 2 ∨ τ = 3 := by fin_cases τ <;> decide
  all_goals simp only [schwChr, schwChrDeriv, schwRiem, Fin.reduceEq, and_self, and_false, false_and,
    and_true, true_and, or_false, false_or, true_or, or_true, ite_true, ite_false,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
  all_goals try field_simp
  all_goals try simp only [hcos]
  all_goals try ring

private lemma riemann_gSchw_rho3 (α : ℝ) (x : Point 4) (hch : schwChart α x) (μ σ τ : Fin 4) :
    riemann (gSchw α) x 3 μ σ τ = schwRiem α x 3 μ σ τ := by
  have _hr := hch.1; have _hsub := sub_ne_zero_of_ne hch.2.1; have _hs := hch.2.2
  unfold riemann
  simp_rw [pderiv_christoffel2_gSchw_eq α x hch, pderiv_schwChr_eval α x hch,
    christoffel2_gSchw_eq α x hch, Fin.sum_univ_four]
  obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3 := by fin_cases σ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : τ = 0 ∨ τ = 1 ∨ τ = 2 ∨ τ = 3 := by fin_cases τ <;> decide
  all_goals simp only [schwChr, schwChrDeriv, schwRiem, Fin.reduceEq, and_self, and_false, false_and,
    and_true, true_and, or_false, false_or, true_or, or_true, ite_true, ite_false,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
  all_goals try field_simp
  all_goals try ring

private lemma riemann_gSchw_eq (α : ℝ) (x : Point 4) (hch : schwChart α x) (ρ μ σ τ : Fin 4) :
    riemann (gSchw α) x ρ μ σ τ = schwRiem α x ρ μ σ τ := by
  obtain rfl | rfl | rfl | rfl : ρ = 0 ∨ ρ = 1 ∨ ρ = 2 ∨ ρ = 3 := by fin_cases ρ <;> decide
  · exact riemann_gSchw_rho0 α x hch μ σ τ
  · exact riemann_gSchw_rho1 α x hch μ σ τ
  · exact riemann_gSchw_rho2 α x hch μ σ τ
  · exact riemann_gSchw_rho3 α x hch μ σ τ

theorem eqSchwarzschildVacuum : EqSchwarzschildVacuum := by
  intro α x hch
  have _hr := hch.1; have _hsub := sub_ne_zero_of_ne hch.2.1
  have hric : ∀ μ ν : Fin 4, ricci (gSchw α) x μ ν = 0 := by
    intro μ ν
    unfold ricci
    simp_rw [riemann_gSchw_eq α x hch, Fin.sum_univ_four]
    obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
    all_goals obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
    all_goals simp only [schwRiem, Fin.reduceEq, and_self, and_false, false_and, and_true, true_and,
      ite_true, ite_false, add_zero, zero_add]
    all_goals try field_simp
    all_goals try ring
  have hscal : ricciScalar (gSchw α) x = 0 := by
    unfold ricciScalar
    simp [hric]
  refine ⟨hric, hscal, fun μ ν => ?_⟩
  unfold einsteinTensor
  rw [hric μ ν, hscal]
  ring

theorem eqSchwarzschildKretschmann : EqSchwarzschildKretschmann := by
  intro α x hch
  have hr : x 0 ≠ 0 := hch.1
  have hra : x 0 ≠ α := hch.2.1
  have _hsub : x 0 - α ≠ 0 := sub_ne_zero_of_ne hra
  have _hs : Real.sin (x 1) ≠ 0 := hch.2.2
  have _hf : 1 - α / x 0 ≠ 0 := one_sub_div_ne_zero hr hra
  have hinv : invMetric (gSchw α) x = gSchwInv α x := ((eqSchwarzschildMetric α x).2.2 hch).2
  have hdiag : kretschmann (gSchw α) x =
      ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        gSchw α x a a * gSchwInv α x b b * gSchwInv α x c c * gSchwInv α x d d *
          schwRiem α x a b c d ^ 2 := by
    unfold kretschmann
    rw [hinv]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.sum_eq_single a
      (fun e _ he => by simp [gSchw, Matrix.diagonal_apply_ne _ he.symm]) (by simp)]
    rw [Finset.sum_eq_single b
      (fun j _ hj => by simp [gSchwInv, Matrix.diagonal_apply_ne _ hj.symm]) (by simp)]
    rw [Finset.sum_eq_single c
      (fun k _ hk => by simp [gSchwInv, Matrix.diagonal_apply_ne _ hk.symm]) (by simp)]
    rw [Finset.sum_eq_single d
      (fun l _ hl => by simp [gSchwInv, Matrix.diagonal_apply_ne _ hl.symm]) (by simp)]
    rw [riemann_gSchw_eq α x hch a b c d]
    ring
  rw [hdiag, Fin.sum_univ_four]
  have hterm : ∀ a : Fin 4,
      (∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
        gSchw α x a a * gSchwInv α x b b * gSchwInv α x c c * gSchwInv α x d d *
          schwRiem α x a b c d ^ 2) = 3 * α ^ 2 / x 0 ^ 6 := by
    intro a
    obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> decide
    all_goals
      simp only [Fin.sum_univ_four, schwRiem, gSchw, gSchwInv, Matrix.diagonal_apply_eq,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons, Fin.reduceEq, and_self, and_false, false_and,
        and_true, true_and, ite_true, ite_false,
        ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add]
      field_simp
      ring
  rw [hterm 0, hterm 1, hterm 2, hterm 3]
  ring

/-! ## 6. Schwarzschild's original 1916 unimodular coordinate formulation -/

private lemma rpow_third_cube {y : ℝ} (hy : 0 ≤ y) : (y ^ ((1 : ℝ) / 3)) ^ 3 = y := by
  rw [← Real.rpow_natCast (y ^ ((1 : ℝ) / 3)) 3, ← Real.rpow_mul hy]
  norm_num

private lemma rpow_cube_third {y : ℝ} (hy : 0 ≤ y) : (y ^ 3) ^ ((1 : ℝ) / 3) = y := by
  rw [← Real.rpow_natCast y 3, ← Real.rpow_mul hy]
  norm_num

theorem eqSchwarzschildAuxCoord : EqSchwarzschildAuxCoord := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro α hα
    unfold schwAuxR
    simpa using rpow_cube_third hα
  · intro α r hnn
    unfold schwAuxR
    exact rpow_third_cube hnn
  · intro α r hpos
    unfold schwAuxR
    have hinner : HasDerivAt (fun t : ℝ => t ^ 3 + α ^ 3) (3 * r ^ 2) r := by
      convert ((hasDerivAt_id' r).pow 3).add_const (α ^ 3) using 1; ring
    have hpow : HasDerivAt (fun u : ℝ => u ^ ((1 : ℝ) / 3))
        ((1 / 3 : ℝ) * (r ^ 3 + α ^ 3) ^ ((1 : ℝ) / 3 - 1)) (r ^ 3 + α ^ 3) :=
      Real.hasDerivAt_rpow_const (Or.inl hpos.ne')
    have hcomp : HasDerivAt (fun t : ℝ => (t ^ 3 + α ^ 3) ^ ((1 : ℝ) / 3))
        ((1 / 3 : ℝ) * (r ^ 3 + α ^ 3) ^ ((1 : ℝ) / 3 - 1) * (3 * r ^ 2)) r := by
      simpa only [Function.comp_def] using hpow.comp r hinner
    rw [hcomp.deriv]
    have hRpos : 0 < (r ^ 3 + α ^ 3) ^ ((1 : ℝ) / 3) := Real.rpow_pos_of_pos hpos _
    have hR3 : ((r ^ 3 + α ^ 3) ^ ((1 : ℝ) / 3)) ^ 3 = r ^ 3 + α ^ 3 := rpow_third_cube hpos.le
    have hexp2 : (r ^ 3 + α ^ 3) ^ ((1 : ℝ) / 3 - 1) = 1 / ((r ^ 3 + α ^ 3) ^ ((1 : ℝ) / 3)) ^ 2 := by
      rw [Real.rpow_sub hpos, Real.rpow_one]
      field_simp [hpos.ne', hRpos.ne']
      linarith [hR3]
    rw [hexp2]
    ring
  · intro α u hpos hRa hu1
    set R := schwAuxR_of_x1 α (u 0)
    have hRpos : 0 < R := Real.rpow_pos_of_pos hpos _
    have hRne : R ≠ 0 := hRpos.ne'
    have hf : 1 - α / R ≠ 0 := one_sub_div_ne_zero hRne hRa
    simp only [gSchwUnimod, Matrix.det_diagonal, Fin.prod_univ_four]
    change (-(R ^ 4 * (1 - α / R))⁻¹) * (-(R ^ 2 / (1 - u 1 ^ 2))) *
        (-(R ^ 2 * (1 - u 1 ^ 2))) * (1 - α / R) = -1
    field_simp [hRne, hf, hu1]
  · intro α x hr hra hs
    have hR_eval : schwAuxR_of_x1 α ((x 0 ^ 3 - α ^ 3) / 3) = x 0 := by
      unfold schwAuxR_of_x1
      have h3 : 3 * ((x 0 ^ 3 - α ^ 3) / 3) + α ^ 3 = x 0 ^ 3 := by ring
      simpa only [h3] using rpow_cube_third hr.le
    constructor
    · intro a μ
      obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> decide
      · have hfn : (fun z => schwCoordMap α z 0) = fun z => (fun t : ℝ => (t ^ 3 - α ^ 3) / 3) (z 0) := by
          funext z; simp [schwCoordMap]
        have hd : HasDerivAt (fun t : ℝ => (t ^ 3 - α ^ 3) / 3) (x 0 ^ 2) (x 0) := by
          convert (((hasDerivAt_id' (x 0)).pow 3).sub_const (α ^ 3)).div_const 3 using 1; ring
        rw [hfn, pderiv_coord _ 0 μ x hd.differentiableAt, hd.deriv]
        fin_cases μ <;> simp [schwJac]
      · have hfn : (fun z => schwCoordMap α z 1) = fun z => (fun t : ℝ => -Real.cos t) (z 1) := by
          funext z; simp [schwCoordMap]
        have hd : HasDerivAt (fun t : ℝ => -Real.cos t) (Real.sin (x 1)) (x 1) := by
          convert (Real.hasDerivAt_cos (x 1)).neg using 1; ring
        rw [hfn, pderiv_coord _ 1 μ x hd.differentiableAt, hd.deriv]
        fin_cases μ <;> simp [schwJac]
      · have hfn : (fun z => schwCoordMap α z 2) = fun z => (fun t : ℝ => t) (z 2) := by
          funext z; simp [schwCoordMap]
        have hd : HasDerivAt (fun t : ℝ => t) 1 (x 2) := hasDerivAt_id' (x 2)
        rw [hfn, pderiv_coord _ 2 μ x hd.differentiableAt, hd.deriv]
        fin_cases μ <;> simp [schwJac]
      · have hfn : (fun z => schwCoordMap α z 3) = fun z => (fun t : ℝ => t) (z 3) := by
          funext z; simp [schwCoordMap]
        have hd : HasDerivAt (fun t : ℝ => t) 1 (x 3) := hasDerivAt_id' (x 3)
        rw [hfn, pderiv_coord _ 3 μ x hd.differentiableAt, hd.deriv]
        fin_cases μ <;> simp [schwJac]
    · have hf : 1 - α / x 0 ≠ 0 := one_sub_div_ne_zero hr.ne' hra
      have hcs : 1 - (-Real.cos (x 1)) ^ 2 = Real.sin (x 1) ^ 2 := by
        nlinarith [Real.sin_sq_add_cos_sq (x 1)]
      have hgU : gSchwUnimod α (schwCoordMap α x) =
          Matrix.diagonal ![-(x 0 ^ 4 * (1 - α / x 0))⁻¹, -(x 0 ^ 2 / Real.sin (x 1) ^ 2),
            -(x 0 ^ 2 * Real.sin (x 1) ^ 2), 1 - α / x 0] := by
        simp only [gSchwUnimod, schwCoordMap, Matrix.cons_val_zero, Matrix.cons_val_one, hR_eval, hcs]
      rw [hgU]
      ext i j
      obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
      all_goals obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> decide
      all_goals
        simp only [schwJac, gSchw, Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply,
          Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, ite_true, ite_false,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, zero_mul, mul_zero, add_zero, zero_add]
        try field_simp

end Einstein1916.Schwarzschild
