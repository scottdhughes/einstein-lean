import EinsteinFormal.EinsteinRosen1935.Statements76
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Proofs for Einstein & Rosen (1935): Bridge Metric & Kruskal Light-Cone Lemma, leg 76

Proves all three statements of `EinsteinFormal.EinsteinRosen1935.Statements76`:
* `eqEinsteinRosenBridgeMetric`
* `eqEinsteinRosenVacuumAndThroat`
* `eqEinsteinRosenKruskalNonTraversable`
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Einstein1935.EinsteinRosen

open Matrix Finset Set Filter Topology
open EinsteinFormal.Core
open Einstein1916.Schwarzschild

/-! ## 1. Common coordinate derivative & Fin 4 helpers -/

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

private lemma erRadius_pos {α u : ℝ} (hα : 0 < α) : 0 < u ^ 2 + α := by positivity

private lemma isOpen_erChart (α : ℝ) : IsOpen {x : Point 4 | erChart α x} := by
  have h1 : IsOpen {x : Point 4 | (0 : ℝ) < α} := isOpen_const
  have h2 : IsOpen {x : Point 4 | x 0 ≠ 0} := isOpen_ne.preimage (continuous_apply 0)
  have h3 : IsOpen {x : Point 4 | Real.sin (x 1) ≠ 0} :=
    isOpen_ne.preimage (Real.continuous_sin.comp (continuous_apply 1))
  exact h1.inter (h2.inter h3)

/-! ## 2. Metric geometry, sheet reflection, inverse, and Schw pullback -/

theorem eqEinsteinRosenBridgeMetric : EqEinsteinRosenBridgeMetric := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro α x
    refine ⟨?_, ?_, ?_⟩
    · intro μ ν
      induction μ using fin4_cases <;> induction ν using fin4_cases <;> simp [gER]
    · ext i
      induction i using fin4_cases <;> simp [erReflect]
    · ext i j
      induction i using fin4_cases <;> induction j using fin4_cases <;> simp [gER, erReflect]
  · intro α θ φ t hα
    have hne : α ≠ 0 := hα.ne'
    simp [gER, Matrix.diagonal_apply]
  · intro α x hα
    have hrne : x 0 ^ 2 + α ≠ 0 := (erRadius_pos hα).ne'
    simp [gER, Matrix.det_diagonal, Fin.prod_univ_four]
    field_simp [hrne]
  · intro α x hch
    rcases hch with ⟨hα, hu, hs⟩
    have hrne : x 0 ^ 2 + α ≠ 0 := (erRadius_pos hα).ne'
    have hdet : (gER α x).det ≠ 0 := by
      have hd : (gER α x).det = -(4 * (x 0 ^ 2 + α) ^ 4 * x 0 ^ 2 * Real.sin (x 1) ^ 2) := by
        simp [gER, Matrix.det_diagonal, Fin.prod_univ_four]
        field_simp [hrne]
      rw [hd]
      exact neg_ne_zero.mpr (mul_ne_zero
        (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hrne)) (pow_ne_zero 2 hu))
        (pow_ne_zero 2 hs))
    refine ⟨hdet, ?_⟩
    unfold invMetric
    apply Matrix.inv_eq_right_inv
    ext i j
    induction i using fin4_cases <;> induction j using fin4_cases <;>
      simp [gER, gERInv, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.tail_cons, Fin.sum_univ_four] <;>
      (field_simp [hrne, hu, hs]; try ring)
  · intro α x hα hu
    have hrne : x 0 ^ 2 + α ≠ 0 := (erRadius_pos hα).ne'
    refine ⟨?_, ?_⟩
    · intro a μ
      induction a using fin4_cases
      · have hfn : (fun z => erToSchwMap α z 0) = fun z => (fun t : ℝ => t ^ 2 + α) (z 0) := rfl
        have hd : HasDerivAt (fun t : ℝ => t ^ 2 + α) (2 * x 0) (x 0) := by
          convert ((hasDerivAt_id' (x 0)).pow 2).add_const α using 1; ring
        rw [hfn, pderiv_coord4 _ 0 μ x hd.differentiableAt, hd.deriv]
        induction μ using fin4_cases <;> simp [erToSchwJac]
      · have hfn : (fun z => erToSchwMap α z 1) = fun z => (fun t : ℝ => t) (z 1) := rfl
        rw [hfn, pderiv_coord4 (fun t : ℝ => t) 1 μ x differentiableAt_id, deriv_id'']
        induction μ using fin4_cases <;> simp [erToSchwJac]
      · have hfn : (fun z => erToSchwMap α z 2) = fun z => (fun t : ℝ => t) (z 2) := rfl
        rw [hfn, pderiv_coord4 (fun t : ℝ => t) 2 μ x differentiableAt_id, deriv_id'']
        induction μ using fin4_cases <;> simp [erToSchwJac]
      · have hfn : (fun z => erToSchwMap α z 3) = fun z => (fun t : ℝ => t) (z 3) := rfl
        rw [hfn, pderiv_coord4 (fun t : ℝ => t) 3 μ x differentiableAt_id, deriv_id'']
        induction μ using fin4_cases <;> simp [erToSchwJac]
    · have h1sub : 1 - α / (x 0 ^ 2 + α) = x 0 ^ 2 / (x 0 ^ 2 + α) := by
        field_simp [hrne]; ring
      ext i j
      induction i using fin4_cases <;> induction j using fin4_cases <;>
        simp [erToSchwJac, gSchw, erToSchwMap, gER, h1sub, Matrix.mul_apply,
          Matrix.diagonal_apply, Matrix.tail_cons, Fin.sum_univ_four] <;>
        (try (field_simp [hrne, hu]; ring))

/-! ## 3. Direct 16-component vacuum Einstein equations for `gER α` & throat flare-out -/

private lemma invMetric_gER_eq {α : ℝ} {x : Point 4} (hch : erChart α x) :
    invMetric (gER α) x = gERInv α x :=
  (eqEinsteinRosenBridgeMetric.2.2.2.1 α x hch).2

private lemma pderiv_gER_00 (α : ℝ) (c : Fin 4) (x : Point 4) :
    pderiv (fun z => gER α z 0 0) c x = if c = 0 then -(8 * x 0) else 0 := by
  have hfn : (fun z => gER α z 0 0) = fun z => (fun u : ℝ => -(4 * (u ^ 2 + α))) (z 0) := by
    funext z; simp [gER]
  have hd : HasDerivAt (fun u : ℝ => -(4 * (u ^ 2 + α))) (-(8 * x 0)) (x 0) := by
    convert ((((hasDerivAt_id' (x 0)).pow 2).add_const α).const_mul 4).neg using 1; ring
  rw [hfn, pderiv_coord4 _ 0 c x hd.differentiableAt, hd.deriv]

private lemma pderiv_gER_11 (α : ℝ) (c : Fin 4) (x : Point 4) :
    pderiv (fun z => gER α z 1 1) c x = if c = 0 then -(4 * x 0 * (x 0 ^ 2 + α)) else 0 := by
  have hfn : (fun z => gER α z 1 1) = fun z => (fun u : ℝ => -((u ^ 2 + α) ^ 2)) (z 0) := by
    funext z; simp [gER]
  have hd : HasDerivAt (fun u : ℝ => -((u ^ 2 + α) ^ 2)) (-(4 * x 0 * (x 0 ^ 2 + α))) (x 0) := by
    have hinner : HasDerivAt (fun u : ℝ => u ^ 2 + α) (2 * x 0) (x 0) := by
      convert ((hasDerivAt_id' (x 0)).pow 2).add_const α using 1; ring
    convert (hinner.pow 2).neg using 1; ring
  rw [hfn, pderiv_coord4 _ 0 c x hd.differentiableAt, hd.deriv]

set_option maxHeartbeats 1000000 in
private lemma pderiv_gER_22 (α : ℝ) (c : Fin 4) (x : Point 4) :
    pderiv (fun z => gER α z 2 2) c x =
      if c = 0 then -(4 * x 0 * (x 0 ^ 2 + α) * Real.sin (x 1) ^ 2)
      else if c = 1 then -((x 0 ^ 2 + α) ^ 2 * (2 * Real.sin (x 1) * Real.cos (x 1)))
      else 0 := by
  have hfn : (fun z => gER α z 2 2) =
      fun z => (fun w => gER α w 1 1) z * (fun w => Real.sin (w 1) ^ 2) z := by
    funext z; simp [gER]
  have hd_g11 : DifferentiableAt ℝ (fun w => gER α w 1 1) x := by
    have h1 : (fun w => gER α w 1 1) = fun w => (fun u : ℝ => -((u ^ 2 + α) ^ 2)) (w 0) := by
      funext w; simp [gER]
    rw [h1]
    exact diff_coord4 _ 0 x ((((differentiableAt_id.pow 2).add_const α).pow 2).neg)
  have hd_s2 : HasDerivAt (fun θ : ℝ => Real.sin θ ^ 2) (2 * Real.sin (x 1) * Real.cos (x 1)) (x 1) := by
    convert (Real.hasDerivAt_sin (x 1)).pow 2 using 1; ring
  rw [hfn, pderiv_mul4 hd_g11 (diff_coord4 _ 1 x hd_s2.differentiableAt),
    pderiv_gER_11 α c x, pderiv_coord4 _ 1 c x hd_s2.differentiableAt, hd_s2.deriv]
  simp only [gER, Matrix.diagonal_apply, Matrix.cons_val_one, Matrix.head_cons]
  induction c using fin4_cases <;> simp

private lemma pderiv_gER_33 (α : ℝ) (c : Fin 4) (x : Point 4) (hα : 0 < α) :
    pderiv (fun z => gER α z 3 3) c x =
      if c = 0 then 2 * α * x 0 / (x 0 ^ 2 + α) ^ 2 else 0 := by
  have hrne : x 0 ^ 2 + α ≠ 0 := (erRadius_pos hα).ne'
  have hfn : (fun z => gER α z 3 3) = fun z => (fun u : ℝ => u ^ 2 / (u ^ 2 + α)) (z 0) := by
    funext z; simp [gER]
  have hnum : HasDerivAt (fun u : ℝ => u ^ 2) (2 * x 0) (x 0) := by
    convert (hasDerivAt_id' (x 0)).pow 2 using 1; ring
  have hden : HasDerivAt (fun u : ℝ => u ^ 2 + α) (2 * x 0) (x 0) := by
    convert hnum.add_const α using 1
  have hq := hnum.div hden hrne
  have hq' : HasDerivAt (fun u : ℝ => u ^ 2 / (u ^ 2 + α)) (2 * α * x 0 / (x 0 ^ 2 + α) ^ 2) (x 0) := by
    convert hq using 1; field_simp [hrne]; ring
  rw [hfn, pderiv_coord4 _ 0 c x hq'.differentiableAt, hq'.deriv]

private lemma pderiv_gER_off (α : ℝ) {μ ν : Fin 4} (hne : μ ≠ ν) (c : Fin 4) (x : Point 4) :
    pderiv (fun z => gER α z μ ν) c x = 0 := by
  have hfn : (fun z => gER α z μ ν) = fun _ => (0 : ℝ) := by
    funext z; simp [gER, Matrix.diagonal_apply_ne _ hne]
  rw [hfn, pderiv_const]

/-- Flat `if`-chain closed-form Christoffel symbols `Γ^σ_{μν}` of the Einstein–Rosen bridge metric `gER α`. -/
private noncomputable def chrER (α : ℝ) (μ ν σ : Fin 4) (x : Point 4) : ℝ :=
  if σ = 0 ∧ μ = 0 ∧ ν = 0 then x 0 / (x 0 ^ 2 + α)
  else if σ = 0 ∧ μ = 1 ∧ ν = 1 then -(x 0 / 2)
  else if σ = 0 ∧ μ = 2 ∧ ν = 2 then -(x 0 * Real.sin (x 1) ^ 2 / 2)
  else if σ = 0 ∧ μ = 3 ∧ ν = 3 then α * x 0 / (4 * (x 0 ^ 2 + α) ^ 3)
  else if (σ = 1 ∧ ((μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0))) ∨
          (σ = 2 ∧ ((μ = 0 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 0))) then 2 * x 0 / (x 0 ^ 2 + α)
  else if σ = 1 ∧ μ = 2 ∧ ν = 2 then -(Real.sin (x 1) * Real.cos (x 1))
  else if σ = 2 ∧ ((μ = 1 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 1)) then Real.cos (x 1) / Real.sin (x 1)
  else if σ = 3 ∧ ((μ = 0 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 0)) then α / (x 0 * (x 0 ^ 2 + α))
  else 0

private lemma christoffel2_gER_eq (α : ℝ) (x : Point 4) (hch : erChart α x) (μ ν σ : Fin 4) :
    christoffel2 (gER α) μ ν σ x = chrER α μ ν σ x := by
  rcases hch with ⟨hα, hu, hs⟩
  have hrne : x 0 ^ 2 + α ≠ 0 := (erRadius_pos hα).ne'
  unfold christoffel2 christoffel1
  rw [invMetric_gER_eq ⟨hα, hu, hs⟩, Fin.sum_univ_four]
  induction σ using fin4_cases <;> induction μ using fin4_cases <;> induction ν using fin4_cases <;>
    simp only [gERInv, chrER, Matrix.diagonal_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.reduceEq, ne_eq, not_false_eq_true, reduceCtorEq,
      zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub,
      pderiv_gER_00 α _ x, pderiv_gER_11 α _ x, pderiv_gER_22 α _ x, pderiv_gER_33 α _ x hα,
      pderiv_gER_off α (by decide : (0 : Fin 4) ≠ 1) _ x,
      pderiv_gER_off α (by decide : (0 : Fin 4) ≠ 2) _ x,
      pderiv_gER_off α (by decide : (0 : Fin 4) ≠ 3) _ x,
      pderiv_gER_off α (by decide : (1 : Fin 4) ≠ 0) _ x,
      pderiv_gER_off α (by decide : (1 : Fin 4) ≠ 2) _ x,
      pderiv_gER_off α (by decide : (1 : Fin 4) ≠ 3) _ x,
      pderiv_gER_off α (by decide : (2 : Fin 4) ≠ 0) _ x,
      pderiv_gER_off α (by decide : (2 : Fin 4) ≠ 1) _ x,
      pderiv_gER_off α (by decide : (2 : Fin 4) ≠ 3) _ x,
      pderiv_gER_off α (by decide : (3 : Fin 4) ≠ 0) _ x,
      pderiv_gER_off α (by decide : (3 : Fin 4) ≠ 1) _ x,
      pderiv_gER_off α (by decide : (3 : Fin 4) ≠ 2) _ x,
      ↓reduceIte] <;>
    simp only [and_self, and_false, false_and, and_true, true_and, or_self, or_false, false_or,
      true_or, or_true, ite_true, ite_false] <;>
    (field_simp [hrne, hu, hs]; try ring)

private lemma christoffel2_gER_eventuallyEq (α : ℝ) (x : Point 4) (hch : erChart α x) (μ ν σ : Fin 4) :
    christoffel2 (gER α) μ ν σ =ᶠ[𝓝 x] chrER α μ ν σ := by
  filter_upwards [(isOpen_erChart α).mem_nhds hch] with z hz
  exact christoffel2_gER_eq α z hz μ ν σ

private noncomputable def pchrER_tr (α : ℝ) (u v s : Fin 4) (x : Point 4) : ℝ :=
  if s = 0 ∧ u = 0 ∧ v = 0 then (α - x 0 ^ 2) / (x 0 ^ 2 + α) ^ 2
  else if (s = 1 ∧ u = 0 ∧ v = 0) ∨ (s = 2 ∧ u = 0 ∧ v = 0) then
    2 * (α - x 0 ^ 2) / (x 0 ^ 2 + α) ^ 2
  else if s = 2 ∧ u = 1 ∧ v = 1 then -(1 / Real.sin (x 1) ^ 2)
  else if s = 3 ∧ u = 0 ∧ v = 0 then
    -(α * (3 * x 0 ^ 2 + α) / (x 0 ^ 2 * (x 0 ^ 2 + α) ^ 2))
  else 0

private lemma pderiv_chrER_tr_eq (α : ℝ) (x : Point 4) (hch : erChart α x) (u v s : Fin 4) :
    pderiv (chrER α u s s) v x = pchrER_tr α u v s x := by
  rcases hch with ⟨hα, hu, hs⟩
  have hrne : x 0 ^ 2 + α ≠ 0 := (erRadius_pos hα).ne'
  have hd_u_div : HasDerivAt (fun t : ℝ => t / (t ^ 2 + α)) ((α - x 0 ^ 2) / (x 0 ^ 2 + α) ^ 2) (x 0) := by
    have hq := (hasDerivAt_id' (x 0)).div
      (by convert (hasDerivAt_pow 2 (x 0)).add_const α using 1) hrne
    convert hq using 1; field_simp [hrne]; ring
  have hd_2u_div : HasDerivAt (fun t : ℝ => 2 * t / (t ^ 2 + α)) (2 * (α - x 0 ^ 2) / (x 0 ^ 2 + α) ^ 2) (x 0) := by
    have hnum : HasDerivAt (fun t : ℝ => 2 * t) 2 (x 0) := by
      simpa using (hasDerivAt_id' (x 0)).const_mul 2
    have hden : HasDerivAt (fun t : ℝ => t ^ 2 + α) (2 * x 0) (x 0) := by
      convert (hasDerivAt_pow 2 (x 0)).add_const α using 1; ring
    convert hnum.div hden hrne using 1; field_simp [hrne]; ring
  have hd_cot : HasDerivAt (fun θ : ℝ => Real.cos θ / Real.sin θ) (-(1 / Real.sin (x 1) ^ 2)) (x 1) := by
    convert (Real.hasDerivAt_cos (x 1)).div (Real.hasDerivAt_sin (x 1)) hs using 1
    field_simp [hs]; (try rw [Real.cos_sq']); ring
  have hd_300 : HasDerivAt (fun t : ℝ => α / (t * (t ^ 2 + α)))
      (-(α * (3 * x 0 ^ 2 + α) / (x 0 ^ 2 * (x 0 ^ 2 + α) ^ 2))) (x 0) := by
    have hden : HasDerivAt (fun t : ℝ => t * (t ^ 2 + α)) (3 * x 0 ^ 2 + α) (x 0) := by
      have ht : HasDerivAt (fun t : ℝ => t ^ 2 + α) (2 * x 0) (x 0) := by
        convert (hasDerivAt_pow 2 (x 0)).add_const α using 1; ring
      convert (hasDerivAt_id' (x 0)).mul ht using 1; ring
    convert (hasDerivAt_const (x 0) α).div hden (mul_ne_zero hu hrne) using 1
    field_simp [hu, hrne]; ring
  induction s using fin4_cases <;> induction u using fin4_cases <;> induction v using fin4_cases <;>
    (change pderiv (fun z : Point 4 => chrER α _ _ _ z) _ x = _;
     simp only [chrER, pchrER_tr, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      and_true, true_and, or_self, or_false, false_or, true_or, or_true, ite_true, ite_false, pderiv_const]) <;>
    first
    | rfl
    | (rw [pderiv_coord4 (fun t : ℝ => t / (t ^ 2 + α)) 0 _ x hd_u_div.differentiableAt, hd_u_div.deriv]; simp)
    | (rw [pderiv_coord4 (fun t : ℝ => 2 * t / (t ^ 2 + α)) 0 _ x hd_2u_div.differentiableAt, hd_2u_div.deriv]; simp)
    | (rw [pderiv_coord4 (fun θ : ℝ => Real.cos θ / Real.sin θ) 1 _ x hd_cot.differentiableAt, hd_cot.deriv]; simp)
    | (rw [pderiv_coord4 (fun t : ℝ => α / (t * (t ^ 2 + α))) 0 _ x hd_300.differentiableAt, hd_300.deriv]; simp)

private noncomputable def pchrER_div (α : ℝ) (u v s : Fin 4) (x : Point 4) : ℝ :=
  if s = 0 ∧ u = 0 ∧ v = 0 then (α - x 0 ^ 2) / (x 0 ^ 2 + α) ^ 2
  else if s = 0 ∧ u = 1 ∧ v = 1 then -(1 / 2 : ℝ)
  else if s = 0 ∧ u = 2 ∧ v = 2 then -(Real.sin (x 1) ^ 2 / 2)
  else if s = 0 ∧ u = 3 ∧ v = 3 then α * (α - 5 * x 0 ^ 2) / (4 * (x 0 ^ 2 + α) ^ 4)
  else if s = 1 ∧ u = 2 ∧ v = 2 then -(Real.cos (x 1) ^ 2 - Real.sin (x 1) ^ 2)
  else 0

private lemma pderiv_chrER_div_eq (α : ℝ) (x : Point 4) (hch : erChart α x) (u v s : Fin 4) :
    pderiv (chrER α u v s) s x = pchrER_div α u v s x := by
  rcases hch with ⟨hα, hu, hs⟩
  have hrne : x 0 ^ 2 + α ≠ 0 := (erRadius_pos hα).ne'
  have hd_u_div : HasDerivAt (fun t : ℝ => t / (t ^ 2 + α)) ((α - x 0 ^ 2) / (x 0 ^ 2 + α) ^ 2) (x 0) := by
    have hq := (hasDerivAt_id' (x 0)).div
      (by convert (hasDerivAt_pow 2 (x 0)).add_const α using 1; try ring1) hrne
    convert hq using 1; field_simp [hrne]; ring
  have hd_2u_div : HasDerivAt (fun t : ℝ => 2 * t / (t ^ 2 + α)) (2 * (α - x 0 ^ 2) / (x 0 ^ 2 + α) ^ 2) (x 0) := by
    have hnum : HasDerivAt (fun t : ℝ => 2 * t) 2 (x 0) := by
      simpa using (hasDerivAt_id' (x 0)).const_mul 2
    have hden : HasDerivAt (fun t : ℝ => t ^ 2 + α) (2 * x 0) (x 0) := by
      convert (hasDerivAt_pow 2 (x 0)).add_const α using 1; ring
    convert hnum.div hden hrne using 1; field_simp [hrne]; ring
  have hd_cot : HasDerivAt (fun θ : ℝ => Real.cos θ / Real.sin θ) (-(1 / Real.sin (x 1) ^ 2)) (x 1) := by
    convert (Real.hasDerivAt_cos (x 1)).div (Real.hasDerivAt_sin (x 1)) hs using 1
    field_simp [hs]; (try rw [Real.cos_sq']); ring
  have hd_300 : HasDerivAt (fun t : ℝ => α / (t * (t ^ 2 + α)))
      (-(α * (3 * x 0 ^ 2 + α) / (x 0 ^ 2 * (x 0 ^ 2 + α) ^ 2))) (x 0) := by
    have hden : HasDerivAt (fun t : ℝ => t * (t ^ 2 + α)) (3 * x 0 ^ 2 + α) (x 0) := by
      have ht : HasDerivAt (fun t : ℝ => t ^ 2 + α) (2 * x 0) (x 0) := by
        convert (hasDerivAt_pow 2 (x 0)).add_const α using 1; ring
      convert (hasDerivAt_id' (x 0)).mul ht using 1; ring
    convert (hasDerivAt_const (x 0) α).div hden (mul_ne_zero hu hrne) using 1
    field_simp [hu, hrne]; ring
  have hd_half : HasDerivAt (fun t : ℝ => -(t / 2)) (-(1 / 2 : ℝ)) (x 0) := by
    convert ((hasDerivAt_id' (x 0)).div_const 2).neg using 1
  have hd_s2 : DifferentiableAt ℝ (fun θ : ℝ => Real.sin θ ^ 2) (x 1) :=
    ((Real.hasDerivAt_sin (x 1)).pow 2).differentiableAt
  have hd_330 : HasDerivAt (fun t : ℝ => α * t / (4 * (t ^ 2 + α) ^ 3))
      (α * (α - 5 * x 0 ^ 2) / (4 * (x 0 ^ 2 + α) ^ 4)) (x 0) := by
    have hnum : HasDerivAt (fun t : ℝ => α * t) α (x 0) := by
      simpa using (hasDerivAt_id' (x 0)).const_mul α
    have hden : HasDerivAt (fun t : ℝ => 4 * (t ^ 2 + α) ^ 3) (24 * x 0 * (x 0 ^ 2 + α) ^ 2) (x 0) := by
      have ht : HasDerivAt (fun t : ℝ => t ^ 2 + α) (2 * x 0) (x 0) := by
        convert (hasDerivAt_pow 2 (x 0)).add_const α using 1; ring
      convert (ht.pow 3).const_mul 4 using 1; ring
    convert hnum.div hden (mul_ne_zero (by norm_num) (pow_ne_zero 3 hrne)) using 1
    field_simp [hrne]; ring
  have hd_122 : HasDerivAt (fun θ : ℝ => -(Real.sin θ * Real.cos θ))
      (-(Real.cos (x 1) ^ 2 - Real.sin (x 1) ^ 2)) (x 1) := by
    convert ((Real.hasDerivAt_sin (x 1)).mul (Real.hasDerivAt_cos (x 1))).neg using 1; ring
  induction s using fin4_cases <;> induction u using fin4_cases <;> induction v using fin4_cases <;>
    (change pderiv (fun z : Point 4 => chrER α _ _ _ z) _ x = _;
     simp only [chrER, pchrER_div, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
      and_true, true_and, or_self, or_false, false_or, true_or, or_true, ite_true, ite_false, pderiv_const]) <;>
    first
    | rfl
    | (rw [pderiv_coord4 (fun t : ℝ => t / (t ^ 2 + α)) 0 _ x hd_u_div.differentiableAt, hd_u_div.deriv]; simp)
    | (rw [pderiv_coord4 (fun t : ℝ => 2 * t / (t ^ 2 + α)) 0 _ x hd_2u_div.differentiableAt, hd_2u_div.deriv]; simp)
    | (rw [pderiv_coord4 (fun θ : ℝ => Real.cos θ / Real.sin θ) 1 _ x hd_cot.differentiableAt, hd_cot.deriv]; simp)
    | (rw [pderiv_coord4 (fun t : ℝ => α / (t * (t ^ 2 + α))) 0 _ x hd_300.differentiableAt, hd_300.deriv]; simp)
    | (rw [pderiv_coord4 (fun t : ℝ => -(t / 2)) 0 _ x hd_half.differentiableAt, hd_half.deriv]; simp)
    | (have hfn : (fun z : Point 4 => -(z 0 * Real.sin (z 1) ^ 2 / 2)) =
          fun z => (fun t : ℝ => -(t / 2)) (z 0) * (fun θ : ℝ => Real.sin θ ^ 2) (z 1) := by
        funext z; ring
       rw [hfn, pderiv_mul4 (diff_coord4 _ 0 x hd_half.differentiableAt) (diff_coord4 _ 1 x hd_s2),
         pderiv_coord4 _ 0 _ x hd_half.differentiableAt, pderiv_coord4 _ 1 _ x hd_s2, hd_half.deriv]
       simp; ring)
    | (rw [pderiv_coord4 (fun t : ℝ => α * t / (4 * (t ^ 2 + α) ^ 3)) 0 _ x hd_330.differentiableAt, hd_330.deriv]; simp)
    | (rw [pderiv_coord4 (fun θ : ℝ => -(Real.sin θ * Real.cos θ)) 1 _ x hd_122.differentiableAt, hd_122.deriv]; simp)

private lemma ricci_gER_row (α : ℝ) (x : Point 4) (hch : erChart α x) (μ ν : Fin 4) :
    ricci (gER α) x μ ν =
      ∑ ρ : Fin 4,
        (-pchrER_div α μ ν ρ x + pchrER_tr α μ ν ρ x +
          ∑ a : Fin 4, chrER α μ ρ a x * chrER α a ν ρ x -
          ∑ a : Fin 4, chrER α μ ν a x * chrER α a ρ ρ x) := by
  unfold ricci riemann
  refine Finset.sum_congr rfl fun ρ _ => ?_
  have h1 := pderiv_congr_nhds (c := ρ) (christoffel2_gER_eventuallyEq α x hch μ ν ρ)
  have h2 := pderiv_congr_nhds (c := ν) (christoffel2_gER_eventuallyEq α x hch μ ρ ρ)
  rw [h1, h2, pderiv_chrER_div_eq α x hch μ ν ρ, pderiv_chrER_tr_eq α x hch μ ν ρ]
  simp only [christoffel2_gER_eq α x hch]

private lemma ricci_gER_eq_zero (α : ℝ) (x : Point 4) (hch : erChart α x) (μ ν : Fin 4) :
    ricci (gER α) x μ ν = 0 := by
  rcases hch with ⟨hα, hu, hs⟩
  have hrne : x 0 ^ 2 + α ≠ 0 := (erRadius_pos hα).ne'
  rw [ricci_gER_row α x ⟨hα, hu, hs⟩ μ ν]
  induction μ using fin4_cases <;> induction ν using fin4_cases <;>
    simp only [Fin.sum_univ_four, chrER, pchrER_tr, pchrER_div,
      Fin.isValue, Fin.reduceEq,
      and_self, and_false, false_and, or_self, or_false, false_or, true_or, or_true, ↓reduceIte,
      zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero,
      neg_add_cancel, add_neg_cancel, sub_self] <;>
    (try (field_simp [hrne, hu, hs]; (try rw [Real.cos_sq']); ring))

theorem eqEinsteinRosenVacuumAndThroat : EqEinsteinRosenVacuumAndThroat := by
  refine ⟨?_, ?_, ?_⟩
  · intro α x hch
    have hric : ∀ μ ν : Fin 4, ricci (gER α) x μ ν = 0 := ricci_gER_eq_zero α x hch
    have hscal : ricciScalar (gER α) x = 0 := by
      unfold ricciScalar
      simp only [hric, mul_zero, Finset.sum_const_zero]
    have hein : ∀ μ ν : Fin 4, einsteinTensor (gER α) x μ ν = 0 := by
      intro μ ν
      unfold einsteinTensor
      rw [hric μ ν, hscal]
      ring
    exact ⟨hric, hscal, hein⟩
  · intro α u hα
    have hle : α ^ 2 ≤ (u ^ 2 + α) ^ 2 := by
      have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
      nlinarith
    refine ⟨mul_le_mul_of_nonneg_left hle (by positivity), ?_⟩
    constructor
    · intro heq
      have hsq : (u ^ 2 + α) ^ 2 = α ^ 2 := by
        have hpi : 4 * Real.pi ≠ 0 := mul_ne_zero (by norm_num) Real.pi_ne_zero
        unfold erSphereArea at heq
        exact mul_left_cancel₀ hpi heq
      have hsum : u ^ 2 + α = α := by
        nlinarith [erRadius_pos (u := u) hα, hα]
      have hu2 : u ^ 2 = 0 := by linarith
      exact sq_eq_zero_iff.mp hu2
    · intro hu; subst hu; simp [erSphereArea]
  · intro α hα
    have hderiv1 : ∀ u : ℝ, deriv (erSphereArea α) u = 16 * Real.pi * u * (u ^ 2 + α) := by
      intro u
      have hu : HasDerivAt (fun t : ℝ => t ^ 2 + α) (2 * u) u := by
        convert ((hasDerivAt_id' u).pow 2).add_const α using 1; ring
      have hA : HasDerivAt (erSphereArea α) (16 * Real.pi * u * (u ^ 2 + α)) u := by
        unfold erSphereArea
        convert (hu.pow 2).const_mul (4 * Real.pi) using 1; ring
      exact hA.deriv
    have hderiv_fn : deriv (erSphereArea α) = fun u => 16 * Real.pi * u * (u ^ 2 + α) :=
      funext hderiv1
    have hd0 : deriv (erSphereArea α) 0 = 0 := by
      rw [hderiv1 0]; ring
    have hd2_at : HasDerivAt (fun u => 16 * Real.pi * u * (u ^ 2 + α)) (16 * Real.pi * α) 0 := by
      have hlin : HasDerivAt (fun u : ℝ => 16 * Real.pi * u) (16 * Real.pi) 0 := by
        simpa using (hasDerivAt_id' (0 : ℝ)).const_mul (16 * Real.pi)
      have hquad : HasDerivAt (fun u : ℝ => u ^ 2 + α) 0 0 := by
        convert ((hasDerivAt_id' (0 : ℝ)).pow 2).add_const α using 1; ring
      convert hlin.mul hquad using 1; ring
    have hd2 : deriv (deriv (erSphereArea α)) 0 = 16 * Real.pi * α := by
      rw [hderiv_fn]; exact hd2_at.deriv
    exact ⟨hd0, hd2, by rw [hd2]; positivity⟩

/-! ## 4. Global Kruskal–Szekeres map and the light-cone lemma (setting of Fuller–Wheeler non-traversability) -/

set_option maxHeartbeats 1000000 in
private lemma abs_sinh_lt_cosh (t : ℝ) : |Real.sinh t| < Real.cosh t := by
  have hc : 0 < Real.cosh t := Real.cosh_pos t
  have hsq : |Real.sinh t| ^ 2 < Real.cosh t ^ 2 := by
    rw [sq_abs]
    linarith [Real.cosh_sq_sub_sinh_sq t]
  nlinarith [abs_nonneg (Real.sinh t)]

set_option maxHeartbeats 1000000 in
theorem eqEinsteinRosenKruskalNonTraversable : EqEinsteinRosenKruskalNonTraversable := by
  refine ⟨?_, ?_⟩
  · intro α x hα
    have hsq_rt : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
    have hrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
    have hrt_ne : Real.sqrt α ≠ 0 := hrt_pos.ne'
    have hα_ne : α ≠ 0 := hα.ne'
    have hr_pos : 0 < x 0 ^ 2 + α := erRadius_pos hα
    have hr_ne : x 0 ^ 2 + α ≠ 0 := hr_pos.ne'
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · dsimp [erKruskalMap, kruskalImplicit]
      set r := x 0 ^ 2 + α
      set S := (x 0 / Real.sqrt α) * Real.exp (r / (2 * α))
      have hcs : Real.cosh (x 3 / (2 * α)) ^ 2 - Real.sinh (x 3 / (2 * α)) ^ 2 = 1 :=
        Real.cosh_sq_sub_sinh_sq _
      have hexp : Real.exp (r / (2 * α)) ^ 2 = Real.exp (r / α) := by
        rw [← Real.exp_nat_mul]; congr 1; ring
      calc (S * Real.cosh (x 3 / (2 * α))) ^ 2 - (S * Real.sinh (x 3 / (2 * α))) ^ 2
        _ = S ^ 2 * (Real.cosh (x 3 / (2 * α)) ^ 2 - Real.sinh (x 3 / (2 * α)) ^ 2) := by ring
        _ = S ^ 2 := by rw [hcs, mul_one]
        _ = (x 0 ^ 2 / α) * Real.exp (r / α) := by
          dsimp [S]; rw [mul_pow, div_pow, hsq_rt, hexp]
        _ = (r / α - 1) * Real.exp (r / α) := by
          congr 1; dsimp [r]; field_simp [hα_ne]; ring
    · intro a μ
      have hS_deriv : HasDerivAt
          (fun u : ℝ => (u / Real.sqrt α) * Real.exp ((u ^ 2 + α) / (2 * α)))
          (((x 0 ^ 2 + α) / (α * Real.sqrt α)) * Real.exp ((x 0 ^ 2 + α) / (2 * α))) (x 0) := by
        have h1 : HasDerivAt (fun u : ℝ => u / Real.sqrt α) (1 / Real.sqrt α) (x 0) := by
          simpa using (hasDerivAt_id' (x 0)).div_const (Real.sqrt α)
        have h2arg : HasDerivAt (fun u : ℝ => (u ^ 2 + α) / (2 * α)) (x 0 / α) (x 0) := by
          have ha : HasDerivAt (fun u : ℝ => u ^ 2 + α) (2 * x 0) (x 0) := by
            convert ((hasDerivAt_id' (x 0)).pow 2).add_const α using 1; ring
          convert ha.div_const (2 * α) using 1; field_simp [hα_ne]
        have h2 := h2arg.exp
        convert h1.mul h2 using 1
        field_simp [hα_ne, hrt_ne]; ring
      have hc_deriv : HasDerivAt (fun t : ℝ => Real.cosh (t / (2 * α)))
          (Real.sinh (x 3 / (2 * α)) * (1 / (2 * α))) (x 3) := by
        have hlin : HasDerivAt (fun t : ℝ => t / (2 * α)) (1 / (2 * α)) (x 3) := by
          simpa using (hasDerivAt_id' (x 3)).div_const (2 * α)
        exact (Real.hasDerivAt_cosh (x 3 / (2 * α))).comp (x 3) hlin
      have hs_deriv : HasDerivAt (fun t : ℝ => Real.sinh (t / (2 * α)))
          (Real.cosh (x 3 / (2 * α)) * (1 / (2 * α))) (x 3) := by
        have hlin : HasDerivAt (fun t : ℝ => t / (2 * α)) (1 / (2 * α)) (x 3) := by
          simpa using (hasDerivAt_id' (x 3)).div_const (2 * α)
        exact (Real.hasDerivAt_sinh (x 3 / (2 * α))).comp (x 3) hlin
      induction a using fin4_cases
      · have hfn : (fun z => erKruskalMap α z 0) =
            fun z => (fun w => (w 0 / Real.sqrt α) * Real.exp ((w 0 ^ 2 + α) / (2 * α))) z *
              (fun w => Real.cosh (w 3 / (2 * α))) z := rfl
        rw [hfn, pderiv_mul4 (diff_coord4 _ 0 x hS_deriv.differentiableAt)
            (diff_coord4 _ 3 x hc_deriv.differentiableAt),
          pderiv_coord4 _ 0 μ x hS_deriv.differentiableAt,
          pderiv_coord4 _ 3 μ x hc_deriv.differentiableAt,
          hS_deriv.deriv, hc_deriv.deriv]
        induction μ using fin4_cases <;> simp [erKruskalJac, Matrix.of_apply] <;> ring
      · have hfn : (fun z => erKruskalMap α z 1) = fun z => (fun t : ℝ => t) (z 1) := rfl
        rw [hfn, pderiv_coord4 (fun t : ℝ => t) 1 μ x differentiableAt_id, deriv_id'']
        induction μ using fin4_cases <;> simp [erKruskalJac, Matrix.of_apply]
      · have hfn : (fun z => erKruskalMap α z 2) = fun z => (fun t : ℝ => t) (z 2) := rfl
        rw [hfn, pderiv_coord4 (fun t : ℝ => t) 2 μ x differentiableAt_id, deriv_id'']
        induction μ using fin4_cases <;> simp [erKruskalJac, Matrix.of_apply]
      · have hfn : (fun z => erKruskalMap α z 3) =
            fun z => (fun w => (w 0 / Real.sqrt α) * Real.exp ((w 0 ^ 2 + α) / (2 * α))) z *
              (fun w => Real.sinh (w 3 / (2 * α))) z := rfl
        rw [hfn, pderiv_mul4 (diff_coord4 _ 0 x hS_deriv.differentiableAt)
            (diff_coord4 _ 3 x hs_deriv.differentiableAt),
          pderiv_coord4 _ 0 μ x hS_deriv.differentiableAt,
          pderiv_coord4 _ 3 μ x hs_deriv.differentiableAt,
          hS_deriv.deriv, hs_deriv.deriv]
        induction μ using fin4_cases <;> simp [erKruskalJac, Matrix.of_apply] <;> ring
    · have hexp_canc :
          Real.exp (-((x 0 ^ 2 + α) / α)) * Real.exp ((x 0 ^ 2 + α) / (2 * α)) *
            Real.exp ((x 0 ^ 2 + α) / (2 * α)) = 1 := by
        rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]
        have hz : -((x 0 ^ 2 + α) / α) + ((x 0 ^ 2 + α) / (2 * α) + (x 0 ^ 2 + α) / (2 * α)) = 0 := by
          field_simp [hα_ne]; ring
        rw [hz, Real.exp_zero]
      have hcs : Real.cosh (x 3 / (2 * α)) ^ 2 - Real.sinh (x 3 / (2 * α)) ^ 2 = 1 :=
        Real.cosh_sq_sub_sinh_sq _
      ext i j
      induction i using fin4_cases <;> induction j using fin4_cases <;>
        (simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
          Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_four,
          erKruskalJac, gKruskal, gER, kruskalFactor,
          Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add];
         try ring1)
      · set r := x 0 ^ 2 + α
        set ch := Real.cosh (x 3 / (2 * α))
        set sh := Real.sinh (x 3 / (2 * α))
        set E2 := Real.exp (r / (2 * α))
        have hstep :
            r / (α * Real.sqrt α) * E2 * ch * -(4 * α ^ 3 / r * Real.exp (-(r / α))) *
                (r / (α * Real.sqrt α) * E2 * ch) +
              r / (α * Real.sqrt α) * E2 * sh * (4 * α ^ 3 / r * Real.exp (-(r / α))) *
                (r / (α * Real.sqrt α) * E2 * sh) =
            -(4 * r * (Real.exp (-(r / α)) * E2 * E2) * (ch ^ 2 - sh ^ 2) * (α / (Real.sqrt α) ^ 2)) := by
          field_simp [hα_ne, hr_ne, hrt_ne]; ring
        rw [hstep, hexp_canc, hcs, hsq_rt, div_self hα_ne]
        ring
      · set r := x 0 ^ 2 + α
        set ch := Real.cosh (x 3 / (2 * α))
        set sh := Real.sinh (x 3 / (2 * α))
        set E2 := Real.exp (r / (2 * α))
        have hstep :
            x 0 / Real.sqrt α * E2 / (2 * α) * sh * -(4 * α ^ 3 / r * Real.exp (-(r / α))) *
                (x 0 / Real.sqrt α * E2 / (2 * α) * sh) +
              x 0 / Real.sqrt α * E2 / (2 * α) * ch * (4 * α ^ 3 / r * Real.exp (-(r / α))) *
                (x 0 / Real.sqrt α * E2 / (2 * α) * ch) =
            (x 0 ^ 2 / r) * (Real.exp (-(r / α)) * E2 * E2) * (ch ^ 2 - sh ^ 2) * (α / (Real.sqrt α) ^ 2) := by
          field_simp [hα_ne, hr_ne, hrt_ne]; ring
        rw [hstep, hexp_canc, hcs, hsq_rt, div_self hα_ne]
        ring
    · intro hx0
      have hrt_sub : Real.sqrt ((x 0 ^ 2 + α) / α - 1) = x 0 / Real.sqrt α := by
        have h1 : (x 0 ^ 2 + α) / α - 1 = (x 0 / Real.sqrt α) ^ 2 := by
          rw [div_pow, hsq_rt]; field_simp [hα_ne]; ring
        rw [h1, Real.sqrt_sq (div_nonneg hx0.le hrt_pos.le)]
      refine ⟨?_, ?_⟩
      · ext i
        induction i using fin4_cases <;> simp [erKruskalMap, kruskalMapI, erToSchwMap, hrt_sub]
      · have hS_pos : 0 < (x 0 / Real.sqrt α) * Real.exp ((x 0 ^ 2 + α) / (2 * α)) :=
          mul_pos (div_pos hx0 hrt_pos) (Real.exp_pos _)
        have habs := abs_sinh_lt_cosh (x 3 / (2 * α))
        dsimp [erKruskalMap]
        rw [abs_mul, abs_of_pos hS_pos]
        exact mul_lt_mul_of_pos_left habs hS_pos
    · intro hx0
      simp [erKruskalMap, hx0]
    · intro hx0
      have hS_neg : (x 0 / Real.sqrt α) * Real.exp ((x 0 ^ 2 + α) / (2 * α)) < 0 :=
        mul_neg_of_neg_of_pos (div_neg_of_neg_of_pos hx0 hrt_pos) (Real.exp_pos _)
      have habs := abs_sinh_lt_cosh (x 3 / (2 * α))
      dsimp [erKruskalMap]
      rw [abs_mul, abs_of_neg hS_neg]
      nlinarith
  · intro X T s₀ s₁ hs hdiff hcausal hstart
    let f : ℝ → ℝ := fun s => X s + T s
    have hmono : MonotoneOn f (Icc s₀ s₁) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc s₀ s₁) ?_ ?_ ?_
      · exact fun s hs => ((hdiff s hs).1.add (hdiff s hs).2).continuousAt.continuousWithinAt
      · intro s hs
        have hmem : s ∈ Icc s₀ s₁ := interior_subset hs
        exact ((hdiff s hmem).1.add (hdiff s hmem).2).differentiableWithinAt
      · intro s hs
        have hmem : s ∈ Icc s₀ s₁ := interior_subset hs
        have hd := hdiff s hmem
        have hder : deriv f s = deriv X s + deriv T s := by
          change deriv (fun z => X z + T z) s = deriv X s + deriv T s
          exact deriv_add hd.1 hd.2
        have hc := (abs_le.mp (hcausal s hmem)).1
        linarith
    have hf0 : 0 < f s₀ := by
      have hT : -(T s₀) ≤ |T s₀| := neg_le_abs (T s₀)
      dsimp [f]; linarith
    have hf1 : f s₀ ≤ f s₁ := hmono (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs) hs
    have hpos1 : 0 < X s₁ + T s₁ := by dsimp [f] at hf0 hf1; linarith
    refine ⟨hpos1, ?_⟩
    intro hreg3
    have hT1 : T s₁ ≤ |T s₁| := le_abs_self (T s₁)
    linarith

end Einstein1935.EinsteinRosen
