import EinsteinFormal.EinsteinRosen1935.Statements76b
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Proofs for Einstein–Rosen (1935) Throat Degeneracy & Fixed-Time Spatial Embedding, leg 76b

Proves `eqEinsteinRosenThroatDegeneracyAndSliceEmbedding` of `Einstein1935.EinsteinRosen.Statements76b`.
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Einstein1935.EinsteinRosen

open Matrix Finset Set
open EinsteinFormal.Core

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) :
    ∀ i : Fin 3, P i := by
  intro i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := by
  intro i; fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma pderiv_coord3 (f : ℝ → ℝ) (i c : Fin 3) (x : Point 3) (hf : DifferentiableAt ℝ f (x i)) :
    pderiv (fun z : Point 3 => f (z i)) c x = if c = i then deriv f (x i) else 0 := by
  let pr : Point 3 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hcomp : HasFDerivAt (fun z : Point 3 => f (z i)) ((deriv f (x i)) • pr) x := by
    have h1 : HasFDerivAt (fun z : Point 3 => f (z i))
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

/-- Smooth bridge radial map `S(u) = (u / √α) exp((u² + α)/(2α))` is strictly increasing on all of `ℝ`
(including through the throat `u = 0`), hence globally injective. -/
private lemma bridgeS_strictMono {α : ℝ} (hα : 0 < α) :
    StrictMono (fun u : ℝ => (u / Real.sqrt α) * Real.exp ((u ^ 2 + α) / (2 * α))) := by
  have hsqrt : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hderiv : ∀ u : ℝ,
      HasDerivAt (fun t : ℝ => (t / Real.sqrt α) * Real.exp ((t ^ 2 + α) / (2 * α)))
        (((u ^ 2 + α) / (α * Real.sqrt α)) * Real.exp ((u ^ 2 + α) / (2 * α))) u := by
    intro u
    have h1 : HasDerivAt (fun t : ℝ => t / Real.sqrt α) (1 / Real.sqrt α) u :=
      (hasDerivAt_id' u).div_const (Real.sqrt α)
    have h2 : HasDerivAt (fun t : ℝ => Real.exp ((t ^ 2 + α) / (2 * α)))
        (Real.exp ((u ^ 2 + α) / (2 * α)) * (u / α)) u := by
      have hin : HasDerivAt (fun t : ℝ => (t ^ 2 + α) / (2 * α)) (u / α) u := by
        have hsq : HasDerivAt (fun t : ℝ => t ^ 2 + α) (2 * u) u := by
          convert ((hasDerivAt_id' u).pow 2).add_const α using 1; ring
        convert hsq.div_const (2 * α) using 1
        field_simp [hα.ne']
      exact hin.exp
    convert h1.mul h2 using 1
    have hsqα : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα.le
    field_simp [hα.ne', hsqrt.ne']
    ring
  refine strictMono_of_deriv_pos fun u => ?_
  rw [(hderiv u).deriv]
  have hpos1 : 0 < (u ^ 2 + α) / (α * Real.sqrt α) := by positivity
  have hpos2 : 0 < Real.exp ((u ^ 2 + α) / (2 * α)) := Real.exp_pos _
  exact mul_pos hpos1 hpos2

private lemma det4_corners (a b c d : ℝ) :
    (!![a, 0, 0, b;
        0, 1, 0, 0;
        0, 0, 1, 0;
        c, 0, 0, d] : Matrix (Fin 4) (Fin 4) ℝ).det = a * d - b * c := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_four, Fin.sum_univ_three, Fin.sum_univ_two,
    Matrix.submatrix_apply, Fin.succAbove]
  ring

private lemma erKruskalJac_det_formula {α : ℝ} (hα : 0 < α) (x : Point 4) :
    (erKruskalJac α x).det =
      (x 0 * (x 0 ^ 2 + α) / (2 * α ^ 3)) * Real.exp ((x 0 ^ 2 + α) / α) := by
  have hsqrt : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hsq : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
  set r := x 0 ^ 2 + α
  set u := x 0
  set t := x 3
  set e1 := Real.exp (r / (2 * α))
  set S := (u / Real.sqrt α) * e1
  set S' := (r / (α * Real.sqrt α)) * e1
  have hcsh : Real.cosh (t / (2 * α)) ^ 2 - Real.sinh (t / (2 * α)) ^ 2 = 1 :=
    Real.cosh_sq_sub_sinh_sq _
  have hexp : e1 * e1 = Real.exp (r / α) := by
    dsimp only [e1]
    rw [← Real.exp_add]
    congr 1
    ring
  have hdet : (erKruskalJac α x).det = S' * (S / (2 * α)) *
      (Real.cosh (t / (2 * α)) ^ 2 - Real.sinh (t / (2 * α)) ^ 2) := by
    dsimp only [erKruskalJac]
    rw [det4_corners]
    dsimp only [r, u, t, e1, S, S']
    ring
  rw [hdet, hcsh, mul_one]
  dsimp only [S', S]
  calc ((r / (α * Real.sqrt α)) * e1) * (((u / Real.sqrt α) * e1) / (2 * α))
      = (u * r / (2 * α ^ 2 * Real.sqrt α ^ 2)) * (e1 * e1) := by ring
    _ = (u * r / (2 * α ^ 3)) * Real.exp (r / α) := by
        rw [hsq, hexp]; ring

theorem eqEinsteinRosenThroatDegeneracyAndSliceEmbedding : EqEinsteinRosenThroatDegeneracyAndSliceEmbedding := by
  intro α hα
  have hsqrt : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα
  have hSmono := bridgeS_strictMono hα
  have hS_inj : Function.Injective (fun u : ℝ => (u / Real.sqrt α) * Real.exp ((u ^ 2 + α) / (2 * α))) :=
    hSmono.injective
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Exact 4D Jacobian determinant
    intro x
    exact erKruskalJac_det_formula hα x
  · -- 2. Det vanishes iff u = 0
    intro x
    rw [erKruskalJac_det_formula hα x]
    have hexp : Real.exp ((x 0 ^ 2 + α) / α) ≠ 0 := (Real.exp_pos _).ne'
    have hden : (2 * α ^ 3 : ℝ) ≠ 0 := by positivity
    have hr : x 0 ^ 2 + α ≠ 0 := by positivity
    rw [mul_eq_zero]
    simp only [hexp, or_false, div_eq_zero_iff, hden, or_false, mul_eq_zero, hr]
  · -- 3. Vanishing t-column at u = 0
    intro θ φ t
    dsimp only [erKruskalJac]
    simp
  · -- 4a. Explicit distinct preimages at u = 0 colliding under erKruskalMap
    intro θ φ t₁ t₂ hne
    refine ⟨?_, ?_⟩
    · intro heq
      have h3 : t₁ = t₂ := by simpa using congrFun heq 3
      exact hne h3
    · ext i; fin_cases i <;> simp [erKruskalMap]
  · -- 4b. Non-injectivity of erKruskalMap
    intro hinj
    have h01 : erKruskalMap α ![(0 : ℝ), 0, 0, 0] = erKruskalMap α ![0, 0, 0, 1] := by
      ext i; fin_cases i <;> simp [erKruskalMap]
    have heq := hinj h01
    have h3 : (0 : ℝ) = 1 := by simpa using congrFun heq 3
    norm_num at h3
  · -- 5. Fixed-t slice injectivity and 3D spatial embedding across the throat
    intro t₀
    have hcsh_pos : 0 < Real.cosh (t₀ / (2 * α)) := Real.cosh_pos _
    refine ⟨?_, ?_, ?_⟩
    · -- Set.InjOn on erFixedTimeSlice t₀
      intro x hx y hy hxy
      change x 3 = t₀ at hx
      change y 3 = t₀ at hy
      have h0 := congrFun hxy 0
      have h1 := congrFun hxy 1
      have h2 := congrFun hxy 2
      simp only [erKruskalMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        hx, hy, mul_eq_mul_right_iff, hcsh_pos.ne', or_false] at h0 h1 h2
      have hx0 : x 0 = y 0 := hS_inj h0
      ext i
      induction i using fin4_cases
      · exact hx0
      · exact h1
      · exact h2
      · rw [hx, hy]
    · -- Function.Injective (erSpatialMap α t₀)
      intro x y hxy
      have h0 := congrFun hxy 0
      have h1 := congrFun hxy 1
      have h2 := congrFun hxy 2
      simp only [erSpatialMap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        mul_eq_mul_right_iff, hcsh_pos.ne', or_false] at h0 h1 h2
      have hx0 : x 0 = y 0 := hS_inj h0
      ext i
      induction i using fin3_cases
      · exact hx0
      · exact h1
      · exact h2
    · -- Jacobian & determinant of erSpatialMap α t₀
      intro y
      refine ⟨?_, ?_⟩
      · intro a i
        induction a using fin3_cases
        · have hfn : (fun z : Point 3 => erSpatialMap α t₀ z 0) =
              fun z => (fun u : ℝ =>
                ((u / Real.sqrt α) * Real.exp ((u ^ 2 + α) / (2 * α))) *
                  Real.cosh (t₀ / (2 * α))) (z 0) := rfl
          have hd : HasDerivAt (fun u : ℝ =>
                ((u / Real.sqrt α) * Real.exp ((u ^ 2 + α) / (2 * α))) *
                  Real.cosh (t₀ / (2 * α)))
              (((y 0 ^ 2 + α) / (α * Real.sqrt α)) * Real.exp ((y 0 ^ 2 + α) / (2 * α)) *
                Real.cosh (t₀ / (2 * α))) (y 0) := by
            have h1 : HasDerivAt (fun t : ℝ => t / Real.sqrt α) (1 / Real.sqrt α) (y 0) :=
              (hasDerivAt_id' (y 0)).div_const (Real.sqrt α)
            have h2 : HasDerivAt (fun t : ℝ => Real.exp ((t ^ 2 + α) / (2 * α)))
                (Real.exp ((y 0 ^ 2 + α) / (2 * α)) * (y 0 / α)) (y 0) := by
              have hin : HasDerivAt (fun t : ℝ => (t ^ 2 + α) / (2 * α)) (y 0 / α) (y 0) := by
                have hsq : HasDerivAt (fun t : ℝ => t ^ 2 + α) (2 * y 0) (y 0) := by
                  convert ((hasDerivAt_id' (y 0)).pow 2).add_const α using 1; ring
                convert hsq.div_const (2 * α) using 1; field_simp [hα.ne']
              exact hin.exp
            convert (h1.mul h2).mul_const (Real.cosh (t₀ / (2 * α))) using 1
            have hsqα : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα.le
            field_simp [hα.ne', hsqrt.ne']
            ring
          rw [hfn, pderiv_coord3 _ 0 i y hd.differentiableAt, hd.deriv]
          induction i using fin3_cases <;> simp [erSpatialJac]
        · have hfn : (fun z : Point 3 => erSpatialMap α t₀ z 1) = fun z => (fun t : ℝ => t) (z 1) := rfl
          rw [hfn, pderiv_coord3 (fun t : ℝ => t) 1 i y differentiableAt_id, deriv_id'']
          induction i using fin3_cases <;> simp [erSpatialJac]
        · have hfn : (fun z : Point 3 => erSpatialMap α t₀ z 2) = fun z => (fun t : ℝ => t) (z 2) := rfl
          rw [hfn, pderiv_coord3 (fun t : ℝ => t) 2 i y differentiableAt_id, deriv_id'']
          induction i using fin3_cases <;> simp [erSpatialJac]
      · have hpos : 0 < ((y 0 ^ 2 + α) / (α * Real.sqrt α) * Real.exp ((y 0 ^ 2 + α) / (2 * α))) *
            Real.cosh (t₀ / (2 * α)) :=
          mul_pos (mul_pos (div_pos (by positivity) (mul_pos hα hsqrt)) (Real.exp_pos _))
            (Real.cosh_pos _)
        convert hpos using 1
        dsimp only [erSpatialJac]
        simp [Matrix.det_diagonal, Fin.prod_univ_three]

end Einstein1935.EinsteinRosen
