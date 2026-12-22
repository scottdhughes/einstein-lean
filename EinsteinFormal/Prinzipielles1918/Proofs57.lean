import EinsteinFormal.Core.ArithCongr
import EinsteinFormal.Prinzipielles1918.Statements57
import EinsteinFormal.Kosmologie1917.Proofs50
import EinsteinFormal.Grundlage1916.Proofs28
import EinsteinFormal.Nov1915.Proofs4
import EinsteinFormal.DeSitter1918.Proofs56b

/-!
# Proofs: *Prinzipielles zur allgemeinen Relativitätstheorie* (1918), leg 57

Proofs of the seven statements of `Statements57.lean`. Part F proves `eqNov243` (through leg 4's `solve_T`) and
`eqFn243` (through leg 28's `B44_eq_ricci` and leg 50's `eq13`); Part C the constant fields; Part V1 `field2_gSt`, the
field equation (2) for de Sitter's world in the chart `gSt`; Part V2 `eqVac243` from it; Part S `eqStatic243` and
`eqMuss244` from `eqFn243` and leg 50's `eq14`, `eqEnd152`.
-/

namespace Einstein1918.Prinzipielles

open Matrix Finset Filter Topology
open Einstein1915.Nov4 (Pt pd pd2 br ricci riem)

/-! ## Part F: `eqNov243`, `eqFn243`: (1) as (2a) of 25 November; footnote 1) of p. 243 -/

section PartF

theorem eqNov243 : EqNov243 := by
  intro g T κ x hκ hs hd
  obtain ⟨hsol, huniq⟩ := Einstein1915.Nov25.solve_T hd hs
    (ricci g) (Einstein1915.Nov25.T2a g κ) hκ (fun _ _ => rfl)
  constructor
  · exact huniq T
  · intro h μ ν
    simpa only [Einstein1915.Nov25.scal, h] using hsol μ ν

/-- Contracting the lowered matter tensor recovers its contravariant scalar. -/
theorem scal_lowT {g : Pt → Matrix (Fin 4) (Fin 4) ℝ}
    (T : Pt → Matrix (Fin 4) (Fin 4) ℝ) {x : Pt}
    (hs : ∀ μ ν, g x μ ν = g x ν μ) (hd : (g x).det ≠ 0) :
    Einstein1915.Nov25.scal g (lowT g T) x = Einstein1917.Kosmologie.scalM (g x) (T x) := by
  change (∑ ρ, ∑ σ, (g x)⁻¹ ρ σ * Einstein1917.Kosmologie.lowM (g x) (T x) ρ σ) = _
  calc
    _ = ∑ ρ, ∑ σ, Einstein1916.Grundlage.gup (g x) ρ σ *
        Einstein1917.Kosmologie.lowM (g x) (T x) ρ σ := by
      refine sum_congr rfl fun ρ _ => sum_congr rfl fun σ _ => ?_
      rw [Einstein1916.Grundlage.gup_apply, Einstein1915.Nov4.inv_symm hs σ ρ]
    _ = _ := Einstein1917.Kosmologie.sum_gup_low hd (T x)

theorem eqFn243 : EqFn243 := by
  intro g U T κ lam hU hC2 hs hneg y hy
  have hC : ∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) y :=
    fun μ ν => (hC2 μ ν).contDiffAt (hU.mem_nhds hy)
  have hR : ∀ μ ν, ricci g μ ν y = Einstein1917.Kosmologie.G13 g y μ ν := by
    intro μ ν
    rw [← Einstein1916.Grundlage.B44_eq_ricci hU hC2 hs
      (fun z hz => (hneg z hz).ne) hy μ ν]
    exact (Einstein1917.Kosmologie.eq13.1 g U y hU hy hs hC (hneg y hy) μ ν).symm
  have hS := scal_lowT T (hs y hy) (hneg y hy).ne
  constructor <;>
    simp only [Field2, Field1, Einstein1917.Kosmologie.Field13a,
      Einstein1917.Kosmologie.Alg13a, Matrix.of_apply, Einstein1917.Kosmologie.Field13,
      Einstein1917.Kosmologie.rhsM, hR, hS, lowT]

end PartF

/-! ## Part C: `eq1Const`, `eq2Const`: the constant fields -/

section PartC

lemma ricci_constG (A : Matrix (Fin 4) (Fin 4) ℝ) (x : Pt) (μ ν : Fin 4) :
    ricci (constG A) μ ν x = 0 := by
  have hpd (r : ℝ) (c : Fin 4) : pd (fun _ : Pt => r) c = fun _ => 0 :=
    funext fun _ => Einstein1915.Nov4.pd_const r c
  simp only [ricci, riem, br, pd2, constG, hpd, add_zero, sub_zero,
    mul_zero, Finset.sum_const_zero]

lemma scal_T0 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt) :
    Einstein1915.Nov25.scal g T0 x = 0 := by
  simp only [Einstein1915.Nov25.scal, T0, mul_zero, Finset.sum_const_zero]

theorem eq1Const : Eq1Const := by
  have hfield (A : Matrix (Fin 4) (Fin 4) ℝ) (κ : ℝ) (x : Pt) :
      Field1 κ (constG A) T0 x := by
    intro μ ν
    simp only [ricci_constG, scal_T0, T0, mul_zero, sub_zero]
  exact ⟨ricci_constG, hfield, hfield _⟩

theorem eq2Const : Eq2Const := by
  constructor
  · intro A κ lam x hdet
    constructor
    · intro h
      by_contra hlam
      have hA : A = 0 := by
        ext μ ν
        have hmul : lam * A μ ν = 0 := by
          simpa only [ricci_constG, scal_T0, T0, constG, mul_zero, sub_zero,
            zero_sub, neg_eq_zero] using h μ ν
        exact (mul_eq_zero.mp hmul).resolve_left hlam
      exact hdet (by rw [hA, Matrix.det_zero])
    · rintro rfl
      intro μ ν
      simp only [ricci_constG, scal_T0, T0, zero_mul, mul_zero, sub_zero]
  · intro κ lam x μ ν
    simp only [ricci_constG, scal_T0, T0, constG, Matrix.zero_apply, mul_zero,
      sub_zero]

end PartC

/-! ## Part V1: `field2_gSt`: de Sitter's world solves (2) with T = 0, λ = 3/R² -/

section PartV1

open Einstein1915.Nov4 (pd_const pd_neg pd_add pd_sub pd_mul pd_const_mul)
open Einstein1916.Grundlage (gup chr23 B43 B44)

private lemma st_den_pos (x : Pt) : 0 < 1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  positivity

private lemma st_pd_coord (x : Pt) (i a : Fin 4) :
    pd (fun y : Pt => y i) a x = if i = a then 1 else 0 := by
  simp [pd, (hasFDerivAt_apply (𝕜 := ℝ) i x).fderiv, Pi.single_apply]

private lemma st_pd_pow {f : Pt → ℝ} {x : Pt} (hf : DifferentiableAt ℝ f x)
    (n : ℕ) (a : Fin 4) :
    pd (fun y => f y ^ n) a x = (n : ℝ) * f x ^ (n - 1) * pd f a x := by
  simp [pd, (hf.hasFDerivAt.pow n).fderiv, smul_eq_mul, mul_assoc]

private lemma st_pd_cosh {f : Pt → ℝ} {x : Pt} (hf : DifferentiableAt ℝ f x) (a : Fin 4) :
    pd (fun y => Real.cosh (f y)) a x = Real.sinh (f x) * pd f a x := by
  simp [pd, hf.hasFDerivAt.cosh.fderiv, smul_eq_mul]

private lemma st_pd_sinh {f : Pt → ℝ} {x : Pt} (hf : DifferentiableAt ℝ f x) (a : Fin 4) :
    pd (fun y => Real.sinh (f y)) a x = Real.cosh (f x) * pd f a x := by
  simp [pd, hf.hasFDerivAt.sinh.fderiv, smul_eq_mul]

private lemma st_pd_div {f g : Pt → ℝ} {x : Pt} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hn : g x ≠ 0) (a : Fin 4) :
    pd (fun y => f y / g y) a x = (pd f a x * g x - f x * pd g a x) / g x ^ 2 := by
  have hi : HasFDerivAt (fun y : Pt => (g y)⁻¹)
      (-(g x ^ 2)⁻¹ • fderiv ℝ g x) x :=
    (hasDerivAt_inv hn).comp_hasFDerivAt x hg.hasFDerivAt
  change pd (fun y => f y * (g y)⁻¹) a x = _
  rw [pd_mul (h := fun y => (g y)⁻¹) hf (hg.inv hn)]
  simp only [pd, hi.fderiv, _root_.smul_apply, smul_eq_mul]
  field_simp
  ring

private lemma st_f_pos {R : ℝ} (hR : 0 < R) (c : ℝ) (x : Pt) : 0 < fSt R c x := by
  unfold fSt
  exact div_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hR))
    (sq_pos_of_pos (Real.cosh_pos _))) (sq_pos_of_pos (st_den_pos x))

private lemma st_contDiff (R c : ℝ) (μ ν : Fin 4) :
    ContDiff ℝ 2 (fun x : Pt => gSt R c x μ ν) := by
  have hf : ContDiff ℝ 2 (fSt R c) := by
    unfold fSt
    fun_prop (disch := exact fun x => pow_ne_zero 2 (st_den_pos x).ne')
  fin_cases μ <;> fin_cases ν <;> simp [gSt, Matrix.diagonal] <;>
    first | exact hf.neg | fun_prop

private lemma st_symm (R c : ℝ) (x : Pt) (μ ν : Fin 4) :
    gSt R c x μ ν = gSt R c x ν μ := by
  by_cases h : μ = ν
  · subst ν; rfl
  · simp [gSt, Matrix.diagonal, h, Ne.symm h]

private lemma st_det_ne {R c : ℝ} (hR : 0 < R) (hc : 0 < c) (x : Pt) :
    (gSt R c x).det ≠ 0 := by
  simp [gSt, Matrix.det_diagonal, Fin.prod_univ_four, (st_f_pos hR c x).ne', hc.ne']

private lemma st_gup {R c : ℝ} (hR : 0 < R) (hc : 0 < c) (x : Pt) (μ ν : Fin 4) :
    gup (gSt R c x) μ ν =
      Matrix.diagonal ![-(fSt R c x)⁻¹, -(fSt R c x)⁻¹, -(fSt R c x)⁻¹, (c ^ 2)⁻¹] μ ν := by
  have hi : (gSt R c x)⁻¹ =
      Matrix.diagonal ![-(fSt R c x)⁻¹, -(fSt R c x)⁻¹, -(fSt R c x)⁻¹, (c ^ 2)⁻¹] := by
    apply Matrix.inv_eq_right_inv
    rw [gSt, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    arith_congr
    funext i
    fin_cases i <;> simp [(st_f_pos hR c x).ne', hc.ne']
  rw [Einstein1916.Grundlage.gup_apply, hi]
  fin_cases μ <;> fin_cases ν <;> simp [Matrix.diagonal]

private lemma st_pd_f {R : ℝ} (hR : R ≠ 0) (c : ℝ) (x : Pt) (a : Fin 4) :
    pd (fSt R c) a x =
      if a = 3 then
        8 * c * R * Real.cosh (c * x 3 / R) * Real.sinh (c * x 3 / R) /
          (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 2
      else -16 * R ^ 2 * Real.cosh (c * x 3 / R) ^ 2 * x a /
          (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 3 := by
  have hu := (st_den_pos x).ne'
  fin_cases a <;> unfold fSt <;>
    simp (disch := first | fun_prop | positivity | assumption) only
      [st_pd_div, pd_mul, st_pd_pow, st_pd_cosh, pd_add, st_pd_coord, pd_const,
        Nat.cast_ofNat] <;>
    norm_num <;> field_simp <;> ring

private lemma st_pd_g {R : ℝ} (_hR : R ≠ 0) (c : ℝ) (x : Pt) (μ ν a : Fin 4) :
    pd (fun y => gSt R c y μ ν) a x =
      Matrix.diagonal ![-pd (fSt R c) a x, -pd (fSt R c) a x, -pd (fSt R c) a x, 0] μ ν := by
  fin_cases μ <;> fin_cases ν <;> simp [gSt, Matrix.diagonal, pd_neg, pd_const]

-- The four matrices list the Christoffel symbols for each upper index.
private lemma st_chr {R c : ℝ} (hR : 0 < R) (hc : 0 < c) (x : Pt) (μ ν τ : Fin 4) :
    chr23 (gSt R c) μ ν τ x =
      let A : Fin 4 → ℝ := fun i => -2 * x i / (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)
      let H := c * Real.sinh (c * x 3 / R) / (R * Real.cosh (c * x 3 / R))
      let K := 4 * R * Real.cosh (c * x 3 / R) * Real.sinh (c * x 3 / R) /
        (c * (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 2)
      ![!![A 0, A 1, A 2, H; A 1, -A 0, 0, 0; A 2, 0, -A 0, 0; H, 0, 0, 0],
        !![-A 1, A 0, 0, 0; A 0, A 1, A 2, H; 0, A 2, -A 1, 0; 0, H, 0, 0],
        !![-A 2, 0, A 0, 0; 0, -A 2, A 1, 0; A 0, A 1, A 2, H; 0, 0, H, 0],
        Matrix.diagonal ![K, K, K, 0]] τ μ ν := by
  have hu := (st_den_pos x).ne'
  have hC := (Real.cosh_pos (c * x 3 / R)).ne'
  simp only [chr23, br, st_gup hR hc, st_pd_g hR.ne', st_pd_f hR.ne', Fin.sum_univ_four]
  fin_cases μ <;> fin_cases ν <;> fin_cases τ <;>
    simp [Matrix.diagonal, fSt] <;> field_simp <;> ring

private lemma st_pd_A (x : Pt) (i a : Fin 4) :
    pd (fun y : Pt => -2 * y i / (1 + y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)) a x =
      -2 * (if i = a then 1 else 0) / (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) +
        4 * x i * (if a = 3 then 0 else x a) /
          (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 2 := by
  have hu := (st_den_pos x).ne'
  fin_cases i <;> fin_cases a <;>
    simp (disch := first | fun_prop | positivity | assumption) only
      [st_pd_div, pd_mul, st_pd_pow, pd_add, st_pd_coord, pd_const, Nat.cast_ofNat] <;>
    norm_num <;> field_simp <;> ring

private lemma st_pd_H {R : ℝ} (hR : R ≠ 0) (c : ℝ) (x : Pt) (a : Fin 4) :
    pd (fun y : Pt => c * Real.sinh (c * y 3 / R) /
      (R * Real.cosh (c * y 3 / R))) a x =
      c ^ 2 / (R ^ 2 * Real.cosh (c * x 3 / R) ^ 2) * (if a = 3 then 1 else 0) := by
  have hC := (Real.cosh_pos (c * x 3 / R)).ne'
  fin_cases a <;>
    simp (disch := first | fun_prop | positivity | exact mul_ne_zero hR hC | assumption) only
      [st_pd_div, pd_mul, st_pd_sinh, st_pd_cosh, st_pd_coord, pd_const]
  all_goals norm_num
  all_goals field_simp
  all_goals simp only [Real.cosh_sq]
  all_goals ring

private lemma st_pd_K {R c : ℝ} (hR : R ≠ 0) (hc : c ≠ 0) (x : Pt) (a : Fin 4) :
    pd (fun y : Pt => 4 * R * Real.cosh (c * y 3 / R) * Real.sinh (c * y 3 / R) /
      (c * (1 + y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) ^ 2)) a x =
      if a = 3 then
        4 * (Real.cosh (c * x 3 / R) ^ 2 + Real.sinh (c * x 3 / R) ^ 2) /
          (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 2
      else -16 * R * Real.cosh (c * x 3 / R) * Real.sinh (c * x 3 / R) * x a /
          (c * (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 3) := by
  have hu := (st_den_pos x).ne'
  fin_cases a <;>
    simp (disch := first | fun_prop | positivity | exact mul_ne_zero hc (pow_ne_zero 2 hu) |
      assumption) only
      [st_pd_div, pd_mul, st_pd_pow, st_pd_sinh, st_pd_cosh, pd_add, st_pd_coord,
        pd_const, Nat.cast_ofNat] <;>
    norm_num <;> field_simp <;> ring

private lemma st_pd_chr {R c : ℝ} (hR : 0 < R) (hc : 0 < c) (x : Pt) (μ ν τ a : Fin 4) :
    pd (chr23 (gSt R c) μ ν τ) a x =
      let A : Fin 4 → ℝ := fun i =>
        -2 * (if i = a then 1 else 0) / (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) +
          4 * x i * (if a = 3 then 0 else x a) /
            (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 2
      let H := c ^ 2 / (R ^ 2 * Real.cosh (c * x 3 / R) ^ 2) * (if a = 3 then 1 else 0)
      let K := if a = 3 then
        4 * (Real.cosh (c * x 3 / R) ^ 2 + Real.sinh (c * x 3 / R) ^ 2) /
          (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 2
        else -16 * R * Real.cosh (c * x 3 / R) * Real.sinh (c * x 3 / R) * x a /
          (c * (1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 3)
      ![!![A 0, A 1, A 2, H; A 1, -A 0, 0, 0; A 2, 0, -A 0, 0; H, 0, 0, 0],
        !![-A 1, A 0, 0, 0; A 0, A 1, A 2, H; 0, A 2, -A 1, 0; 0, H, 0, 0],
        !![-A 2, 0, A 0, 0; 0, -A 2, A 1, 0; A 0, A 1, A 2, H; 0, 0, H, 0],
        Matrix.diagonal ![K, K, K, 0]] τ μ ν := by
  rw [funext (fun y => st_chr hR hc y μ ν τ)]
  fin_cases μ <;> fin_cases ν <;> fin_cases τ <;>
    simp only [Matrix.cons_val_zero', Matrix.cons_val_succ', Matrix.of_apply,
      Matrix.diagonal_apply, ite_true, pd_neg, pd_const, st_pd_A,
      st_pd_H hR.ne', st_pd_K hR.ne' hc.ne'] <;> simp [pd_const]

set_option maxHeartbeats 800000 in
private lemma st_B44 {R c : ℝ} (hR : 0 < R) (hc : 0 < c) (x : Pt) (μ ν : Fin 4) :
    B44 (gSt R c) x μ ν = 3 / R ^ 2 * gSt R c x μ ν := by
  have hu := (st_den_pos x).ne'
  have hC := (Real.cosh_pos (c * x 3 / R)).ne'
  simp only [B44, B43, st_pd_chr hR hc, st_chr hR hc, Fin.sum_univ_four]
  fin_cases μ <;> fin_cases ν <;> simp [gSt, Matrix.diagonal, fSt] <;>
    field_simp <;> (try simp only [Real.cosh_sq]) <;> ring

theorem field2_gSt {R c : ℝ} (hR : 0 < R) (hc : 0 < c) (κ : ℝ) (x : Pt) :
    Field2 κ (3 / R ^ 2) (gSt R c) T0 x := by
  intro μ ν
  have he := Einstein1916.Grundlage.B44_eq_ricci (g := gSt R c) (U := Set.univ)
    isOpen_univ (fun a b => (st_contDiff R c a b).contDiffOn)
    (fun y _ a b => st_symm R c y a b) (fun y _ => st_det_ne hR hc y)
    (Set.mem_univ x) μ ν
  rw [← he, st_B44 hR hc]
  simp [T0, Einstein1915.Nov25.scal]

end PartV1

/-! ## Part V2: `eqVac243` -/

section PartV2

private lemma stereo_denom_pos (x : Pt) :
    0 < 1 + x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  positivity

private lemma fSt_pos {R : ℝ} (hR : 0 < R) (c : ℝ) (x : Pt) :
    0 < fSt R c x := by
  unfold fSt
  exact div_pos (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos hR))
    (sq_pos_of_pos (Real.cosh_pos _))) (sq_pos_of_pos (stereo_denom_pos x))

private lemma contDiff_fSt (R c : ℝ) : ContDiff ℝ 2 (fSt R c) := by
  unfold fSt
  apply ContDiff.div (by fun_prop) (by fun_prop)
  intro x
  exact pow_ne_zero 2 (stereo_denom_pos x).ne'

private lemma det_gSt (R c : ℝ) (x : Pt) :
    (gSt R c x).det = -(c ^ 2 * fSt R c x ^ 3) := by
  simp only [gSt, Matrix.det_diagonal, Fin.prod_univ_four, Matrix.cons_val]
  ring

private lemma det_gSt_neg {R c : ℝ} (hR : 0 < R) (hc : 0 < c) (x : Pt) :
    (gSt R c x).det < 0 := by
  rw [det_gSt]
  exact neg_neg_of_pos (mul_pos (sq_pos_of_pos hc) (pow_pos (fSt_pos hR c x) 3))

private lemma stetig_gSt {R c : ℝ} (hR : 0 < R) (hc : 0 < c) (x : Pt) :
    Einstein1918.DeSitter.Stetig (gSt R c) x := by
  refine ⟨?_, (det_gSt_neg hR hc x).ne⟩
  intro μ ν
  have hf := (contDiff_fSt R c).contDiffAt (x := x)
  fin_cases μ <;> fin_cases ν <;> simp [gSt, Matrix.diagonal] <;> fun_prop

private lemma sq_inv57 (x : Pt) (hs : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≠ 0) :
    inv57 x 0 ^ 2 + inv57 x 1 ^ 2 + inv57 x 2 ^ 2 =
      1 / (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by
  simp only [inv57, Matrix.cons_val]
  field_simp [hs]

private lemma inv57_invol (x : Pt) (hs : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≠ 0) :
    inv57 (inv57 x) = x := by
  have hsq := sq_inv57 x hs
  ext i
  fin_cases i <;> simp [inv57] at hsq ⊢
  all_goals rw [hsq]; field_simp

private lemma fSt_inv57 (R c : ℝ) (x : Pt)
    (hs : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≠ 0) :
    fSt R c (inv57 x) = fSt R c x * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 2 := by
  have hd := (stereo_denom_pos x).ne'
  unfold fSt
  rw [show 1 + inv57 x 0 ^ 2 + inv57 x 1 ^ 2 + inv57 x 2 ^ 2 =
    1 + (inv57 x 0 ^ 2 + inv57 x 1 ^ 2 + inv57 x 2 ^ 2) by ring,
    sq_inv57 x hs]
  simp only [inv57, Matrix.cons_val]
  field_simp [hs, hd]
  ring

private lemma jac_inv57 (x : Pt) (hs : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≠ 0) :
    let s := x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2
    Einstein1916.Grundlage.jac inv57 x =
      !![(s - 2 * x 0 ^ 2) / s ^ 2, -2 * x 0 * x 1 / s ^ 2, -2 * x 0 * x 2 / s ^ 2, 0;
        -2 * x 1 * x 0 / s ^ 2, (s - 2 * x 1 ^ 2) / s ^ 2, -2 * x 1 * x 2 / s ^ 2, 0;
        -2 * x 2 * x 0 / s ^ 2, -2 * x 2 * x 1 / s ^ 2, (s - 2 * x 2 ^ 2) / s ^ 2, 0;
        0, 0, 0, 1] := by
  dsimp only
  have hd (i : Fin 4) : DifferentiableAt ℝ (fun y : Pt => y i) x := by fun_prop
  have hds : DifferentiableAt ℝ (fun y : Pt => y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) x := by
    fun_prop
  have hp (i j : Fin 4) :
      pd (fun y : Pt => y i / (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)) j x =
        ((if i = j then 1 else 0) * (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) -
          x i * (2 * x 0 * (if 0 = j then 1 else 0) +
            2 * x 1 * (if 1 = j then 1 else 0) + 2 * x 2 * (if 2 = j then 1 else 0))) /
          (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ^ 2 := by
    rw [Einstein1915.Nov18.pd_div_fun (hd i) hds hs]
    simp (disch := fun_prop) only [Einstein1915.Nov4.pd_add,
      Einstein1915.Nov18.pd_pow_fun, Einstein1916.Grundlage.pd_coord',
      Nat.cast_ofNat, Nat.reduceSub, pow_one]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Einstein1916.Grundlage.jac, inv57, hp, Einstein1916.Grundlage.pd_coord'] <;> ring

private lemma pullG_inv57 (R c : ℝ) (x : Pt)
    (hs : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 ≠ 0) :
    Einstein1918.DeSitter.pullG (gSt R c) inv57 x = gSt R c x := by
  ext μ ν
  simp only [Einstein1918.DeSitter.pullG, Matrix.of_apply, jac_inv57 x hs,
    Fin.sum_univ_four, gSt, Matrix.diagonal_apply, fSt_inv57 R c x hs]
  fin_cases μ <;> fin_cases ν <;> simp <;> field_simp [hs] <;> ring

theorem eqVac243 : EqVac243 := by
  constructor
  · intro R c hR hc
    refine ⟨stetig_gSt hR hc, ?_, det_gSt_neg hR hc, field2_gSt hR hc, ?_⟩
    · intro x μ ν
      by_cases h : μ = ν
      · subst ν; rfl
      · simp only [gSt, Matrix.diagonal_apply, h, Ne.symm h, ite_false]
    · intro x hs
      exact ⟨by rw [sq_inv57 x hs]; exact one_div_ne_zero hs,
        inv57_invol x hs, pullG_inv57 R c x hs⟩
  · intro lam hlam
    refine ⟨Real.sqrt (3 / lam), Real.sqrt_pos.2 (div_pos (by norm_num) hlam), ?_⟩
    rw [Real.sq_sqrt (le_of_lt (div_pos (by norm_num) hlam))]
    field_simp

end PartV2

/-! ## Part S: `eqStatic243`, `eqMuss244` -/

section PartS

open Einstein1917.Kosmologie

theorem field_gE_iff57 (R κ lam : ℝ) (T : Pt → Matrix (Fin 4) (Fin 4) ℝ)
    {x : Pt} (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < R ^ 2) :
    (Field2 κ lam (gE R) (lowT (gE R) T) x ↔ Field13a κ lam (gE R) (T x) x) ∧
      (Field1 κ (gE R) (lowT (gE R) T) x ↔ Field13 κ (gE R) (T x) x) := by
  refine eqFn243 (gE R) {z : Pt | z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2 < R ^ 2}
    T κ lam ?_ ?_ ?_ ?_ x (by simpa only [Set.mem_ofPred_eq] using hx)
  · exact isOpen_lt (by fun_prop) continuous_const
  · intro μ ν z hz
    exact (contDiffAt_gE R (ball_dE hz).ne' μ ν).contDiffWithinAt
  · exact fun z _ μ ν => gE_symm R z μ ν
  · intro z hz
    rw [det_gE (ball_dE hz).ne']
    exact neg_lt_zero.mpr (div_pos (sq_pos_of_ne_zero (ball_ne hz)) (ball_dE hz))

theorem eqStatic243 : EqStatic243 := by
  intro κ lam hκ hlam
  refine ⟨by positivity, Real.sqrt_pos.mpr (by positivity), fun x hx => ?_⟩
  apply ((field_gE_iff57 (Real.sqrt (1 / lam)) κ lam (fun _ => T6 (2 * lam / κ)) hx).1).mpr
  have h14 := eq14.1 (Real.sqrt (1 / lam)) κ (2 * lam / κ) lam x hx
  apply h14.1.mpr (h14.2.mpr ?_)
  constructor
  · show lam = κ * (2 * lam / κ) / 2
    field_simp
  · show κ * (2 * lam / κ) / 2 = 1 / Real.sqrt (1 / lam) ^ 2
    rw [Real.sq_sqrt (by positivity)]
    field_simp

theorem eqMuss244 : EqMuss244 := by
  constructor
  · intro R κ ρ x hx hF
    have h13 := ((field_gE_iff57 R κ 0 (fun _ => T6 ρ) hx).2).mp hF
    exact (eqEnd152.1 R κ ρ x hx).2.mp (h13 3 3)
  · intro κ z hκ hz
    have hDust := eqEnd152.2.2.2 κ z hκ.ne' hz
    refine ⟨?_, hDust.2.2.1 hκ, ?_, hDust.2.2.2⟩
    · have hFn := eqFn243 gDust {w : Pt | 0 < w 3}
        (fun w => Matrix.of (T5b (rhoDust κ w) (uDust w))) κ 0
        (isOpen_lt continuous_const (by fun_prop)) ?_ ?_ ?_ z hz
      · exact hFn.2.mpr hDust.1
      · intro μ ν
        simp only [gDust_apply]
        split_ifs <;> fun_prop
      · intro w _ μ ν
        by_cases h : μ = ν
        · subst ν
          rfl
        · simp only [gDust_apply, h, Ne.symm h, ite_false]
      · intro w hw
        simp only [gDust, Matrix.det_diagonal, Fin.prod_univ_four,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
        have hp : 0 < w 3 ^ 4 := pow_pos hw 4
        nlinarith [mul_pos hp hp, mul_pos (mul_pos hp hp) (mul_pos hp hp)]
    · intro w hw
      simp only [rhoDust, hw]

end PartS

end Einstein1918.Prinzipielles
