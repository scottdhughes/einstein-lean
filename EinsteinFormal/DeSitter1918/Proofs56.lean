import EinsteinFormal.Core.ArithCongr
import EinsteinFormal.DeSitter1918.Statements56
import EinsteinFormal.Kosmologie1917.Proofs50

/-!
# Proofs: *Kritisches zu einer von Hrn. de Sitter gegebenen Lösung der Gravitationsgleichungen* (1918), leg 56

Proofs of the four statements of `Statements56.lean`. Parts A, H1 and K1 prove the field equations in the three charts
(`G13_gDS`, `G13_gHem`, `G13_gHyp`); Parts M1, MH and MK prove `eq2`, `eqDet271`, `eqScheinbar` and `eqEcht` from them.
Helpers named alike in two parts carry the suffix `_M` in the later part.
-/

namespace Einstein1918.DeSitter

open Matrix Finset Filter Topology
open Einstein1915.Nov4 (Pt pd pd2 br)
open Einstein1916.Grundlage (sqrtg gup chr23 R44 S44 jac)
open Einstein1917.Kosmologie (G13 Field13a Alg13a rhsM lowM scalM hE)

/-! ## Part A: `G13_gDS`: (2) solves (1) with T = 0 where g ≠ 0 -/

section PartA

open Einstein1915.Nov4 (pd_const pd_neg pd_add pd_sub pd_mul pd_const_mul pd_eq_of_eventuallyEq)

private lemma det_gDS (R c : ℝ) (x : Pt) :
    (gDS R c x).det =
      -(c ^ 2 * R ^ 4 * Real.sin (x 0 / R) ^ 4 * Real.sin (x 1) ^ 2 * Real.cos (x 0 / R) ^ 2) := by
  simp [gDS, Matrix.det_diagonal, Fin.prod_univ_four]
  ring

private lemma regular_gDS {R c : ℝ} {x : Pt} (hx : (gDS R c x).det ≠ 0) :
    Real.sin (x 0 / R) ≠ 0 ∧ Real.sin (x 1) ≠ 0 ∧ Real.cos (x 0 / R) ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> intro hz <;> apply hx <;> simp [det_gDS, hz]

private lemma contDiff_gDS (R c : ℝ) (μ ν : Fin 4) :
    ContDiff ℝ 2 (fun x : Pt => gDS R c x μ ν) := by
  fin_cases μ <;> fin_cases ν <;> simp [gDS, Matrix.diagonal] <;> fun_prop

private lemma gup_gDS {R c : ℝ} {x : Pt} (hx : (gDS R c x).det ≠ 0) (μ ν : Fin 4) :
    gup (gDS R c x) μ ν =
      Matrix.diagonal ![-1, -(R ^ 2 * Real.sin (x 0 / R) ^ 2)⁻¹,
        -(R ^ 2 * Real.sin (x 0 / R) ^ 2 * Real.sin (x 1) ^ 2)⁻¹,
        (c ^ 2 * Real.cos (x 0 / R) ^ 2)⁻¹] μ ν := by
  have hi : (gDS R c x)⁻¹ = Matrix.diagonal
      ![-1, -(R ^ 2 * Real.sin (x 0 / R) ^ 2)⁻¹,
        -(R ^ 2 * Real.sin (x 0 / R) ^ 2 * Real.sin (x 1) ^ 2)⁻¹,
        (c ^ 2 * Real.cos (x 0 / R) ^ 2)⁻¹] := by
    apply Matrix.inv_eq_right_inv
    rw [gDS, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    arith_congr
    funext i
    have hn : ∀ j, ![-1, -(R ^ 2 * Real.sin (x 0 / R) ^ 2),
        -(R ^ 2 * Real.sin (x 0 / R) ^ 2 * Real.sin (x 1) ^ 2),
        c ^ 2 * Real.cos (x 0 / R) ^ 2] j ≠ 0 := by
      have hd : (∏ j : Fin 4, ![-1, -(R ^ 2 * Real.sin (x 0 / R) ^ 2),
          -(R ^ 2 * Real.sin (x 0 / R) ^ 2 * Real.sin (x 1) ^ 2),
          c ^ 2 * Real.cos (x 0 / R) ^ 2] j) ≠ 0 := by
        simpa only [gDS, Matrix.det_diagonal] using hx
      exact fun j => (Finset.prod_ne_zero_iff.mp hd) j (mem_univ j)
    have h1 := hn 1
    have h2 := hn 2
    have h3 := hn 3
    fin_cases i <;> simp_all <;> field_simp [h1.1, h1.2, h2, h3.1, h3.2]
  rw [Einstein1916.Grundlage.gup_apply, hi]
  fin_cases μ <;> fin_cases ν <;> simp [Matrix.diagonal]

private lemma pd_coordDS (x : Pt) (a b : Fin 4) :
    pd (fun y : Pt => y a) b x = if b = a then 1 else 0 := by
  simp [pd, (hasFDerivAt_apply (𝕜 := ℝ) a x).fderiv, Pi.single_apply, eq_comm]

private lemma pd_powDS {f : Pt → ℝ} {x : Pt} (hf : DifferentiableAt ℝ f x)
    (n : ℕ) (a : Fin 4) :
    pd (fun y => f y ^ n) a x = (n : ℝ) * f x ^ (n - 1) * pd f a x := by
  simp [pd, (hf.hasFDerivAt.pow n).fderiv, smul_eq_mul, mul_assoc]

private lemma pd_sinDS {f : Pt → ℝ} {x : Pt} (hf : DifferentiableAt ℝ f x) (a : Fin 4) :
    pd (fun y => Real.sin (f y)) a x = Real.cos (f x) * pd f a x := by
  simp [pd, hf.hasFDerivAt.sin.fderiv, smul_eq_mul]

private lemma pd_cosDS {f : Pt → ℝ} {x : Pt} (hf : DifferentiableAt ℝ f x) (a : Fin 4) :
    pd (fun y => Real.cos (f y)) a x = -Real.sin (f x) * pd f a x := by
  simp [pd, hf.hasFDerivAt.cos.fderiv, smul_eq_mul]

private lemma pd_div_constDS {f : Pt → ℝ} {x : Pt} (hf : DifferentiableAt ℝ f x)
    (r : ℝ) (a : Fin 4) : pd (fun y => f y / r) a x = pd f a x / r := by
  simp [div_eq_mul_inv, pd_mul hf (differentiableAt_const _), pd_const, mul_comm]

private lemma pd_invDS {f : Pt → ℝ} {x : Pt} (hf : DifferentiableAt ℝ f x)
    (hn : f x ≠ 0) (a : Fin 4) :
    pd (fun y => (f y)⁻¹) a x = -(f x ^ 2)⁻¹ * pd f a x := by
  have h : HasFDerivAt (fun y : Pt => (f y)⁻¹) (-(f x ^ 2)⁻¹ • fderiv ℝ f x) x :=
    (hasDerivAt_inv hn).comp_hasFDerivAt x hf.hasFDerivAt
  simp [pd, h.fderiv, smul_eq_mul]

private lemma pd_divDS {f g : Pt → ℝ} {x : Pt} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (hn : g x ≠ 0) (a : Fin 4) :
    pd (fun y => f y / g y) a x = (pd f a x * g x - f x * pd g a x) / g x ^ 2 := by
  change pd (fun y => f y * (g y)⁻¹) a x = _
  rw [pd_mul (h := fun y => (g y)⁻¹) hf (hg.inv hn), pd_invDS hg hn]
  field_simp
  ring

private lemma pd_gDS {R : ℝ} (hR : R ≠ 0) (c : ℝ) (x : Pt) (μ ν a : Fin 4) :
    pd (fun y => gDS R c y μ ν) a x =
      Matrix.diagonal ![0, -2 * R * Real.sin (x 0 / R) * Real.cos (x 0 / R),
        -2 * R * Real.sin (x 0 / R) * Real.cos (x 0 / R) * Real.sin (x 1) ^ 2,
        -2 * c ^ 2 / R * Real.sin (x 0 / R) * Real.cos (x 0 / R)] μ ν * (if a = 0 then 1 else 0)
      + Matrix.diagonal ![0, 0,
        -2 * R ^ 2 * Real.sin (x 0 / R) ^ 2 * Real.sin (x 1) * Real.cos (x 1), 0] μ ν *
          (if a = 1 then 1 else 0) := by
  fin_cases μ <;> fin_cases ν <;> fin_cases a <;> simp [gDS, Matrix.diagonal] <;>
    simp (disch := fun_prop) only [pd_neg, pd_mul, pd_powDS, pd_sinDS, pd_cosDS,
      pd_div_constDS, pd_coordDS, pd_const, Nat.cast_ofNat] <;>
    norm_num <;> field_simp

private lemma chr23_gDS {R c : ℝ} (hR : R ≠ 0) (hc : c ≠ 0) {x : Pt}
    (hx : (gDS R c x).det ≠ 0) (μ ν τ : Fin 4) :
    chr23 (gDS R c) μ ν τ x =
      if τ = 0 then
        Matrix.diagonal ![0, -R * Real.sin (x 0 / R) * Real.cos (x 0 / R),
          -R * Real.sin (x 0 / R) * Real.cos (x 0 / R) * Real.sin (x 1) ^ 2,
          -(c ^ 2 / R) * Real.sin (x 0 / R) * Real.cos (x 0 / R)] μ ν
      else if τ = 1 then
        if μ = 2 ∧ ν = 2 then -Real.sin (x 1) * Real.cos (x 1)
        else if (μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0) then
          Real.cos (x 0 / R) / (R * Real.sin (x 0 / R)) else 0
      else if τ = 2 then
        if (μ = 0 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 0) then
          Real.cos (x 0 / R) / (R * Real.sin (x 0 / R))
        else if (μ = 1 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 1) then Real.cos (x 1) / Real.sin (x 1) else 0
      else if (μ = 0 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 0) then
        -Real.sin (x 0 / R) / (R * Real.cos (x 0 / R)) else 0 := by
  obtain ⟨hS, hs, hC⟩ := regular_gDS hx
  simp only [chr23, br, gup_gDS hx, pd_gDS hR, Fin.sum_univ_four]
  fin_cases μ <;> fin_cases ν <;> fin_cases τ <;> simp [Matrix.diagonal] <;>
    field_simp

set_option maxHeartbeats 800000 in
private lemma pd_chr23_gDS {R c : ℝ} (hR : R ≠ 0) (hc : c ≠ 0) {x : Pt}
    (hx : (gDS R c x).det ≠ 0) (μ ν τ a : Fin 4) :
    pd (chr23 (gDS R c) μ ν τ) a x =
      if τ = 0 then
        Matrix.diagonal ![0, Real.sin (x 0 / R) ^ 2 - Real.cos (x 0 / R) ^ 2,
          (Real.sin (x 0 / R) ^ 2 - Real.cos (x 0 / R) ^ 2) * Real.sin (x 1) ^ 2,
          c ^ 2 / R ^ 2 * (Real.sin (x 0 / R) ^ 2 - Real.cos (x 0 / R) ^ 2)] μ ν *
            (if a = 0 then 1 else 0)
        + Matrix.diagonal ![0, 0,
          -2 * R * Real.sin (x 0 / R) * Real.cos (x 0 / R) * Real.sin (x 1) * Real.cos (x 1), 0] μ ν *
            (if a = 1 then 1 else 0)
      else if τ = 1 then
        if μ = 2 ∧ ν = 2 then
          (Real.sin (x 1) ^ 2 - Real.cos (x 1) ^ 2) * (if a = 1 then 1 else 0)
        else if (μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0) then
          -(Real.sin (x 0 / R) ^ 2 + Real.cos (x 0 / R) ^ 2) /
            (R ^ 2 * Real.sin (x 0 / R) ^ 2) * (if a = 0 then 1 else 0) else 0
      else if τ = 2 then
        if (μ = 0 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 0) then
          -(Real.sin (x 0 / R) ^ 2 + Real.cos (x 0 / R) ^ 2) /
            (R ^ 2 * Real.sin (x 0 / R) ^ 2) * (if a = 0 then 1 else 0)
        else if (μ = 1 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 1) then
          -(Real.sin (x 1) ^ 2 + Real.cos (x 1) ^ 2) / Real.sin (x 1) ^ 2 * (if a = 1 then 1 else 0)
        else 0
      else if (μ = 0 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 0) then
        -(Real.sin (x 0 / R) ^ 2 + Real.cos (x 0 / R) ^ 2) /
          (R ^ 2 * Real.cos (x 0 / R) ^ 2) * (if a = 0 then 1 else 0) else 0 := by
  obtain ⟨hS, hs, hC⟩ := regular_gDS hx
  have hd : Continuous (fun y : Pt => (gDS R c y).det) := by
    simp only [det_gDS]
    fun_prop
  have hev := (hd.continuousAt.eventually_ne hx).mono fun y hy => chr23_gDS hR hc hy μ ν τ
  rw [pd_eq_of_eventuallyEq hev]
  fin_cases μ <;> fin_cases ν <;> fin_cases τ <;> simp [Matrix.diagonal, pd_const]
  all_goals
    fin_cases a <;>
      simp (disch := first | fun_prop | exact mul_ne_zero hR hS | exact mul_ne_zero hR hC | assumption)
        only [pd_neg, pd_mul, pd_divDS, pd_powDS, pd_sinDS, pd_cosDS,
          pd_coordDS, pd_const, Nat.cast_ofNat] <;>
      norm_num <;> field_simp
  all_goals ring_nf
  all_goals nlinarith [Real.sin_sq_add_cos_sq (x 0 * R⁻¹), Real.sin_sq_add_cos_sq (x 1)]

set_option maxHeartbeats 800000 in
private lemma B44_gDS {R c : ℝ} (hR : R ≠ 0) (hc : c ≠ 0) {x : Pt}
    (hx : (gDS R c x).det ≠ 0) (μ ν : Fin 4) :
    Einstein1916.Grundlage.B44 (gDS R c) x μ ν = 3 / R ^ 2 * gDS R c x μ ν := by
  obtain ⟨hS, hs, hC⟩ := regular_gDS hx
  simp only [Einstein1916.Grundlage.B44, Einstein1916.Grundlage.B43,
    pd_chr23_gDS hR hc hx, chr23_gDS hR hc hx, Fin.sum_univ_four]
  fin_cases μ <;> fin_cases ν <;> simp [gDS, Matrix.diagonal] <;>
    field_simp <;> ring_nf <;>
    nlinarith [Real.sin_sq_add_cos_sq (x 0 * R⁻¹), Real.sin_sq_add_cos_sq (x 1)]

/-- (2) solves (1) with T = 0 at every point where g ≠ 0: G_μν = (3/R²) g_μν. -/
theorem G13_gDS {R c : ℝ} (hR : 0 < R) (hc : 0 < c) {x : Pt} (hx : (gDS R c x).det ≠ 0) (μ ν : Fin 4) :
    G13 (gDS R c) x μ ν = 3 / R ^ 2 * gDS R c x μ ν := by
  have hneg : (gDS R c x).det < 0 := by
    have hn : (gDS R c x).det ≤ 0 := by
      rw [det_gDS]
      exact neg_nonpos.mpr (by positivity)
    exact (lt_or_eq_of_le hn).resolve_right hx
  have he := Einstein1916.Grundlage.eq44 (gDS R c) Set.univ x isOpen_univ (Set.mem_univ x)
    (fun z _ a b => by
      by_cases hab : a = b
      · subst b; rfl
      · simp [gDS, Matrix.diagonal, hab, Ne.symm hab])
    (fun a b => (contDiff_gDS R c a b).contDiffAt) hneg μ ν
  unfold G13
  rw [← he]
  exact B44_gDS hR.ne' hc.ne' hx μ ν

end PartA

/-! ## Part H1: `G13_gHem`: the hemisphere chart -/

section PartH1

open Einstein1915.Nov4 (pd_eq_of_eventuallyEq pd_const pd_add pd_sub pd_mul pd_const_mul)
open Einstein1916.Grundlage (gup_apply)
open Einstein1917.Kosmologie (dE pj sd gE hE_eq hE_3 hE_comm sd_comm
  differentiable_pj differentiable_dE differentiableAt_hE pd_pj pd_dE pd_hE
  pd_inv_dE isOpen_ball_dE det_gE dmul)

private lemma gHem_eq (R c : ℝ) (x : Pt) (μ ν : Fin 4) :
    gHem R c x μ ν = (if μ = 3 ∧ ν = 3 then c ^ 2 / R ^ 2 else 0) * dE R x
      - hE R x μ ν := by
  by_cases h : μ = 3 ∧ ν = 3 <;> simp [gHem, h, dE]
  ring

private lemma det_gHem {R : ℝ} (c : ℝ) {x : Pt} (hR : R ≠ 0) (hd : dE R x ≠ 0) :
    (gHem R c x).det = -c ^ 2 := by
  have he : gHem R c x =
      Matrix.diagonal ![1, 1, 1, c ^ 2 * dE R x / R ^ 2] * gE R x := by
    ext i j
    simp only [Matrix.diagonal_mul]
    fin_cases i <;> fin_cases j <;> simp [gHem, gE, hE, sd, pj, dE]
  rw [he, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_four, det_gE hd]
  simp
  field_simp

private lemma gup_gHem {R c : ℝ} {x : Pt} (hR : R ≠ 0) (hc : c ≠ 0)
    (hd : dE R x ≠ 0) (μ ν : Fin 4) :
    gup (gHem R c x) μ ν =
      (if μ = 3 ∧ ν = 3 then R ^ 2 / (c ^ 2 * dE R x) else 0)
        - sd μ ν + pj x μ * pj x ν / R ^ 2 := by
  have hd' : R ^ 2 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≠ 0 := hd
  have hi : gHem R c x * (Matrix.of fun i j =>
      (if i = 3 ∧ j = 3 then R ^ 2 / (c ^ 2 * dE R x) else 0)
        - sd i j + pj x i * pj x j / R ^ 2) = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Fin.sum_univ_four, gHem, hE, Matrix.of_apply, dE]
    fin_cases i <;> fin_cases j <;> simp [sd, pj] <;> field_simp <;> ring
  rw [gup_apply, Matrix.inv_eq_right_inv hi]
  simp only [Matrix.of_apply, sd_comm ν μ, and_comm (a := ν = 3)]
  ring

private lemma differentiableAt_gHem (R c : ℝ) {x : Pt} (hd : dE R x ≠ 0)
    (μ ν : Fin 4) : DifferentiableAt ℝ (fun z => gHem R c z μ ν) x := by
  simp only [gHem_eq]
  exact ((differentiableAt_const _).mul (differentiable_dE R x)).sub
    (differentiableAt_hE R hd μ ν)

private lemma pd_gHem (R c : ℝ) {x : Pt} (hd : dE R x ≠ 0) (μ ν a : Fin 4) :
    pd (fun z => gHem R c z μ ν) a x =
      -2 * (if μ = 3 ∧ ν = 3 then c ^ 2 / R ^ 2 else 0) * pj x a
        - ((sd a μ * pj x ν + pj x μ * sd a ν) / dE R x
          + 2 * pj x μ * pj x ν * pj x a / dE R x ^ 2) := by
  simp only [gHem_eq]
  have ht : DifferentiableAt ℝ
      (fun z : Pt => (if μ = 3 ∧ ν = 3 then c ^ 2 / R ^ 2 else 0) * dE R z) x :=
    (differentiable_dE R x).const_mul _
  rw [pd_sub ht
      (differentiableAt_hE R hd μ ν),
    pd_const_mul (differentiable_dE R x), pd_dE, pd_hE R hd]
  ring

set_option maxHeartbeats 2000000 in
private lemma chr23_gHem {R c : ℝ} {x : Pt} (hR : R ≠ 0) (hc : c ≠ 0)
    (hd : dE R x ≠ 0) (μ ν τ : Fin 4) :
    chr23 (gHem R c) μ ν τ x =
      -pj x τ * gHem R c x μ ν / R ^ 2
        - ((if τ = 3 ∧ ν = 3 then 1 else 0) * pj x μ
          + (if τ = 3 ∧ μ = 3 then 1 else 0) * pj x ν) / dE R x := by
  have hd' : R ^ 2 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≠ 0 := hd
  simp only [chr23, gup_gHem hR hc hd]
  simp only [br, pd_gHem R c hd]
  simp only [Fin.sum_univ_four, gHem_eq, hE_eq, dE]
  fin_cases μ <;> fin_cases ν <;> fin_cases τ <;> simp [sd, pj] <;> field_simp <;> ring

private lemma pd_chr23_gHem {R c : ℝ} {x : Pt} (hR : R ≠ 0) (hc : c ≠ 0)
    (hd : 0 < dE R x) (μ ν τ a : Fin 4) :
    pd (chr23 (gHem R c) μ ν τ) a x =
      -(sd a τ * gHem R c x μ ν
          + pj x τ * pd (fun z => gHem R c z μ ν) a x) / R ^ 2
        - (((if τ = 3 ∧ ν = 3 then 1 else 0) * sd a μ
            + (if τ = 3 ∧ μ = 3 then 1 else 0) * sd a ν) / dE R x
          + 2 * ((if τ = 3 ∧ ν = 3 then 1 else 0) * pj x μ
            + (if τ = 3 ∧ μ = 3 then 1 else 0) * pj x ν) * pj x a / dE R x ^ 2) := by
  have he : chr23 (gHem R c) μ ν τ =ᶠ[𝓝 x] fun z =>
      -(R ^ 2)⁻¹ * (pj z τ * gHem R c z μ ν)
        - (((if τ = 3 ∧ ν = 3 then 1 else 0) * pj z μ
          + (if τ = 3 ∧ μ = 3 then 1 else 0) * pj z ν) * (dE R z)⁻¹) := by
    filter_upwards [(isOpen_ball_dE R).mem_nhds hd] with z hz
    rw [chr23_gHem hR hc hz.ne']
    ring
  have hp := fun i => (differentiable_pj i) x
  have hg := differentiableAt_gHem R c hd.ne' μ ν
  have hi : DifferentiableAt ℝ (fun z => (dE R z)⁻¹) x :=
    (differentiable_dE R x).inv hd.ne'
  have hl : DifferentiableAt ℝ (fun z : Pt =>
      (if τ = 3 ∧ ν = 3 then 1 else 0) * pj z μ
        + (if τ = 3 ∧ μ = 3 then 1 else 0) * pj z ν) x :=
    ((hp μ).const_mul _).add ((hp ν).const_mul _)
  have ht : DifferentiableAt ℝ
      (fun z => -(R ^ 2)⁻¹ * (pj z τ * gHem R c z μ ν)) x :=
    ((hp τ).mul hg).const_mul _
  have hm : DifferentiableAt ℝ
      (fun z : Pt => (if τ = 3 ∧ ν = 3 then 1 else 0) * pj z μ) x :=
    (hp μ).const_mul _
  have hn : DifferentiableAt ℝ
      (fun z : Pt => (if τ = 3 ∧ μ = 3 then 1 else 0) * pj z ν) x :=
    (hp ν).const_mul _
  rw [pd_eq_of_eventuallyEq he, pd_sub ht (dmul hl hi),
    pd_const_mul (dmul (hp τ) hg), pd_mul (hp τ) hg, pd_mul hl hi,
    pd_add hm hn,
    pd_const_mul (hp μ), pd_const_mul (hp ν), pd_pj, pd_pj, pd_pj, pd_inv_dE R hd.ne']
  ring

private lemma pd_lg_gHem {R : ℝ} (c : ℝ) {x : Pt} (hR : R ≠ 0)
    (hd : 0 < dE R x) (a : Fin 4) :
    pd (fun z => Real.log (sqrtg (gHem R c) z)) a x = 0 := by
  have he : (fun z => Real.log (sqrtg (gHem R c) z)) =ᶠ[𝓝 x]
      fun _ => Real.log (Real.sqrt (c ^ 2)) := by
    filter_upwards [(isOpen_ball_dE R).mem_nhds hd] with z hz
    rw [sqrtg, det_gHem c hR hz.ne', neg_neg]
  rw [pd_eq_of_eventuallyEq he, pd_const]

private lemma pd2_lg_gHem {R : ℝ} (c : ℝ) {x : Pt} (hR : R ≠ 0)
    (hd : 0 < dE R x) (μ ν : Fin 4) :
    pd2 (fun z => Real.log (sqrtg (gHem R c) z)) μ ν x = 0 := by
  have he : pd (fun z => Real.log (sqrtg (gHem R c) z)) μ =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [(isOpen_ball_dE R).mem_nhds hd] with z hz
    exact pd_lg_gHem c hR hz μ
  rw [pd2, pd_eq_of_eventuallyEq he, pd_const]

set_option maxHeartbeats 2000000 in
/-- The hemisphere chart solves (1) with T = 0 on ρ² < R²: G_μν = (3/R²) g_μν. -/
theorem G13_gHem {R c : ℝ} (hR : 0 < R) (hc : 0 < c) {y : Pt} (hy : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 < R ^ 2)
    (μ ν : Fin 4) : G13 (gHem R c) y μ ν = 3 / R ^ 2 * gHem R c y μ ν := by
  have hd : 0 < dE R y := by unfold dE; linarith
  have hd' : R ^ 2 - (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) ≠ 0 := hd.ne'
  have hR0 := hR.ne'
  have hc0 := hc.ne'
  simp only [G13, R44, S44, pd_lg_gHem c hR0 hd, pd2_lg_gHem c hR0 hd,
    mul_zero, Finset.sum_const_zero, sub_zero, add_zero]
  simp only [pd_chr23_gHem hR0 hc0 hd, chr23_gHem hR0 hc0 hd.ne']
  simp only [pd_gHem R c hd.ne']
  simp only [Fin.sum_univ_four, gHem_eq, hE_eq, dE]
  fin_cases μ <;> fin_cases ν <;> simp [sd, pj] <;> field_simp <;> ring

end PartH1

/-! ## Part K1: `G13_gHyp`: the quasi-sphere chart -/

section PartK1

open Einstein1915.Nov4 (pd_eq_of_eventuallyEq pd_const pd_add pd_sub pd_mul pd_neg pd_const_mul)
open Einstein1916.Grundlage (gup_apply B43 B44 eq44)
open Einstein1917.Kosmologie (dmul)

lemma pd_coord (y : Pt) (a c : Fin 4) :
    pd (fun z => z a) c y = if a = c then 1 else 0 := by
  rw [pd, (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) a y).fderiv]
  simp [Pi.single_apply]

lemma contDiff_sHyp (R : ℝ) : ContDiff ℝ 2 (sHyp R) := by
  unfold sHyp
  fun_prop

lemma pd_sHyp (R : ℝ) (y : Pt) (c : Fin 4) :
    pd (sHyp R) c y = 2 * sgn c * y c := by
  have e : sHyp R = fun z => Einstein1917.Kosmologie.dE R z + z 3 * z 3 := by
    funext z
    simp only [sHyp, Einstein1917.Kosmologie.dE]
    ring
  rw [e, pd_add (Einstein1917.Kosmologie.differentiable_dE R y)
    (dmul (differentiableAt_apply 3 y) (differentiableAt_apply 3 y)),
    pd_mul (differentiableAt_apply 3 y) (differentiableAt_apply 3 y),
    Einstein1917.Kosmologie.pd_dE, pd_coord]
  fin_cases c <;> simp [sgn, Einstein1917.Kosmologie.pj]
  ring

lemma pd_inv_sHyp (R : ℝ) {y : Pt} (hy : sHyp R y ≠ 0) (c : Fin 4) :
    pd (fun z => (sHyp R z)⁻¹) c y = -(2 * sgn c * y c) / sHyp R y ^ 2 := by
  have h : HasFDerivAt (fun z => (sHyp R z)⁻¹)
      ((-(sHyp R y ^ 2)⁻¹) • fderiv ℝ (sHyp R) y) y :=
    (hasDerivAt_inv hy).comp_hasFDerivAt y
      ((contDiff_sHyp R).differentiable (by norm_num) y).hasFDerivAt
  have e := pd_sHyp R y c
  simp only [pd] at e
  simp only [pd, h.fderiv, _root_.smul_apply, smul_eq_mul, e]
  ring

lemma contDiffAt_gHyp (R : ℝ) {y : Pt} (hy : sHyp R y ≠ 0) (μ ν : Fin 4) :
    ContDiffAt ℝ 2 (fun z => gHyp R z μ ν) y := by
  unfold gHyp
  dsimp only [Matrix.of_apply]
  exact contDiffAt_const.sub
    (((contDiffAt_const.mul (contDiffAt_apply ℝ (fun _ : Fin 4 => ℝ) μ y)).mul
      (contDiffAt_const.mul (contDiffAt_apply ℝ (fun _ : Fin 4 => ℝ) ν y))).div
        (contDiff_sHyp R).contDiffAt hy)

lemma pd_gHyp (R : ℝ) {y : Pt} (hy : sHyp R y ≠ 0) (μ ν c : Fin 4) :
    pd (fun z => gHyp R z μ ν) c y =
      -(sgn μ * sgn ν) *
        (((if μ = c then 1 else 0) * y ν + y μ * (if ν = c then 1 else 0)) /
          sHyp R y - y μ * y ν * (2 * sgn c * y c) / sHyp R y ^ 2) := by
  have e : (fun z => gHyp R z μ ν) = fun z =>
      (if μ = ν then sgn μ else 0) - (sgn μ * sgn ν) * (z μ * z ν * (sHyp R z)⁻¹) := by
    funext z
    simp only [gHyp, Matrix.of_apply, div_eq_mul_inv]
    ring
  have hp := fun a : Fin 4 => (differentiableAt_apply a y :
    DifferentiableAt ℝ (fun z : Pt => z a) y)
  have hi : DifferentiableAt ℝ (fun z => (sHyp R z)⁻¹) y :=
    ((contDiff_sHyp R).differentiable (by norm_num) y).inv hy
  rw [e, pd_sub (differentiableAt_const _)
      ((dmul (dmul (hp μ) (hp ν)) hi).const_mul _), pd_const,
    pd_const_mul (dmul (dmul (hp μ) (hp ν)) hi),
    pd_mul (dmul (hp μ) (hp ν)) hi, pd_mul (hp μ) (hp ν), pd_inv_sHyp R hy]
  simp only [pd_coord]
  ring

lemma gHyp_symm (R : ℝ) (y : Pt) (μ ν : Fin 4) :
    gHyp R y μ ν = gHyp R y ν μ := by
  simp only [gHyp, Matrix.of_apply]
  by_cases h : μ = ν
  · subst ν; rfl
  · simp only [h, Ne.symm h, ite_false]
    ring

lemma br_gHyp (R : ℝ) {y : Pt} (hy : sHyp R y ≠ 0) (μ ν α : Fin 4) :
    br (gHyp R) μ ν α y = -sgn α * y α * gHyp R y μ ν / sHyp R y := by
  simp only [br, pd_gHyp R hy]
  simp only [gHyp, Matrix.of_apply]
  by_cases hmn : μ = ν <;> by_cases hma : μ = α <;> by_cases hna : ν = α <;>
    simp_all only [ite_true, ite_false, not_true_eq_false, not_false_eq_true, eq_comm] <;>
    field_simp <;> ring

lemma gHyp_mul_inv {R : ℝ} {y : Pt} (hR : R ≠ 0) (hy : sHyp R y ≠ 0) :
    gHyp R y * (Matrix.of fun μ ν =>
      (if μ = ν then sgn μ else 0) + y μ * y ν / R ^ 2) = 1 := by
  have hy' : R ^ 2 - y 0 ^ 2 - y 1 ^ 2 - y 2 ^ 2 + y 3 ^ 2 ≠ 0 := hy
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, gHyp, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp [sgn, sHyp] <;>
    field_simp <;> ring

lemma gup_gHyp {R : ℝ} {y : Pt} (hR : R ≠ 0) (hy : sHyp R y ≠ 0) (μ ν : Fin 4) :
    gup (gHyp R y) μ ν = (if μ = ν then sgn μ else 0) + y μ * y ν / R ^ 2 := by
  rw [gup_apply, Matrix.inv_eq_right_inv (gHyp_mul_inv hR hy)]
  simp only [Matrix.of_apply]
  by_cases h : μ = ν
  · subst ν; rfl
  · simp only [h, Ne.symm h, ite_false]
    ring

lemma chr23_gHyp {R : ℝ} {y : Pt} (hR : R ≠ 0) (hy : sHyp R y ≠ 0) (μ ν τ : Fin 4) :
    chr23 (gHyp R) μ ν τ y = -y τ * gHyp R y μ ν / R ^ 2 := by
  have hy' : R ^ 2 - y 0 ^ 2 - y 1 ^ 2 - y 2 ^ 2 + y 3 ^ 2 ≠ 0 := hy
  simp only [chr23, gup_gHyp hR hy, br_gHyp R hy, Fin.sum_univ_four]
  fin_cases τ <;> simp [sgn, sHyp] <;> field_simp <;> ring

lemma pd_chr23_gHyp {R : ℝ} {y : Pt} (hR : R ≠ 0) (hy : sHyp R y ≠ 0)
    (μ ν τ c : Fin 4) :
    pd (chr23 (gHyp R) μ ν τ) c y =
      -(y τ * pd (fun z => gHyp R z μ ν) c y +
        gHyp R y μ ν * (if τ = c then 1 else 0)) / R ^ 2 := by
  have hev : chr23 (gHyp R) μ ν τ =ᶠ[𝓝 y]
      fun z => -(R ^ 2)⁻¹ * (z τ * gHyp R z μ ν) := by
    filter_upwards [((contDiff_sHyp R).continuous.isOpen_preimage _ isOpen_ne).mem_nhds hy]
      with z hz
    rw [chr23_gHyp hR hz]
    ring
  have hg := (contDiffAt_gHyp R hy μ ν).differentiableAt (by norm_num)
  rw [pd_eq_of_eventuallyEq hev, pd_const_mul (dmul (differentiableAt_apply τ y) hg),
    pd_mul (differentiableAt_apply τ y) hg, pd_coord]
  ring

lemma sum_y_gHyp (R : ℝ) {y : Pt} (hy : sHyp R y ≠ 0) (τ : Fin 4) :
    ∑ α, y α * gHyp R y α τ = sgn τ * y τ * R ^ 2 / sHyp R y := by
  have hy' : R ^ 2 - y 0 ^ 2 - y 1 ^ 2 - y 2 ^ 2 + y 3 ^ 2 ≠ 0 := hy
  simp only [Fin.sum_univ_four, gHyp, Matrix.of_apply]
  fin_cases τ <;> simp [sgn, sHyp] <;> field_simp <;> ring

lemma pd_gHyp_skew (R : ℝ) {y : Pt} (hy : sHyp R y ≠ 0) (μ σ τ : Fin 4) :
    pd (fun z => gHyp R z μ σ) τ y - pd (fun z => gHyp R z μ τ) σ y =
      (gHyp R y μ σ * sgn τ * y τ - gHyp R y μ τ * sgn σ * y σ) / sHyp R y := by
  simp only [pd_gHyp R hy]
  simp only [gHyp, Matrix.of_apply]
  by_cases hms : μ = σ <;> by_cases hmt : μ = τ <;> by_cases hst : σ = τ <;>
    simp_all only [ite_true, ite_false, not_true_eq_false, not_false_eq_true, eq_comm] <;>
    field_simp <;> ring

lemma B43_gHyp {R : ℝ} {y : Pt} (hR : R ≠ 0) (hy : sHyp R y ≠ 0) (ρ μ σ τ : Fin 4) :
    B43 (gHyp R) y ρ μ σ τ =
      ((if ρ = τ then 1 else 0) * gHyp R y μ σ -
        (if ρ = σ then 1 else 0) * gHyp R y μ τ) / R ^ 2 := by
  have hp : ∀ a b c d : Fin 4,
      ∑ α, chr23 (gHyp R) a b α y * chr23 (gHyp R) α c d y =
        gHyp R y a b * y d / R ^ 4 * (sgn c * y c * R ^ 2 / sHyp R y) := by
    intro a b c d
    simp only [chr23_gHyp hR hy]
    rw [← sum_y_gHyp R hy c]
    simp only [Fin.sum_univ_four]
    field_simp
  calc
    B43 (gHyp R) y ρ μ σ τ =
        ((if ρ = τ then 1 else 0) * gHyp R y μ σ -
          (if ρ = σ then 1 else 0) * gHyp R y μ τ) / R ^ 2 +
        y ρ / R ^ 2 *
          (pd (fun z => gHyp R z μ σ) τ y - pd (fun z => gHyp R z μ τ) σ y -
            (gHyp R y μ σ * sgn τ * y τ - gHyp R y μ τ * sgn σ * y σ) / sHyp R y) := by
      simp only [B43, pd_chr23_gHyp hR hy, hp]
      field_simp
      ring
    _ = _ := by rw [pd_gHyp_skew R hy]; ring

lemma B44_gHyp {R : ℝ} {y : Pt} (hR : R ≠ 0) (hy : sHyp R y ≠ 0) (μ ν : Fin 4) :
    B44 (gHyp R) y μ ν = 3 / R ^ 2 * gHyp R y μ ν := by
  simp only [B44, B43_gHyp hR hy, ite_true]
  simp only [div_eq_mul_inv, sub_mul, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ite_mul]
  simp
  ring

lemma det_gHyp (R : ℝ) {y : Pt} (hy : sHyp R y ≠ 0) :
    (gHyp R y).det = -(R ^ 2 / sHyp R y) := by
  have hy' : R ^ 2 - y 0 ^ 2 - y 1 ^ 2 - y 2 ^ 2 + y 3 ^ 2 ≠ 0 := hy
  simp [gHyp, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, sgn]
  simp only [sHyp] at *
  field_simp
  ring

/-- The quasi-sphere chart solves (1) with T = 0 on sHyp > 0: G_μν = (3/R²) g_μν. -/
theorem G13_gHyp {R : ℝ} (hR : 0 < R) {y : Pt} (hy : 0 < sHyp R y) (μ ν : Fin 4) :
    G13 (gHyp R) y μ ν = 3 / R ^ 2 * gHyp R y μ ν := by
  have hdet : (gHyp R y).det < 0 := by
    rw [det_gHyp R hy.ne']
    exact neg_lt_zero.mpr (div_pos (sq_pos_of_pos hR) hy)
  have h := eq44 (gHyp R) {z | 0 < sHyp R z} y
    (isOpen_lt continuous_const (contDiff_sHyp R).continuous) hy
    (fun z _ a b => gHyp_symm R z a b)
    (fun a b => contDiffAt_gHyp R hy.ne' a b) hdet μ ν
  unfold G13
  rw [← h, B44_gHyp hR.ne' hy.ne']

end PartK1

/-! ## Part M1: `eq2`, `eqDet271` -/

section PartM1

theorem contDiff_gDS_M (R c : ℝ) (μ ν : Fin 4) :
    ContDiff ℝ 2 (fun x : Pt => gDS R c x μ ν) := by
  fin_cases μ <;> fin_cases ν <;> dsimp [gDS, Matrix.diagonal] <;> fun_prop

/-- (1) and (2), p. 270, and p. 272. -/
theorem eq2 : Eq2 := by
  intro R c hR hc
  constructor
  · intro x
    exact ⟨fun h => h.2,
      fun h => ⟨fun μ ν => (contDiff_gDS_M R c μ ν).contDiffAt, h⟩⟩
  · intro x hx
    refine ⟨G13_gDS hR hc hx, ?_⟩
    intro κ lam
    have hrhs (μ ν : Fin 4) : rhsM κ (gDS R c x) 0 μ ν = 0 := by
      simp [rhsM, lowM, scalM]
    change (∀ μ ν, G13 (gDS R c) x μ ν - lam * gDS R c x μ ν
      = rhsM κ (gDS R c x) 0 μ ν) ↔ _
    simp only [G13_gDS hR hc hx, hrhs]
    constructor
    · intro h
      have h00 := h 0 0
      norm_num [gDS] at h00
      linarith
    · rintro rfl μ ν
      exact sub_self _

set_option maxHeartbeats 1000000 in
/-- p. 271's g, its zeros, g₄₄ and the radial integral. -/
theorem eqDet271 : EqDet271 := by
  have hdet (R c : ℝ) (x : Pt) : (gDS R c x).det
      = -(c ^ 2 * R ^ 4 * Real.sin (x 0 / R) ^ 4 * Real.sin (x 1) ^ 2
        * Real.cos (x 0 / R) ^ 2) := by
    simp only [gDS, Matrix.det_diagonal, Fin.prod_univ_four]
    dsimp
    ring
  refine ⟨hdet, ?_, ?_, ?_, ?_⟩
  · intro R c x
    have hscale : (gDS R c x).det = c ^ 2 * g271 R x := by
      rw [hdet]
      unfold g271
      ring
    rw [hscale]
    constructor
    · intro h
      have hz : (c ^ 2 - 1) * g271 R x = 0 := by
        linear_combination h
      simpa only [sub_eq_zero] using mul_eq_zero.mp hz
    · rintro (h | h) <;> simp [h]
  · intro R c r ψ θ t hR hc hr hrmax hψ hψmax
    have htop : (Real.pi * R / 2) / R = Real.pi / 2 := by
      field_simp
    have hr0 : 0 ≤ r / R := div_nonneg hr hR.le
    have hrmax' : r / R ≤ Real.pi / 2 := (div_le_iff₀ hR).2 (by linarith)
    have hsinr : Real.sin (r / R) = 0 ↔ r = 0 := by
      rw [Real.sin_eq_zero_iff_of_lt_of_lt (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])]
      simp [hR.ne']
    have hcosr : Real.cos (r / R) = 0 ↔ r = Real.pi * R / 2 := by
      constructor
      · intro h
        have heq : r / R = Real.pi / 2 := by
          by_contra hne
          exact (Real.cos_pos_of_mem_Ioo
            ⟨by linarith [Real.pi_pos], lt_of_le_of_ne hrmax' hne⟩).ne' h
        have := (div_eq_iff hR.ne').mp heq
        linarith
      · rintro rfl
        rw [htop, Real.cos_pi_div_two]
    have hsinψ : Real.sin ψ = 0 ↔ ψ = 0 ∨ ψ = Real.pi := by
      constructor
      · intro h
        by_cases h0 : ψ = 0
        · exact Or.inl h0
        · right
          by_contra hpi
          exact (Real.sin_pos_of_pos_of_lt_pi (lt_of_le_of_ne hψ (Ne.symm h0))
            (lt_of_le_of_ne hψmax hpi)).ne' h
      · rintro (rfl | rfl) <;> simp
    rw [hdet]
    simp only [ptDS, Matrix.cons_val_zero, Matrix.cons_val_one]
    simp only [neg_eq_zero, mul_eq_zero, pow_eq_zero_iff (by decide : 2 ≠ 0),
      pow_eq_zero_iff (by decide : 4 ≠ 0), hR.ne', hc, hsinr, hcosr, hsinψ, false_or]
    generalize (r = 0) = P₁
    generalize (r = Real.pi * R / 2) = P₂
    generalize (ψ = 0) = P₃
    generalize (ψ = Real.pi) = P₄
    clear * -
    tauto
  · intro R c ψ θ t hR
    have htop : (Real.pi * R / 2) / R = Real.pi / 2 := by
      field_simp
    simp [gDS, ptDS, htop, Real.cos_pi_div_two]
  · intro R c ψ θ t
    simp [gDS, ptDS, intervalIntegral.integral_const]

end PartM1

/-! ## Part MH: `eqScheinbar` -/

section PartMH

open Einstein1917.Kosmologie (dE gE sd pj contDiff_pj contDiff_dE det_gE)
open Einstein1915.Nov4 (pd_mul pd_const_mul)

lemma det_gHem_M {R c : ℝ} (hR : R ≠ 0) {y : Pt}
    (hd : R ^ 2 - (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) ≠ 0) :
    (gHem R c y).det = -c ^ 2 := by
  have he : gHem R c y =
      diagonal ![1, 1, 1, c ^ 2 * dE R y / R ^ 2] * gE R y := by
    ext μ ν
    fin_cases μ <;> fin_cases ν <;>
      simp [gHem, gE, hE, sd, pj, dE, Matrix.diagonal_mul]
  rw [he, Matrix.det_mul, det_gE hd, Matrix.det_diagonal]
  simp only [Fin.prod_univ_four, Matrix.cons_val, one_mul]
  dsimp only [dE]
  field_simp

lemma contDiffAt_gHem (R c : ℝ) {y : Pt}
    (hd : R ^ 2 - (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) ≠ 0) (μ ν : Fin 4) :
    ContDiffAt ℝ 2 (fun z => gHem R c z μ ν) y := by
  have hh : ContDiffAt ℝ 2 (fun z => hE R z μ ν) y :=
    contDiffAt_const.add (((contDiff_pj μ).contDiffAt.mul
      (contDiff_pj ν).contDiffAt).div (contDiff_dE R).contDiffAt hd)
  simp only [gHem, of_apply]
  split_ifs
  · exact ((contDiffAt_const.mul (contDiff_dE R).contDiffAt).div_const (R ^ 2)).sub hh
  · exact contDiffAt_const.sub hh

lemma sq_PhiHem (R : ℝ) (x : Pt) :
    PhiHem R x 0 ^ 2 + PhiHem R x 1 ^ 2 + PhiHem R x 2 ^ 2 =
      R ^ 2 * Real.sin (x 0 / R) ^ 2 := by
  calc
    _ = R ^ 2 * Real.sin (x 0 / R) ^ 2 *
        (Real.sin (x 1) ^ 2 * (Real.cos (x 2) ^ 2 + Real.sin (x 2) ^ 2) +
          Real.cos (x 1) ^ 2) := by simp only [PhiHem, Matrix.cons_val]; ring
    _ = _ := by rw [Real.cos_sq_add_sin_sq, mul_one, Real.sin_sq_add_cos_sq, mul_one]

lemma dHem_PhiHem (R : ℝ) (x : Pt) :
    R ^ 2 - (PhiHem R x 0 ^ 2 + PhiHem R x 1 ^ 2 + PhiHem R x 2 ^ 2) =
      R ^ 2 * Real.cos (x 0 / R) ^ 2 := by
  rw [sq_PhiHem]
  linear_combination -(R ^ 2) * Real.sin_sq_add_cos_sq (x 0 / R)

lemma pd_comp_coord {φ : ℝ → ℝ} {φ' : ℝ} {x : Pt} (i μ : Fin 4)
    (h : HasDerivAt φ φ' (x i)) :
    pd (fun y => φ (y i)) μ x = φ' * (if μ = i then 1 else 0) := by
  have h2 : HasFDerivAt (fun y : Pt => φ (y i))
      (φ' • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) x :=
    h.comp_hasFDerivAt x (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) i x)
  simp only [pd, h2.fderiv, _root_.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  by_cases hμ : μ = i <;> simp [hμ]

lemma jac_PhiHem {R : ℝ} (hR : R ≠ 0) (x : Pt) :
    jac (PhiHem R) x =
      !![Real.cos (x 0 / R) * Real.sin (x 1) * Real.cos (x 2),
          R * Real.sin (x 0 / R) * Real.cos (x 1) * Real.cos (x 2),
          -(R * Real.sin (x 0 / R) * Real.sin (x 1) * Real.sin (x 2)), 0;
        Real.cos (x 0 / R) * Real.sin (x 1) * Real.sin (x 2),
          R * Real.sin (x 0 / R) * Real.cos (x 1) * Real.sin (x 2),
          R * Real.sin (x 0 / R) * Real.sin (x 1) * Real.cos (x 2), 0;
        Real.cos (x 0 / R) * Real.cos (x 1),
          -(R * Real.sin (x 0 / R) * Real.sin (x 1)), 0, 0;
        0, 0, 0, 1] := by
  have hs μ : pd (fun y : Pt => R * Real.sin (y 0 / R)) μ x =
      Real.cos (x 0 / R) * (if μ = 0 then 1 else 0) := by
    have h := (((hasDerivAt_id (x 0)).div_const R).sin).const_mul R
    have hd : R * (Real.cos (x 0 / R) * (1 / R)) = Real.cos (x 0 / R) := by
      field_simp
    exact pd_comp_coord 0 μ (h.congr_deriv hd)
  have hsin i μ := pd_comp_coord (x := x) i μ (Real.hasDerivAt_sin (x i))
  have hcos i μ := pd_comp_coord (x := x) i μ (Real.hasDerivAt_cos (x i))
  ext a μ
  fin_cases a <;>
    simp [jac, PhiHem] <;>
    simp (disch := fun_prop) only [hs, hsin, hcos, pd_mul,
      Einstein1916.Grundlage.pd_coord'] <;>
    fin_cases μ <;> simp <;> ring

lemma pullG_gHem (R c : ℝ) (Φ : Pt → Pt) (x : Pt) (μ ν : Fin 4) :
    pullG (gHem R c) Φ x μ ν =
      jac Φ x 3 μ * jac Φ x 3 ν *
          (c ^ 2 * (R ^ 2 - (Φ x 0 ^ 2 + Φ x 1 ^ 2 + Φ x 2 ^ 2)) / R ^ 2) -
        (jac Φ x 0 μ * jac Φ x 0 ν + jac Φ x 1 μ * jac Φ x 1 ν +
          jac Φ x 2 μ * jac Φ x 2 ν) -
        (Φ x 0 * jac Φ x 0 μ + Φ x 1 * jac Φ x 1 μ + Φ x 2 * jac Φ x 2 μ) *
          (Φ x 0 * jac Φ x 0 ν + Φ x 1 * jac Φ x 1 ν + Φ x 2 * jac Φ x 2 ν) /
          (R ^ 2 - (Φ x 0 ^ 2 + Φ x 1 ^ 2 + Φ x 2 ^ 2)) := by
  simp only [pullG, of_apply, gHem, hE, sd, pj, Fin.sum_univ_four]
  norm_num
  ring

lemma PhiHem_dot_jac {R : ℝ} (hR : R ≠ 0) (x : Pt) (μ : Fin 4) :
    PhiHem R x 0 * jac (PhiHem R) x 0 μ +
        PhiHem R x 1 * jac (PhiHem R) x 1 μ +
        PhiHem R x 2 * jac (PhiHem R) x 2 μ =
      if μ = 0 then R * Real.sin (x 0 / R) * Real.cos (x 0 / R) else 0 := by
  have hθ := Real.cos_sq_add_sin_sq (x 2)
  have hψ := Real.sin_sq_add_cos_sq (x 1)
  fin_cases μ <;> simp [PhiHem, jac_PhiHem hR] <;> try ring1
  · linear_combination R * Real.sin (x 0 / R) * Real.cos (x 0 / R) *
        Real.sin (x 1) ^ 2 * hθ + R * Real.sin (x 0 / R) * Real.cos (x 0 / R) * hψ
  · linear_combination R ^ 2 * Real.sin (x 0 / R) ^ 2 *
        Real.sin (x 1) * Real.cos (x 1) * hθ

lemma jac_PhiHem_gram {R : ℝ} (hR : R ≠ 0) (x : Pt) (μ ν : Fin 4) :
    jac (PhiHem R) x 0 μ * jac (PhiHem R) x 0 ν +
        jac (PhiHem R) x 1 μ * jac (PhiHem R) x 1 ν +
        jac (PhiHem R) x 2 μ * jac (PhiHem R) x 2 ν =
      diagonal ![Real.cos (x 0 / R) ^ 2, R ^ 2 * Real.sin (x 0 / R) ^ 2,
        R ^ 2 * Real.sin (x 0 / R) ^ 2 * Real.sin (x 1) ^ 2, 0] μ ν := by
  have hθ := Real.cos_sq_add_sin_sq (x 2)
  have hψ := Real.sin_sq_add_cos_sq (x 1)
  fin_cases μ <;> fin_cases ν <;> simp [jac_PhiHem hR, diagonal] <;> try ring1
  · linear_combination Real.cos (x 0 / R) ^ 2 * Real.sin (x 1) ^ 2 * hθ +
        Real.cos (x 0 / R) ^ 2 * hψ
  · linear_combination R * Real.sin (x 0 / R) * Real.cos (x 0 / R) *
        Real.sin (x 1) * Real.cos (x 1) * hθ
  · linear_combination R * Real.sin (x 0 / R) * Real.cos (x 0 / R) *
        Real.sin (x 1) * Real.cos (x 1) * hθ
  · linear_combination R ^ 2 * Real.sin (x 0 / R) ^ 2 * Real.cos (x 1) ^ 2 * hθ +
        R ^ 2 * Real.sin (x 0 / R) ^ 2 * hψ
  · linear_combination R ^ 2 * Real.sin (x 0 / R) ^ 2 * Real.sin (x 1) ^ 2 * hθ

lemma pullG_PhiHem {R : ℝ} (hR : R ≠ 0) (c : ℝ) {x : Pt}
    (hx : Real.cos (x 0 / R) ≠ 0) :
    pullG (gHem R c) (PhiHem R) x = gDS R c x := by
  have hr := Real.sin_sq_add_cos_sq (x 0 / R)
  ext μ ν
  rw [pullG_gHem, dHem_PhiHem, PhiHem_dot_jac hR, PhiHem_dot_jac hR,
    jac_PhiHem_gram hR, jac_PhiHem hR]
  fin_cases μ <;> fin_cases ν <;> simp [gDS, diagonal] <;>
    field_simp
  nlinarith

/-- p. 271, "nur scheinbare Verletzung der Stetigkeitsbedingung". -/
theorem eqScheinbar : EqScheinbar := by
  intro R c hR hc
  constructor
  · intro y hy
    have hd : R ^ 2 - (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) ≠ 0 := (sub_pos.mpr hy).ne'
    have hdet := det_gHem_M (c := c) hR.ne' hd
    refine ⟨⟨contDiffAt_gHem R c hd, ?_⟩, hdet, G13_gHem hR hc hy⟩
    rw [hdet]
    exact neg_ne_zero.mpr (pow_ne_zero 2 hc.ne')
  · intro x hx
    refine ⟨?_, pullG_PhiHem hR.ne' c hx⟩
    apply sub_pos.mp
    rw [dHem_PhiHem]
    exact mul_pos (sq_pos_of_ne_zero hR.ne') (sq_pos_of_ne_zero hx)

end PartMH

/-! ## Part MK: `eqEcht` -/

section PartMK

lemma contDiff_sHyp_M (R : ℝ) : ContDiff ℝ 2 (sHyp R) := by
  unfold sHyp
  fun_prop

lemma contDiffAt_gHyp_M (R : ℝ) {y : Pt} (hy : sHyp R y ≠ 0) (μ ν : Fin 4) :
    ContDiffAt ℝ 2 (fun z => gHyp R z μ ν) y := by
  have hp (i : Fin 4) : ContDiffAt ℝ 2 (fun z : Pt => z i) y :=
    (contDiff_pi.1 contDiff_id i).contDiffAt
  exact contDiffAt_const.sub
    (((contDiffAt_const.mul (hp μ)).mul (contDiffAt_const.mul (hp ν))).div
      (contDiff_sHyp_M R).contDiffAt hy)

lemma det_gHyp_M {R : ℝ} {y : Pt} (hy : sHyp R y ≠ 0) :
    (gHyp R y).det = -(R ^ 2 / sHyp R y) := by
  have he : gHyp R y = Matrix.diagonal sgn *
      (1 + Matrix.replicateCol Unit (fun i => -y i) *
        Matrix.replicateRow Unit (fun i => sgn i * y i / sHyp R y)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gHyp, sgn, Matrix.mul_apply, Fin.sum_univ_four] <;> ring
  rw [he, Matrix.det_mul, Matrix.det_diagonal,
    Matrix.det_one_add_replicateCol_mul_replicateRow]
  simp [Fin.prod_univ_four, dotProduct, Fin.sum_univ_four, sgn]
  field_simp
  simp only [sHyp]
  ring

lemma rhsM_zero_iff {κ : ℝ} {g T : Matrix (Fin 4) (Fin 4) ℝ}
    (hκ : κ ≠ 0) (hg : g.det ≠ 0) : (∀ μ ν, rhsM κ g T μ ν = 0) ↔ T = 0 := by
  constructor
  · intro h
    have hl (μ ν : Fin 4) : lowM g T μ ν = (1 / 2 : ℝ) * scalM g T * g μ ν := by
      have hh := h μ ν
      unfold rhsM at hh
      have hh' := (mul_eq_zero.mp hh).resolve_left (neg_ne_zero.mpr hκ)
      linear_combination hh'
    have ht : scalM g T = 0 := by
      have hh := Einstein1917.Kosmologie.sum_gup_low hg T
      have he (α β : Fin 4) : gup g α β * lowM g T α β =
          (1 / 2 * scalM g T) * (gup g α β * g α β) := by rw [hl]; ring
      simp only [he, ← Finset.mul_sum] at hh
      rw [Einstein1917.Kosmologie.sum_gup_g hg] at hh
      linarith
    have hz : g * T * gᵀ = 0 := by
      ext μ ν
      rw [← Einstein1917.Kosmologie.lowM_eq, hl, ht]
      simp
    have hh := congrArg (fun M => g⁻¹ * M * gᵀ⁻¹) hz
    have hu := isUnit_iff_ne_zero.mpr hg
    have hut : IsUnit gᵀ.det := by rwa [Matrix.det_transpose]
    have he : g⁻¹ * (g * T * gᵀ) * gᵀ⁻¹ = T := by
      calc
        _ = (g⁻¹ * g) * T * (gᵀ * gᵀ⁻¹) := by simp only [Matrix.mul_assoc]
        _ = T := by rw [Matrix.nonsing_inv_mul g hu, Matrix.mul_nonsing_inv gᵀ hut,
          Matrix.one_mul, Matrix.mul_one]
    simpa only [he, Matrix.mul_zero, Matrix.zero_mul] using hh
  · rintro rfl μ ν
    simp [rhsM, lowM, scalM]

lemma sHyp_PhiHyp (R c : ℝ) (x : Pt) :
    sHyp R (PhiHyp R c x) = R ^ 2 * Real.sin (x 0 / R) ^ 2 * Real.cos (x 1) ^ 2 := by
  change R ^ 2 - (R * Real.sin (x 0 / R) * Real.sin (x 1) * Real.cos (x 2)) ^ 2 -
    (R * Real.sin (x 0 / R) * Real.sin (x 1) * Real.sin (x 2)) ^ 2 -
    (R * Real.cos (x 0 / R) * Real.cosh (c * x 3 / R)) ^ 2 +
    (R * Real.cos (x 0 / R) * Real.sinh (c * x 3 / R)) ^ 2 = _
  linear_combination
    -R ^ 2 * Real.sin_sq_add_cos_sq (x 0 / R) -
    R ^ 2 * Real.sin (x 0 / R) ^ 2 * Real.sin_sq_add_cos_sq (x 1) -
    R ^ 2 * Real.sin (x 0 / R) ^ 2 * Real.sin (x 1) ^ 2 * Real.sin_sq_add_cos_sq (x 2) -
    R ^ 2 * Real.cos (x 0 / R) ^ 2 * Real.cosh_sq (c * x 3 / R)

lemma sHyp_pHyp (R ψ θ : ℝ) :
    sHyp R (pHyp R ψ θ) = R ^ 2 * Real.cos ψ ^ 2 := by
  change R ^ 2 - (R * Real.sin ψ * Real.cos θ) ^ 2 -
    (R * Real.sin ψ * Real.sin θ) ^ 2 - 0 ^ 2 + 0 ^ 2 = _
  linear_combination -R ^ 2 * Real.sin_sq_add_cos_sq ψ -
    R ^ 2 * Real.sin ψ ^ 2 * Real.sin_sq_add_cos_sq θ

lemma continuous_PhiHyp (R c : ℝ) : Continuous (PhiHyp R c) := by
  unfold PhiHyp
  fun_prop

lemma PhiHyp_boundary {R : ℝ} (hR : R ≠ 0) (c ψ θ t : ℝ) :
    PhiHyp R c (ptDS (Real.pi * R / 2) ψ θ t) = pHyp R ψ θ := by
  have he : Real.pi * R / 2 / R = Real.pi / 2 := by field_simp
  ext i
  fin_cases i <;> simp [PhiHyp, ptDS, pHyp, he]

lemma PhiHyp_ne_pHyp {R : ℝ} (hR : 0 < R) (c ψ θ : ℝ) {x : Pt}
    (hx : |x 0| < Real.pi * R / 2) : PhiHyp R c x ≠ pHyp R ψ θ := by
  have hb := abs_lt.mp hx
  have hc : 0 < Real.cos (x 0 / R) := by
    apply Real.cos_pos_of_mem_Ioo
    constructor
    · rw [lt_div_iff₀ hR]
      nlinarith [hb.1]
    · rw [div_lt_iff₀ hR]
      nlinarith [hb.2]
  intro he
  have hh := congrFun he 2
  have hp : 0 < R * Real.cos (x 0 / R) * Real.cosh (c * x 3 / R) :=
    mul_pos (mul_pos hR hc) (Real.cosh_pos _)
  change R * Real.cos (x 0 / R) * Real.cosh (c * x 3 / R) = 0 at hh
  linarith

lemma jac_PhiHyp {R : ℝ} (hR : R ≠ 0) (c : ℝ) (x : Pt) :
    jac (PhiHyp R c) x =
      !![Real.cos (x 0 / R) * Real.sin (x 1) * Real.cos (x 2),
          R * Real.sin (x 0 / R) * Real.cos (x 1) * Real.cos (x 2),
          -(R * Real.sin (x 0 / R) * Real.sin (x 1) * Real.sin (x 2)), 0;
        Real.cos (x 0 / R) * Real.sin (x 1) * Real.sin (x 2),
          R * Real.sin (x 0 / R) * Real.cos (x 1) * Real.sin (x 2),
          R * Real.sin (x 0 / R) * Real.sin (x 1) * Real.cos (x 2), 0;
        -(Real.sin (x 0 / R) * Real.cosh (c * x 3 / R)), 0, 0,
          c * Real.cos (x 0 / R) * Real.sinh (c * x 3 / R);
        -(Real.sin (x 0 / R) * Real.sinh (c * x 3 / R)), 0, 0,
          c * Real.cos (x 0 / R) * Real.cosh (c * x 3 / R)] := by
  have hd (i : Fin 4) := hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) i x
  have hr := (hd 0).mul_const R⁻¹
  have ht := ((hd 3).const_mul c).mul_const R⁻¹
  have h0 := ((hr.sin.const_mul R).mul (hd 1).sin).mul (hd 2).cos
  have h1 := ((hr.sin.const_mul R).mul (hd 1).sin).mul (hd 2).sin
  have h2 := (hr.cos.const_mul R).mul ht.cosh
  have h3 := (hr.cos.const_mul R).mul ht.sinh
  have e0 := h0.fderiv
  have e1 := h1.fderiv
  have e2 := h2.fderiv
  have e3 := h3.fderiv
  change fderiv ℝ (fun y : Pt => R * Real.sin (y 0 * R⁻¹) * Real.sin (y 1) * Real.cos (y 2)) x = _ at e0
  change fderiv ℝ (fun y : Pt => R * Real.sin (y 0 * R⁻¹) * Real.sin (y 1) * Real.sin (y 2)) x = _ at e1
  change fderiv ℝ (fun y : Pt => R * Real.cos (y 0 * R⁻¹) * Real.cosh (c * y 3 * R⁻¹)) x = _ at e2
  change fderiv ℝ (fun y : Pt => R * Real.cos (y 0 * R⁻¹) * Real.sinh (c * y 3 * R⁻¹)) x = _ at e3
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jac, PhiHyp, pd, div_eq_mul_inv, e0, e1, e2, e3] <;>
    field_simp

lemma pullG_gHyp_formula (R : ℝ) (Φ : Pt → Pt) (x : Pt) (μ ν : Fin 4) :
    pullG (gHyp R) Φ x μ ν =
      (∑ a, sgn a * jac Φ x a μ * jac Φ x a ν) -
      (∑ a, sgn a * Φ x a * jac Φ x a μ) *
        (∑ a, sgn a * Φ x a * jac Φ x a ν) / sHyp R (Φ x) := by
  simp only [pullG, gHyp, Matrix.of_apply, Fin.sum_univ_four, sgn]
  norm_num
  ring

lemma jac_PhiHyp_normal {R : ℝ} (hR : R ≠ 0) (c : ℝ) (x : Pt) (μ : Fin 4) :
    (∑ a, sgn a * PhiHyp R c x a * jac (PhiHyp R c) x a μ) =
      (R * Real.sin (x 0 / R) * Real.cos (x 1)) *
        ![Real.cos (x 0 / R) * Real.cos (x 1),
          -(R * Real.sin (x 0 / R) * Real.sin (x 1)), 0, 0] μ := by
  rw [jac_PhiHyp hR]
  fin_cases μ <;> simp [Fin.sum_univ_four, PhiHyp, sgn] <;>
    ring_nf <;> simp only [Real.cos_sq', Real.cosh_sq] <;> ring

lemma jac_PhiHyp_metric {R : ℝ} (hR : R ≠ 0) (c : ℝ) (x : Pt) (μ ν : Fin 4) :
    (∑ a, sgn a * jac (PhiHyp R c) x a μ * jac (PhiHyp R c) x a ν) -
      ![Real.cos (x 0 / R) * Real.cos (x 1),
        -(R * Real.sin (x 0 / R) * Real.sin (x 1)), 0, 0] μ *
      ![Real.cos (x 0 / R) * Real.cos (x 1),
        -(R * Real.sin (x 0 / R) * Real.sin (x 1)), 0, 0] ν = gDS R c x μ ν := by
  rw [jac_PhiHyp hR]
  fin_cases μ <;> fin_cases ν <;> simp [Fin.sum_univ_four, sgn, gDS] <;>
    ring_nf <;> simp only [Real.cos_sq', Real.cosh_sq] <;> ring

lemma pullG_gHyp {R : ℝ} (hR : R ≠ 0) (c : ℝ) (x : Pt)
    (hx : Real.sin (x 0 / R) * Real.cos (x 1) ≠ 0) :
    pullG (gHyp R) (PhiHyp R c) x = gDS R c x := by
  have hq : R * Real.sin (x 0 / R) * Real.cos (x 1) ≠ 0 := by
    rwa [mul_assoc, mul_ne_zero_iff, and_iff_right hR]
  have hs : sHyp R (PhiHyp R c x) = (R * Real.sin (x 0 / R) * Real.cos (x 1)) ^ 2 := by
    rw [sHyp_PhiHyp]
    ring
  ext μ ν
  rw [pullG_gHyp_formula, jac_PhiHyp_normal hR, jac_PhiHyp_normal hR, hs]
  rw [← jac_PhiHyp_metric hR]
  arith_congr
  apply (div_eq_iff (pow_ne_zero 2 hq)).2
  ring

/-- p. 271, "eine echte Singularität", false, and p. 272's matter on the surface. -/
theorem eqEcht : EqEcht := by
  intro R c hR _hc
  refine ⟨?_, ?_, ?_⟩
  · intro y hy
    have hd : (gHyp R y).det ≠ 0 := by
      rw [det_gHyp_M hy.ne']
      exact neg_ne_zero.mpr (div_ne_zero (pow_ne_zero 2 hR.ne') hy.ne')
    refine ⟨⟨fun μ ν => contDiffAt_gHyp_M R hy.ne' μ ν, hd⟩,
      det_gHyp_M hy.ne', G13_gHyp hR hy, ?_⟩
    intro κ hκ T
    change (∀ μ ν, G13 (gHyp R) y μ ν - 3 / R ^ 2 * gHyp R y μ ν =
      rhsM κ (gHyp R y) T μ ν) ↔ T = 0
    simp only [G13_gHyp hR hy, sub_self]
    rw [← rhsM_zero_iff hκ hd]
    exact forall_congr' fun μ => forall_congr' fun ν => eq_comm
  · intro x hx
    refine ⟨?_, pullG_gHyp hR.ne' c x hx⟩
    rw [sHyp_PhiHyp]
    have hsin := (mul_ne_zero_iff.mp hx).1
    have hcos := (mul_ne_zero_iff.mp hx).2
    exact mul_pos (mul_pos (sq_pos_of_pos hR) (sq_pos_of_ne_zero hsin))
      (sq_pos_of_ne_zero hcos)
  · intro ψ θ t hψ
    refine ⟨?_, ?_, fun x hx => PhiHyp_ne_pHyp hR c ψ θ hx⟩
    · have hcont : Continuous (fun r => PhiHyp R c (ptDS r ψ θ t)) :=
        (continuous_PhiHyp R c).comp (by unfold ptDS; fun_prop)
      have ht := hcont.tendsto (Real.pi * R / 2)
      rw [PhiHyp_boundary hR.ne'] at ht
      exact ht.mono_left nhdsWithin_le_nhds
    · rw [sHyp_pHyp]
      exact mul_pos (sq_pos_of_pos hR) (sq_pos_of_ne_zero hψ)

end PartMK

end Einstein1918.DeSitter
