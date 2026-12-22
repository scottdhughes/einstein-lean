import EinsteinFormal.Friedmann1922.Statements60

/-!
# Proofs for Friedmann (1922) and Einstein (1922–1923), leg 60

Proves all eight statements of `EinsteinFormal.Friedmann1922.Statements60`:
* `eqFriedmannMetric`
* `eqFriedmannFieldEquations`
* `eqFriedmannConservation`
* `eqFriedmannBianchiMass`
* `eqFriedmannStaticLimit`
* `eqFriedmannDeSitter`
* `eqEinstein1922Error`
* `eqFriedmannCycloid`
-/

namespace Einstein1922.Friedmann

open Matrix Finset Set Filter Topology
open EinsteinFormal.Core
open Einstein1917.Kosmologie (T6 lowM Rel14)

/-! ## 1. Metric symmetry, determinant, and diagonal inverse -/

theorem eqFriedmannMetric : EqFriedmannMetric := by
  intro R x
  refine ⟨?_, ?_, ?_⟩
  · intro μ ν
    fin_cases μ <;> fin_cases ν <;> simp [gFLRW]
  · simp [gFLRW, Matrix.det_diagonal, Fin.prod_univ_four]
    ring
  · intro hR hch
    have hdet : (gFLRW R x).det ≠ 0 := by
      have hd : (gFLRW R x).det = -(R (x 3) ^ 6 * Real.sin (x 0) ^ 4 * Real.sin (x 1) ^ 2) := by
        simp [gFLRW, Matrix.det_diagonal, Fin.prod_univ_four]; ring
      rw [hd]
      exact neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero (pow_ne_zero 6 hR) (pow_ne_zero 4 hch.1))
        (pow_ne_zero 2 hch.2))
    refine ⟨hdet, ?_⟩
    unfold invMetric
    apply Matrix.inv_eq_right_inv
    ext i j
    have hs0 : Real.sin (x 0) ≠ 0 := hch.1
    have hs1 : Real.sin (x 1) ≠ 0 := hch.2
    fin_cases i <;> fin_cases j <;>
      simp [gFLRW, gFLRWInv, Matrix.mul_apply, Fin.sum_univ_four] <;>
      field_simp [hR, hs0, hs1]

/-! ## 2. Coordinate partial-derivative helpers -/

private lemma differentiableAt_deriv_of_contDiffAt2 {R : ℝ → ℝ} {t : ℝ} (hR2 : ContDiffAt ℝ 2 R t) :
    DifferentiableAt ℝ (deriv R) t := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ R) t :=
    (hR2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hclm : DifferentiableAt ℝ (fun s => fderiv ℝ R s 1) t :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp t hfd
  refine hclm.congr_of_eventuallyEq ?_
  filter_upwards [hR2.eventually (by simp)] with s hs
  exact (hs.differentiableAt (by norm_num)).hasFDerivAt.hasDerivAt.deriv

private lemma pderiv_coord (f : ℝ → ℝ) (i c : Fin 4) (x : Point 4) (hf : DifferentiableAt ℝ f (x i)) :
    pderiv (fun z : Point 4 => f (z i)) c x = if c = i then deriv f (x i) else 0 := by
  let pr : Point 4 →L[ℝ] ℝ := ContinuousLinearMap.proj i
  have hcomp : HasFDerivAt (fun z : Point 4 => f (z i)) ((deriv f (x i)) • pr) x := by
    have h1 : HasFDerivAt (fun z : Point 4 => f (z i)) ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv f (x i))).comp pr) x :=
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

private lemma pderiv_gFLRW_00 (R : ℝ → ℝ) (c : Fin 4) (x : Point 4) (hR : DifferentiableAt ℝ R (x 3)) :
    pderiv (fun z => gFLRW R z 0 0) c x = if c = 3 then -(2 * R (x 3) * deriv R (x 3)) else 0 := by
  have hfn : (fun z => gFLRW R z 0 0) = fun z => -((fun t => R t ^ 2) (z 3)) := by
    funext z; simp [gFLRW]
  rw [hfn, pderiv_neg, pderiv_coord (fun t => R t ^ 2) 3 c x (hR.pow 2)]
  have hd : deriv (fun t => R t ^ 2) (x 3) = 2 * R (x 3) * deriv R (x 3) := by
    have := (hR.hasDerivAt.fun_pow 2).deriv
    rw [this]; ring
  rw [hd]; split_ifs <;> simp

private lemma pderiv_gFLRW_11 (R : ℝ → ℝ) (c : Fin 4) (x : Point 4) (hR : DifferentiableAt ℝ R (x 3)) :
    pderiv (fun z => gFLRW R z 1 1) c x =
      if c = 0 then -(R (x 3) ^ 2 * (2 * Real.sin (x 0) * Real.cos (x 0)))
      else if c = 3 then -(2 * R (x 3) * deriv R (x 3) * Real.sin (x 0) ^ 2)
      else 0 := by
  have hfn : (fun z => gFLRW R z 1 1) = fun z => -((fun w => R (w 3) ^ 2) z * (fun w => Real.sin (w 0) ^ 2) z) := by
    funext z; simp [gFLRW]
  rw [hfn, pderiv_neg, pderiv_mul_at (diff_coord (fun t => R t ^ 2) 3 x (hR.pow 2))
    (diff_coord (fun t => Real.sin t ^ 2) 0 x (Real.differentiableAt_sin.pow 2))]
  rw [pderiv_coord (fun t => R t ^ 2) 3 c x (hR.pow 2),
      pderiv_coord (fun t => Real.sin t ^ 2) 0 c x (Real.differentiableAt_sin.pow 2)]
  have hdR : deriv (fun t => R t ^ 2) (x 3) = 2 * R (x 3) * deriv R (x 3) := by
    rw [(hR.hasDerivAt.fun_pow 2).deriv]; ring
  have hdS : deriv (fun t => Real.sin t ^ 2) (x 0) = 2 * Real.sin (x 0) * Real.cos (x 0) := by
    rw [((Real.hasDerivAt_sin (x 0)).fun_pow 2).deriv]; ring
  rw [hdR, hdS]
  fin_cases c <;> simp

private lemma pderiv_gFLRW_22 (R : ℝ → ℝ) (c : Fin 4) (x : Point 4) (hR : DifferentiableAt ℝ R (x 3)) :
    pderiv (fun z => gFLRW R z 2 2) c x =
      if c = 0 then -(R (x 3) ^ 2 * (2 * Real.sin (x 0) * Real.cos (x 0)) * Real.sin (x 1) ^ 2)
      else if c = 1 then -(R (x 3) ^ 2 * Real.sin (x 0) ^ 2 * (2 * Real.sin (x 1) * Real.cos (x 1)))
      else if c = 3 then -(2 * R (x 3) * deriv R (x 3) * Real.sin (x 0) ^ 2 * Real.sin (x 1) ^ 2)
      else 0 := by
  have hfn : (fun z => gFLRW R z 2 2) =
      fun z => -((fun w => R (w 3) ^ 2 * Real.sin (w 0) ^ 2) z * (fun w => Real.sin (w 1) ^ 2) z) := by
    funext z; simp [gFLRW]
  have hdA : DifferentiableAt ℝ (fun w : Point 4 => R (w 3) ^ 2) x :=
    diff_coord (fun t => R t ^ 2) 3 x (hR.pow 2)
  have hdB : DifferentiableAt ℝ (fun w : Point 4 => Real.sin (w 0) ^ 2) x :=
    diff_coord (fun t => Real.sin t ^ 2) 0 x (Real.differentiableAt_sin.pow 2)
  have hdC : DifferentiableAt ℝ (fun w : Point 4 => Real.sin (w 1) ^ 2) x :=
    diff_coord (fun t => Real.sin t ^ 2) 1 x (Real.differentiableAt_sin.pow 2)
  rw [hfn, pderiv_neg, pderiv_mul_at (hdA.fun_mul hdB) hdC, pderiv_mul_at hdA hdB]
  rw [pderiv_coord (fun t => R t ^ 2) 3 c x (hR.pow 2),
      pderiv_coord (fun t => Real.sin t ^ 2) 0 c x (Real.differentiableAt_sin.pow 2),
      pderiv_coord (fun t => Real.sin t ^ 2) 1 c x (Real.differentiableAt_sin.pow 2)]
  have hdR : deriv (fun t => R t ^ 2) (x 3) = 2 * R (x 3) * deriv R (x 3) := by
    rw [(hR.hasDerivAt.fun_pow 2).deriv]; ring
  have hdS0 : deriv (fun t => Real.sin t ^ 2) (x 0) = 2 * Real.sin (x 0) * Real.cos (x 0) := by
    rw [((Real.hasDerivAt_sin (x 0)).fun_pow 2).deriv]; ring
  have hdS1 : deriv (fun t => Real.sin t ^ 2) (x 1) = 2 * Real.sin (x 1) * Real.cos (x 1) := by
    rw [((Real.hasDerivAt_sin (x 1)).fun_pow 2).deriv]; ring
  rw [hdR, hdS0, hdS1]
  fin_cases c <;> simp

private lemma pderiv_gFLRW_33 (R : ℝ → ℝ) (c : Fin 4) (x : Point 4) :
    pderiv (fun z => gFLRW R z 3 3) c x = 0 := by
  have hfn : (fun z => gFLRW R z 3 3) = fun _ => (1 : ℝ) := by funext z; simp [gFLRW]
  rw [hfn, pderiv_const]

private lemma pderiv_gFLRW_offdiag (R : ℝ → ℝ) {a b : Fin 4} (hab : a ≠ b) (c : Fin 4) (x : Point 4) :
    pderiv (fun z => gFLRW R z a b) c x = 0 := by
  have hfn : (fun z => gFLRW R z a b) = fun _ => (0 : ℝ) := by
    funext z; simp [gFLRW, Matrix.diagonal_apply_ne _ hab]
  rw [hfn, pderiv_const]

private lemma pderiv_gFLRW (R : ℝ → ℝ) (a b c : Fin 4) (x : Point 4) (hRd : DifferentiableAt ℝ R (x 3)) :
    pderiv (fun z => gFLRW R z a b) c x =
      match a.val, b.val, c.val with
      | 0, 0, 3 => -(2 * R (x 3) * deriv R (x 3))
      | 1, 1, 0 => -(R (x 3) ^ 2 * (2 * Real.sin (x 0) * Real.cos (x 0)))
      | 1, 1, 3 => -(2 * R (x 3) * deriv R (x 3) * Real.sin (x 0) ^ 2)
      | 2, 2, 0 => -(R (x 3) ^ 2 * (2 * Real.sin (x 0) * Real.cos (x 0)) * Real.sin (x 1) ^ 2)
      | 2, 2, 1 => -(R (x 3) ^ 2 * Real.sin (x 0) ^ 2 * (2 * Real.sin (x 1) * Real.cos (x 1)))
      | 2, 2, 3 => -(2 * R (x 3) * deriv R (x 3) * Real.sin (x 0) ^ 2 * Real.sin (x 1) ^ 2)
      | _, _, _ => 0 := by
  by_cases hab : a = b
  · subst hab
    obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> decide
    · rw [pderiv_gFLRW_00 R c x hRd]; fin_cases c <;> simp
    · rw [pderiv_gFLRW_11 R c x hRd]; fin_cases c <;> simp
    · rw [pderiv_gFLRW_22 R c x hRd]; fin_cases c <;> simp
    · rw [pderiv_gFLRW_33 R c x]; fin_cases c <;> simp
  · rw [pderiv_gFLRW_offdiag R hab c x]
    obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> decide
    all_goals obtain rfl | rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by fin_cases b <;> decide
    all_goals first | exact absurd rfl hab | (fin_cases c <;> rfl)

/-! ## 3. Exact closed-form Christoffel symbols of `gFLRW R` -/

/-- Closed-form Christoffel symbols `Γ^σ_{μν}` of `gFLRW R` at `x`. -/
private noncomputable def chrFLRW (R : ℝ → ℝ) (x : Point 4) (μ ν σ : Fin 4) : ℝ :=
  match μ, ν, σ with
  | 0, 0, 3 => R (x 3) * deriv R (x 3)
  | 1, 1, 3 => R (x 3) * deriv R (x 3) * Real.sin (x 0) ^ 2
  | 2, 2, 3 => R (x 3) * deriv R (x 3) * Real.sin (x 0) ^ 2 * Real.sin (x 1) ^ 2
  | 0, 3, 0 => deriv R (x 3) / R (x 3)
  | 3, 0, 0 => deriv R (x 3) / R (x 3)
  | 1, 3, 1 => deriv R (x 3) / R (x 3)
  | 3, 1, 1 => deriv R (x 3) / R (x 3)
  | 2, 3, 2 => deriv R (x 3) / R (x 3)
  | 3, 2, 2 => deriv R (x 3) / R (x 3)
  | 1, 1, 0 => -(Real.sin (x 0) * Real.cos (x 0))
  | 2, 2, 0 => -(Real.sin (x 0) * Real.cos (x 0) * Real.sin (x 1) ^ 2)
  | 0, 1, 1 => Real.cos (x 0) / Real.sin (x 0)
  | 1, 0, 1 => Real.cos (x 0) / Real.sin (x 0)
  | 0, 2, 2 => Real.cos (x 0) / Real.sin (x 0)
  | 2, 0, 2 => Real.cos (x 0) / Real.sin (x 0)
  | 2, 2, 1 => -(Real.sin (x 1) * Real.cos (x 1))
  | 1, 2, 2 => Real.cos (x 1) / Real.sin (x 1)
  | 2, 1, 2 => Real.cos (x 1) / Real.sin (x 1)
  | _, _, _ => 0

private lemma christoffel2_gFLRW_diag (R : ℝ → ℝ) (x : Point 4) (hR0 : R (x 3) ≠ 0) (hch : flrwChart x)
    (μ ν σ : Fin 4) :
    christoffel2 (gFLRW R) μ ν σ x = gFLRWInv R x σ σ * christoffel1 (gFLRW R) μ ν σ x := by
  have hinv := ((eqFriedmannMetric R x).2.2 hR0 hch).2
  unfold christoffel2
  rw [hinv]
  rw [Finset.sum_eq_single σ]
  · intro α _ hne
    simp [gFLRWInv, Matrix.diagonal_apply_ne _ hne.symm]
  · intro h; exact absurd (Finset.mem_univ σ) h

private lemma christoffel2_gFLRW (R : ℝ → ℝ) (x : Point 4) (hRd : DifferentiableAt ℝ R (x 3))
    (hR0 : R (x 3) ≠ 0) (hch : flrwChart x) (μ ν σ : Fin 4) :
    christoffel2 (gFLRW R) μ ν σ x = chrFLRW R x μ ν σ := by
  rw [christoffel2_gFLRW_diag R x hR0 hch μ ν σ]
  unfold christoffel1
  rw [pderiv_gFLRW R μ σ ν x hRd, pderiv_gFLRW R ν σ μ x hRd, pderiv_gFLRW R μ ν σ x hRd]
  have hs0 : Real.sin (x 0) ≠ 0 := hch.1
  have hs1 : Real.sin (x 1) ≠ 0 := hch.2
  fin_cases σ
  · fin_cases μ <;> fin_cases ν <;> simp [chrFLRW, gFLRWInv] <;> field_simp [hR0, hs0, hs1]
  · fin_cases μ <;> fin_cases ν <;> simp [chrFLRW, gFLRWInv] <;> field_simp [hR0, hs0, hs1]
  · fin_cases μ <;> fin_cases ν <;> simp [chrFLRW, gFLRWInv] <;> field_simp [hR0, hs0, hs1]
  · fin_cases μ <;> fin_cases ν <;> simp [chrFLRW, gFLRWInv] <;> field_simp [hR0, hs0, hs1]

/-! ## 4. Exact Ricci tensor, Ricci scalar, Einstein tensor, and field equations -/

private lemma christoffel2_gFLRW_eventually (R : ℝ → ℝ) (x : Point 4)
    (hR2 : ContDiffAt ℝ 2 R (x 3)) (hR0 : R (x 3) ≠ 0) (hch : flrwChart x) (μ ν σ : Fin 4) :
    christoffel2 (gFLRW R) μ ν σ =ᶠ[nhds x] fun z => chrFLRW R z μ ν σ := by
  have h1 : ∀ᶠ t in nhds (x 3), DifferentiableAt ℝ R t ∧ R t ≠ 0 := by
    filter_upwards [hR2.eventually (by simp), hR2.continuousAt.eventually_ne hR0] with t ht1 ht2
    exact ⟨ht1.differentiableAt (by norm_num), ht2⟩
  have h_t : ∀ᶠ z : Point 4 in nhds x, DifferentiableAt ℝ R (z 3) ∧ R (z 3) ≠ 0 :=
    ((continuous_apply (3 : Fin 4)).continuousAt (x := x)).eventually h1
  have h_s0 : ∀ᶠ z : Point 4 in nhds x, Real.sin (z 0) ≠ 0 :=
    (Real.continuous_sin.comp (continuous_apply 0)).continuousAt.eventually_ne hch.1
  have h_s1 : ∀ᶠ z : Point 4 in nhds x, Real.sin (z 1) ≠ 0 :=
    (Real.continuous_sin.comp (continuous_apply 1)).continuousAt.eventually_ne hch.2
  filter_upwards [h_t, h_s0, h_s1] with z hz hs0 hs1
  exact christoffel2_gFLRW R z hz.1 hz.2 ⟨hs0, hs1⟩ μ ν σ

private lemma pderiv_RR' (R : ℝ → ℝ) (c : Fin 4) (x : Point 4) (hR2 : ContDiffAt ℝ 2 R (x 3)) :
    pderiv (fun z => R (z 3) * deriv R (z 3)) c x =
      if c = 3 then deriv R (x 3) ^ 2 + R (x 3) * deriv (deriv R) (x 3) else 0 := by
  have hRd : DifferentiableAt ℝ R (x 3) := hR2.differentiableAt (by norm_num)
  have hR'd : DifferentiableAt ℝ (deriv R) (x 3) := differentiableAt_deriv_of_contDiffAt2 hR2
  have hfn : (fun z : Point 4 => R (z 3) * deriv R (z 3)) = fun z => (fun t => R t * deriv R t) (z 3) := rfl
  rw [hfn, pderiv_coord (fun t => R t * deriv R t) 3 c x (hRd.fun_mul hR'd)]
  have hd : deriv (fun t => R t * deriv R t) (x 3) = deriv R (x 3) ^ 2 + R (x 3) * deriv (deriv R) (x 3) := by
    have := (hRd.hasDerivAt.fun_mul hR'd.hasDerivAt).deriv
    rw [this]; ring
  rw [hd]

private lemma pderiv_R'divR (R : ℝ → ℝ) (c : Fin 4) (x : Point 4) (hR2 : ContDiffAt ℝ 2 R (x 3))
    (hR0 : R (x 3) ≠ 0) :
    pderiv (fun z => deriv R (z 3) / R (z 3)) c x =
      if c = 3 then (deriv (deriv R) (x 3) * R (x 3) - deriv R (x 3) ^ 2) / R (x 3) ^ 2 else 0 := by
  have hRd : DifferentiableAt ℝ R (x 3) := hR2.differentiableAt (by norm_num)
  have hR'd : DifferentiableAt ℝ (deriv R) (x 3) := differentiableAt_deriv_of_contDiffAt2 hR2
  have hfn : (fun z : Point 4 => deriv R (z 3) / R (z 3)) = fun z => (fun t => deriv R t / R t) (z 3) := rfl
  rw [hfn, pderiv_coord (fun t => deriv R t / R t) 3 c x (hR'd.fun_div hRd hR0)]
  have hd : deriv (fun t => deriv R t / R t) (x 3) =
      (deriv (deriv R) (x 3) * R (x 3) - deriv R (x 3) ^ 2) / R (x 3) ^ 2 := by
    have := (hR'd.hasDerivAt.fun_div hRd.hasDerivAt hR0).deriv
    rw [this]; ring
  rw [hd]

private lemma pderiv_cot (i c : Fin 4) (x : Point 4) (hs : Real.sin (x i) ≠ 0) :
    pderiv (fun z : Point 4 => Real.cos (z i) / Real.sin (z i)) c x =
      if c = i then -(1 / Real.sin (x i) ^ 2) else 0 := by
  have hfn : (fun z : Point 4 => Real.cos (z i) / Real.sin (z i)) = fun z => (fun t => Real.cos t / Real.sin t) (z i) := rfl
  rw [hfn, pderiv_coord (fun t => Real.cos t / Real.sin t) i c x
    (Real.differentiableAt_cos.fun_div Real.differentiableAt_sin hs)]
  have hd : deriv (fun t => Real.cos t / Real.sin t) (x i) = -(1 / Real.sin (x i) ^ 2) := by
    have := ((Real.hasDerivAt_cos (x i)).fun_div (Real.hasDerivAt_sin (x i)) hs).deriv
    rw [this]
    have hpyth := Real.sin_sq_add_cos_sq (x i)
    field_simp [hs]
    nlinarith
  rw [hd]

private lemma pderiv_neg_sincos (i c : Fin 4) (x : Point 4) :
    pderiv (fun z : Point 4 => -(Real.sin (z i) * Real.cos (z i))) c x =
      if c = i then Real.sin (x i) ^ 2 - Real.cos (x i) ^ 2 else 0 := by
  have hfn : (fun z : Point 4 => -(Real.sin (z i) * Real.cos (z i))) =
      fun z => (fun t => -(Real.sin t * Real.cos t)) (z i) := rfl
  rw [hfn, pderiv_coord (fun t => -(Real.sin t * Real.cos t)) i c x
    ((Real.differentiableAt_sin.fun_mul Real.differentiableAt_cos).fun_neg)]
  have hd : deriv (fun t => -(Real.sin t * Real.cos t)) (x i) = Real.sin (x i) ^ 2 - Real.cos (x i) ^ 2 := by
    have := (((Real.hasDerivAt_sin (x i)).fun_mul (Real.hasDerivAt_cos (x i))).fun_neg).deriv
    rw [this]; ring
  rw [hd]

private lemma pderiv_chrFLRW_diag (R : ℝ → ℝ) (x : Point 4)
    (hR2 : ContDiffAt ℝ 2 R (x 3)) (hR0 : R (x 3) ≠ 0) (hch : flrwChart x) :
    pderiv (christoffel2 (gFLRW R) 0 0 3) 3 x = deriv R (x 3) ^ 2 + R (x 3) * deriv (deriv R) (x 3) ∧
    pderiv (christoffel2 (gFLRW R) 1 1 3) 3 x =
      (deriv R (x 3) ^ 2 + R (x 3) * deriv (deriv R) (x 3)) * Real.sin (x 0) ^ 2 ∧
    pderiv (christoffel2 (gFLRW R) 2 2 3) 3 x =
      (deriv R (x 3) ^ 2 + R (x 3) * deriv (deriv R) (x 3)) * Real.sin (x 0) ^ 2 * Real.sin (x 1) ^ 2 ∧
    pderiv (christoffel2 (gFLRW R) 1 1 0) 0 x = Real.sin (x 0) ^ 2 - Real.cos (x 0) ^ 2 ∧
    pderiv (christoffel2 (gFLRW R) 2 2 0) 0 x = (Real.sin (x 0) ^ 2 - Real.cos (x 0) ^ 2) * Real.sin (x 1) ^ 2 ∧
    pderiv (christoffel2 (gFLRW R) 2 2 1) 1 x = Real.sin (x 1) ^ 2 - Real.cos (x 1) ^ 2 ∧
    pderiv (christoffel2 (gFLRW R) 0 1 1) 0 x = -(1 / Real.sin (x 0) ^ 2) ∧
    pderiv (christoffel2 (gFLRW R) 0 2 2) 0 x = -(1 / Real.sin (x 0) ^ 2) ∧
    pderiv (christoffel2 (gFLRW R) 1 2 2) 1 x = -(1 / Real.sin (x 1) ^ 2) ∧
    pderiv (christoffel2 (gFLRW R) 3 0 0) 3 x =
      (deriv (deriv R) (x 3) * R (x 3) - deriv R (x 3) ^ 2) / R (x 3) ^ 2 ∧
    pderiv (christoffel2 (gFLRW R) 3 1 1) 3 x =
      (deriv (deriv R) (x 3) * R (x 3) - deriv R (x 3) ^ 2) / R (x 3) ^ 2 ∧
    pderiv (christoffel2 (gFLRW R) 3 2 2) 3 x =
      (deriv (deriv R) (x 3) * R (x 3) - deriv R (x 3) ^ 2) / R (x 3) ^ 2 := by
  have hev := christoffel2_gFLRW_eventually R x hR2 hR0 hch
  have hRd : DifferentiableAt ℝ R (x 3) := hR2.differentiableAt (by norm_num)
  have hR'd : DifferentiableAt ℝ (deriv R) (x 3) := differentiableAt_deriv_of_contDiffAt2 hR2
  have hdRR' : DifferentiableAt ℝ (fun z : Point 4 => R (z 3) * deriv R (z 3)) x :=
    diff_coord (fun t => R t * deriv R t) 3 x (hRd.fun_mul hR'd)
  have hds0 : DifferentiableAt ℝ (fun z : Point 4 => Real.sin (z 0) ^ 2) x :=
    diff_coord (fun t => Real.sin t ^ 2) 0 x (Real.differentiableAt_sin.pow 2)
  have hds1 : DifferentiableAt ℝ (fun z : Point 4 => Real.sin (z 1) ^ 2) x :=
    diff_coord (fun t => Real.sin t ^ 2) 1 x (Real.differentiableAt_sin.pow 2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [pderiv_congr_nhds (hev 0 0 3)]; simp [chrFLRW, pderiv_RR' R 3 x hR2]
  · rw [pderiv_congr_nhds (hev 1 1 3)]
    change pderiv (fun z => (R (z 3) * deriv R (z 3)) * Real.sin (z 0) ^ 2) 3 x = _
    rw [pderiv_mul_at hdRR' hds0, pderiv_RR' R 3 x hR2,
        pderiv_coord (fun t => Real.sin t ^ 2) 0 3 x (Real.differentiableAt_sin.pow 2)]
    simp
  · rw [pderiv_congr_nhds (hev 2 2 3)]
    change pderiv (fun z => (R (z 3) * deriv R (z 3) * Real.sin (z 0) ^ 2) * Real.sin (z 1) ^ 2) 3 x = _
    rw [pderiv_mul_at (hdRR'.fun_mul hds0) hds1, pderiv_mul_at hdRR' hds0, pderiv_RR' R 3 x hR2,
        pderiv_coord (fun t => Real.sin t ^ 2) 0 3 x (Real.differentiableAt_sin.pow 2),
        pderiv_coord (fun t => Real.sin t ^ 2) 1 3 x (Real.differentiableAt_sin.pow 2)]
    simp
  · rw [pderiv_congr_nhds (hev 1 1 0)]
    change pderiv (fun z => -(Real.sin (z 0) * Real.cos (z 0))) 0 x = _
    simp [pderiv_neg_sincos 0 0 x]
  · rw [pderiv_congr_nhds (hev 2 2 0)]
    have hfn : (fun z : Point 4 => chrFLRW R z 2 2 0) =
        fun z => (-(Real.sin (z 0) * Real.cos (z 0))) * Real.sin (z 1) ^ 2 := by
      funext z; simp [chrFLRW]
    rw [hfn, pderiv_mul_at (diff_coord (fun t => -(Real.sin t * Real.cos t)) 0 x
          ((Real.differentiableAt_sin.fun_mul Real.differentiableAt_cos).fun_neg)) hds1,
        pderiv_neg_sincos 0 0 x,
        pderiv_coord (fun t => Real.sin t ^ 2) 1 0 x (Real.differentiableAt_sin.pow 2)]
    simp
  · rw [pderiv_congr_nhds (hev 2 2 1)]
    change pderiv (fun z => -(Real.sin (z 1) * Real.cos (z 1))) 1 x = _
    simp [pderiv_neg_sincos 1 1 x]
  · rw [pderiv_congr_nhds (hev 0 1 1)]
    change pderiv (fun z => Real.cos (z 0) / Real.sin (z 0)) 0 x = _
    simp [pderiv_cot 0 0 x hch.1]
  · rw [pderiv_congr_nhds (hev 0 2 2)]
    change pderiv (fun z => Real.cos (z 0) / Real.sin (z 0)) 0 x = _
    simp [pderiv_cot 0 0 x hch.1]
  · rw [pderiv_congr_nhds (hev 1 2 2)]
    change pderiv (fun z => Real.cos (z 1) / Real.sin (z 1)) 1 x = _
    simp [pderiv_cot 1 1 x hch.2]
  · rw [pderiv_congr_nhds (hev 3 0 0)]
    change pderiv (fun z => deriv R (z 3) / R (z 3)) 3 x = _
    simp [pderiv_R'divR R 3 x hR2 hR0]
  · rw [pderiv_congr_nhds (hev 3 1 1)]
    change pderiv (fun z => deriv R (z 3) / R (z 3)) 3 x = _
    simp [pderiv_R'divR R 3 x hR2 hR0]
  · rw [pderiv_congr_nhds (hev 3 2 2)]
    change pderiv (fun z => deriv R (z 3) / R (z 3)) 3 x = _
    simp [pderiv_R'divR R 3 x hR2 hR0]

/-- Vanishing partial derivatives of Christoffel symbols when the differentiated coordinate does not appear. -/
private lemma pderiv_chrFLRW_zero_of_const (R : ℝ → ℝ) (x : Point 4)
    (hR2 : ContDiffAt ℝ 2 R (x 3)) (hR0 : R (x 3) ≠ 0) (hch : flrwChart x)
    (μ ν σ c : Fin 4) (hconst : ∀ z : Point 4, chrFLRW R z μ ν σ = chrFLRW R (Function.update z c (x c)) μ ν σ) :
    pderiv (christoffel2 (gFLRW R) μ ν σ) c x = 0 := by
  rw [pderiv_congr_nhds (christoffel2_gFLRW_eventually R x hR2 hR0 hch μ ν σ)]
  let g : Point 4 → ℝ := fun z => chrFLRW R z μ ν σ
  have h0 : ∀ t : ℝ, g (x + t • Pi.single c 1) = g x := by
    intro t
    have hupd : Function.update (x + t • Pi.single c 1) c (x c) = x := by
      ext k; by_cases hk : k = c
      · subst hk; simp
      · simp [hk]
    change chrFLRW R (x + t • Pi.single c 1) μ ν σ = chrFLRW R x μ ν σ
    rw [hconst (x + t • Pi.single c 1), hupd]
  by_cases hd : DifferentiableAt ℝ g x
  · have hline : HasDerivAt (fun t : ℝ => g (x + t • Pi.single c 1)) (pderiv g c x) 0 := by
      have haff : HasDerivAt (fun t : ℝ => x + t • (Pi.single c (1 : ℝ) : Point 4)) (Pi.single c 1) 0 := by
        have h0' := (hasDerivAt_const (0 : ℝ) x).fun_add
          ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single c (1 : ℝ) : Point 4))
        simpa using h0'
      have hfd0 : HasFDerivAt g (fderiv ℝ g x) (x + (0 : ℝ) • Pi.single c 1) := by
        simpa [zero_smul, add_zero] using hd.hasFDerivAt
      exact hfd0.comp_hasDerivAt (0 : ℝ) haff
    have hconst_d : HasDerivAt (fun t : ℝ => g (x + t • Pi.single c 1)) 0 0 := by
      have : (fun t : ℝ => g (x + t • Pi.single c 1)) = fun _ => g x := funext h0
      rw [this]; exact hasDerivAt_const 0 (g x)
    exact hline.unique hconst_d
  · change fderiv ℝ g x (Pi.single c 1) = 0
    rw [fderiv_zero_of_not_differentiableAt hd]; rfl

private lemma ricci_gFLRW_00 (R : ℝ → ℝ) (x : Point 4)
    (hR2 : ContDiffAt ℝ 2 R (x 3)) (hR0 : R (x 3) ≠ 0) (hch : flrwChart x) :
    ricci (gFLRW R) x 0 0 = -(R (x 3) * deriv (deriv R) (x 3) + 2 * deriv R (x 3) ^ 2 + 2) := by
  have hRd : DifferentiableAt ℝ R (x 3) := hR2.differentiableAt (by norm_num)
  have hchr := fun a b c => christoffel2_gFLRW R x hRd hR0 hch a b c
  have hp := pderiv_chrFLRW_diag R x hR2 hR0 hch
  have hz := fun a b c d (hc : ∀ z : Point 4, chrFLRW R z a b c = chrFLRW R (Function.update z d (x d)) a b c) =>
    pderiv_chrFLRW_zero_of_const R x hR2 hR0 hch a b c d hc
  have hcos0 : Real.cos (x 0) ^ 2 = 1 - Real.sin (x 0) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (x 0)]
  have hs0 : Real.sin (x 0) ≠ 0 := hch.1
  unfold ricci riemann
  simp only [Fin.sum_univ_four, hchr]
  rw [hp.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.1,
      hz 0 0 0 0 (fun _ => by simp [chrFLRW]), hz 0 0 1 1 (fun _ => by simp [chrFLRW]),
      hz 0 0 2 2 (fun _ => by simp [chrFLRW]), hz 0 3 3 0 (fun _ => by simp [chrFLRW])]
  simp only [chrFLRW]
  field_simp [hR0, hs0]
  rw [hcos0]; ring

private lemma ricci_gFLRW_11 (R : ℝ → ℝ) (x : Point 4)
    (hR2 : ContDiffAt ℝ 2 R (x 3)) (hR0 : R (x 3) ≠ 0) (hch : flrwChart x) :
    ricci (gFLRW R) x 1 1 =
      -(R (x 3) * deriv (deriv R) (x 3) + 2 * deriv R (x 3) ^ 2 + 2) * Real.sin (x 0) ^ 2 := by
  have hRd : DifferentiableAt ℝ R (x 3) := hR2.differentiableAt (by norm_num)
  have hchr := fun a b c => christoffel2_gFLRW R x hRd hR0 hch a b c
  have hp := pderiv_chrFLRW_diag R x hR2 hR0 hch
  have hz := fun a b c d (hc : ∀ z : Point 4, chrFLRW R z a b c = chrFLRW R (Function.update z d (x d)) a b c) =>
    pderiv_chrFLRW_zero_of_const R x hR2 hR0 hch a b c d hc
  have hcos0 : Real.cos (x 0) ^ 2 = 1 - Real.sin (x 0) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (x 0)]
  have hcos1 : Real.cos (x 1) ^ 2 = 1 - Real.sin (x 1) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (x 1)]
  have hs0 : Real.sin (x 0) ≠ 0 := hch.1
  have hs1 : Real.sin (x 1) ≠ 0 := hch.2
  unfold ricci riemann
  simp only [Fin.sum_univ_four, hchr]
  rw [hp.2.1, hp.2.2.2.1, hp.2.2.2.2.2.2.2.2.1,
      hz 1 1 1 1 (fun _ => by simp [chrFLRW]), hz 1 1 2 2 (fun _ => by simp [chrFLRW]),
      hz 1 0 0 1 (fun _ => by simp [chrFLRW]), hz 1 3 3 1 (fun _ => by simp [chrFLRW])]
  simp only [chrFLRW]
  field_simp [hR0, hs0, hs1]
  rw [hcos0, hcos1]; ring

private lemma ricci_gFLRW_22 (R : ℝ → ℝ) (x : Point 4)
    (hR2 : ContDiffAt ℝ 2 R (x 3)) (hR0 : R (x 3) ≠ 0) (hch : flrwChart x) :
    ricci (gFLRW R) x 2 2 =
      -(R (x 3) * deriv (deriv R) (x 3) + 2 * deriv R (x 3) ^ 2 + 2) *
        Real.sin (x 0) ^ 2 * Real.sin (x 1) ^ 2 := by
  have hRd : DifferentiableAt ℝ R (x 3) := hR2.differentiableAt (by norm_num)
  have hchr := fun a b c => christoffel2_gFLRW R x hRd hR0 hch a b c
  have hp := pderiv_chrFLRW_diag R x hR2 hR0 hch
  have hz := fun a b c d (hc : ∀ z : Point 4, chrFLRW R z a b c = chrFLRW R (Function.update z d (x d)) a b c) =>
    pderiv_chrFLRW_zero_of_const R x hR2 hR0 hch a b c d hc
  have hcos0 : Real.cos (x 0) ^ 2 = 1 - Real.sin (x 0) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (x 0)]
  have hcos1 : Real.cos (x 1) ^ 2 = 1 - Real.sin (x 1) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (x 1)]
  have hs0 : Real.sin (x 0) ≠ 0 := hch.1
  have hs1 : Real.sin (x 1) ≠ 0 := hch.2
  unfold ricci riemann
  simp only [Fin.sum_univ_four, hchr]
  rw [hp.2.2.1, hp.2.2.2.2.1, hp.2.2.2.2.2.1,
      hz 2 2 2 2 (fun _ => by simp [chrFLRW]), hz 2 0 0 2 (fun _ => by simp [chrFLRW]),
      hz 2 1 1 2 (fun _ => by simp [chrFLRW]), hz 2 3 3 2 (fun _ => by simp [chrFLRW])]
  simp only [chrFLRW]
  field_simp [hR0, hs0, hs1]
  rw [hcos0, hcos1]; ring

private lemma ricci_gFLRW_33 (R : ℝ → ℝ) (x : Point 4)
    (hR2 : ContDiffAt ℝ 2 R (x 3)) (hR0 : R (x 3) ≠ 0) (hch : flrwChart x) :
    ricci (gFLRW R) x 3 3 = 3 * deriv (deriv R) (x 3) / R (x 3) := by
  have hRd : DifferentiableAt ℝ R (x 3) := hR2.differentiableAt (by norm_num)
  have hchr := fun a b c => christoffel2_gFLRW R x hRd hR0 hch a b c
  have hp := pderiv_chrFLRW_diag R x hR2 hR0 hch
  have hz := fun a b c d (hc : ∀ z : Point 4, chrFLRW R z a b c = chrFLRW R (Function.update z d (x d)) a b c) =>
    pderiv_chrFLRW_zero_of_const R x hR2 hR0 hch a b c d hc
  unfold ricci riemann
  simp only [Fin.sum_univ_four, hchr]
  rw [hp.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2.2.2.2.2,
      hz 3 3 0 0 (fun _ => by simp [chrFLRW]), hz 3 3 1 1 (fun _ => by simp [chrFLRW]),
      hz 3 3 2 2 (fun _ => by simp [chrFLRW]), hz 3 3 3 3 (fun _ => by simp [chrFLRW])]
  simp only [chrFLRW]
  field_simp [hR0]
  ring

private lemma ricci_gFLRW_offdiag_0 (R : ℝ → ℝ) (x : Point 4)
    (hR2 : ContDiffAt ℝ 2 R (x 3)) (hR0 : R (x 3) ≠ 0) (hch : flrwChart x) {ν : Fin 4} (hne : (0 : Fin 4) ≠ ν) :
    ricci (gFLRW R) x 0 ν = 0 := by
  have hRd : DifferentiableAt ℝ R (x 3) := hR2.differentiableAt (by norm_num)
  have hchr := fun a b c => christoffel2_gFLRW R x hRd hR0 hch a b c
  have hz := fun a b c d (hc : ∀ z : Point 4, chrFLRW R z a b c = chrFLRW R (Function.update z d (x d)) a b c) =>
    pderiv_chrFLRW_zero_of_const R x hR2 hR0 hch a b c d hc
  unfold ricci riemann
  simp only [Fin.sum_univ_four, hchr]
  obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
  · exact absurd rfl hne
  · rw [hz 0 1 0 0 (fun _ => by simp [chrFLRW]), hz 0 1 1 1 (fun _ => by simp [chrFLRW]), hz 0 1 2 2 (fun _ => by simp [chrFLRW]), hz 0 1 3 3 (fun _ => by simp [chrFLRW]),
        hz 0 0 0 1 (fun _ => by simp [chrFLRW]), hz 0 2 2 1 (fun _ => by simp [chrFLRW]), hz 0 3 3 1 (fun _ => by simp [chrFLRW])]
    simp only [chrFLRW, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero]; ring
  · rw [hz 0 2 0 0 (fun _ => by simp [chrFLRW]), hz 0 2 1 1 (fun _ => by simp [chrFLRW]), hz 0 2 2 2 (fun _ => by simp [chrFLRW]), hz 0 2 3 3 (fun _ => by simp [chrFLRW]),
        hz 0 0 0 2 (fun _ => by simp [chrFLRW]), hz 0 1 1 2 (fun _ => by simp [chrFLRW]), hz 0 3 3 2 (fun _ => by simp [chrFLRW])]
    simp only [chrFLRW, mul_zero, zero_mul, add_zero, neg_zero, sub_zero]
  · rw [hz 0 3 0 0 (fun _ => by simp [chrFLRW]), hz 0 3 1 1 (fun _ => by simp [chrFLRW]), hz 0 3 2 2 (fun _ => by simp [chrFLRW]), hz 0 3 3 3 (fun _ => by simp [chrFLRW]),
        hz 0 0 0 3 (fun _ => by simp [chrFLRW]), hz 0 1 1 3 (fun _ => by simp [chrFLRW]), hz 0 2 2 3 (fun _ => by simp [chrFLRW])]
    simp only [chrFLRW, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero]; ring

private lemma ricci_gFLRW_offdiag_1 (R : ℝ → ℝ) (x : Point 4)
    (hR2 : ContDiffAt ℝ 2 R (x 3)) (hR0 : R (x 3) ≠ 0) (hch : flrwChart x) {ν : Fin 4} (hne : (1 : Fin 4) ≠ ν) :
    ricci (gFLRW R) x 1 ν = 0 := by
  have hRd : DifferentiableAt ℝ R (x 3) := hR2.differentiableAt (by norm_num)
  have hchr := fun a b c => christoffel2_gFLRW R x hRd hR0 hch a b c
  have hz := fun a b c d (hc : ∀ z : Point 4, chrFLRW R z a b c = chrFLRW R (Function.update z d (x d)) a b c) =>
    pderiv_chrFLRW_zero_of_const R x hR2 hR0 hch a b c d hc
  unfold ricci riemann
  simp only [Fin.sum_univ_four, hchr]
  obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
  · rw [hz 1 0 0 0 (fun _ => by simp [chrFLRW]), hz 1 0 1 1 (fun _ => by simp [chrFLRW]), hz 1 0 2 2 (fun _ => by simp [chrFLRW]), hz 1 0 3 3 (fun _ => by simp [chrFLRW]),
        hz 1 1 1 0 (fun _ => by simp [chrFLRW]), hz 1 2 2 0 (fun _ => by simp [chrFLRW]), hz 1 3 3 0 (fun _ => by simp [chrFLRW])]
    simp only [chrFLRW, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero]; ring
  · exact absurd rfl hne
  · rw [hz 1 2 0 0 (fun _ => by simp [chrFLRW]), hz 1 2 1 1 (fun _ => by simp [chrFLRW]), hz 1 2 2 2 (fun _ => by simp [chrFLRW]), hz 1 2 3 3 (fun _ => by simp [chrFLRW]),
        hz 1 0 0 2 (fun _ => by simp [chrFLRW]), hz 1 1 1 2 (fun _ => by simp [chrFLRW]), hz 1 3 3 2 (fun _ => by simp [chrFLRW])]
    simp only [chrFLRW, mul_zero, zero_mul, add_zero, neg_zero, sub_zero]
  · rw [hz 1 3 0 0 (fun _ => by simp [chrFLRW]), hz 1 3 1 1 (fun _ => by simp [chrFLRW]), hz 1 3 2 2 (fun _ => by simp [chrFLRW]), hz 1 3 3 3 (fun _ => by simp [chrFLRW]),
        hz 1 0 0 3 (fun _ => by simp [chrFLRW]), hz 1 1 1 3 (fun _ => by simp [chrFLRW]), hz 1 2 2 3 (fun _ => by simp [chrFLRW])]
    simp only [chrFLRW, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero]; ring

private lemma ricci_gFLRW_offdiag_2 (R : ℝ → ℝ) (x : Point 4)
    (hR2 : ContDiffAt ℝ 2 R (x 3)) (hR0 : R (x 3) ≠ 0) (hch : flrwChart x) {ν : Fin 4} (hne : (2 : Fin 4) ≠ ν) :
    ricci (gFLRW R) x 2 ν = 0 := by
  have hRd : DifferentiableAt ℝ R (x 3) := hR2.differentiableAt (by norm_num)
  have hchr := fun a b c => christoffel2_gFLRW R x hRd hR0 hch a b c
  have hz := fun a b c d (hc : ∀ z : Point 4, chrFLRW R z a b c = chrFLRW R (Function.update z d (x d)) a b c) =>
    pderiv_chrFLRW_zero_of_const R x hR2 hR0 hch a b c d hc
  unfold ricci riemann
  simp only [Fin.sum_univ_four, hchr]
  obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
  · rw [hz 2 0 0 0 (fun _ => by simp [chrFLRW]), hz 2 0 1 1 (fun _ => by simp [chrFLRW]), hz 2 0 2 2 (fun _ => by simp [chrFLRW]), hz 2 0 3 3 (fun _ => by simp [chrFLRW]),
        hz 2 1 1 0 (fun _ => by simp [chrFLRW]), hz 2 2 2 0 (fun _ => by simp [chrFLRW]), hz 2 3 3 0 (fun _ => by simp [chrFLRW])]
    simp only [chrFLRW, mul_zero, zero_mul, add_zero, neg_zero, sub_zero]
  · rw [hz 2 1 0 0 (fun _ => by simp [chrFLRW]), hz 2 1 1 1 (fun _ => by simp [chrFLRW]), hz 2 1 2 2 (fun _ => by simp [chrFLRW]), hz 2 1 3 3 (fun _ => by simp [chrFLRW]),
        hz 2 0 0 1 (fun _ => by simp [chrFLRW]), hz 2 2 2 1 (fun _ => by simp [chrFLRW]), hz 2 3 3 1 (fun _ => by simp [chrFLRW])]
    simp only [chrFLRW, mul_zero, zero_mul, add_zero, neg_zero, sub_zero]
  · exact absurd rfl hne
  · rw [hz 2 3 0 0 (fun _ => by simp [chrFLRW]), hz 2 3 1 1 (fun _ => by simp [chrFLRW]), hz 2 3 2 2 (fun _ => by simp [chrFLRW]), hz 2 3 3 3 (fun _ => by simp [chrFLRW]),
        hz 2 0 0 3 (fun _ => by simp [chrFLRW]), hz 2 1 1 3 (fun _ => by simp [chrFLRW]), hz 2 2 2 3 (fun _ => by simp [chrFLRW])]
    simp only [chrFLRW, mul_zero, zero_mul, add_zero, neg_zero, sub_zero]

private lemma ricci_gFLRW_offdiag_3 (R : ℝ → ℝ) (x : Point 4)
    (hR2 : ContDiffAt ℝ 2 R (x 3)) (hR0 : R (x 3) ≠ 0) (hch : flrwChart x) {ν : Fin 4} (hne : (3 : Fin 4) ≠ ν) :
    ricci (gFLRW R) x 3 ν = 0 := by
  have hRd : DifferentiableAt ℝ R (x 3) := hR2.differentiableAt (by norm_num)
  have hchr := fun a b c => christoffel2_gFLRW R x hRd hR0 hch a b c
  have hz := fun a b c d (hc : ∀ z : Point 4, chrFLRW R z a b c = chrFLRW R (Function.update z d (x d)) a b c) =>
    pderiv_chrFLRW_zero_of_const R x hR2 hR0 hch a b c d hc
  unfold ricci riemann
  simp only [Fin.sum_univ_four, hchr]
  obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
  · rw [hz 3 0 0 0 (fun _ => by simp [chrFLRW]), hz 3 0 1 1 (fun _ => by simp [chrFLRW]), hz 3 0 2 2 (fun _ => by simp [chrFLRW]), hz 3 0 3 3 (fun _ => by simp [chrFLRW]),
        hz 3 1 1 0 (fun _ => by simp [chrFLRW]), hz 3 2 2 0 (fun _ => by simp [chrFLRW]), hz 3 3 3 0 (fun _ => by simp [chrFLRW])]
    simp only [chrFLRW, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero]; ring
  · rw [hz 3 1 0 0 (fun _ => by simp [chrFLRW]), hz 3 1 1 1 (fun _ => by simp [chrFLRW]), hz 3 1 2 2 (fun _ => by simp [chrFLRW]), hz 3 1 3 3 (fun _ => by simp [chrFLRW]),
        hz 3 0 0 1 (fun _ => by simp [chrFLRW]), hz 3 2 2 1 (fun _ => by simp [chrFLRW]), hz 3 3 3 1 (fun _ => by simp [chrFLRW])]
    simp only [chrFLRW, mul_zero, zero_mul, add_zero, zero_add, neg_zero, sub_zero]; ring
  · rw [hz 3 2 0 0 (fun _ => by simp [chrFLRW]), hz 3 2 1 1 (fun _ => by simp [chrFLRW]), hz 3 2 2 2 (fun _ => by simp [chrFLRW]), hz 3 2 3 3 (fun _ => by simp [chrFLRW]),
        hz 3 0 0 2 (fun _ => by simp [chrFLRW]), hz 3 1 1 2 (fun _ => by simp [chrFLRW]), hz 3 3 3 2 (fun _ => by simp [chrFLRW])]
    simp only [chrFLRW, mul_zero, zero_mul, add_zero, neg_zero, sub_zero]
  · exact absurd rfl hne

private lemma ricci_gFLRW_offdiag (R : ℝ → ℝ) (x : Point 4)
    (hR2 : ContDiffAt ℝ 2 R (x 3)) (hR0 : R (x 3) ≠ 0) (hch : flrwChart x) {μ ν : Fin 4} (hne : μ ≠ ν) :
    ricci (gFLRW R) x μ ν = 0 := by
  obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
  · exact ricci_gFLRW_offdiag_0 R x hR2 hR0 hch hne
  · exact ricci_gFLRW_offdiag_1 R x hR2 hR0 hch hne
  · exact ricci_gFLRW_offdiag_2 R x hR2 hR0 hch hne
  · exact ricci_gFLRW_offdiag_3 R x hR2 hR0 hch hne

/-- Exact closed-form Ricci tensor `Core.ricci (gFLRW R) x μ ν` (= `B44` of Grundlage 1916). -/
private theorem ricci_gFLRW (R : ℝ → ℝ) (x : Point 4)
    (hR2 : ContDiffAt ℝ 2 R (x 3)) (hR0 : R (x 3) ≠ 0) (hch : flrwChart x) (μ ν : Fin 4) :
    ricci (gFLRW R) x μ ν =
      match μ, ν with
      | 0, 0 => -(R (x 3) * deriv (deriv R) (x 3) + 2 * deriv R (x 3) ^ 2 + 2)
      | 1, 1 => -(R (x 3) * deriv (deriv R) (x 3) + 2 * deriv R (x 3) ^ 2 + 2) * Real.sin (x 0) ^ 2
      | 2, 2 => -(R (x 3) * deriv (deriv R) (x 3) + 2 * deriv R (x 3) ^ 2 + 2) *
                  Real.sin (x 0) ^ 2 * Real.sin (x 1) ^ 2
      | 3, 3 => 3 * deriv (deriv R) (x 3) / R (x 3)
      | _, _ => 0 := by
  by_cases hne : μ = ν
  · subst hne
    obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
    · exact ricci_gFLRW_00 R x hR2 hR0 hch
    · exact ricci_gFLRW_11 R x hR2 hR0 hch
    · exact ricci_gFLRW_22 R x hR2 hR0 hch
    · exact ricci_gFLRW_33 R x hR2 hR0 hch
  · rw [ricci_gFLRW_offdiag R x hR2 hR0 hch hne]
    obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
    all_goals obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
    all_goals first | exact absurd rfl hne | rfl

private theorem ricciScalar_gFLRW (R : ℝ → ℝ) (x : Point 4)
    (hR2 : ContDiffAt ℝ 2 R (x 3)) (hR0 : R (x 3) ≠ 0) (hch : flrwChart x) :
    ricciScalar (gFLRW R) x = 6 * (R (x 3) * deriv (deriv R) (x 3) + deriv R (x 3) ^ 2 + 1) / R (x 3) ^ 2 := by
  have hinv := ((eqFriedmannMetric R x).2.2 hR0 hch).2
  have hric := fun μ ν => ricci_gFLRW R x hR2 hR0 hch μ ν
  unfold ricciScalar
  rw [hinv]
  simp only [Fin.sum_univ_four, gFLRWInv, hric]
  simp
  have hs0 : Real.sin (x 0) ≠ 0 := hch.1
  have hs1 : Real.sin (x 1) ≠ 0 := hch.2
  field_simp [hR0, hs0, hs1]
  ring

private theorem einsteinWithLambda_gFLRW (lam : ℝ) (R : ℝ → ℝ) (x : Point 4)
    (hR2 : ContDiffAt ℝ 2 R (x 3)) (hR0 : R (x 3) ≠ 0) (hch : flrwChart x) (μ ν : Fin 4) :
    einsteinWithLambda lam (gFLRW R) x μ ν =
      match μ, ν with
      | 0, 0 => 2 * R (x 3) * deriv (deriv R) (x 3) + deriv R (x 3) ^ 2 + 1 - lam * R (x 3) ^ 2
      | 1, 1 => (2 * R (x 3) * deriv (deriv R) (x 3) + deriv R (x 3) ^ 2 + 1 - lam * R (x 3) ^ 2) *
                  Real.sin (x 0) ^ 2
      | 2, 2 => (2 * R (x 3) * deriv (deriv R) (x 3) + deriv R (x 3) ^ 2 + 1 - lam * R (x 3) ^ 2) *
                  Real.sin (x 0) ^ 2 * Real.sin (x 1) ^ 2
      | 3, 3 => -(3 * deriv R (x 3) ^ 2 + 3 - lam * R (x 3) ^ 2) / R (x 3) ^ 2
      | _, _ => 0 := by
  unfold einsteinWithLambda einsteinTensor
  rw [ricci_gFLRW R x hR2 hR0 hch μ ν, ricciScalar_gFLRW R x hR2 hR0 hch]
  obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
  all_goals simp [gFLRW]
  all_goals try (field_simp [hR0]; ring)

private lemma lowM_T6_gFLRW (R : ℝ → ℝ) (ρ : ℝ) (x : Point 4) (μ ν : Fin 4) :
    lowM (gFLRW R x) (T6 ρ) μ ν = if μ = 3 ∧ ν = 3 then ρ else 0 := by
  unfold lowM T6
  fin_cases μ <;> fin_cases ν <;> simp [gFLRW, Fin.sum_univ_four]

theorem eqFriedmannFieldEquations : EqFriedmannFieldEquations := by
  intro κ lam R ρ x hR2 hR0 hch
  constructor
  · intro hfe
    have h00 := hfe 0 0
    have h33 := hfe 3 3
    rw [einsteinWithLambda_gFLRW lam R x hR2 hR0 hch 0 0, lowM_T6_gFLRW] at h00
    rw [einsteinWithLambda_gFLRW lam R x hR2 hR0 hch 3 3, lowM_T6_gFLRW] at h33
    simp only [show ¬((0 : Fin 4) = 3 ∧ (0 : Fin 4) = 3) by decide, ↓reduceIte, mul_zero] at h00
    simp only [and_self, ↓reduceIte] at h33
    refine ⟨h00, ?_⟩
    unfold FriedmannEq5
    have hR2ne : R (x 3) ^ 2 ≠ 0 := pow_ne_zero 2 hR0
    have hmul := congr_arg (fun v => -(v * R (x 3) ^ 2)) h33
    rw [neg_div, neg_mul, neg_neg, div_mul_cancel₀ _ hR2ne] at hmul
    linarith
  · rintro ⟨heq4, heq5⟩ μ ν
    rw [einsteinWithLambda_gFLRW lam R x hR2 hR0 hch μ ν, lowM_T6_gFLRW]
    unfold FriedmannEq4 at heq4
    unfold FriedmannEq5 at heq5
    obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
    all_goals obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
    · simp only [show ¬((0 : Fin 4) = 3 ∧ (0 : Fin 4) = 3) by decide, ↓reduceIte, mul_zero]; exact heq4
    · simp
    · simp
    · simp
    · simp
    · simp only [show ¬((1 : Fin 4) = 3 ∧ (1 : Fin 4) = 3) by decide, ↓reduceIte, mul_zero]; rw [heq4, zero_mul]
    · simp
    · simp
    · simp
    · simp
    · simp only [show ¬((2 : Fin 4) = 3 ∧ (2 : Fin 4) = 3) by decide, ↓reduceIte, mul_zero]; rw [heq4, zero_mul, zero_mul]
    · simp
    · simp
    · simp
    · simp
    · simp only [and_self, ↓reduceIte]
      have hR2ne : R (x 3) ^ 2 ≠ 0 := pow_ne_zero 2 hR0
      rw [heq5]; field_simp [hR2ne]

/-! ## 5. Exact covariant conservation and the mass integral -/

theorem eqFriedmannConservation : EqFriedmannConservation := by
  intro R ρ x hRd hρd hR0 hch
  have hchr := fun a b c => christoffel2_gFLRW R x hRd hR0 hch a b c
  have hpT : ∀ μ ν : Fin 4, pderiv (fun z => Tmixed ρ z μ ν) μ x =
      if μ = 3 ∧ ν = 3 then deriv ρ (x 3) else 0 := by
    intro μ ν
    by_cases h : μ = 3 ∧ ν = 3
    · rcases h with ⟨rfl, rfl⟩
      have hfn : (fun z => Tmixed ρ z 3 3) = fun z => ρ (z 3) := by funext z; simp [Tmixed]
      rw [hfn, pderiv_coord ρ 3 3 x hρd]; simp
    · have hfn : (fun z => Tmixed ρ z μ ν) = fun _ => (0 : ℝ) := by
        funext z
        obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
        all_goals obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
        all_goals first | exact absurd ⟨rfl, rfl⟩ h | simp [Tmixed]
      rw [hfn, pderiv_const]; simp [h]
  have hdiv3 : covDivMixed (gFLRW R) (Tmixed ρ) x 3 =
      deriv ρ (x 3) + 3 * (deriv R (x 3) / R (x 3)) * ρ (x 3) := by
    unfold covDivMixed
    simp only [Fin.sum_univ_four, hpT, hchr]
    simp [Tmixed, chrFLRW]
    ring
  refine ⟨?_, hdiv3, ?_⟩
  · intro i hi
    unfold covDivMixed
    simp only [Fin.sum_univ_four, hpT, hchr]
    obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
    · simp [Tmixed, chrFLRW]
    · simp [Tmixed, chrFLRW]
    · simp [Tmixed, chrFLRW]
    · exact absurd rfl hi
  · rw [hdiv3]
    have hd : HasDerivAt (fun s => ρ s * R s ^ 3)
        (deriv ρ (x 3) * R (x 3) ^ 3 + ρ (x 3) * (3 * R (x 3) ^ 2 * deriv R (x 3))) (x 3) := by
      have hR3 := hRd.hasDerivAt.fun_pow 3
      convert hρd.hasDerivAt.fun_mul hR3 using 1
    convert hd using 1
    field_simp [hR0]

theorem eqFriedmannBianchiMass : EqFriedmannBianchiMass := by
  intro κ lam a b R ρ hκ hI s hs t ht
  have hder : ∀ u ∈ Set.Ioo a b, HasDerivAt (fun r => κ * (ρ r * R r ^ 3)) 0 u := by
    intro u hu
    obtain ⟨hR2, hρd, hR0, heq4, heq5⟩ := hI u hu
    have hRd : DifferentiableAt ℝ R u := hR2.differentiableAt (by norm_num)
    have hR'd : DifferentiableAt ℝ (deriv R) u := differentiableAt_deriv_of_contDiffAt2 hR2
    have hev : (fun r => κ * (ρ r * R r ^ 3)) =ᶠ[nhds u]
        fun r => 3 * R r * deriv R r ^ 2 + 3 * R r - lam * R r ^ 3 := by
      filter_upwards [isOpen_Ioo.mem_nhds hu] with r hr
      have h5 := (hI r hr).2.2.2.2
      unfold FriedmannEq5 at h5
      calc κ * (ρ r * R r ^ 3) = (κ * ρ r * R r ^ 2) * R r := by ring
        _ = (3 * deriv R r ^ 2 + 3 - lam * R r ^ 2) * R r := by rw [← h5]
        _ = 3 * R r * deriv R r ^ 2 + 3 * R r - lam * R r ^ 3 := by ring
    have hd_rhs : HasDerivAt (fun r => 3 * R r * deriv R r ^ 2 + 3 * R r - lam * R r ^ 3)
        (3 * deriv R u * (2 * R u * deriv (deriv R) u + deriv R u ^ 2 + 1 - lam * R u ^ 2)) u := by
      have h1 := ((hRd.hasDerivAt.const_mul 3).mul (hR'd.hasDerivAt.pow 2))
      have h2 := hRd.hasDerivAt.const_mul 3
      have h3 := (hRd.hasDerivAt.pow 3).const_mul lam
      convert (h1.add h2).sub h3 using 1
      norm_num; ring
    unfold FriedmannEq4 at heq4
    rw [heq4, mul_zero] at hd_rhs
    exact hd_rhs.congr_of_eventuallyEq hev
  have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun u hu => (hder u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (hder u hu).deriv) hs ht
  exact mul_left_cancel₀ hκ hconst

/-! ## 6. Static Einstein (1917) limit and closed-form de Sitter solution -/

theorem eqFriedmannStaticLimit : EqFriedmannStaticLimit := by
  intro κ lam R₀ ρ₀ hR0
  have hd0 : deriv (fun _ : ℝ => R₀) 0 = 0 := deriv_const 0 R₀
  have hdd0 : deriv (deriv (fun _ : ℝ => R₀)) 0 = 0 := by
    rw [show deriv (fun _ : ℝ => R₀) = fun _ => (0 : ℝ) from funext fun _ => deriv_const _ R₀, deriv_const]
  unfold FriedmannEq4 FriedmannEq5 Rel14
  rw [hd0, hdd0]
  have hR2 : R₀ ^ 2 ≠ 0 := pow_ne_zero 2 hR0
  constructor
  · rintro ⟨h4, h5⟩
    have hlam : lam = 1 / R₀ ^ 2 := by
      have : lam * R₀ ^ 2 = 1 := by linarith
      field_simp [hR2]; linarith
    have hrho : κ * ρ₀ / 2 = 1 / R₀ ^ 2 := by
      have : κ * ρ₀ * R₀ ^ 2 = 2 := by linarith
      field_simp [hR2]; linarith
    exact ⟨by linarith, hrho⟩
  · rintro ⟨h1, h2⟩
    have hlam : lam * R₀ ^ 2 = 1 := by
      have : lam = 1 / R₀ ^ 2 := by linarith
      rw [this, one_div_mul_cancel hR2]
    have hkr : κ * ρ₀ * R₀ ^ 2 = 2 := by
      have h2' : κ * ρ₀ = 2 / R₀ ^ 2 := by
        calc κ * ρ₀ = 2 * (κ * ρ₀ / 2) := by ring
          _ = 2 * (1 / R₀ ^ 2) := by rw [h2]
          _ = 2 / R₀ ^ 2 := by ring
      rw [h2', div_mul_cancel₀ _ hR2]
    constructor <;> linarith

theorem eqFriedmannDeSitter : EqFriedmannDeSitter := by
  intro κ lam hlam
  set ω := Real.sqrt (lam / 3) with hω_def
  set A := Real.sqrt (3 / lam) with hA_def
  have hω_pos : 0 < ω := Real.sqrt_pos.mpr (by positivity)
  have hA_pos : 0 < A := Real.sqrt_pos.mpr (by positivity)
  have hω_sq : ω ^ 2 = lam / 3 := Real.sq_sqrt (by positivity)
  have hA_sq : A ^ 2 = 3 / lam := Real.sq_sqrt (by positivity)
  have hAω_sq : A ^ 2 * ω ^ 2 = 1 := by rw [hA_sq, hω_sq]; field_simp [hlam.ne']
  have hR_pos : ∀ t : ℝ, 0 < deSitterScale lam t := fun t => by
    unfold deSitterScale
    exact mul_pos hA_pos (Real.cosh_pos _)
  have hR_d1 : ∀ t : ℝ, HasDerivAt (deSitterScale lam) (A * ω * Real.sinh (ω * t)) t := fun t => by
    have hfn : deSitterScale lam = fun s => A * Real.cosh (ω * s) := rfl
    rw [hfn]
    have hlin : HasDerivAt (fun s => ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
    have hcosh : HasDerivAt (fun s => Real.cosh (ω * s)) (Real.sinh (ω * t) * ω) t :=
      (Real.hasDerivAt_cosh (ω * t)).comp t hlin
    convert hcosh.const_mul A using 1
    ring
  have hR_d2 : ∀ t : ℝ, HasDerivAt (deriv (deSitterScale lam)) (A * ω ^ 2 * Real.cosh (ω * t)) t := fun t => by
    have hdeq : deriv (deSitterScale lam) = fun s => A * ω * Real.sinh (ω * s) :=
      funext fun s => (hR_d1 s).deriv
    rw [hdeq]
    have hlin : HasDerivAt (fun s => ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
    have hsinh : HasDerivAt (fun s => Real.sinh (ω * s)) (Real.cosh (ω * t) * ω) t :=
      (Real.hasDerivAt_sinh (ω * t)).comp t hlin
    convert hsinh.const_mul (A * ω) using 1
    ring
  have hR_c2 : ∀ t : ℝ, ContDiffAt ℝ 2 (deSitterScale lam) t := fun t => by
    unfold deSitterScale
    exact (contDiff_const.mul (Real.contDiff_cosh.comp (contDiff_const.mul contDiff_id))).contDiffAt
  refine ⟨?_, hR_pos, ?_⟩
  · intro x hch
    rw [eqFriedmannFieldEquations κ lam (deSitterScale lam) (fun _ => 0) x (hR_c2 (x 3)) (hR_pos (x 3)).ne' hch]
    have h1 := (hR_d1 (x 3)).deriv
    have h2 := (hR_d2 (x 3)).deriv
    have hhyp := Real.cosh_sq_sub_sinh_sq (ω * x 3)
    unfold FriedmannEq4 FriedmannEq5
    rw [h1, h2]
    change 2 * (A * Real.cosh (ω * x 3)) * (A * ω ^ 2 * Real.cosh (ω * x 3))
        + (A * ω * Real.sinh (ω * x 3)) ^ 2 + 1 - lam * (A * Real.cosh (ω * x 3)) ^ 2 = 0 ∧
      3 * (A * ω * Real.sinh (ω * x 3)) ^ 2 + 3 - lam * (A * Real.cosh (ω * x 3)) ^ 2
        = κ * 0 * (A * Real.cosh (ω * x 3)) ^ 2
    constructor
    · have : 2 * (A * Real.cosh (ω * x 3)) * (A * ω ^ 2 * Real.cosh (ω * x 3))
          + (A * ω * Real.sinh (ω * x 3)) ^ 2 + 1 - lam * (A * Real.cosh (ω * x 3)) ^ 2
          = (3 * ω ^ 2 - lam) * A ^ 2 * Real.cosh (ω * x 3) ^ 2
            + (1 - A ^ 2 * ω ^ 2 * (Real.cosh (ω * x 3) ^ 2 - Real.sinh (ω * x 3) ^ 2)) := by ring
      rw [this, hhyp, mul_one, hAω_sq, sub_self, add_zero, hω_sq]
      ring
    · have : 3 * (A * ω * Real.sinh (ω * x 3)) ^ 2 + 3 - lam * (A * Real.cosh (ω * x 3)) ^ 2
          = (3 * ω ^ 2 - lam) * A ^ 2 * Real.cosh (ω * x 3) ^ 2
            + 3 * (1 - A ^ 2 * ω ^ 2 * (Real.cosh (ω * x 3) ^ 2 - Real.sinh (ω * x 3) ^ 2)) := by ring
      rw [this, hhyp, mul_one, hAω_sq, sub_self, mul_zero, add_zero, hω_sq]
      ring
  · intro t ht
    rw [(hR_d1 t).deriv]
    refine mul_ne_zero (mul_ne_zero hA_pos.ne' hω_pos.ne') ?_
    rw [Real.sinh_ne_zero]
    exact mul_ne_zero hω_pos.ne' ht

/-! ## 7. Lean refutation (existence of a non-static solution) of Einstein (1922) Z. Phys. 11, 326 -/

/-- Autonomous first-order Friedmann vector field `(R, v) ↦ (v, (λ R² − v² − 1)/(2 R))`. -/
private noncomputable def friedmannVF (lam : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.2, (lam * p.1 ^ 2 - p.2 ^ 2 - 1) / (2 * p.1))

private lemma contDiffAt_friedmannVF (lam : ℝ) {p : ℝ × ℝ} (hp : p.1 ≠ 0) :
    ContDiffAt ℝ 1 (friedmannVF lam) p := by
  unfold friedmannVF
  refine contDiffAt_snd.prodMk ?_
  have hnum : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => lam * q.1 ^ 2 - q.2 ^ 2 - 1) p :=
    ((contDiffAt_const.mul (contDiffAt_fst.pow 2)).sub (contDiffAt_snd.pow 2)).sub contDiffAt_const
  have hden : ContDiffAt ℝ 1 (fun q : ℝ × ℝ => 2 * q.1) p :=
    contDiffAt_const.mul contDiffAt_fst
  exact hnum.div hden (mul_ne_zero two_ne_zero hp)

theorem eqEinstein1922Error : EqEinstein1922Error := by
  intro κ lam hκ
  set v₀ : ℝ := Real.sqrt (max 0 lam + 1) with hv₀_def
  have hv₀_sq : v₀ ^ 2 = max 0 lam + 1 := Real.sq_sqrt (by linarith [le_max_left (0 : ℝ) lam])
  have hv₀_pos : 0 < v₀ := Real.sqrt_pos.mpr (by linarith [le_max_left (0 : ℝ) lam])
  set M₀ : ℝ := 3 * v₀ ^ 2 + 3 - lam with hM₀_def
  have hM₀_pos : 0 < M₀ := by
    have h1 : lam ≤ max 0 lam := le_max_right 0 lam
    have h2 : 0 ≤ max 0 lam := le_max_left 0 lam
    linarith [hv₀_sq]
  -- Local C¹ existence for the Friedmann ODE starting at (R(0), R'(0)) = (1, v₀)
  obtain ⟨α, hα0, ε₀, hε₀, hα⟩ :=
    (contDiffAt_friedmannVF lam (p := (1, v₀)) one_ne_zero).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  simp only [zero_sub, zero_add] at hα
  set R : ℝ → ℝ := fun t => (α t).1
  set v : ℝ → ℝ := fun t => (α t).2
  set ρ : ℝ → ℝ := fun t => M₀ / (κ * R t ^ 3)
  have h0_mem : (0 : ℝ) ∈ Set.Ioo (-ε₀) ε₀ := ⟨by linarith, hε₀⟩
  have hR0 : R 0 = 1 := by simp [R, hα0]
  have hv0 : v 0 = v₀ := by simp [v, hα0]
  have hR_d0 : HasDerivAt R (v 0) 0 := (hα 0 h0_mem).fst
  have hR_cont0 : ContinuousAt R 0 := hR_d0.continuousAt
  have hpos_nhds : R ⁻¹' Set.Ioi (0 : ℝ) ∩ Set.Ioo (-ε₀) ε₀ ∈ nhds (0 : ℝ) :=
    Filter.inter_mem (hR_cont0.preimage_mem_nhds (isOpen_Ioi.mem_nhds (by rw [hR0]; norm_num)))
      (isOpen_Ioo.mem_nhds h0_mem)
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hpos_nhds
  have hsub : ∀ t ∈ Set.Ioo (-ε) ε, 0 < R t ∧ t ∈ Set.Ioo (-ε₀) ε₀ := by
    intro t ht
    have hb : t ∈ Metric.ball (0 : ℝ) ε := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]; exact ht
    exact hε_sub hb
  have hR_deriv : ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt R (v t) t := fun t ht =>
    (hα t (hsub t ht).2).fst
  have hv_deriv : ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt v ((lam * R t ^ 2 - v t ^ 2 - 1) / (2 * R t)) t :=
    fun t ht => (hα t (hsub t ht).2).snd
  have hdR_ev : ∀ t ∈ Set.Ioo (-ε) ε, deriv R =ᶠ[nhds t] v := fun t ht =>
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds ht) fun s hs => (hR_deriv s hs).deriv
  have hR_eq4 : ∀ t ∈ Set.Ioo (-ε) ε, FriedmannEq4 lam R t := by
    intro t ht
    have hRt : R t ≠ 0 := (hsub t ht).1.ne'
    have hd1 : deriv R t = v t := (hR_deriv t ht).deriv
    have hd2 : deriv (deriv R) t = (lam * R t ^ 2 - v t ^ 2 - 1) / (2 * R t) := by
      rw [(hdR_ev t ht).deriv_eq, (hv_deriv t ht).deriv]
    unfold FriedmannEq4
    rw [hd1, hd2]
    field_simp [hRt]
    ring
  -- Conserved energy integral: 3 R v² + 3 R − λ R³ = M₀ on (-ε, ε)
  have hcons : ∀ t ∈ Set.Ioo (-ε) ε, 3 * R t * v t ^ 2 + 3 * R t - lam * R t ^ 3 = M₀ := by
    have hder : ∀ t ∈ Set.Ioo (-ε) ε,
        HasDerivAt (fun s => 3 * R s * v s ^ 2 + 3 * R s - lam * R s ^ 3) 0 t := by
      intro t ht
      have hRt : R t ≠ 0 := (hsub t ht).1.ne'
      have h1 := ((hR_deriv t ht).const_mul 3).fun_mul ((hv_deriv t ht).fun_pow 2)
      have h2 := (hR_deriv t ht).const_mul 3
      have h3 := ((hR_deriv t ht).fun_pow 3).const_mul lam
      convert (h1.fun_add h2).fun_sub h3 using 1
      field_simp [hRt]
      ring
    intro t ht
    have h0I : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨by linarith, hε_pos⟩
    have hc := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun u hu => (hder u hu).differentiableAt.differentiableWithinAt)
      (fun u hu => (hder u hu).deriv) ht h0I
    rw [hc, hR0, hv0]
    simp only [hM₀_def]; ring
  have hR_eq5 : ∀ t ∈ Set.Ioo (-ε) ε, FriedmannEq5 κ lam R ρ t := by
    intro t ht
    have hRt : R t ≠ 0 := (hsub t ht).1.ne'
    have hc := hcons t ht
    unfold FriedmannEq5
    rw [(hR_deriv t ht).deriv]
    simp only [ρ]
    field_simp [hκ.ne', hRt]
    linarith
  have hR_c2 : ContDiffOn ℝ 2 R (Set.Ioo (-ε) ε) := by
    have h2eq : (2 : WithTop ℕ∞) = (1 : ℕ) + 1 := rfl
    have h1eq : ((1 : ℕ) : WithTop ℕ∞) = (0 : ℕ) + 1 := rfl
    rw [h2eq, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun t ht => (hR_deriv t ht).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [h1eq, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    refine ⟨fun t ht => ((hv_deriv t ht).congr_of_eventuallyEq (hdR_ev t ht)).differentiableAt.differentiableWithinAt,
      by simp, ?_⟩
    rw [show ((0 : ℕ) : WithTop ℕ∞) = 0 from rfl, contDiffOn_zero]
    have hcont_R : ContinuousOn R (Set.Ioo (-ε) ε) :=
      fun t ht => (hR_deriv t ht).continuousAt.continuousWithinAt
    have hcont_v : ContinuousOn v (Set.Ioo (-ε) ε) :=
      fun t ht => (hv_deriv t ht).continuousAt.continuousWithinAt
    have hcont_rhs : ContinuousOn (fun t => (lam * R t ^ 2 - v t ^ 2 - 1) / (2 * R t)) (Set.Ioo (-ε) ε) :=
      (((continuousOn_const.mul (hcont_R.pow 2)).sub (hcont_v.pow 2)).sub continuousOn_const).div
        (continuousOn_const.mul hcont_R) (fun t ht => mul_ne_zero two_ne_zero (hsub t ht).1.ne')
    refine hcont_rhs.congr fun t ht => ?_
    rw [(hdR_ev t ht).deriv_eq, (hv_deriv t ht).deriv]
  have hρ_deriv : ∀ t ∈ Set.Ioo (-ε) ε, HasDerivAt ρ (-(3 * M₀ * v t) / (κ * R t ^ 4)) t := by
    intro t ht
    have hRt : R t ≠ 0 := (hsub t ht).1.ne'
    have hden : HasDerivAt (fun s => κ * R s ^ 3) (κ * (3 * R t ^ 2 * v t)) t := by
      have := ((hR_deriv t ht).fun_pow 3).const_mul κ
      convert this using 1
    have hq := (hasDerivAt_const t M₀).fun_div hden (mul_ne_zero hκ.ne' (pow_ne_zero 3 hRt))
    convert hq using 1
    field_simp [hκ.ne', hRt]
    ring
  have h0I : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨by linarith, hε_pos⟩
  refine ⟨ε, R, ρ, hε_pos, ?_, ?_, ?_, ?_⟩
  · intro t ht
    exact ⟨hR_c2.contDiffAt (isOpen_Ioo.mem_nhds ht),
      (hρ_deriv t ht).differentiableAt,
      (hsub t ht).1,
      div_pos hM₀_pos (mul_pos hκ (pow_pos (hsub t ht).1 3))⟩
  · rw [(hR_deriv 0 h0I).deriv, hv0]
    exact hv₀_pos.ne'
  · rw [(hρ_deriv 0 h0I).deriv, hR0, hv0]
    have hnum : -(3 * M₀ * v₀) ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero three_ne_zero hM₀_pos.ne') hv₀_pos.ne')
    have hden : κ * (1 : ℝ) ^ 4 ≠ 0 := by simp [hκ.ne']
    exact div_ne_zero hnum hden
  · intro x hx3 hch
    have hRt : 0 < R (x 3) := (hsub (x 3) hx3).1
    have hR2_at : ContDiffAt ℝ 2 R (x 3) := hR_c2.contDiffAt (isOpen_Ioo.mem_nhds hx3)
    refine ⟨?_, ?_⟩
    · rw [eqFriedmannFieldEquations κ lam R ρ x hR2_at hRt.ne' hch]
      exact ⟨hR_eq4 (x 3) hx3, hR_eq5 (x 3) hx3⟩
    · intro ν
      have hcons_all := eqFriedmannConservation R ρ x (hR_deriv (x 3) hx3).differentiableAt
        (hρ_deriv (x 3) hx3).differentiableAt hRt.ne' hch
      by_cases hν : ν = 3
      · subst hν
        rw [hcons_all.2.1, (hρ_deriv (x 3) hx3).deriv, (hR_deriv (x 3) hx3).deriv]
        simp only [ρ]
        field_simp [hκ.ne', hRt.ne']
        ring
      · exact hcons_all.1 ν hν

/-! ## 8. Parametric cycloid identities (`λ = 0`) -/

theorem eqFriedmannCycloid : EqFriedmannCycloid := by
  intro a η ha hη
  dsimp only
  have hcos_lt : Real.cos η < 1 := by
    have hne : Real.cos η ≠ 1 := by
      intro h
      rw [Real.cos_eq_one_iff] at h
      obtain ⟨k, hk⟩ := h
      have h1 : (0 : ℝ) < (k : ℝ) * (2 * Real.pi) := hk ▸ hη.1
      have h2 : (k : ℝ) * (2 * Real.pi) < 2 * Real.pi := hk ▸ hη.2
      have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
      have hk0 : (0 : ℝ) < (k : ℝ) := by nlinarith
      have hk1 : (k : ℝ) < 1 := by nlinarith
      have hk_int0 : (0 : ℤ) < k := by exact_mod_cast hk0
      have hk_int1 : k < 1 := by exact_mod_cast hk1
      omega
    exact lt_of_le_of_ne (Real.cos_le_one η) hne
  have hR_pos : 0 < a * (1 - Real.cos η) := mul_pos ha (sub_pos.mpr hcos_lt)
  have h1mcos_ne : 1 - Real.cos η ≠ 0 := (sub_pos.mpr hcos_lt).ne'
  have hR' : ∀ s : ℝ, deriv (fun u => a * (1 - Real.cos u)) s = a * Real.sin s := fun s => by
    have h := (((hasDerivAt_const s (1 : ℝ)).fun_sub (Real.hasDerivAt_cos s)).const_mul a).deriv
    rw [h]; ring
  have hT' : ∀ s : ℝ, deriv (fun u => a * (u - Real.sin u)) s = a * (1 - Real.cos s) := fun s => by
    exact (((hasDerivAt_id s).fun_sub (Real.hasDerivAt_sin s)).const_mul a).deriv
  have hRdot_ev : (fun s => deriv (fun u => a * (1 - Real.cos u)) s / deriv (fun u => a * (u - Real.sin u)) s)
      = fun s => Real.sin s / (1 - Real.cos s) := by
    funext s
    rw [hR' s, hT' s]
    by_cases h : 1 - Real.cos s = 0
    · simp [h]
    · field_simp [ha.ne', h]
  have hRdot_d : HasDerivAt (fun s => Real.sin s / (1 - Real.cos s)) (-(1 / (1 - Real.cos η))) η := by
    have hnum := Real.hasDerivAt_sin η
    have hden : HasDerivAt (fun s => 1 - Real.cos s) (Real.sin η) η := by
      have := (hasDerivAt_const η (1 : ℝ)).fun_sub (Real.hasDerivAt_cos η)
      simpa using this
    have hq := hnum.fun_div hden h1mcos_ne
    convert hq using 1
    have hpyth := Real.sin_sq_add_cos_sq η
    field_simp [h1mcos_ne]
    nlinarith
  have hpyth := Real.sin_sq_add_cos_sq η
  refine ⟨hR_pos, hT' η, ?_, ?_⟩
  · rw [hR' η, hT' η]
    field_simp [ha.ne', h1mcos_ne]
    nlinarith
  · rw [hRdot_ev, hRdot_d.deriv, hR' η, hT' η]
    field_simp [ha.ne', h1mcos_ne]
    nlinarith

end Einstein1922.Friedmann
