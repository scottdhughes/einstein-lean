import EinsteinFormal.Kerr1963.Statements67
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Proofs for Kerr (1963) rotating black holes, Boyer–Lindquist (1967), and Penrose (1969), leg 67

Proves all four statements of `EinsteinFormal.Kerr1963.Statements67`:
* `eqKerrMetricAndLimits`
* `eqKerrVacuum` (all 16 vacuum Einstein equations of the rotating Kerr metric in Boyer–Lindquist coordinates!)
* `eqKerrHorizonsAndErgosphere`
* `eqKerrFrameDraggingAndPenrose`
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace Einstein1963.Kerr

open Matrix Finset Filter Topology
open EinsteinFormal.Core
open Einstein1916.Schwarzschild (gSchw)

/-! ## 1. Shared coordinate partial-derivative & openness helpers -/

private lemma pderiv_coord67 (f : ℝ → ℝ) (i c : Fin 4) (x : Point 4) (hf : DifferentiableAt ℝ f (x i)) :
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

private lemma diff_coord67 (f : ℝ → ℝ) (i : Fin 4) (x : Point 4) (hf : DifferentiableAt ℝ f (x i)) :
    DifferentiableAt ℝ (fun z : Point 4 => f (z i)) x :=
  hf.comp x (ContinuousLinearMap.proj i : Point 4 →L[ℝ] ℝ).differentiableAt

private lemma pderiv_add_at67 {f g : Point 4 → ℝ} {c : Fin 4} {x : Point 4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv (fun z => f z + g z) c x = pderiv f c x + pderiv g c x := by
  have h := (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  simp only [pderiv]
  change fderiv ℝ (f + g) x (Pi.single c 1) = _
  rw [h]
  simp only [_root_.add_apply]

private lemma pderiv_sum_fin4 {F : Fin 4 → Point 4 → ℝ} {c : Fin 4} {x : Point 4}
    (hF : ∀ i : Fin 4, DifferentiableAt ℝ (F i) x) :
    pderiv (fun z => ∑ i : Fin 4, F i z) c x = ∑ i : Fin 4, pderiv (F i) c x := by
  have h1 : (fun z => ∑ i : Fin 4, F i z) = fun z => ((F 0 z + F 1 z) + F 2 z) + F 3 z := by
    funext z; simp [Fin.sum_univ_four]
  have h01 : DifferentiableAt ℝ (fun z => F 0 z + F 1 z) x := (hF 0).add (hF 1)
  have h012 : DifferentiableAt ℝ (fun z => (F 0 z + F 1 z) + F 2 z) x := h01.add (hF 2)
  rw [h1, pderiv_add_at67 h012 (hF 3), pderiv_add_at67 h01 (hF 2), pderiv_add_at67 (hF 0) (hF 1)]
  simp [Fin.sum_univ_four]

private lemma pderiv_mul_at67 {f g : Point 4 → ℝ} {c : Fin 4} {x : Point 4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv (fun z => f z * g z) c x = pderiv f c x * g x + f x * pderiv g c x := by
  have h := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  simp only [pderiv]
  change fderiv ℝ (f * g) x (Pi.single c 1) = _
  rw [h]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

private lemma pderiv_slice_0 {f : Point 4 → ℝ} {x : Point 4} {d : ℝ}
    (hf : DifferentiableAt ℝ f x)
    (hd : HasDerivAt (fun r => f ![r, x 1, x 2, x 3]) d (x 0)) :
    pderiv f 0 x = d := by
  let emb : ℝ → Point 4 := fun r => x + (r - x 0) • Pi.single (0 : Fin 4) (1 : ℝ)
  have hemb0 : emb (x 0) = x := by simp [emb]
  have hd_emb : HasDerivAt emb (Pi.single (0 : Fin 4) (1 : ℝ)) (x 0) := by
    have h1 : HasDerivAt (fun r : ℝ => (r - x 0) • Pi.single (0 : Fin 4) (1 : ℝ))
        ((1 : ℝ) • Pi.single (0 : Fin 4) (1 : ℝ)) (x 0) :=
      ((hasDerivAt_id' (x 0)).sub_const (x 0)).smul_const _
    simpa [emb] using h1.const_add x
  have hcomp : HasDerivAt (fun r => f (emb r)) (pderiv f 0 x) (x 0) := by
    have hfd : HasFDerivAt f (fderiv ℝ f x) (emb (x 0)) := by rw [hemb0]; exact hf.hasFDerivAt
    simpa only [Function.comp_def, pderiv] using hfd.comp_hasDerivAt (x 0) hd_emb
  have hfn : (fun r => f (emb r)) = fun r => f ![r, x 1, x 2, x 3] := by
    funext r; congr 1; ext i; fin_cases i <;> simp [emb, Pi.single_apply]
  rw [hfn] at hcomp
  exact hcomp.unique hd

private lemma pderiv_slice_1 {f : Point 4 → ℝ} {x : Point 4} {d : ℝ}
    (hf : DifferentiableAt ℝ f x)
    (hd : HasDerivAt (fun θ => f ![x 0, θ, x 2, x 3]) d (x 1)) :
    pderiv f 1 x = d := by
  let emb : ℝ → Point 4 := fun θ => x + (θ - x 1) • Pi.single (1 : Fin 4) (1 : ℝ)
  have hemb0 : emb (x 1) = x := by simp [emb]
  have hd_emb : HasDerivAt emb (Pi.single (1 : Fin 4) (1 : ℝ)) (x 1) := by
    have h1 : HasDerivAt (fun θ : ℝ => (θ - x 1) • Pi.single (1 : Fin 4) (1 : ℝ))
        ((1 : ℝ) • Pi.single (1 : Fin 4) (1 : ℝ)) (x 1) :=
      ((hasDerivAt_id' (x 1)).sub_const (x 1)).smul_const _
    simpa [emb] using h1.const_add x
  have hcomp : HasDerivAt (fun θ => f (emb θ)) (pderiv f 1 x) (x 1) := by
    have hfd : HasFDerivAt f (fderiv ℝ f x) (emb (x 1)) := by rw [hemb0]; exact hf.hasFDerivAt
    simpa only [Function.comp_def, pderiv] using hfd.comp_hasDerivAt (x 1) hd_emb
  have hfn : (fun θ => f (emb θ)) = fun θ => f ![x 0, θ, x 2, x 3] := by
    funext θ; congr 1; ext i; fin_cases i <;> simp [emb, Pi.single_apply]
  rw [hfn] at hcomp
  exact hcomp.unique hd

private lemma pderiv_slice_2_zero {f : Point 4 → ℝ} {x : Point 4}
    (hf : DifferentiableAt ℝ f x)
    (hindep : ∀ φ : ℝ, f ![x 0, x 1, φ, x 3] = f x) :
    pderiv f 2 x = 0 := by
  let emb : ℝ → Point 4 := fun φ => x + (φ - x 2) • Pi.single (2 : Fin 4) (1 : ℝ)
  have hemb0 : emb (x 2) = x := by simp [emb]
  have hd_emb : HasDerivAt emb (Pi.single (2 : Fin 4) (1 : ℝ)) (x 2) := by
    have h1 : HasDerivAt (fun φ : ℝ => (φ - x 2) • Pi.single (2 : Fin 4) (1 : ℝ))
        ((1 : ℝ) • Pi.single (2 : Fin 4) (1 : ℝ)) (x 2) :=
      ((hasDerivAt_id' (x 2)).sub_const (x 2)).smul_const _
    simpa [emb] using h1.const_add x
  have hcomp : HasDerivAt (fun φ => f (emb φ)) (pderiv f 2 x) (x 2) := by
    have hfd : HasFDerivAt f (fderiv ℝ f x) (emb (x 2)) := by rw [hemb0]; exact hf.hasFDerivAt
    simpa only [Function.comp_def, pderiv] using hfd.comp_hasDerivAt (x 2) hd_emb
  have hfn : (fun φ => f (emb φ)) = fun _ => f x := by
    funext φ
    have heq : emb φ = ![x 0, x 1, φ, x 3] := by ext i; fin_cases i <;> simp [emb, Pi.single_apply]
    rw [heq, hindep φ]
  rw [hfn] at hcomp
  exact hcomp.unique (hasDerivAt_const (x 2) (f x))

private lemma pderiv_slice_3_zero {f : Point 4 → ℝ} {x : Point 4}
    (hf : DifferentiableAt ℝ f x)
    (hindep : ∀ t : ℝ, f ![x 0, x 1, x 2, t] = f x) :
    pderiv f 3 x = 0 := by
  let emb : ℝ → Point 4 := fun t => x + (t - x 3) • Pi.single (3 : Fin 4) (1 : ℝ)
  have hemb0 : emb (x 3) = x := by simp [emb]
  have hd_emb : HasDerivAt emb (Pi.single (3 : Fin 4) (1 : ℝ)) (x 3) := by
    have h1 : HasDerivAt (fun t : ℝ => (t - x 3) • Pi.single (3 : Fin 4) (1 : ℝ))
        ((1 : ℝ) • Pi.single (3 : Fin 4) (1 : ℝ)) (x 3) :=
      ((hasDerivAt_id' (x 3)).sub_const (x 3)).smul_const _
    simpa [emb] using h1.const_add x
  have hcomp : HasDerivAt (fun t => f (emb t)) (pderiv f 3 x) (x 3) := by
    have hfd : HasFDerivAt f (fderiv ℝ f x) (emb (x 3)) := by rw [hemb0]; exact hf.hasFDerivAt
    simpa only [Function.comp_def, pderiv] using hfd.comp_hasDerivAt (x 3) hd_emb
  have hfn : (fun t => f (emb t)) = fun _ => f x := by
    funext t
    have heq : emb t = ![x 0, x 1, x 2, t] := by ext i; fin_cases i <;> simp [emb, Pi.single_apply]
    rw [heq, hindep t]
  rw [hfn] at hcomp
  exact hcomp.unique (hasDerivAt_const (x 3) (f x))

private lemma isOpen_kerrChart (M a : ℝ) : IsOpen {x : Point 4 | kerrChart M a x} := by
  have h1 : IsOpen {x : Point 4 | 0 < kerrSigma a (x 0) (x 1)} := by
    refine isOpen_lt continuous_const ?_
    unfold kerrSigma; fun_prop
  have h2 : IsOpen {x : Point 4 | kerrDelta M a (x 0) ≠ 0} := by
    refine isOpen_ne_fun ?_ continuous_const
    unfold kerrDelta; fun_prop
  have h3 : IsOpen {x : Point 4 | Real.sin (x 1) ≠ 0} :=
    isOpen_ne_fun (Real.continuous_sin.comp (continuous_apply 1)) continuous_const
  exact h1.inter (h2.inter h3)

/-! ## 2. Metric determinant, inverse, Schwarzschild limit & oblate Minkowski pullback -/

private lemma kerr_A_alt (M a r θ : ℝ) :
    kerrA M a r θ = kerrSigma a r θ * (r ^ 2 + a ^ 2) + 2 * M * r * a ^ 2 * Real.sin θ ^ 2 := by
  unfold kerrA kerrSigma kerrDelta
  have hcs : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  rw [hcs]; ring

private lemma kerr_det23 (M a r θ : ℝ) (hSig : kerrSigma a r θ ≠ 0) :
    (-(kerrA M a r θ * Real.sin θ ^ 2 / kerrSigma a r θ)) * (1 - 2 * M * r / kerrSigma a r θ) -
      (2 * M * r * a * Real.sin θ ^ 2 / kerrSigma a r θ) ^ 2 =
      -(kerrDelta M a r * Real.sin θ ^ 2) := by
  have hcs : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  field_simp [hSig]
  unfold kerrA kerrSigma kerrDelta
  rw [hcs]; ring

private lemma det_gKerr (M a : ℝ) (x : Point 4) (hch : kerrChart M a x) :
    (gKerr M a x).det = -(kerrSigma a (x 0) (x 1) ^ 2 * Real.sin (x 1) ^ 2) := by
  rcases hch with ⟨hSig, hDel, _hs⟩
  have h30 : Fin.succAbove (0 : Fin 4) 0 = 1 := by decide
  have h31 : Fin.succAbove (0 : Fin 4) 1 = 2 := by decide
  have h32 : Fin.succAbove (0 : Fin 4) 2 = 3 := by decide
  rw [Matrix.det_succ_row_zero]
  simp only [gKerr, Fin.sum_univ_four, Matrix.submatrix_apply, Matrix.det_fin_three,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_succ, Matrix.head_cons,
    Matrix.tail_cons, Matrix.empty_val', h30, h31, h32, zero_mul, mul_zero, add_zero, zero_add,
    sub_zero, pow_zero, one_mul, Fin.val_zero]
  have h23 := kerr_det23 M a (x 0) (x 1) hSig.ne'
  set Sig := kerrSigma a (x 0) (x 1)
  set Δ := kerrDelta M a (x 0)
  set A := kerrA M a (x 0) (x 1)
  set s := Real.sin (x 1)
  have hfac : -(Sig / Δ) * (-Sig * -(A * s ^ 2 / Sig) * (1 - 2 * M * x 0 / Sig) -
      -Sig * (2 * M * x 0 * a * s ^ 2 / Sig) * (2 * M * x 0 * a * s ^ 2 / Sig)) =
      (Sig ^ 2 / Δ) * (-(A * s ^ 2 / Sig) * (1 - 2 * M * x 0 / Sig) -
        (2 * M * x 0 * a * s ^ 2 / Sig) ^ 2) := by ring
  rw [hfac, h23]
  field_simp [hDel]

private lemma invMetric_gKerr (M a : ℝ) (x : Point 4) (hch : kerrChart M a x) :
    invMetric (gKerr M a) x = gKerrInv M a x := by
  rcases hch with ⟨hSig, hDel, hs⟩
  unfold invMetric
  apply Matrix.inv_eq_right_inv
  have hcs : Real.cos (x 1) ^ 2 = 1 - Real.sin (x 1) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (x 1)]
  ext i j
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> decide
  all_goals
    simp only [gKerr, gKerrInv, Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons,
      Matrix.empty_val', Fin.sum_univ_four, Fin.reduceEq, ite_true, ite_false,
      zero_mul, mul_zero, add_zero, zero_add]
  all_goals
    field_simp [hSig.ne', hDel, hs]
    try (simp only [kerrA, kerrSigma, kerrDelta]; rw [hcs]; ring)

theorem eqKerrMetricAndLimits : EqKerrMetricAndLimits := by
  refine ⟨?_, ?_, ?_⟩
  · intro M a x
    refine ⟨?_, ?_⟩
    · intro μ ν
      fin_cases μ <;> fin_cases ν <;> simp [gKerr]
    · intro hch
      have hdet := det_gKerr M a x hch
      have hne : (gKerr M a x).det ≠ 0 := by
        rw [hdet]
        exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hch.1.ne') (pow_ne_zero 2 hch.2.2))
      exact ⟨hdet, hne, invMetric_gKerr M a x hch⟩
  · intro M x hr hne
    have hDel : kerrDelta M 0 (x 0) = x 0 ^ 2 - 2 * M * x 0 := by unfold kerrDelta; ring
    have hSig : kerrSigma 0 (x 0) (x 1) = x 0 ^ 2 := by unfold kerrSigma; ring
    have hA : kerrA M 0 (x 0) (x 1) = x 0 ^ 4 := by unfold kerrA; ring
    have hsub : x 0 - 2 * M ≠ 0 := sub_ne_zero.mpr hne
    have h1sub : 1 - 2 * M / x 0 ≠ 0 := by
      intro h0; apply hsub; field_simp [hr.ne'] at h0; linarith
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gKerr, gSchw, hDel, hSig, hA]
    all_goals field_simp [hr.ne', hsub, h1sub]
  · intro a x hr
    have hrad : 0 < x 0 ^ 2 + a ^ 2 := by positivity
    have hρ_pos : 0 < Real.sqrt (x 0 ^ 2 + a ^ 2) := Real.sqrt_pos.mpr hrad
    have hρ2 : Real.sqrt (x 0 ^ 2 + a ^ 2) ^ 2 = x 0 ^ 2 + a ^ 2 := Real.sq_sqrt hrad.le
    have hdρ : HasDerivAt (fun r : ℝ => Real.sqrt (r ^ 2 + a ^ 2)) (x 0 / Real.sqrt (x 0 ^ 2 + a ^ 2)) (x 0) := by
      have harg : HasDerivAt (fun r : ℝ => r ^ 2 + a ^ 2) (2 * x 0) (x 0) := by
        convert ((hasDerivAt_id' (x 0)).pow 2).add (hasDerivAt_const (x 0) (a ^ 2)) using 1; ring
      have hpow : HasDerivAt (fun v : ℝ => v ^ ((1 : ℝ) / 2))
          ((1 / 2 : ℝ) * (x 0 ^ 2 + a ^ 2) ^ ((1 : ℝ) / 2 - 1)) (x 0 ^ 2 + a ^ 2) :=
        Real.hasDerivAt_rpow_const (Or.inl hrad.ne')
      have hfn : (fun r : ℝ => Real.sqrt (r ^ 2 + a ^ 2)) = fun r => (r ^ 2 + a ^ 2) ^ ((1 : ℝ) / 2) := by
        funext r; exact Real.sqrt_eq_rpow _
      have hcomp : HasDerivAt (fun r : ℝ => Real.sqrt (r ^ 2 + a ^ 2))
          ((1 / 2 : ℝ) * (x 0 ^ 2 + a ^ 2) ^ ((1 : ℝ) / 2 - 1) * (2 * x 0)) (x 0) := by
        rw [hfn]; simpa only [Function.comp_def] using hpow.comp (x 0) harg
      convert hcomp using 1
      have hneg : (x 0 ^ 2 + a ^ 2) ^ ((1 : ℝ) / 2 - 1) = (Real.sqrt (x 0 ^ 2 + a ^ 2))⁻¹ := by
        rw [Real.rpow_sub hrad, Real.rpow_one, ← Real.sqrt_eq_rpow, div_eq_iff hrad.ne',
          eq_inv_mul_iff_mul_eq₀ hρ_pos.ne', Real.mul_self_sqrt hrad.le]
      rw [hneg]; field_simp [hρ_pos.ne']
    constructor
    · intro b μ
      have hdρ_pt : DifferentiableAt ℝ (fun z : Point 4 => Real.sqrt (z 0 ^ 2 + a ^ 2)) x :=
        diff_coord67 _ 0 x hdρ.differentiableAt
      have hds1 : DifferentiableAt ℝ (fun z : Point 4 => Real.sin (z 1)) x :=
        diff_coord67 Real.sin 1 x (Real.hasDerivAt_sin (x 1)).differentiableAt
      have hdc1 : DifferentiableAt ℝ (fun z : Point 4 => Real.cos (z 1)) x :=
        diff_coord67 Real.cos 1 x (Real.hasDerivAt_cos (x 1)).differentiableAt
      have hds2 : DifferentiableAt ℝ (fun z : Point 4 => Real.sin (z 2)) x :=
        diff_coord67 Real.sin 2 x (Real.hasDerivAt_sin (x 2)).differentiableAt
      have hdc2 : DifferentiableAt ℝ (fun z : Point 4 => Real.cos (z 2)) x :=
        diff_coord67 Real.cos 2 x (Real.hasDerivAt_cos (x 2)).differentiableAt
      obtain rfl | rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by fin_cases b <;> decide
      · have hfn : (fun z => oblateMap a z 0) =
            fun z => (fun w : Point 4 => Real.sqrt (w 0 ^ 2 + a ^ 2) * Real.sin (w 1)) z *
              (fun w : Point 4 => Real.cos (w 2)) z := rfl
        have h12 : DifferentiableAt ℝ (fun w : Point 4 => Real.sqrt (w 0 ^ 2 + a ^ 2) * Real.sin (w 1)) x :=
          hdρ_pt.mul hds1
        rw [hfn, pderiv_mul_at67 h12 hdc2, pderiv_mul_at67 hdρ_pt hds1,
          pderiv_coord67 (fun r => Real.sqrt (r ^ 2 + a ^ 2)) 0 μ x hdρ.differentiableAt, hdρ.deriv,
          pderiv_coord67 Real.sin 1 μ x (Real.hasDerivAt_sin (x 1)).differentiableAt, (Real.hasDerivAt_sin (x 1)).deriv,
          pderiv_coord67 Real.cos 2 μ x (Real.hasDerivAt_cos (x 2)).differentiableAt, (Real.hasDerivAt_cos (x 2)).deriv]
        fin_cases μ <;> simp [oblateJac]
      · have hfn : (fun z => oblateMap a z 1) =
            fun z => (fun w : Point 4 => Real.sqrt (w 0 ^ 2 + a ^ 2) * Real.sin (w 1)) z *
              (fun w : Point 4 => Real.sin (w 2)) z := rfl
        have h12 : DifferentiableAt ℝ (fun w : Point 4 => Real.sqrt (w 0 ^ 2 + a ^ 2) * Real.sin (w 1)) x :=
          hdρ_pt.mul hds1
        rw [hfn, pderiv_mul_at67 h12 hds2, pderiv_mul_at67 hdρ_pt hds1,
          pderiv_coord67 (fun r => Real.sqrt (r ^ 2 + a ^ 2)) 0 μ x hdρ.differentiableAt, hdρ.deriv,
          pderiv_coord67 Real.sin 1 μ x (Real.hasDerivAt_sin (x 1)).differentiableAt, (Real.hasDerivAt_sin (x 1)).deriv,
          pderiv_coord67 Real.sin 2 μ x (Real.hasDerivAt_sin (x 2)).differentiableAt, (Real.hasDerivAt_sin (x 2)).deriv]
        fin_cases μ <;> simp [oblateJac]
      · have hfn : (fun z => oblateMap a z 2) = fun z => (fun w : Point 4 => w 0) z * (fun w : Point 4 => Real.cos (w 1)) z := rfl
        have hd0 : DifferentiableAt ℝ (fun w : Point 4 => w 0) x :=
          diff_coord67 (fun r => r) 0 x (hasDerivAt_id' (x 0)).differentiableAt
        rw [hfn, pderiv_mul_at67 hd0 hdc1,
          pderiv_coord67 (fun r => r) 0 μ x (hasDerivAt_id' (x 0)).differentiableAt, (hasDerivAt_id' (x 0)).deriv,
          pderiv_coord67 Real.cos 1 μ x (Real.hasDerivAt_cos (x 1)).differentiableAt, (Real.hasDerivAt_cos (x 1)).deriv]
        fin_cases μ <;> simp [oblateJac]
      · have hfn : (fun z => oblateMap a z 3) = fun z => (fun t : ℝ => t) (z 3) := rfl
        rw [hfn, pderiv_coord67 (fun t => t) 3 μ x (hasDerivAt_id' (x 3)).differentiableAt, (hasDerivAt_id' (x 3)).deriv]
        fin_cases μ <;> simp [oblateJac]
    · ext i j
      have hsp : Real.sin (x 2) ^ 2 = 1 - Real.cos (x 2) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (x 2)]
      have hst : Real.sin (x 1) ^ 2 = 1 - Real.cos (x 1) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (x 1)]
      obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
      all_goals obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> decide
      all_goals
        simp only [oblateJac, minkowskiEinstein, gKerr, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_succ,
          Matrix.head_cons, Matrix.tail_cons, Matrix.empty_val', Fin.sum_univ_four, Fin.reduceEq,
          ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]
      all_goals try ring1
      all_goals
        set ρ := Real.sqrt (x 0 ^ 2 + a ^ 2)
        have hρ2' : ρ ^ 2 = x 0 ^ 2 + a ^ 2 := hρ2
        have hρ4' : ρ ^ 4 = (x 0 ^ 2 + a ^ 2) ^ 2 := by rw [show ρ ^ 4 = (ρ ^ 2) ^ 2 by ring, hρ2']
        have hst4 : Real.sin (x 1) ^ 4 = (1 - Real.cos (x 1) ^ 2) ^ 2 := by
          rw [show Real.sin (x 1) ^ 4 = (Real.sin (x 1) ^ 2) ^ 2 by ring, hst]
        have hρ_ne : ρ ≠ 0 := hρ_pos.ne'
        try simp only [kerrSigma, kerrDelta, kerrA]
        field_simp [hρ_ne, hrad.ne']
        try ring_nf
        try simp only [hρ4', hρ2', hst4, hsp, hst]
        field_simp [hρ_ne, hrad.ne']
        try ring

/-! ## 3. Exact Boyer–Lindquist Christoffel symbols and all 16 Kerr vacuum Einstein equations -/

private noncomputable def kerrK (a r θ : ℝ) : ℝ :=
  a ^ 2 * Real.cos θ ^ 2 - r ^ 2

private lemma pderiv_gKerr (M a : ℝ) (i j c : Fin 4) (x : Point 4) (hch : kerrChart M a x) :
    let r := x 0
    let s := Real.sin (x 1)
    let c1 := Real.cos (x 1)
    let Sig := kerrSigma a r (x 1)
    let Δ := kerrDelta M a r
    let K := kerrK a r (x 1)
    let H := 2 * M * r / Sig
    let dHr := 2 * M * K / Sig ^ 2
    let dHt := 4 * M * r * a ^ 2 * s * c1 / Sig ^ 2
    pderiv (fun z => gKerr M a z i j) c x =
      if i = 0 ∧ j = 0 ∧ c = 0 then -(2 * r * Δ - 2 * (r - M) * Sig) / Δ ^ 2
      else if i = 0 ∧ j = 0 ∧ c = 1 then 2 * a ^ 2 * s * c1 / Δ
      else if i = 1 ∧ j = 1 ∧ c = 0 then -(2 * r)
      else if i = 1 ∧ j = 1 ∧ c = 1 then 2 * a ^ 2 * s * c1
      else if i = 2 ∧ j = 2 ∧ c = 0 then -(2 * r * s ^ 2) - a ^ 2 * s ^ 4 * dHr
      else if i = 2 ∧ j = 2 ∧ c = 1 then -(2 * (r ^ 2 + a ^ 2) * s * c1) - 4 * a ^ 2 * s ^ 3 * c1 * H - a ^ 2 * s ^ 4 * dHt
      else if ((i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)) ∧ c = 0 then a * s ^ 2 * dHr
      else if ((i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)) ∧ c = 1 then 2 * a * s * c1 * H + a * s ^ 2 * dHt
      else if i = 3 ∧ j = 3 ∧ c = 0 then -dHr
      else if i = 3 ∧ j = 3 ∧ c = 1 then -dHt
      else 0 := by
  rcases hch with ⟨hSig, hDel, _hs⟩
  have hSig_ne : kerrSigma a (x 0) (x 1) ≠ 0 := hSig.ne'
  have hSig_d : DifferentiableAt ℝ (fun z : Point 4 => kerrSigma a (z 0) (z 1)) x := by
    unfold kerrSigma; fun_prop
  have hDel_d : DifferentiableAt ℝ (fun z : Point 4 => kerrDelta M a (z 0)) x := by
    unfold kerrDelta; fun_prop
  have hA_d : DifferentiableAt ℝ (fun z : Point 4 => kerrA M a (z 0) (z 1)) x := by
    unfold kerrA kerrDelta; fun_prop
  have hdSig_r : HasDerivAt (fun r => kerrSigma a r (x 1)) (2 * x 0) (x 0) := by
    unfold kerrSigma
    convert ((hasDerivAt_id' (x 0)).pow 2).add (hasDerivAt_const (x 0) (a ^ 2 * Real.cos (x 1) ^ 2)) using 1; ring
  have hdSig_t : HasDerivAt (fun θ => kerrSigma a (x 0) θ) (-(2 * a ^ 2 * Real.sin (x 1) * Real.cos (x 1))) (x 1) := by
    unfold kerrSigma
    have hcos2 : HasDerivAt (fun θ => Real.cos θ ^ 2) (2 * Real.cos (x 1) * (-Real.sin (x 1))) (x 1) := by
      convert (Real.hasDerivAt_cos (x 1)).pow 2 using 1; ring
    convert (hasDerivAt_const (x 1) (x 0 ^ 2)).add (hcos2.const_mul (a ^ 2)) using 1; ring
  have hdDel_r : HasDerivAt (fun r => kerrDelta M a r) (2 * (x 0 - M)) (x 0) := by
    unfold kerrDelta
    convert (((hasDerivAt_id' (x 0)).pow 2).sub ((hasDerivAt_id' (x 0)).const_mul (2 * M))).add
      (hasDerivAt_const (x 0) (a ^ 2)) using 1; ring
  have hdH_r : HasDerivAt (fun r => 2 * M * r / kerrSigma a r (x 1))
      (2 * M * kerrK a (x 0) (x 1) / kerrSigma a (x 0) (x 1) ^ 2) (x 0) := by
    convert ((hasDerivAt_id' (x 0)).const_mul (2 * M)).div hdSig_r hSig.ne' using 1
    unfold kerrSigma kerrK; field_simp [hSig.ne']; ring
  have hdH_t : HasDerivAt (fun θ => 2 * M * x 0 / kerrSigma a (x 0) θ)
      (4 * M * x 0 * a ^ 2 * Real.sin (x 1) * Real.cos (x 1) / kerrSigma a (x 0) (x 1) ^ 2) (x 1) := by
    convert (hasDerivAt_const (x 1) (2 * M * x 0)).div hdSig_t hSig.ne' using 1
    field_simp [hSig.ne']; ring
  have hds2_t : HasDerivAt (fun θ => Real.sin θ ^ 2) (2 * Real.sin (x 1) * Real.cos (x 1)) (x 1) := by
    convert (Real.hasDerivAt_sin (x 1)).pow 2 using 1; ring
  have hds4_t : HasDerivAt (fun θ => Real.sin θ ^ 4) (4 * Real.sin (x 1) ^ 3 * Real.cos (x 1)) (x 1) := by
    convert (Real.hasDerivAt_sin (x 1)).pow 4 using 1
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> decide
  all_goals
    simp only [gKerr, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_succ, Matrix.head_cons,
      Matrix.tail_cons, Matrix.empty_val', Fin.reduceEq, and_self, and_false, false_and, and_true,
      true_and, or_false, false_or, true_or, or_true, ite_true, ite_false]
  all_goals
    first
    | exact pderiv_const 0 c x
    | (have hd : DifferentiableAt ℝ (fun z : Point 4 => -(kerrSigma a (z 0) (z 1) / kerrDelta M a (z 0))) x := by
         fun_prop (disch := assumption)
       obtain rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> decide
       · simp only [Fin.reduceEq, ite_true, ite_false]
         refine pderiv_slice_0 hd ?_
         simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
         convert (hdSig_r.div hdDel_r hDel).neg using 1
         field_simp [hDel]
       · simp only [Fin.reduceEq, ite_true, ite_false]
         refine pderiv_slice_1 hd ?_
         simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
         convert (hdSig_t.div_const (kerrDelta M a (x 0))).neg using 1; try ring
       · simp only [Fin.reduceEq, ite_true, ite_false]
         exact pderiv_slice_2_zero hd (fun _ => by simp)
       · simp only [Fin.reduceEq, ite_true, ite_false]
         exact pderiv_slice_3_zero hd (fun _ => by simp))
    | (have hd : DifferentiableAt ℝ (fun z : Point 4 => -kerrSigma a (z 0) (z 1)) x := hSig_d.neg
       obtain rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> decide
       · simp only [Fin.reduceEq, ite_true, ite_false]
         refine pderiv_slice_0 hd ?_
         simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
         exact hdSig_r.neg
       · simp only [Fin.reduceEq, ite_true, ite_false]
         refine pderiv_slice_1 hd ?_
         simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
         convert hdSig_t.neg using 1; try ring
       · simp only [Fin.reduceEq, ite_true, ite_false]
         exact pderiv_slice_2_zero hd (fun _ => by simp)
       · simp only [Fin.reduceEq, ite_true, ite_false]
         exact pderiv_slice_3_zero hd (fun _ => by simp))
    | (have hd : DifferentiableAt ℝ (fun z : Point 4 => -(kerrA M a (z 0) (z 1) * Real.sin (z 1) ^ 2 / kerrSigma a (z 0) (z 1))) x := by
         fun_prop (disch := assumption)
       obtain rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> decide
       · simp only [Fin.reduceEq, ite_true, ite_false]
         refine pderiv_slice_0 hd ?_
         simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
         have hrew : (fun r => -(kerrA M a r (x 1) * Real.sin (x 1) ^ 2 / kerrSigma a r (x 1))) =ᶠ[nhds (x 0)]
             fun r => -((r ^ 2 + a ^ 2) * Real.sin (x 1) ^ 2 +
               a ^ 2 * Real.sin (x 1) ^ 4 * (2 * M * r / kerrSigma a r (x 1))) := by
           have hopen : IsOpen {r : ℝ | kerrSigma a r (x 1) ≠ 0} := by
             refine isOpen_ne_fun ?_ continuous_const; unfold kerrSigma; fun_prop
           filter_upwards [hopen.mem_nhds hSig.ne'] with r hrS
           rw [kerr_A_alt]; field_simp [hrS]
         refine (HasDerivAt.congr_of_eventuallyEq ?_ hrew)
         have h1a : HasDerivAt (fun r : ℝ => r ^ 2 + a ^ 2) (2 * x 0) (x 0) := by
           have h := ((hasDerivAt_id' (x 0)).pow 2).add (hasDerivAt_const (x 0) (a ^ 2))
           rw [show (2 : ℕ) * x 0 ^ (2 - 1) * 1 + 0 = 2 * x 0 by ring] at h
           exact h
         have h1 : HasDerivAt (fun r : ℝ => (r ^ 2 + a ^ 2) * Real.sin (x 1) ^ 2) (2 * x 0 * Real.sin (x 1) ^ 2) (x 0) :=
           h1a.mul_const (Real.sin (x 1) ^ 2)
         have h2 : HasDerivAt (fun r : ℝ => a ^ 2 * Real.sin (x 1) ^ 4 * (2 * M * r / kerrSigma a r (x 1)))
             (a ^ 2 * Real.sin (x 1) ^ 4 * (2 * M * kerrK a (x 0) (x 1) / kerrSigma a (x 0) (x 1) ^ 2)) (x 0) :=
           hdH_r.const_mul (a ^ 2 * Real.sin (x 1) ^ 4)
         have hres := (h1.add h2).neg
         have hval : -(2 * x 0 * Real.sin (x 1) ^ 2 +
             a ^ 2 * Real.sin (x 1) ^ 4 * (2 * M * kerrK a (x 0) (x 1) / kerrSigma a (x 0) (x 1) ^ 2)) =
             -(2 * x 0 * Real.sin (x 1) ^ 2) -
               a ^ 2 * Real.sin (x 1) ^ 4 * (2 * M * kerrK a (x 0) (x 1) / kerrSigma a (x 0) (x 1) ^ 2) := by ring
         rw [← hval]; exact hres
       · simp only [Fin.reduceEq, ite_true, ite_false]
         refine pderiv_slice_1 hd ?_
         simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
         have hrew : (fun θ => -(kerrA M a (x 0) θ * Real.sin θ ^ 2 / kerrSigma a (x 0) θ)) =ᶠ[nhds (x 1)]
             fun θ => -((x 0 ^ 2 + a ^ 2) * Real.sin θ ^ 2 +
               a ^ 2 * Real.sin θ ^ 4 * (2 * M * x 0 / kerrSigma a (x 0) θ)) := by
           have hopen : IsOpen {θ : ℝ | kerrSigma a (x 0) θ ≠ 0} := by
             refine isOpen_ne_fun ?_ continuous_const; unfold kerrSigma; fun_prop
           filter_upwards [hopen.mem_nhds hSig.ne'] with θ hθS
           rw [kerr_A_alt]; field_simp [hθS]
         refine (HasDerivAt.congr_of_eventuallyEq ?_ hrew)
         have h1 := hds2_t.const_mul (x 0 ^ 2 + a ^ 2)
         have h2 := (hds4_t.const_mul (a ^ 2)).mul hdH_t
         have hres := (h1.add h2).neg
         have hval : -((x 0 ^ 2 + a ^ 2) * (2 * Real.sin (x 1) * Real.cos (x 1)) +
             (a ^ 2 * (4 * Real.sin (x 1) ^ 3 * Real.cos (x 1)) * (2 * M * x 0 / kerrSigma a (x 0) (x 1)) +
               a ^ 2 * Real.sin (x 1) ^ 4 * (4 * M * x 0 * a ^ 2 * Real.sin (x 1) * Real.cos (x 1) / kerrSigma a (x 0) (x 1) ^ 2))) =
             -(2 * (x 0 ^ 2 + a ^ 2) * Real.sin (x 1) * Real.cos (x 1)) -
               4 * a ^ 2 * Real.sin (x 1) ^ 3 * Real.cos (x 1) * (2 * M * x 0 / kerrSigma a (x 0) (x 1)) -
               a ^ 2 * Real.sin (x 1) ^ 4 * (4 * M * x 0 * a ^ 2 * Real.sin (x 1) * Real.cos (x 1) / kerrSigma a (x 0) (x 1) ^ 2) := by ring
         rw [← hval]; exact hres
       · simp only [Fin.reduceEq, ite_true, ite_false]
         exact pderiv_slice_2_zero hd (fun _ => by simp)
       · simp only [Fin.reduceEq, ite_true, ite_false]
         exact pderiv_slice_3_zero hd (fun _ => by simp))
    | (have hd : DifferentiableAt ℝ (fun z : Point 4 => 2 * M * z 0 * a * Real.sin (z 1) ^ 2 / kerrSigma a (z 0) (z 1)) x := by
         fun_prop (disch := assumption)
       obtain rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> decide
       · simp only [Fin.reduceEq, ite_true, ite_false]
         refine pderiv_slice_0 hd ?_
         simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
         have hrew : (fun r => 2 * M * r * a * Real.sin (x 1) ^ 2 / kerrSigma a r (x 1)) =
             fun r => (a * Real.sin (x 1) ^ 2) * (2 * M * r / kerrSigma a r (x 1)) := by funext r; ring
         rw [hrew]; exact hdH_r.const_mul (a * Real.sin (x 1) ^ 2)
       · simp only [Fin.reduceEq, ite_true, ite_false]
         refine pderiv_slice_1 hd ?_
         simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
         have hrew : (fun θ => 2 * M * x 0 * a * Real.sin θ ^ 2 / kerrSigma a (x 0) θ) =
             fun θ => (a * Real.sin θ ^ 2) * (2 * M * x 0 / kerrSigma a (x 0) θ) := by funext θ; ring
         rw [hrew]; convert (hds2_t.const_mul a).mul hdH_t using 1; ring
       · simp only [Fin.reduceEq, ite_true, ite_false]
         exact pderiv_slice_2_zero hd (fun _ => by simp)
       · simp only [Fin.reduceEq, ite_true, ite_false]
         exact pderiv_slice_3_zero hd (fun _ => by simp))
    | (have hd : DifferentiableAt ℝ (fun z : Point 4 => 1 - 2 * M * z 0 / kerrSigma a (z 0) (z 1)) x := by
         fun_prop (disch := assumption)
       obtain rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> decide
       · simp only [Fin.reduceEq, ite_true, ite_false]
         refine pderiv_slice_0 hd ?_
         simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
         convert (hasDerivAt_const (x 0) (1 : ℝ)).sub hdH_r using 1; ring
       · simp only [Fin.reduceEq, ite_true, ite_false]
         refine pderiv_slice_1 hd ?_
         simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
         convert (hasDerivAt_const (x 1) (1 : ℝ)).sub hdH_t using 1; ring
       · simp only [Fin.reduceEq, ite_true, ite_false]
         exact pderiv_slice_2_zero hd (fun _ => by simp)
       · simp only [Fin.reduceEq, ite_true, ite_false]
         exact pderiv_slice_3_zero hd (fun _ => by simp))

/-- Exact closed-form Boyer–Lindquist Christoffel symbols `Γ^σ_{μν}` for the rotating Kerr metric. -/
private noncomputable def kerrChr (M a : ℝ) (μ ν σ : Fin 4) (x : Point 4) : ℝ :=
  let r := x 0
  let s := Real.sin (x 1)
  let c := Real.cos (x 1)
  let Sig := kerrSigma a r (x 1)
  let Δ := kerrDelta M a r
  let A := kerrA M a r (x 1)
  let K := kerrK a r (x 1)
  let r2a2 := r ^ 2 + a ^ 2
  if μ = 0 ∧ ν = 0 ∧ σ = 0 then r / Sig - (r - M) / Δ
  else if μ = 0 ∧ ν = 0 ∧ σ = 1 then a ^ 2 * s * c / (Sig * Δ)
  else if ((μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0)) ∧ σ = 0 then -(a ^ 2 * s * c / Sig)
  else if ((μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0)) ∧ σ = 1 then r / Sig
  else if μ = 1 ∧ ν = 1 ∧ σ = 0 then -(r * Δ / Sig)
  else if μ = 1 ∧ ν = 1 ∧ σ = 1 then -(a ^ 2 * s * c / Sig)
  else if ((μ = 0 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 0)) ∧ σ = 3 then -(M * r2a2 * K / (Sig ^ 2 * Δ))
  else if ((μ = 0 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 0)) ∧ σ = 2 then -(M * a * K / (Sig ^ 2 * Δ))
  else if ((μ = 1 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 1)) ∧ σ = 3 then -(2 * M * r * a ^ 2 * s * c / Sig ^ 2)
  else if ((μ = 1 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 1)) ∧ σ = 2 then -(2 * M * r * a * c / (Sig ^ 2 * s))
  else if ((μ = 0 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 0)) ∧ σ = 3 then M * a * s ^ 2 * (K * r2a2 - 2 * r ^ 2 * Sig) / (Sig ^ 2 * Δ)
  else if ((μ = 0 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 0)) ∧ σ = 2 then (r * Sig * (Sig - 2 * M * r) + M * a ^ 2 * s ^ 2 * K) / (Sig ^ 2 * Δ)
  else if ((μ = 1 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 1)) ∧ σ = 3 then 2 * M * r * a ^ 3 * s ^ 3 * c / Sig ^ 2
  else if ((μ = 1 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 1)) ∧ σ = 2 then (c / s) * (Sig ^ 2 + 2 * M * r * a ^ 2 * s ^ 2) / Sig ^ 2
  else if μ = 3 ∧ ν = 3 ∧ σ = 0 then -(M * Δ * K / Sig ^ 3)
  else if μ = 3 ∧ ν = 3 ∧ σ = 1 then -(2 * M * r * a ^ 2 * s * c / Sig ^ 3)
  else if ((μ = 2 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 2)) ∧ σ = 0 then M * a * Δ * s ^ 2 * K / Sig ^ 3
  else if ((μ = 2 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 2)) ∧ σ = 1 then 2 * M * r * a * r2a2 * s * c / Sig ^ 3
  else if μ = 2 ∧ ν = 2 ∧ σ = 0 then -(Δ * s ^ 2 * (r * Sig ^ 2 + M * a ^ 2 * s ^ 2 * K) / Sig ^ 3)
  else if μ = 2 ∧ ν = 2 ∧ σ = 1 then -(s * c * (A * Sig + 2 * M * r * a ^ 2 * r2a2 * s ^ 2) / Sig ^ 3)
  else 0

private lemma christoffel2_gKerr_eq (M a : ℝ) (x : Point 4) (hch : kerrChart M a x) (μ ν σ : Fin 4) :
    christoffel2 (gKerr M a) μ ν σ x = kerrChr M a μ ν σ x := by
  have hinv := invMetric_gKerr M a x hch
  rcases hch with ⟨hSig, hDel, hs⟩
  have hch' : kerrChart M a x := ⟨hSig, hDel, hs⟩
  have hcs : Real.cos (x 1) ^ 2 = 1 - Real.sin (x 1) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (x 1)]
  have hs2 : Real.sin (x 1) ^ 2 = 1 - Real.cos (x 1) ^ 2 := by linarith
  have hs4 : Real.sin (x 1) ^ 4 = (1 - Real.cos (x 1) ^ 2) ^ 2 := by
    rw [show Real.sin (x 1) ^ 4 = (Real.sin (x 1) ^ 2) ^ 2 by ring, hs2]
  have hs6 : Real.sin (x 1) ^ 6 = (1 - Real.cos (x 1) ^ 2) ^ 3 := by
    rw [show Real.sin (x 1) ^ 6 = (Real.sin (x 1) ^ 2) ^ 3 by ring, hs2]
  have hs3 : Real.sin (x 1) ^ 3 = Real.sin (x 1) * (1 - Real.cos (x 1) ^ 2) := by
    rw [show Real.sin (x 1) ^ 3 = Real.sin (x 1) * Real.sin (x 1) ^ 2 by ring, hs2]
  have hs5 : Real.sin (x 1) ^ 5 = Real.sin (x 1) * (1 - Real.cos (x 1) ^ 2) ^ 2 := by
    rw [show Real.sin (x 1) ^ 5 = Real.sin (x 1) * (Real.sin (x 1) ^ 2) ^ 2 by ring, hs2]
  unfold christoffel2 christoffel1
  rw [hinv, Fin.sum_univ_four]
  simp_rw [pderiv_gKerr M a _ _ _ x hch']
  obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3 := by fin_cases σ <;> decide
  all_goals
    simp only [kerrChr, gKerrInv, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, Matrix.empty_val', Fin.reduceEq, and_self, and_false, false_and,
      and_true, true_and, or_false, false_or, true_or, or_true, ite_true, ite_false,
      zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
  all_goals
    field_simp [hSig.ne', hDel, hs]
    try simp only [kerrA, kerrSigma, kerrDelta, kerrK]
    try ring_nf
    try simp only [hs6, hs5, hs4, hs3, hs2]
    try ring

private lemma pderiv_christoffel2_gKerr_eq (M a : ℝ) (x : Point 4) (hch : kerrChart M a x) (μ ν σ c : Fin 4) :
    pderiv (christoffel2 (gKerr M a) μ ν σ) c x = pderiv (kerrChr M a μ ν σ) c x := by
  apply pderiv_congr_nhds
  filter_upwards [(isOpen_kerrChart M a).mem_nhds hch] with z hz
  exact christoffel2_gKerr_eq M a z hz μ ν σ

/-- Contracted Christoffel trace `∑_ρ Γ^ρ_{μρ} = ∂_μ log(Σ sin θ)`. -/
private noncomputable def kerrTr (a : ℝ) (μ : Fin 4) (x : Point 4) : ℝ :=
  if μ = 0 then 2 * x 0 / kerrSigma a (x 0) (x 1)
  else if μ = 1 then -(2 * a ^ 2 * Real.sin (x 1) * Real.cos (x 1) / kerrSigma a (x 0) (x 1)) +
      Real.cos (x 1) / Real.sin (x 1)
  else 0

private lemma sum_kerrChr_trace (M a : ℝ) (x : Point 4) (hch : kerrChart M a x) (μ : Fin 4) :
    (∑ ρ : Fin 4, kerrChr M a μ ρ ρ x) = kerrTr a μ x := by
  rcases hch with ⟨hSig, hDel, hs⟩
  have hs2 : Real.sin (x 1) ^ 2 = 1 - Real.cos (x 1) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (x 1)]
  obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
  all_goals
    simp only [Fin.sum_univ_four, kerrChr, kerrTr, Fin.reduceEq, and_self, and_false, false_and,
      and_true, true_and, or_false, false_or, true_or, or_true, ite_true, ite_false, add_zero, zero_add]
  all_goals
    field_simp [hSig.ne', hDel, hs]
    try simp only [kerrSigma, kerrDelta, kerrK]
    try ring_nf
    try simp only [hs2]
    try ring

private lemma diffAt_kerrChr (M a : ℝ) (x : Point 4) (hch : kerrChart M a x) (μ ν σ : Fin 4) :
    DifferentiableAt ℝ (kerrChr M a μ ν σ) x := by
  rcases hch with ⟨hSig, hDel, hs⟩
  have hSig_ne : kerrSigma a (x 0) (x 1) ≠ 0 := hSig.ne'
  have hSig_d : DifferentiableAt ℝ (fun z : Point 4 => kerrSigma a (z 0) (z 1)) x := by unfold kerrSigma; fun_prop
  have hDel_d : DifferentiableAt ℝ (fun z : Point 4 => kerrDelta M a (z 0)) x := by unfold kerrDelta; fun_prop
  have hA_d : DifferentiableAt ℝ (fun z : Point 4 => kerrA M a (z 0) (z 1)) x := by unfold kerrA kerrDelta; fun_prop
  have hK_d : DifferentiableAt ℝ (fun z : Point 4 => kerrK a (z 0) (z 1)) x := by unfold kerrK; fun_prop
  have hSD : kerrSigma a (x 0) (x 1) * kerrDelta M a (x 0) ≠ 0 := mul_ne_zero hSig.ne' hDel
  have hS2D : kerrSigma a (x 0) (x 1) ^ 2 * kerrDelta M a (x 0) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hSig.ne') hDel
  have hS2 : kerrSigma a (x 0) (x 1) ^ 2 ≠ 0 := pow_ne_zero 2 hSig.ne'
  have hS3 : kerrSigma a (x 0) (x 1) ^ 3 ≠ 0 := pow_ne_zero 3 hSig.ne'
  have hS2s : kerrSigma a (x 0) (x 1) ^ 2 * Real.sin (x 1) ≠ 0 := mul_ne_zero hS2 hs
  obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3 := by fin_cases σ <;> decide
  all_goals
    change DifferentiableAt ℝ (fun z : Point 4 => kerrChr M a _ _ _ z) x
    simp only [kerrChr, Fin.reduceEq, and_self, and_false, false_and, and_true, true_and,
      or_false, false_or, true_or, or_true, ite_true, ite_false]
  all_goals fun_prop (disch := assumption)

private lemma pderiv_kerrChr_indep23 (M a : ℝ) (x : Point 4) (hch : kerrChart M a x) (μ ν σ : Fin 4) :
    pderiv (kerrChr M a μ ν σ) 2 x = 0 ∧ pderiv (kerrChr M a μ ν σ) 3 x = 0 := by
  have hd := diffAt_kerrChr M a x hch μ ν σ
  refine ⟨pderiv_slice_2_zero hd (fun φ => ?_), pderiv_slice_3_zero hd (fun t => ?_)⟩ <;>
    simp [kerrChr]

private lemma sum_pderiv_kerrChr_trace (M a : ℝ) (x : Point 4) (hch : kerrChart M a x) (μ ν : Fin 4) :
    (∑ ρ : Fin 4, pderiv (kerrChr M a μ ρ ρ) ν x) = pderiv (kerrTr a μ) ν x := by
  rw [← pderiv_sum_fin4 (fun ρ => diffAt_kerrChr M a x hch μ ρ ρ)]
  apply pderiv_congr_nhds
  filter_upwards [(isOpen_kerrChart M a).mem_nhds hch] with z hz
  exact sum_kerrChr_trace M a z hz μ

/-- Exact Ricci tensor reduction for Kerr: only `∂_0 Γ^0_{μν}`, `∂_1 Γ^1_{μν}`, and `∂_ν (kerrTr a μ)` enter! -/
private lemma ricci_gKerr_formula (M a : ℝ) (x : Point 4) (hch : kerrChart M a x) (μ ν : Fin 4) :
    ricci (gKerr M a) x μ ν =
      -pderiv (kerrChr M a μ ν 0) 0 x - pderiv (kerrChr M a μ ν 1) 1 x + pderiv (kerrTr a μ) ν x +
        (∑ ρ : Fin 4, ∑ α : Fin 4, kerrChr M a μ ρ α x * kerrChr M a α ν ρ x) -
        (kerrChr M a μ ν 0 x * kerrTr a 0 x + kerrChr M a μ ν 1 x * kerrTr a 1 x) := by
  unfold ricci riemann
  simp_rw [pderiv_christoffel2_gKerr_eq M a x hch, christoffel2_gKerr_eq M a x hch]
  have h1 : (∑ ρ : Fin 4, (-pderiv (kerrChr M a μ ν ρ) ρ x + pderiv (kerrChr M a μ ρ ρ) ν x +
        ∑ α : Fin 4, kerrChr M a μ ρ α x * kerrChr M a α ν ρ x -
        ∑ α : Fin 4, kerrChr M a μ ν α x * kerrChr M a α ρ ρ x)) =
      -(∑ ρ : Fin 4, pderiv (kerrChr M a μ ν ρ) ρ x) + (∑ ρ : Fin 4, pderiv (kerrChr M a μ ρ ρ) ν x) +
      (∑ ρ : Fin 4, ∑ α : Fin 4, kerrChr M a μ ρ α x * kerrChr M a α ν ρ x) -
      (∑ α : Fin 4, kerrChr M a μ ν α x * ∑ ρ : Fin 4, kerrChr M a α ρ ρ x) := by
    simp only [Fin.sum_univ_four]; ring
  rw [h1, sum_pderiv_kerrChr_trace M a x hch μ ν]
  have h23 := pderiv_kerrChr_indep23 M a x hch μ ν 2
  have h33 := pderiv_kerrChr_indep23 M a x hch μ ν 3
  have htr : ∀ α : Fin 4, (∑ ρ : Fin 4, kerrChr M a α ρ ρ x) = kerrTr a α x :=
    fun α => sum_kerrChr_trace M a x hch α
  simp_rw [htr]
  have htr2 : kerrTr a 2 x = 0 := by simp [kerrTr]
  have htr3 : kerrTr a 3 x = 0 := by simp [kerrTr]
  simp only [Fin.sum_univ_four, h23.1, h33.2, htr2, htr3, mul_zero, add_zero]
  ring

/-! ### Exact 12 single-variable Christoffel derivatives & 4 trace derivatives -/

private lemma kerr_trace_derivs (M a : ℝ) (x : Point 4) (hch : kerrChart M a x) :
    let r := x 0
    let s := Real.sin (x 1)
    let c := Real.cos (x 1)
    let Sig := kerrSigma a r (x 1)
    let d1Sig := -(2 * a ^ 2 * s * c)
    pderiv (kerrTr a 0) 0 x = 2 * (Sig - 2 * r ^ 2) / Sig ^ 2 ∧
    pderiv (kerrTr a 0) 1 x = -(2 * r * d1Sig / Sig ^ 2) ∧
    pderiv (kerrTr a 1) 0 x = 4 * r * a ^ 2 * s * c / Sig ^ 2 ∧
    pderiv (kerrTr a 1) 1 x = -(2 * a ^ 2 * ((c ^ 2 - s ^ 2) * Sig - s * c * d1Sig) / Sig ^ 2) - 1 / s ^ 2 ∧
    (∀ μ : Fin 4, pderiv (kerrTr a μ) 2 x = 0 ∧ pderiv (kerrTr a μ) 3 x = 0) ∧
    (∀ ν : Fin 4, pderiv (kerrTr a 2) ν x = 0 ∧ pderiv (kerrTr a 3) ν x = 0) := by
  rcases hch with ⟨hSig, _hDel, hs⟩
  have hSig_d : DifferentiableAt ℝ (fun z : Point 4 => kerrSigma a (z 0) (z 1)) x := by unfold kerrSigma; fun_prop
  have hdSig_r : HasDerivAt (fun r => kerrSigma a r (x 1)) (2 * x 0) (x 0) := by
    unfold kerrSigma
    convert ((hasDerivAt_id' (x 0)).pow 2).add (hasDerivAt_const (x 0) (a ^ 2 * Real.cos (x 1) ^ 2)) using 1; ring
  have hdSig_t : HasDerivAt (fun θ => kerrSigma a (x 0) θ) (-(2 * a ^ 2 * Real.sin (x 1) * Real.cos (x 1))) (x 1) := by
    unfold kerrSigma
    have hcos2 : HasDerivAt (fun θ => Real.cos θ ^ 2) (2 * Real.cos (x 1) * (-Real.sin (x 1))) (x 1) := by
      convert (Real.hasDerivAt_cos (x 1)).pow 2 using 1; ring
    convert (hasDerivAt_const (x 1) (x 0 ^ 2)).add (hcos2.const_mul (a ^ 2)) using 1; ring
  have hd_sc : HasDerivAt (fun θ => Real.sin θ * Real.cos θ) (Real.cos (x 1) ^ 2 - Real.sin (x 1) ^ 2) (x 1) := by
    convert (Real.hasDerivAt_sin (x 1)).mul (Real.hasDerivAt_cos (x 1)) using 1; ring
  have hd_cot : HasDerivAt (fun θ => Real.cos θ / Real.sin θ) (-(1 / Real.sin (x 1) ^ 2)) (x 1) := by
    convert (Real.hasDerivAt_cos (x 1)).div (Real.hasDerivAt_sin (x 1)) hs using 1
    field_simp [hs]; nlinarith [Real.sin_sq_add_cos_sq (x 1)]
  have hSig_ne : kerrSigma a (x 0) (x 1) ≠ 0 := hSig.ne'
  have hd_tr0 : DifferentiableAt ℝ (kerrTr a 0) x := by
    have hfn : kerrTr a 0 = fun z => 2 * z 0 / kerrSigma a (z 0) (z 1) := by funext z; simp [kerrTr]
    rw [hfn]; fun_prop (disch := assumption)
  have hd_tr1 : DifferentiableAt ℝ (kerrTr a 1) x := by
    have hfn : kerrTr a 1 = fun z => -(2 * a ^ 2 * Real.sin (z 1) * Real.cos (z 1) / kerrSigma a (z 0) (z 1)) +
        Real.cos (z 1) / Real.sin (z 1) := by funext z; simp [kerrTr]
    rw [hfn]; fun_prop (disch := assumption)
  have htr2_eq : kerrTr a 2 = fun _ => (0 : ℝ) := by funext z; simp [kerrTr]
  have htr3_eq : kerrTr a 3 = fun _ => (0 : ℝ) := by funext z; simp [kerrTr]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact pderiv_slice_0 hd_tr0 (by
      have hrew : (fun r => kerrTr a 0 ![r, x 1, x 2, x 3]) = fun r => 2 * r / kerrSigma a r (x 1) := by
        funext r; simp [kerrTr]
      rw [hrew]; convert ((hasDerivAt_id' (x 0)).const_mul 2).div hdSig_r hSig.ne' using 1
      field_simp [hSig.ne'])
  · exact pderiv_slice_1 hd_tr0 (by
      have hrew : (fun θ => kerrTr a 0 ![x 0, θ, x 2, x 3]) = fun θ => 2 * x 0 / kerrSigma a (x 0) θ := by
        funext θ; simp [kerrTr]
      rw [hrew]; convert (hasDerivAt_const (x 1) (2 * x 0)).div hdSig_t hSig.ne' using 1
      field_simp [hSig.ne']; try ring)
  · exact pderiv_slice_0 hd_tr1 (by
      have hrew : (fun r => kerrTr a 1 ![r, x 1, x 2, x 3]) =
          fun r => -(2 * a ^ 2 * Real.sin (x 1) * Real.cos (x 1) / kerrSigma a r (x 1)) +
            Real.cos (x 1) / Real.sin (x 1) := by funext r; simp [kerrTr]
      rw [hrew]
      convert ((hasDerivAt_const (x 0) (2 * a ^ 2 * Real.sin (x 1) * Real.cos (x 1))).div hdSig_r hSig.ne').neg.add
        (hasDerivAt_const (x 0) (Real.cos (x 1) / Real.sin (x 1))) using 1
      field_simp [hSig.ne']; try ring)
  · exact pderiv_slice_1 hd_tr1 (by
      have hrew : (fun θ => kerrTr a 1 ![x 0, θ, x 2, x 3]) =
          fun θ => -((2 * a ^ 2) * (Real.sin θ * Real.cos θ) / kerrSigma a (x 0) θ) +
            Real.cos θ / Real.sin θ := by funext θ; simp [kerrTr]; ring
      rw [hrew]
      convert ((hd_sc.const_mul (2 * a ^ 2)).div hdSig_t hSig.ne').neg.add hd_cot using 1
      field_simp [hSig.ne', hs]; try ring)
  · intro μ
    obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
    · exact ⟨pderiv_slice_2_zero hd_tr0 (fun _ => by simp [kerrTr]),
        pderiv_slice_3_zero hd_tr0 (fun _ => by simp [kerrTr])⟩
    · exact ⟨pderiv_slice_2_zero hd_tr1 (fun _ => by simp [kerrTr]),
        pderiv_slice_3_zero hd_tr1 (fun _ => by simp [kerrTr])⟩
    · rw [htr2_eq]; exact ⟨pderiv_const 0 2 x, pderiv_const 0 3 x⟩
    · rw [htr3_eq]; exact ⟨pderiv_const 0 2 x, pderiv_const 0 3 x⟩
  · intro ν
    rw [htr2_eq, htr3_eq]
    exact ⟨pderiv_const 0 ν x, pderiv_const 0 ν x⟩

private lemma kerr_chr_derivs_pair (M a : ℝ) (x : Point 4) (hch : kerrChart M a x) :
    let r := x 0
    let s := Real.sin (x 1)
    let c := Real.cos (x 1)
    let Sig := kerrSigma a r (x 1)
    let Δ := kerrDelta M a r
    let A := kerrA M a r (x 1)
    let K := kerrK a r (x 1)
    let r2a2 := r ^ 2 + a ^ 2
    let d0Sig := 2 * r
    let d1Sig := -(2 * a ^ 2 * s * c)
    let d0Δ := 2 * (r - M)
    let d0K := -(2 * r)
    let d1A := -(2 * a ^ 2 * Δ * s * c)
    let P221 := A * Sig + 2 * M * r * a ^ 2 * r2a2 * s ^ 2
    let d1P221 := d1A * Sig + A * d1Sig + 4 * M * r * a ^ 2 * r2a2 * s * c
    pderiv (kerrChr M a 0 0 0) 0 x = (Sig - 2 * r ^ 2) / Sig ^ 2 - (Δ - 2 * (r - M) ^ 2) / Δ ^ 2 ∧
    pderiv (kerrChr M a 0 0 1) 1 x = a ^ 2 * ((c ^ 2 - s ^ 2) * Sig - s * c * d1Sig) / (Sig ^ 2 * Δ) ∧
    pderiv (kerrChr M a 0 1 0) 0 x = 2 * r * a ^ 2 * s * c / Sig ^ 2 ∧
    pderiv (kerrChr M a 0 1 1) 1 x = -(r * d1Sig / Sig ^ 2) ∧
    pderiv (kerrChr M a 1 1 0) 0 x = -(((Δ + r * d0Δ) * Sig - r * Δ * d0Sig) / Sig ^ 2) ∧
    pderiv (kerrChr M a 1 1 1) 1 x = -(a ^ 2 * ((c ^ 2 - s ^ 2) * Sig - s * c * d1Sig) / Sig ^ 2) ∧
    pderiv (kerrChr M a 3 3 0) 0 x = -(M * ((d0Δ * K + Δ * d0K) * Sig - 3 * Δ * K * d0Sig) / Sig ^ 4) ∧
    pderiv (kerrChr M a 3 3 1) 1 x = -(2 * M * r * a ^ 2 * ((c ^ 2 - s ^ 2) * Sig - 3 * s * c * d1Sig) / Sig ^ 4) ∧
    pderiv (kerrChr M a 2 3 0) 0 x = M * a * s ^ 2 * ((d0Δ * K + Δ * d0K) * Sig - 3 * Δ * K * d0Sig) / Sig ^ 4 ∧
    pderiv (kerrChr M a 2 3 1) 1 x = 2 * M * r * a * r2a2 * ((c ^ 2 - s ^ 2) * Sig - 3 * s * c * d1Sig) / Sig ^ 4 ∧
    pderiv (kerrChr M a 2 2 0) 0 x = -(s ^ 2 * (((Δ + r * d0Δ) * Sig - r * Δ * d0Sig) / Sig ^ 2 +
      M * a ^ 2 * s ^ 2 * ((d0Δ * K + Δ * d0K) * Sig - 3 * Δ * K * d0Sig) / Sig ^ 4)) ∧
    pderiv (kerrChr M a 2 2 1) 1 x = -((((c ^ 2 - s ^ 2) * P221 + s * c * d1P221) * Sig - 3 * s * c * P221 * d1Sig) / Sig ^ 4) := by
  rcases hch with ⟨hSig, hDel, hs⟩
  have hch' : kerrChart M a x := ⟨hSig, hDel, hs⟩
  have hdSig_r : HasDerivAt (fun r => kerrSigma a r (x 1)) (2 * x 0) (x 0) := by
    unfold kerrSigma
    convert ((hasDerivAt_id' (x 0)).pow 2).add (hasDerivAt_const (x 0) (a ^ 2 * Real.cos (x 1) ^ 2)) using 1; ring
  have hdSig_t : HasDerivAt (fun θ => kerrSigma a (x 0) θ) (-(2 * a ^ 2 * Real.sin (x 1) * Real.cos (x 1))) (x 1) := by
    unfold kerrSigma
    have hcos2 : HasDerivAt (fun θ => Real.cos θ ^ 2) (2 * Real.cos (x 1) * (-Real.sin (x 1))) (x 1) := by
      convert (Real.hasDerivAt_cos (x 1)).pow 2 using 1; ring
    convert (hasDerivAt_const (x 1) (x 0 ^ 2)).add (hcos2.const_mul (a ^ 2)) using 1; ring
  have hdDel_r : HasDerivAt (fun r => kerrDelta M a r) (2 * (x 0 - M)) (x 0) := by
    unfold kerrDelta
    convert (((hasDerivAt_id' (x 0)).pow 2).sub ((hasDerivAt_id' (x 0)).const_mul (2 * M))).add
      (hasDerivAt_const (x 0) (a ^ 2)) using 1; ring
  have hdK_r : HasDerivAt (fun r => kerrK a r (x 1)) (-(2 * x 0)) (x 0) := by
    unfold kerrK
    convert (hasDerivAt_const (x 0) (a ^ 2 * Real.cos (x 1) ^ 2)).sub ((hasDerivAt_id' (x 0)).pow 2) using 1; ring
  have hd_sc : HasDerivAt (fun θ => Real.sin θ * Real.cos θ) (Real.cos (x 1) ^ 2 - Real.sin (x 1) ^ 2) (x 1) := by
    convert (Real.hasDerivAt_sin (x 1)).mul (Real.hasDerivAt_cos (x 1)) using 1; ring
  have hd_s2 : HasDerivAt (fun θ => Real.sin θ ^ 2) (2 * Real.sin (x 1) * Real.cos (x 1)) (x 1) := by
    convert (Real.hasDerivAt_sin (x 1)).pow 2 using 1; ring
  have hdA_t : HasDerivAt (fun θ => kerrA M a (x 0) θ)
      (-(2 * a ^ 2 * kerrDelta M a (x 0) * Real.sin (x 1) * Real.cos (x 1))) (x 1) := by
    unfold kerrA
    convert (hasDerivAt_const (x 1) ((x 0 ^ 2 + a ^ 2) ^ 2)).sub
      (hd_s2.const_mul (a ^ 2 * kerrDelta M a (x 0))) using 1; ring
  have hdSig3_r : HasDerivAt (fun r => kerrSigma a r (x 1) ^ 3)
      (3 * kerrSigma a (x 0) (x 1) ^ 2 * (2 * x 0)) (x 0) := by
    convert hdSig_r.pow 3 using 1
  have hdSig3_t : HasDerivAt (fun θ => kerrSigma a (x 0) θ ^ 3)
      (3 * kerrSigma a (x 0) (x 1) ^ 2 * (-(2 * a ^ 2 * Real.sin (x 1) * Real.cos (x 1)))) (x 1) := by
    convert hdSig_t.pow 3 using 1
  have hdDK_Sig3 : HasDerivAt (fun r => kerrDelta M a r * kerrK a r (x 1) / kerrSigma a r (x 1) ^ 3)
      (((2 * (x 0 - M) * kerrK a (x 0) (x 1) + kerrDelta M a (x 0) * (-(2 * x 0))) * kerrSigma a (x 0) (x 1) -
        3 * kerrDelta M a (x 0) * kerrK a (x 0) (x 1) * (2 * x 0)) / kerrSigma a (x 0) (x 1) ^ 4) (x 0) := by
    convert (hdDel_r.mul hdK_r).div hdSig3_r (pow_ne_zero 3 hSig.ne') using 1
    dsimp only [Pi.mul_apply]; field_simp [hSig.ne']
  have hd_sc_Sig3 : HasDerivAt (fun θ => Real.sin θ * Real.cos θ / kerrSigma a (x 0) θ ^ 3)
      (((Real.cos (x 1) ^ 2 - Real.sin (x 1) ^ 2) * kerrSigma a (x 0) (x 1) -
        3 * Real.sin (x 1) * Real.cos (x 1) * (-(2 * a ^ 2 * Real.sin (x 1) * Real.cos (x 1)))) /
        kerrSigma a (x 0) (x 1) ^ 4) (x 1) := by
    convert hd_sc.div hdSig3_t (pow_ne_zero 3 hSig.ne') using 1
    field_simp [hSig.ne']
  have hd_rDel_Sig : HasDerivAt (fun r => r * kerrDelta M a r / kerrSigma a r (x 1))
      (((kerrDelta M a (x 0) + x 0 * (2 * (x 0 - M))) * kerrSigma a (x 0) (x 1) -
        x 0 * kerrDelta M a (x 0) * (2 * x 0)) / kerrSigma a (x 0) (x 1) ^ 2) (x 0) := by
    convert ((hasDerivAt_id' (x 0)).mul hdDel_r).div hdSig_r hSig.ne' using 1
    dsimp only [Pi.mul_apply]; field_simp [hSig.ne']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact pderiv_slice_0 (diffAt_kerrChr M a x hch' 0 0 0) (by
      have hrew : (fun r => kerrChr M a 0 0 0 ![r, x 1, x 2, x 3]) =
          fun r => r / kerrSigma a r (x 1) - (r - M) / kerrDelta M a r := by funext r; simp [kerrChr]
      rw [hrew]
      have h1 := (hasDerivAt_id' (x 0)).div hdSig_r hSig.ne'
      have h2 := ((hasDerivAt_id' (x 0)).sub_const M).div hdDel_r hDel
      convert h1.sub h2 using 1
      field_simp [hSig.ne', hDel])
  · exact pderiv_slice_1 (diffAt_kerrChr M a x hch' 0 0 1) (by
      have hrew : (fun θ => kerrChr M a 0 0 1 ![x 0, θ, x 2, x 3]) =
          fun θ => (a ^ 2 / kerrDelta M a (x 0)) * (Real.sin θ * Real.cos θ / kerrSigma a (x 0) θ) := by
        funext θ; simp [kerrChr]; ring
      rw [hrew]
      convert (hd_sc.div hdSig_t hSig.ne').const_mul (a ^ 2 / kerrDelta M a (x 0)) using 1
      field_simp [hSig.ne', hDel])
  · exact pderiv_slice_0 (diffAt_kerrChr M a x hch' 0 1 0) (by
      have hrew : (fun r => kerrChr M a 0 1 0 ![r, x 1, x 2, x 3]) =
          fun r => -(a ^ 2 * Real.sin (x 1) * Real.cos (x 1) / kerrSigma a r (x 1)) := by funext r; simp [kerrChr]
      rw [hrew]
      convert ((hasDerivAt_const (x 0) (a ^ 2 * Real.sin (x 1) * Real.cos (x 1))).div hdSig_r hSig.ne').neg using 1
      field_simp [hSig.ne']; ring)
  · exact pderiv_slice_1 (diffAt_kerrChr M a x hch' 0 1 1) (by
      have hrew : (fun θ => kerrChr M a 0 1 1 ![x 0, θ, x 2, x 3]) =
          fun θ => x 0 / kerrSigma a (x 0) θ := by funext θ; simp [kerrChr]
      rw [hrew]
      convert (hasDerivAt_const (x 1) (x 0)).div hdSig_t hSig.ne' using 1
      field_simp [hSig.ne']; ring)
  · exact pderiv_slice_0 (diffAt_kerrChr M a x hch' 1 1 0) (by
      have hrew : (fun r => kerrChr M a 1 1 0 ![r, x 1, x 2, x 3]) =
          fun r => -(r * kerrDelta M a r / kerrSigma a r (x 1)) := by funext r; simp [kerrChr]
      rw [hrew]; exact hd_rDel_Sig.neg)
  · exact pderiv_slice_1 (diffAt_kerrChr M a x hch' 1 1 1) (by
      have hrew : (fun θ => kerrChr M a 1 1 1 ![x 0, θ, x 2, x 3]) =
          fun θ => -(a ^ 2 * (Real.sin θ * Real.cos θ / kerrSigma a (x 0) θ)) := by funext θ; simp [kerrChr]; ring
      rw [hrew]
      convert ((hd_sc.div hdSig_t hSig.ne').const_mul (a ^ 2)).neg using 1
      field_simp [hSig.ne'])
  · exact pderiv_slice_0 (diffAt_kerrChr M a x hch' 3 3 0) (by
      have hrew : (fun r => kerrChr M a 3 3 0 ![r, x 1, x 2, x 3]) =
          fun r => -(M * (kerrDelta M a r * kerrK a r (x 1) / kerrSigma a r (x 1) ^ 3)) := by
        funext r; simp [kerrChr]; ring
      rw [hrew]; convert (hdDK_Sig3.const_mul M).neg using 1; ring)
  · exact pderiv_slice_1 (diffAt_kerrChr M a x hch' 3 3 1) (by
      have hrew : (fun θ => kerrChr M a 3 3 1 ![x 0, θ, x 2, x 3]) =
          fun θ => -((2 * M * x 0 * a ^ 2) * (Real.sin θ * Real.cos θ / kerrSigma a (x 0) θ ^ 3)) := by
        funext θ; simp [kerrChr]; ring
      rw [hrew]; convert (hd_sc_Sig3.const_mul (2 * M * x 0 * a ^ 2)).neg using 1; ring)
  · exact pderiv_slice_0 (diffAt_kerrChr M a x hch' 2 3 0) (by
      have hrew : (fun r => kerrChr M a 2 3 0 ![r, x 1, x 2, x 3]) =
          fun r => (M * a * Real.sin (x 1) ^ 2) * (kerrDelta M a r * kerrK a r (x 1) / kerrSigma a r (x 1) ^ 3) := by
        funext r; simp [kerrChr]; ring
      rw [hrew]; convert hdDK_Sig3.const_mul (M * a * Real.sin (x 1) ^ 2) using 1; ring)
  · exact pderiv_slice_1 (diffAt_kerrChr M a x hch' 2 3 1) (by
      have hrew : (fun θ => kerrChr M a 2 3 1 ![x 0, θ, x 2, x 3]) =
          fun θ => (2 * M * x 0 * a * (x 0 ^ 2 + a ^ 2)) * (Real.sin θ * Real.cos θ / kerrSigma a (x 0) θ ^ 3) := by
        funext θ; simp [kerrChr]; ring
      rw [hrew]; convert hd_sc_Sig3.const_mul (2 * M * x 0 * a * (x 0 ^ 2 + a ^ 2)) using 1; ring)
  · exact pderiv_slice_0 (diffAt_kerrChr M a x hch' 2 2 0) (by
      have hrew : (fun r => kerrChr M a 2 2 0 ![r, x 1, x 2, x 3]) =ᶠ[nhds (x 0)]
          fun r => -(Real.sin (x 1) ^ 2 * (r * kerrDelta M a r / kerrSigma a r (x 1) +
            M * a ^ 2 * Real.sin (x 1) ^ 2 * (kerrDelta M a r * kerrK a r (x 1) / kerrSigma a r (x 1) ^ 3))) := by
        have hopen : IsOpen {r : ℝ | kerrSigma a r (x 1) ≠ 0} := by
          refine isOpen_ne_fun ?_ continuous_const; unfold kerrSigma; fun_prop
        filter_upwards [hopen.mem_nhds hSig.ne'] with r hrS
        simp only [kerrChr, Fin.reduceEq, and_self, and_false, false_and, and_true, true_and,
          or_false, false_or, ite_true, ite_false,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
        field_simp [hrS]
      refine HasDerivAt.congr_of_eventuallyEq ?_ hrew
      convert ((hd_rDel_Sig.add (hdDK_Sig3.const_mul (M * a ^ 2 * Real.sin (x 1) ^ 2))).const_mul (Real.sin (x 1) ^ 2)).neg using 1
      ring)
  · exact pderiv_slice_1 (diffAt_kerrChr M a x hch' 2 2 1) (by
      have hrew : (fun θ => kerrChr M a 2 2 1 ![x 0, θ, x 2, x 3]) =
          fun θ => -((Real.sin θ * Real.cos θ *
            (kerrA M a (x 0) θ * kerrSigma a (x 0) θ +
              2 * M * x 0 * a ^ 2 * (x 0 ^ 2 + a ^ 2) * Real.sin θ ^ 2)) / kerrSigma a (x 0) θ ^ 3) := by
        funext θ; simp [kerrChr]
      rw [hrew]
      have hdP : HasDerivAt (fun θ => kerrA M a (x 0) θ * kerrSigma a (x 0) θ +
            2 * M * x 0 * a ^ 2 * (x 0 ^ 2 + a ^ 2) * Real.sin θ ^ 2)
          (-(2 * a ^ 2 * kerrDelta M a (x 0) * Real.sin (x 1) * Real.cos (x 1)) * kerrSigma a (x 0) (x 1) +
            kerrA M a (x 0) (x 1) * (-(2 * a ^ 2 * Real.sin (x 1) * Real.cos (x 1))) +
            4 * M * x 0 * a ^ 2 * (x 0 ^ 2 + a ^ 2) * Real.sin (x 1) * Real.cos (x 1)) (x 1) := by
        convert (hdA_t.mul hdSig_t).add (hd_s2.const_mul (2 * M * x 0 * a ^ 2 * (x 0 ^ 2 + a ^ 2))) using 1; ring
      convert ((hd_sc.mul hdP).div hdSig3_t (pow_ne_zero 3 hSig.ne')).neg using 1
      dsimp only [Pi.mul_apply]; field_simp [hSig.ne'])

private lemma kerr_sin_pow_reduce (θ : ℝ) :
    let s := Real.sin θ
    let c := Real.cos θ
    s ^ 2 = 1 - c ^ 2 ∧
    s ^ 3 = s * (1 - c ^ 2) ∧
    s ^ 4 = (1 - c ^ 2) ^ 2 ∧
    s ^ 5 = s * (1 - c ^ 2) ^ 2 ∧
    s ^ 6 = (1 - c ^ 2) ^ 3 ∧
    s ^ 7 = s * (1 - c ^ 2) ^ 3 ∧
    s ^ 8 = (1 - c ^ 2) ^ 4 ∧
    s ^ 9 = s * (1 - c ^ 2) ^ 4 ∧
    s ^ 10 = (1 - c ^ 2) ^ 5 ∧
    s ^ 11 = s * (1 - c ^ 2) ^ 5 ∧
    s ^ 12 = (1 - c ^ 2) ^ 6 ∧
    s ^ 13 = s * (1 - c ^ 2) ^ 6 ∧
    s ^ 14 = (1 - c ^ 2) ^ 7 := by
  have hs2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  refine ⟨hs2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [show Real.sin θ ^ 3 = Real.sin θ * Real.sin θ ^ 2 by ring, hs2]
  · rw [show Real.sin θ ^ 4 = (Real.sin θ ^ 2) ^ 2 by ring, hs2]
  · rw [show Real.sin θ ^ 5 = Real.sin θ * (Real.sin θ ^ 2) ^ 2 by ring, hs2]
  · rw [show Real.sin θ ^ 6 = (Real.sin θ ^ 2) ^ 3 by ring, hs2]
  · rw [show Real.sin θ ^ 7 = Real.sin θ * (Real.sin θ ^ 2) ^ 3 by ring, hs2]
  · rw [show Real.sin θ ^ 8 = (Real.sin θ ^ 2) ^ 4 by ring, hs2]
  · rw [show Real.sin θ ^ 9 = Real.sin θ * (Real.sin θ ^ 2) ^ 4 by ring, hs2]
  · rw [show Real.sin θ ^ 10 = (Real.sin θ ^ 2) ^ 5 by ring, hs2]
  · rw [show Real.sin θ ^ 11 = Real.sin θ * (Real.sin θ ^ 2) ^ 5 by ring, hs2]
  · rw [show Real.sin θ ^ 12 = (Real.sin θ ^ 2) ^ 6 by ring, hs2]
  · rw [show Real.sin θ ^ 13 = Real.sin θ * (Real.sin θ ^ 2) ^ 6 by ring, hs2]
  · rw [show Real.sin θ ^ 14 = (Real.sin θ ^ 2) ^ 7 by ring, hs2]

private lemma kerr_ricci_00 (M a : ℝ) (x : Point 4) (hch : kerrChart M a x) :
    ricci (gKerr M a) x 0 0 = 0 := by
  rcases hch with ⟨hSig, hDel, hs⟩
  have hch' : kerrChart M a x := ⟨hSig, hDel, hs⟩
  have htr := kerr_trace_derivs M a x hch'
  have hcd := kerr_chr_derivs_pair M a x hch'
  rcases kerr_sin_pow_reduce (x 1) with ⟨hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14⟩
  rw [ricci_gKerr_formula M a x hch' 0 0, hcd.1, hcd.2.1, htr.1]
  simp only [Fin.sum_univ_four, kerrChr, kerrTr, Fin.reduceEq, and_self, and_false, false_and,
    and_true, true_and, or_false, false_or, true_or, or_true, ite_true, ite_false,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
  field_simp [hSig.ne', hDel, hs]
  simp only [kerrA, kerrSigma, kerrDelta, kerrK]
  try ring_nf
  simp only [hs14, hs13, hs12, hs11, hs10, hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2]
  ring

private lemma kerr_ricci_11 (M a : ℝ) (x : Point 4) (hch : kerrChart M a x) :
    ricci (gKerr M a) x 1 1 = 0 := by
  rcases hch with ⟨hSig, hDel, hs⟩
  have hch' : kerrChart M a x := ⟨hSig, hDel, hs⟩
  have htr := kerr_trace_derivs M a x hch'
  have hcd := kerr_chr_derivs_pair M a x hch'
  rcases kerr_sin_pow_reduce (x 1) with ⟨hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14⟩
  rw [ricci_gKerr_formula M a x hch' 1 1, hcd.2.2.2.2.1, hcd.2.2.2.2.2.1, htr.2.2.2.1]
  simp only [Fin.sum_univ_four, kerrChr, kerrTr, Fin.reduceEq, and_self, and_false, false_and,
    and_true, true_and, or_false, false_or, true_or, or_true, ite_true, ite_false,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
  field_simp [hSig.ne', hDel, hs]
  simp only [kerrA, kerrSigma, kerrDelta, kerrK]
  try ring_nf
  simp only [hs14, hs13, hs12, hs11, hs10, hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2]
  ring

private lemma kerr_ricci_01 (M a : ℝ) (x : Point 4) (hch : kerrChart M a x) :
    ricci (gKerr M a) x 0 1 = 0 := by
  rcases hch with ⟨hSig, hDel, hs⟩
  have hch' : kerrChart M a x := ⟨hSig, hDel, hs⟩
  have htr := kerr_trace_derivs M a x hch'
  have hcd := kerr_chr_derivs_pair M a x hch'
  rcases kerr_sin_pow_reduce (x 1) with ⟨hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14⟩
  rw [ricci_gKerr_formula M a x hch' 0 1, hcd.2.2.1, hcd.2.2.2.1, htr.2.1]
  simp only [Fin.sum_univ_four, kerrChr, kerrTr, Fin.reduceEq, and_self, and_false, false_and,
    and_true, true_and, or_false, false_or, true_or, or_true, ite_true, ite_false,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
  field_simp [hSig.ne', hDel, hs]
  simp only [kerrA, kerrSigma, kerrDelta, kerrK]
  try ring_nf
  simp only [hs14, hs13, hs12, hs11, hs10, hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2]
  ring

private lemma kerr_ricci_10 (M a : ℝ) (x : Point 4) (hch : kerrChart M a x) :
    ricci (gKerr M a) x 1 0 = 0 := by
  rcases hch with ⟨hSig, hDel, hs⟩
  have hch' : kerrChart M a x := ⟨hSig, hDel, hs⟩
  have htr := kerr_trace_derivs M a x hch'
  have hcd := kerr_chr_derivs_pair M a x hch'
  rcases kerr_sin_pow_reduce (x 1) with ⟨hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14⟩
  have hs0 : kerrChr M a 1 0 0 = kerrChr M a 0 1 0 := by funext z; simp [kerrChr]
  have hs1 : kerrChr M a 1 0 1 = kerrChr M a 0 1 1 := by funext z; simp [kerrChr]
  rw [ricci_gKerr_formula M a x hch' 1 0, hs0, hs1, hcd.2.2.1, hcd.2.2.2.1, htr.2.2.1]
  simp only [Fin.sum_univ_four, kerrChr, kerrTr, Fin.reduceEq, and_self, and_false, false_and,
    and_true, true_and, or_false, false_or, true_or, or_true, ite_true, ite_false,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
  field_simp [hSig.ne', hDel, hs]
  simp only [kerrA, kerrSigma, kerrDelta, kerrK]
  try ring_nf
  simp only [hs14, hs13, hs12, hs11, hs10, hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2]
  ring

private lemma kerr_ricci_33 (M a : ℝ) (x : Point 4) (hch : kerrChart M a x) :
    ricci (gKerr M a) x 3 3 = 0 := by
  rcases hch with ⟨hSig, hDel, hs⟩
  have hch' : kerrChart M a x := ⟨hSig, hDel, hs⟩
  have htr := kerr_trace_derivs M a x hch'
  have hcd := kerr_chr_derivs_pair M a x hch'
  rcases kerr_sin_pow_reduce (x 1) with ⟨hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14⟩
  rw [ricci_gKerr_formula M a x hch' 3 3, hcd.2.2.2.2.2.2.1, hcd.2.2.2.2.2.2.2.1, (htr.2.2.2.2.2 3).2]
  simp only [Fin.sum_univ_four, kerrChr, kerrTr, Fin.reduceEq, and_self, and_false, false_and,
    and_true, true_and, or_false, false_or, true_or, or_true, ite_true, ite_false,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
  field_simp [hSig.ne', hDel, hs]
  simp only [kerrA, kerrSigma, kerrDelta, kerrK]
  try ring_nf
  simp only [hs14, hs13, hs12, hs11, hs10, hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2]
  ring

private lemma kerr_ricci_23 (M a : ℝ) (x : Point 4) (hch : kerrChart M a x) :
    ricci (gKerr M a) x 2 3 = 0 := by
  rcases hch with ⟨hSig, hDel, hs⟩
  have hch' : kerrChart M a x := ⟨hSig, hDel, hs⟩
  have htr := kerr_trace_derivs M a x hch'
  have hcd := kerr_chr_derivs_pair M a x hch'
  rcases kerr_sin_pow_reduce (x 1) with ⟨hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14⟩
  rw [ricci_gKerr_formula M a x hch' 2 3, hcd.2.2.2.2.2.2.2.2.1, hcd.2.2.2.2.2.2.2.2.2.1, (htr.2.2.2.2.2 3).1]
  simp only [Fin.sum_univ_four, kerrChr, kerrTr, Fin.reduceEq, and_self, and_false, false_and,
    and_true, true_and, or_false, false_or, true_or, or_true, ite_true, ite_false,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
  field_simp [hSig.ne', hDel, hs]
  simp only [kerrA, kerrSigma, kerrDelta, kerrK]
  try ring_nf
  simp only [hs14, hs13, hs12, hs11, hs10, hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2]
  ring

private lemma kerr_ricci_32 (M a : ℝ) (x : Point 4) (hch : kerrChart M a x) :
    ricci (gKerr M a) x 3 2 = 0 := by
  rcases hch with ⟨hSig, hDel, hs⟩
  have hch' : kerrChart M a x := ⟨hSig, hDel, hs⟩
  have htr := kerr_trace_derivs M a x hch'
  have hcd := kerr_chr_derivs_pair M a x hch'
  rcases kerr_sin_pow_reduce (x 1) with ⟨hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14⟩
  have hs0 : kerrChr M a 3 2 0 = kerrChr M a 2 3 0 := by funext z; simp [kerrChr]
  have hs1 : kerrChr M a 3 2 1 = kerrChr M a 2 3 1 := by funext z; simp [kerrChr]
  rw [ricci_gKerr_formula M a x hch' 3 2, hs0, hs1, hcd.2.2.2.2.2.2.2.2.1, hcd.2.2.2.2.2.2.2.2.2.1, (htr.2.2.2.2.2 2).2]
  simp only [Fin.sum_univ_four, kerrChr, kerrTr, Fin.reduceEq, and_self, and_false, false_and,
    and_true, true_and, or_false, false_or, true_or, or_true, ite_true, ite_false,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
  field_simp [hSig.ne', hDel, hs]
  simp only [kerrA, kerrSigma, kerrDelta, kerrK]
  try ring_nf
  simp only [hs14, hs13, hs12, hs11, hs10, hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2]
  ring

private lemma kerr_ricci_22 (M a : ℝ) (x : Point 4) (hch : kerrChart M a x) :
    ricci (gKerr M a) x 2 2 = 0 := by
  rcases hch with ⟨hSig, hDel, hs⟩
  have hch' : kerrChart M a x := ⟨hSig, hDel, hs⟩
  have htr := kerr_trace_derivs M a x hch'
  have hcd := kerr_chr_derivs_pair M a x hch'
  rcases kerr_sin_pow_reduce (x 1) with ⟨hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14⟩
  rw [ricci_gKerr_formula M a x hch' 2 2, hcd.2.2.2.2.2.2.2.2.2.2.1, hcd.2.2.2.2.2.2.2.2.2.2.2, (htr.2.2.2.2.2 2).1]
  simp only [Fin.sum_univ_four, kerrChr, kerrTr, Fin.reduceEq, and_self, and_false, false_and,
    and_true, true_and, or_false, false_or, true_or, or_true, ite_true, ite_false,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
  field_simp [hSig.ne', hDel, hs]
  simp only [kerrA, kerrSigma, kerrDelta, kerrK]
  try ring_nf
  simp only [hs14, hs13, hs12, hs11, hs10, hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2]
  ring

theorem eqKerrVacuum : EqKerrVacuum := by
  intro M a x hch
  have hric : ∀ μ ν : Fin 4, ricci (gKerr M a) x μ ν = 0 := by
    intro μ ν
    have htr := kerr_trace_derivs M a x hch
    obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
    all_goals obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
    · exact kerr_ricci_00 M a x hch
    · exact kerr_ricci_01 M a x hch
    · rw [ricci_gKerr_formula M a x hch 0 2, (htr.2.2.2.2.1 0).1]
      have h0 : kerrChr M a 0 2 0 = fun _ => 0 := by funext z; simp [kerrChr]
      have h1 : kerrChr M a 0 2 1 = fun _ => 0 := by funext z; simp [kerrChr]
      rw [h0, h1, pderiv_const, pderiv_const]
      simp [Fin.sum_univ_four, kerrChr]
    · rw [ricci_gKerr_formula M a x hch 0 3, (htr.2.2.2.2.1 0).2]
      have h0 : kerrChr M a 0 3 0 = fun _ => 0 := by funext z; simp [kerrChr]
      have h1 : kerrChr M a 0 3 1 = fun _ => 0 := by funext z; simp [kerrChr]
      rw [h0, h1, pderiv_const, pderiv_const]
      simp [Fin.sum_univ_four, kerrChr]
    · exact kerr_ricci_10 M a x hch
    · exact kerr_ricci_11 M a x hch
    · rw [ricci_gKerr_formula M a x hch 1 2, (htr.2.2.2.2.1 1).1]
      have h0 : kerrChr M a 1 2 0 = fun _ => 0 := by funext z; simp [kerrChr]
      have h1 : kerrChr M a 1 2 1 = fun _ => 0 := by funext z; simp [kerrChr]
      rw [h0, h1, pderiv_const, pderiv_const]
      simp [Fin.sum_univ_four, kerrChr]
    · rw [ricci_gKerr_formula M a x hch 1 3, (htr.2.2.2.2.1 1).2]
      have h0 : kerrChr M a 1 3 0 = fun _ => 0 := by funext z; simp [kerrChr]
      have h1 : kerrChr M a 1 3 1 = fun _ => 0 := by funext z; simp [kerrChr]
      rw [h0, h1, pderiv_const, pderiv_const]
      simp [Fin.sum_univ_four, kerrChr]
    · rw [ricci_gKerr_formula M a x hch 2 0, (htr.2.2.2.2.2 0).1]
      have h0 : kerrChr M a 2 0 0 = fun _ => 0 := by funext z; simp [kerrChr]
      have h1 : kerrChr M a 2 0 1 = fun _ => 0 := by funext z; simp [kerrChr]
      rw [h0, h1, pderiv_const, pderiv_const]
      simp [Fin.sum_univ_four, kerrChr]
    · rw [ricci_gKerr_formula M a x hch 2 1, (htr.2.2.2.2.2 1).1]
      have h0 : kerrChr M a 2 1 0 = fun _ => 0 := by funext z; simp [kerrChr]
      have h1 : kerrChr M a 2 1 1 = fun _ => 0 := by funext z; simp [kerrChr]
      rw [h0, h1, pderiv_const, pderiv_const]
      simp [Fin.sum_univ_four, kerrChr]
    · exact kerr_ricci_22 M a x hch
    · exact kerr_ricci_23 M a x hch
    · rw [ricci_gKerr_formula M a x hch 3 0, (htr.2.2.2.2.2 0).2]
      have h0 : kerrChr M a 3 0 0 = fun _ => 0 := by funext z; simp [kerrChr]
      have h1 : kerrChr M a 3 0 1 = fun _ => 0 := by funext z; simp [kerrChr]
      rw [h0, h1, pderiv_const, pderiv_const]
      simp [Fin.sum_univ_four, kerrChr]
    · rw [ricci_gKerr_formula M a x hch 3 1, (htr.2.2.2.2.2 1).2]
      have h0 : kerrChr M a 3 1 0 = fun _ => 0 := by funext z; simp [kerrChr]
      have h1 : kerrChr M a 3 1 1 = fun _ => 0 := by funext z; simp [kerrChr]
      rw [h0, h1, pderiv_const, pderiv_const]
      simp [Fin.sum_univ_four, kerrChr]
    · exact kerr_ricci_32 M a x hch
    · exact kerr_ricci_33 M a x hch
  have hscal : ricciScalar (gKerr M a) x = 0 := by
    unfold ricciScalar; simp [hric]
  refine ⟨hric, hscal, fun μ ν => ?_⟩
  unfold einsteinTensor
  rw [hric μ ν, hscal]; ring

/-! ## 4. Horizons, ergosphere, frame dragging, ZAMO & negative-Killing-energy vectors -/

theorem eqKerrHorizonsAndErgosphere : EqKerrHorizonsAndErgosphere := by
  intro M a hM
  refine ⟨?_, ?_, ?_⟩
  · intro hapos hlt
    have ha2_pos : 0 < a ^ 2 := by simpa [sq_abs] using sq_pos_of_pos hapos
    have ha2_lt : a ^ 2 < M ^ 2 := by
      simpa [sq_abs] using sq_lt_sq' (by linarith [abs_nonneg a]) hlt
    have hdisc : 0 < M ^ 2 - a ^ 2 := by linarith
    set Δs := Real.sqrt (M ^ 2 - a ^ 2)
    have hΔ_pos : 0 < Δs := Real.sqrt_pos.mpr hdisc
    have hΔ2 : Δs ^ 2 = M ^ 2 - a ^ 2 := Real.sq_sqrt hdisc.le
    have hΔ_lt_M : Δs < M := by nlinarith [hΔ2, ha2_pos]
    set rMinus := M - Δs
    set rPlus := M + Δs
    have hfact : ∀ r : ℝ, kerrDelta M a r = (r - rMinus) * (r - rPlus) := by
      intro r; unfold kerrDelta; dsimp only [rMinus, rPlus]
      have : (r - (M - Δs)) * (r - (M + Δs)) = r ^ 2 - 2 * M * r + (M ^ 2 - Δs ^ 2) := by ring
      rw [this, hΔ2]; ring
    have hergo_bounds : ∀ θ : ℝ, rPlus ≤ kerrErgosurface M a θ ∧ kerrErgosurface M a θ ≤ 2 * M := by
      intro θ
      have hc2_le : Real.cos θ ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, sq_nonneg (Real.sin θ)]
      have h1 : M ^ 2 - a ^ 2 ≤ M ^ 2 - a ^ 2 * Real.cos θ ^ 2 := by nlinarith
      have h2 : M ^ 2 - a ^ 2 * Real.cos θ ^ 2 ≤ M ^ 2 := by nlinarith [sq_nonneg (Real.cos θ)]
      have hsq1 : Δs ≤ Real.sqrt (M ^ 2 - a ^ 2 * Real.cos θ ^ 2) := Real.sqrt_le_sqrt h1
      have hsq2 : Real.sqrt (M ^ 2 - a ^ 2 * Real.cos θ ^ 2) ≤ M :=
        (Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_sq hM.le)
      unfold kerrErgosurface; dsimp only [rPlus]; exact ⟨by linarith, by linarith⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_, hergo_bounds, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hfact, sub_self, zero_mul]
    · rw [hfact, sub_self, mul_zero]
    · intro r; rw [hfact, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    · intro r; rw [hfact, mul_neg_iff]
      constructor
      · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
        · exact ⟨by linarith, by linarith⟩
        · linarith
      · rintro ⟨h1, h2⟩; left; exact ⟨by linarith, by linarith⟩
    · intro θ hs
      have hs2_pos : 0 < Real.sin θ ^ 2 := sq_pos_of_ne_zero hs
      have hc2_lt : Real.cos θ ^ 2 < 1 := by linarith [Real.sin_sq_add_cos_sq θ]
      have hlt_in : M ^ 2 - a ^ 2 < M ^ 2 - a ^ 2 * Real.cos θ ^ 2 := by nlinarith
      have hsq : Δs < Real.sqrt (M ^ 2 - a ^ 2 * Real.cos θ ^ 2) := Real.sqrt_lt_sqrt hdisc.le hlt_in
      unfold kerrErgosurface; dsimp only [rPlus]; linarith
    · intro θ hs
      have hc2 : Real.cos θ ^ 2 = 1 := by nlinarith [Real.sin_sq_add_cos_sq θ, hs]
      unfold kerrErgosurface; dsimp only [rPlus, Δs]; rw [hc2, mul_one]
    · unfold kerrErgosurface; simp [Real.cos_pi_div_two, Real.sqrt_sq hM.le]; ring
    · intro x hgt hlt_e
      have hr_pos : 0 < x 0 := by linarith
      have hSig_pos : 0 < kerrSigma a (x 0) (x 1) := by unfold kerrSigma; positivity
      have hc2_le : Real.cos (x 1) ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq (x 1), sq_nonneg (Real.sin (x 1))]
      have hdisc_e : 0 < M ^ 2 - a ^ 2 * Real.cos (x 1) ^ 2 := by nlinarith
      set Δe := Real.sqrt (M ^ 2 - a ^ 2 * Real.cos (x 1) ^ 2)
      have hΔe2 : Δe ^ 2 = M ^ 2 - a ^ 2 * Real.cos (x 1) ^ 2 := Real.sq_sqrt hdisc_e.le
      have hΔe_ge : Δs ≤ Δe := Real.sqrt_le_sqrt (by nlinarith)
      have hpoly : kerrSigma a (x 0) (x 1) - 2 * M * x 0 < 0 := by
        unfold kerrSigma
        have heq : x 0 ^ 2 + a ^ 2 * Real.cos (x 1) ^ 2 - 2 * M * x 0 =
            (x 0 - (M - Δe)) * (x 0 - (M + Δe)) := by
          have : (x 0 - (M - Δe)) * (x 0 - (M + Δe)) = x 0 ^ 2 - 2 * M * x 0 + (M ^ 2 - Δe ^ 2) := by ring
          rw [this, hΔe2]; ring
        rw [heq]
        have h1 : 0 < x 0 - (M - Δe) := by dsimp only [rPlus] at hgt; linarith
        have h2 : x 0 - (M + Δe) < 0 := by unfold kerrErgosurface at hlt_e; linarith
        nlinarith
      simp only [gKerr, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      have hrew : 1 - 2 * M * x 0 / kerrSigma a (x 0) (x 1) =
          (kerrSigma a (x 0) (x 1) - 2 * M * x 0) / kerrSigma a (x 0) (x 1) := by
        field_simp [hSig_pos.ne']
      rw [hrew]
      exact div_neg_of_neg_of_pos hpoly hSig_pos
    · intro x hgt_e
      have hc2_le : Real.cos (x 1) ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq (x 1), sq_nonneg (Real.sin (x 1))]
      have hdisc_e : 0 < M ^ 2 - a ^ 2 * Real.cos (x 1) ^ 2 := by nlinarith
      set Δe := Real.sqrt (M ^ 2 - a ^ 2 * Real.cos (x 1) ^ 2)
      have hΔe2 : Δe ^ 2 = M ^ 2 - a ^ 2 * Real.cos (x 1) ^ 2 := Real.sq_sqrt hdisc_e.le
      have hΔe_pos : 0 < Δe := Real.sqrt_pos.mpr hdisc_e
      have hr_pos : 0 < x 0 := by unfold kerrErgosurface at hgt_e; linarith
      have hSig_pos : 0 < kerrSigma a (x 0) (x 1) := by unfold kerrSigma; positivity
      have hpoly : 0 < kerrSigma a (x 0) (x 1) - 2 * M * x 0 := by
        unfold kerrSigma
        have heq : x 0 ^ 2 + a ^ 2 * Real.cos (x 1) ^ 2 - 2 * M * x 0 =
            (x 0 - (M - Δe)) * (x 0 - (M + Δe)) := by
          have : (x 0 - (M - Δe)) * (x 0 - (M + Δe)) = x 0 ^ 2 - 2 * M * x 0 + (M ^ 2 - Δe ^ 2) := by ring
          rw [this, hΔe2]; ring
        rw [heq]
        unfold kerrErgosurface at hgt_e
        exact mul_pos (by linarith) (by linarith)
      simp only [gKerr, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      have hrew : 1 - 2 * M * x 0 / kerrSigma a (x 0) (x 1) =
          (kerrSigma a (x 0) (x 1) - 2 * M * x 0) / kerrSigma a (x 0) (x 1) := by
        field_simp [hSig_pos.ne']
      rw [hrew]
      exact div_pos hpoly hSig_pos
  · intro heq
    have ha2 : a ^ 2 = M ^ 2 := by rw [← sq_abs a, heq]
    refine ⟨?_, ?_, ?_⟩
    · intro r; unfold kerrDelta; rw [ha2]; ring
    · intro r; unfold kerrDelta; rw [ha2]
      have : r ^ 2 - 2 * M * r + M ^ 2 = (r - M) ^ 2 := by ring
      rw [this, sq_eq_zero_iff, sub_eq_zero]
    · have hd : HasDerivAt (kerrDelta M a) (2 * M - 2 * M) M := by
        unfold kerrDelta
        convert (((hasDerivAt_id' M).pow 2).sub ((hasDerivAt_id' M).const_mul (2 * M))).add
          (hasDerivAt_const M (a ^ 2)) using 1; ring
      rw [hd.deriv]; ring
  · intro hgt r
    have ha2_gt : M ^ 2 < a ^ 2 := by simpa [sq_abs] using sq_lt_sq' (by linarith) hgt
    unfold kerrDelta
    nlinarith [sq_nonneg (r - M)]

theorem eqKerrFrameDraggingAndPenrose : EqKerrFrameDraggingAndPenrose := by
  intro M a hM ha hlt
  have hdisc : 0 < M ^ 2 - a ^ 2 := by nlinarith
  set Δs := Real.sqrt (M ^ 2 - a ^ 2)
  have hΔ_pos : 0 < Δs := Real.sqrt_pos.mpr hdisc
  have hΔ2 : Δs ^ 2 = M ^ 2 - a ^ 2 := Real.sq_sqrt hdisc.le
  have hΔ_lt_M : Δs < M := by nlinarith [hΔ2, sq_pos_of_pos ha]
  set rPlus := M + Δs
  have hrP_pos : 0 < rPlus := by linarith
  have hrP_del : rPlus ^ 2 + a ^ 2 = 2 * M * rPlus := by
    dsimp only [rPlus]; nlinarith [hΔ2]
  have hΩH_eq : kerrOmegaH M a = a / (rPlus ^ 2 + a ^ 2) := by
    unfold kerrOmegaH; rw [hrP_del]
  have hΩH_pos : 0 < kerrOmegaH M a := by
    rw [hΩH_eq]; exact div_pos ha (by positivity)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨hΩH_eq, hΩH_pos, ?_⟩
    intro θ
    have hSigH : 0 < kerrSigma a rPlus θ := by unfold kerrSigma; positivity
    have hDelH : kerrDelta M a rPlus = 0 := by unfold kerrDelta; linarith [hrP_del]
    have hAH : kerrA M a rPlus θ = (2 * M * rPlus) ^ 2 := by
      unfold kerrA; rw [hDelH, hrP_del]; ring
    rw [hAH, hΩH_eq, hrP_del]
    have hden : 2 * M * rPlus ≠ 0 := by positivity
    field_simp [hSigH.ne', hden]
    unfold kerrSigma
    have hcs : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
    rw [hcs]
    nlinarith [hrP_del]
  · intro x hgt hs
    have hr_pos : 0 < x 0 := by linarith
    have hSig_pos : 0 < kerrSigma a (x 0) (x 1) := by unfold kerrSigma; positivity
    have hDel_pos : 0 < kerrDelta M a (x 0) := by
      unfold kerrDelta
      have : x 0 ^ 2 - 2 * M * x 0 + a ^ 2 = (x 0 - (M - Δs)) * (x 0 - (M + Δs)) := by
        have h1 : (x 0 - (M - Δs)) * (x 0 - (M + Δs)) = x 0 ^ 2 - 2 * M * x 0 + (M ^ 2 - Δs ^ 2) := by ring
        rw [h1, hΔ2]; ring
      rw [this]
      exact mul_pos (by linarith) (by linarith)
    have hA_pos : 0 < kerrA M a (x 0) (x 1) := by
      rw [kerr_A_alt]; positivity
    have hω_pos : 0 < kerrOmega M a (x 0) (x 1) := by unfold kerrOmega; positivity
    have hdet23 := kerr_det23 M a (x 0) (x 1) hSig_pos.ne'
    refine ⟨hA_pos, hω_pos, ?_, ?_, ?_, ?_⟩
    · unfold kerrOmega
      simp only [gKerr, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      field_simp [hSig_pos.ne', hA_pos.ne', hs]
    · unfold kerrInner kerrOmega
      simp only [gKerr, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons, Matrix.empty_val', zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one]
      field_simp [hSig_pos.ne', hA_pos.ne']
      ring
    · unfold kerrLineElem kerrInner kerrOmega
      simp only [gKerr, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
        Matrix.tail_cons, Matrix.empty_val', zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one]
      have hcs : Real.cos (x 1) ^ 2 = 1 - Real.sin (x 1) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (x 1)]
      field_simp [hSig_pos.ne', hA_pos.ne']
      unfold kerrA kerrSigma kerrDelta
      rw [hcs]; ring
    · have hnorm : kerrLineElem M a x ![0, 0, kerrOmega M a (x 0) (x 1), 1] =
          kerrSigma a (x 0) (x 1) * kerrDelta M a (x 0) / kerrA M a (x 0) (x 1) := by
        unfold kerrLineElem kerrInner kerrOmega
        simp only [gKerr, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
          Matrix.tail_cons, Matrix.empty_val', zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one]
        have hcs : Real.cos (x 1) ^ 2 = 1 - Real.sin (x 1) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (x 1)]
        field_simp [hSig_pos.ne', hA_pos.ne']
        unfold kerrA kerrSigma kerrDelta
        rw [hcs]; ring
      rw [hnorm]; positivity
  · intro x hgt hlt_e hs
    have hr_pos : 0 < x 0 := by linarith
    have hSig_pos : 0 < kerrSigma a (x 0) (x 1) := by unfold kerrSigma; positivity
    have hDel_pos : 0 < kerrDelta M a (x 0) := by
      unfold kerrDelta
      have : x 0 ^ 2 - 2 * M * x 0 + a ^ 2 = (x 0 - (M - Δs)) * (x 0 - (M + Δs)) := by
        have h1 : (x 0 - (M - Δs)) * (x 0 - (M + Δs)) = x 0 ^ 2 - 2 * M * x 0 + (M ^ 2 - Δs ^ 2) := by ring
        rw [h1, hΔ2]; ring
      rw [this]; exact mul_pos (by linarith) (by linarith)
    have hA_pos : 0 < kerrA M a (x 0) (x 1) := by rw [kerr_A_alt]; positivity
    have hg33_neg : gKerr M a x 3 3 < 0 := by
      have hhe := (eqKerrHorizonsAndErgosphere M a hM).1 (by rwa [abs_of_pos ha]) (by rwa [abs_of_pos ha])
      exact hhe.2.2.2.2.2.2.2.2.2.2.2.2.1 x hgt hlt_e
    have hg22_neg : gKerr M a x 2 2 < 0 := by
      simp only [gKerr, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have hpos : 0 < kerrA M a (x 0) (x 1) * Real.sin (x 1) ^ 2 / kerrSigma a (x 0) (x 1) := by
        exact div_pos (mul_pos hA_pos (sq_pos_of_ne_zero hs)) hSig_pos
      linarith
    have hg23_pos : 0 < gKerr M a x 2 3 := by
      simp only [gKerr, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_two, Matrix.cons_val_three,
        Matrix.head_cons, Matrix.tail_cons]
      exact div_pos (mul_pos (mul_pos (mul_pos (mul_pos two_pos hM) hr_pos) ha) (sq_pos_of_ne_zero hs)) hSig_pos
    have hle_expand : ∀ Ω : ℝ, kerrLineElem M a x ![0, 0, Ω, 1] =
        gKerr M a x 2 2 * Ω ^ 2 + 2 * gKerr M a x 2 3 * Ω + gKerr M a x 3 3 := by
      intro Ω
      unfold kerrLineElem kerrInner
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, zero_mul, mul_zero, add_zero, zero_add,
        one_mul, mul_one]
      have hsym : gKerr M a x 3 2 = gKerr M a x 2 3 := by simp [gKerr]
      rw [hsym]; ring
    constructor
    · intro Ω hnn
      rw [hle_expand] at hnn
      by_contra hle
      push Not at hle
      have h1 : gKerr M a x 2 2 * Ω ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hg22_neg.le (sq_nonneg Ω)
      have h2 : 2 * gKerr M a x 2 3 * Ω ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hle
      linarith
    · -- A timelike vector of negative Killing energy: choose Ω between Ω_min and -g_{33}/g_{23}!
      -- Specifically, Ω_0 = -g_{33}/g_{23} > 0 has E(Ω_0) = 0 and norm g_{22} Ω_0² + 2 g_{23} Ω_0 + g_{33} = -g_{33} (g_{23}² - g_{22} g_{33}) / g_{23}² > 0!
      -- Wait: check norm at Ω_0 = -g_{33}/g_{23}:
      -- g_{22} (-g_{33}/g_{23})² + 2 g_{23} (-g_{33}/g_{23}) + g_{33} = (g_{22} g_{33}² - g_{33} g_{23}²) / g_{23}² = (-g_{33}) * (g_{23}² - g_{22} g_{33}) / g_{23}² = (-g_{33}) * Δ * sin²θ / g_{23}² > 0!!
      -- SO AT Ω_0 = -g_{33}/g_{23}, THE VECTOR IS STRICTLY TIMELIKE AND E = 0!
      -- Nudging Ω slightly below Ω_0 (say Ω = Ω_0 - ε with tiny explicit ε > 0) keeps BOTH norm > 0 AND Ω > 0 AND makes E = -g_{23} ε < 0!!
      set g22 := gKerr M a x 2 2
      set g23 := gKerr M a x 2 3
      set g33 := gKerr M a x 3 3
      have hdet : g23 ^ 2 - g22 * g33 = kerrDelta M a (x 0) * Real.sin (x 1) ^ 2 := by
        have h := kerr_det23 M a (x 0) (x 1) hSig_pos.ne'
        have h22 : g22 = -(kerrA M a (x 0) (x 1) * Real.sin (x 1) ^ 2 / kerrSigma a (x 0) (x 1)) := by
          simp [g22, gKerr]
        have h33 : g33 = 1 - 2 * M * x 0 / kerrSigma a (x 0) (x 1) := by simp [g33, gKerr]
        have h23 : g23 = 2 * M * x 0 * a * Real.sin (x 1) ^ 2 / kerrSigma a (x 0) (x 1) := by simp [g23, gKerr]
        rw [h22, h33, h23]; linarith
      have hdet_pos : 0 < g23 ^ 2 - g22 * g33 := by rw [hdet]; exact mul_pos hDel_pos (sq_pos_of_ne_zero hs)
      set Ω₀ := -g33 / g23
      have hΩ₀_pos : 0 < Ω₀ := div_pos (by linarith) hg23_pos
      have hnorm0 : g22 * Ω₀ ^ 2 + 2 * g23 * Ω₀ + g33 = (-g33) * (g23 ^ 2 - g22 * g33) / g23 ^ 2 := by
        dsimp only [Ω₀]; field_simp [hg23_pos.ne']; ring
      have hnorm0_pos : 0 < g22 * Ω₀ ^ 2 + 2 * g23 * Ω₀ + g33 := by
        rw [hnorm0]; exact div_pos (mul_pos (by linarith) hdet_pos) (sq_pos_of_pos hg23_pos)
      -- Choose explicit ε = min (Ω₀ / 2) ((g22 * Ω₀² + 2 g23 Ω₀ + g33) / (4 * (g23 + (-g22) * Ω₀) + 1)) > 0
      -- Even simpler: let q(t) = g22*(Ω₀ - t)^2 + 2*g23*(Ω₀ - t) + g33 = N₀ - 2*(g23 + g22*Ω₀)*t + g22*t^2.
      -- Notice g23 + g22*Ω₀ = (g23² - g22*g33)/g23 > 0!
      -- So for 0 < t < Ω₀: q(t) > N₀ - (2*(g23 + g22*Ω₀) + (-g22)*Ω₀)*t!
      set N₀ := g22 * Ω₀ ^ 2 + 2 * g23 * Ω₀ + g33
      set B := 2 * (g23 + (-g22) * Ω₀) + (-g22) * Ω₀ + 1
      have hB_pos : 0 < B := by
        have h1 : 0 < (-g22) * Ω₀ := mul_pos (by linarith) hΩ₀_pos
        linarith
      set ε := min (Ω₀ / 2) (N₀ / (2 * B))
      have hε_pos : 0 < ε := lt_min (half_pos hΩ₀_pos) (div_pos hnorm0_pos (by linarith))
      have hε_le1 : ε ≤ Ω₀ / 2 := min_le_left _ _
      have hε_le2 : ε ≤ N₀ / (2 * B) := min_le_right _ _
      set Ω := Ω₀ - ε
      have hΩ_pos : 0 < Ω := by linarith
      have hΩ_lt : Ω < Ω₀ := by linarith
      refine ⟨Ω, hΩ_pos, ?_, ?_, ?_, ?_⟩
      · rw [hle_expand]
        have hexp : g22 * (Ω₀ - ε) ^ 2 + 2 * g23 * (Ω₀ - ε) + g33 =
            N₀ - 2 * (g23 + g22 * Ω₀) * ε + g22 * ε ^ 2 := by dsimp only [N₀]; ring
        rw [show Ω = Ω₀ - ε from rfl, hexp]
        have hBε : B * ε ≤ N₀ / 2 := (le_div_iff₀ (by linarith)).mp hε_le2 |> fun h => by linarith
        have hbound1 : 2 * (g23 + g22 * Ω₀) * ε ≤ 2 * (g23 + (-g22) * Ω₀) * ε := by
          have : g22 * Ω₀ ≤ (-g22) * Ω₀ := by nlinarith
          nlinarith
        have hbound2 : (-g22) * ε ^ 2 ≤ (-g22) * Ω₀ * ε := by
          have h1 : ε ≤ Ω₀ := by linarith
          nlinarith [sq_nonneg ε]
        have : 2 * (g23 + g22 * Ω₀) * ε + (-g22) * ε ^ 2 ≤ B * ε := by
          dsimp only [B]; nlinarith
        linarith
      · -- Future-directed: g(u, u_ZAMO) = g(u_ZAMO, u_ZAMO) = Σ Δ / A > 0!
        have hinner : kerrInner M a x ![0, 0, Ω, 1] ![0, 0, kerrOmega M a (x 0) (x 1), 1] =
            kerrSigma a (x 0) (x 1) * kerrDelta M a (x 0) / kerrA M a (x 0) (x 1) := by
          unfold kerrInner kerrOmega
          simp only [gKerr, Fin.sum_univ_four, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
            Matrix.tail_cons, Matrix.empty_val', zero_mul, mul_zero, add_zero, zero_add, one_mul, mul_one]
          have hcs : Real.cos (x 1) ^ 2 = 1 - Real.sin (x 1) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (x 1)]
          field_simp [hSig_pos.ne', hA_pos.ne']
          unfold kerrA kerrSigma kerrDelta
          rw [hcs]; ring
        rw [hinner]; positivity
      · -- Strictly negative Killing energy E = g(∂_t, u) = g33 + Ω * g23 = -ε * g23 < 0!
        have hE : kerrInner M a x ![0, 0, 0, 1] ![0, 0, Ω, 1] = g33 + Ω * g23 := by
          unfold kerrInner
          simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, zero_mul, mul_zero, add_zero, zero_add,
            one_mul, mul_one]
          have hsym : gKerr M a x 3 2 = gKerr M a x 2 3 := by simp [gKerr]
          dsimp only [g33, g23]; rw [hsym]; ring
        rw [hE]
        have hval : g33 + Ω * g23 = -(ε * g23) := by
          dsimp only [Ω, Ω₀]; field_simp [hg23_pos.ne']; ring
        rw [hval]
        linarith [mul_pos hε_pos hg23_pos]
      · -- Strictly negative (retrograde) angular momentum L = -g(∂_φ, u) = -(g22 * Ω + g23) < 0!
        have hL : -(kerrInner M a x ![0, 0, 1, 0] ![0, 0, Ω, 1]) = -(g22 * Ω + g23) := by
          unfold kerrInner
          simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, zero_mul, mul_zero, add_zero, zero_add,
            one_mul, mul_one]
          dsimp only [g22, g23]
        rw [hL]
        -- Since g22 < 0 and Ω < Ω₀ = -g33/g23: g22 * Ω + g23 > g22 * (-g33/g23) + g23 = (g23² - g22*g33)/g23 > 0!
        have hpos_sum : 0 < g22 * Ω + g23 := by
          have h1 : g22 * Ω₀ + g23 = (g23 ^ 2 - g22 * g33) / g23 := by
            dsimp only [Ω₀]; field_simp [hg23_pos.ne']; ring
          have h2 : 0 < g22 * Ω₀ + g23 := by rw [h1]; exact div_pos hdet_pos hg23_pos
          nlinarith
        linarith
  · refine ⟨fun E₀ E₁ E₂ heq h1 => by linarith, ?_, ?_, ?_⟩
    · intro δM δJ harea hneg
      have hle : δJ ≤ δM / kerrOmegaH M a := by
        rw [le_div_iff₀ hΩH_pos]; linarith
      have hdiv_neg : δM / kerrOmegaH M a < 0 := div_neg_of_neg_of_pos hneg hΩH_pos
      exact ⟨hle, lt_of_le_of_lt hle hdiv_neg⟩
    · unfold kerrIrreducibleMassSq; nlinarith [mul_pos hM hΔ_pos]
    · unfold kerrIrreducibleMassSq; nlinarith [mul_pos hM (show 0 < M - Δs by linarith)]

end Einstein1963.Kerr
