import EinsteinFormal.KerrNewman1965.Statements72
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Proofs for Kerr–Newman (1965) charged rotating black holes, leg 72

Proves all three statements of `EinsteinFormal.KerrNewman1965.Statements72`:
* `eqKerrNewmanMetricAndLimits`
* `eqKerrNewmanMaxwell` (exterior derivative, Bianchi identity, Voss–Weyl and full covariant Maxwell `∇_μ F^{μν} = 0`)
* `eqKerrNewmanEinsteinMaxwell` (all 16 coupled rotating Boyer–Lindquist Einstein–Maxwell equations `G_{μν} = R_{μν} = −8 π T^{EM}_{μν}`!)
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 800000

namespace Einstein1965.KerrNewman

open Matrix Finset Filter Topology
open EinsteinFormal.Core
open Einstein1963.Kerr (kerrSigma kerrDelta kerrA gKerr)
open Einstein1916.ReissnerNordstrom (rnFactor gRN emFieldRN emFieldUp emStressTensor)

/-! ## 1. Shared coordinate partial-derivative & openness helpers -/

private lemma pderiv_add_at72 {f g : Point 4 → ℝ} {c : Fin 4} {x : Point 4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv (fun z => f z + g z) c x = pderiv f c x + pderiv g c x := by
  have h := (hf.hasFDerivAt.add hg.hasFDerivAt).fderiv
  simp only [pderiv]
  change fderiv ℝ (f + g) x (Pi.single c 1) = _
  rw [h]
  simp only [_root_.add_apply]

private lemma pderiv_sum_fin4_72 {F : Fin 4 → Point 4 → ℝ} {c : Fin 4} {x : Point 4}
    (hF : ∀ i : Fin 4, DifferentiableAt ℝ (F i) x) :
    pderiv (fun z => ∑ i : Fin 4, F i z) c x = ∑ i : Fin 4, pderiv (F i) c x := by
  have h1 : (fun z => ∑ i : Fin 4, F i z) = fun z => ((F 0 z + F 1 z) + F 2 z) + F 3 z := by
    funext z; simp [Fin.sum_univ_four]
  have h01 : DifferentiableAt ℝ (fun z => F 0 z + F 1 z) x := (hF 0).add (hF 1)
  have h012 : DifferentiableAt ℝ (fun z => (F 0 z + F 1 z) + F 2 z) x := h01.add (hF 2)
  rw [h1, pderiv_add_at72 h012 (hF 3), pderiv_add_at72 h01 (hF 2), pderiv_add_at72 (hF 0) (hF 1)]
  simp [Fin.sum_univ_four]

private lemma pderiv_mul_at72 {f g : Point 4 → ℝ} {c : Fin 4} {x : Point 4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv (fun z => f z * g z) c x = pderiv f c x * g x + f x * pderiv g c x := by
  have h := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  simp only [pderiv]
  change fderiv ℝ (f * g) x (Pi.single c 1) = _
  rw [h]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

private lemma pderiv_slice_0_72 {f : Point 4 → ℝ} {x : Point 4} {d : ℝ}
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

private lemma pderiv_slice_1_72 {f : Point 4 → ℝ} {x : Point 4} {d : ℝ}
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

private lemma pderiv_slice_2_zero_72 {f : Point 4 → ℝ} {x : Point 4}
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

private lemma pderiv_slice_3_zero_72 {f : Point 4 → ℝ} {x : Point 4}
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

private lemma isOpen_knChart (M a Q : ℝ) : IsOpen {x : Point 4 | knChart M a Q x} := by
  have h1 : IsOpen {x : Point 4 | 0 < kerrSigma a (x 0) (x 1)} := by
    refine isOpen_lt continuous_const ?_
    unfold kerrSigma; fun_prop
  have h2 : IsOpen {x : Point 4 | knDelta M a Q (x 0) ≠ 0} := by
    refine isOpen_ne_fun ?_ continuous_const
    unfold knDelta; fun_prop
  have h3 : IsOpen {x : Point 4 | Real.sin (x 1) ≠ 0} :=
    isOpen_ne_fun (Real.continuous_sin.comp (continuous_apply 1)) continuous_const
  exact h1.inter (h2.inter h3)

private lemma kn_sin_pow_reduce (θ : ℝ) :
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

/-! ## 2. Metric determinant, inverse, limits & horizon classification -/

private noncomputable def knK (a r θ : ℝ) : ℝ :=
  a ^ 2 * Real.cos θ ^ 2 - r ^ 2

private noncomputable def knP (M a Q r θ : ℝ) : ℝ :=
  M * (a ^ 2 * Real.cos θ ^ 2 - r ^ 2) + r * Q ^ 2

private lemma kn_A_alt (M a Q r θ : ℝ) :
    knA M a Q r θ = kerrSigma a r θ * (r ^ 2 + a ^ 2) + knRho M Q r * a ^ 2 * Real.sin θ ^ 2 := by
  unfold knA kerrSigma knDelta knRho
  have hcs : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  rw [hcs]; ring

private lemma kn_det23 (M a Q r θ : ℝ) (hSig : kerrSigma a r θ ≠ 0) :
    (-(knA M a Q r θ * Real.sin θ ^ 2 / kerrSigma a r θ)) * (1 - knRho M Q r / kerrSigma a r θ) -
      (knRho M Q r * a * Real.sin θ ^ 2 / kerrSigma a r θ) ^ 2 =
      -(knDelta M a Q r * Real.sin θ ^ 2) := by
  have hcs : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  field_simp [hSig]
  unfold knA kerrSigma knDelta knRho
  rw [hcs]; ring

private lemma det_gKN (M a Q : ℝ) (x : Point 4) (hch : knChart M a Q x) :
    (gKN M a Q x).det = -(kerrSigma a (x 0) (x 1) ^ 2 * Real.sin (x 1) ^ 2) := by
  rcases hch with ⟨hSig, hDel, _hs⟩
  have h30 : Fin.succAbove (0 : Fin 4) 0 = 1 := by decide
  have h31 : Fin.succAbove (0 : Fin 4) 1 = 2 := by decide
  have h32 : Fin.succAbove (0 : Fin 4) 2 = 3 := by decide
  rw [Matrix.det_succ_row_zero]
  simp only [gKN, Fin.sum_univ_four, Matrix.submatrix_apply, Matrix.det_fin_three,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_succ, Matrix.head_cons,
    Matrix.tail_cons, Matrix.empty_val', h30, h31, h32, zero_mul, mul_zero, add_zero, zero_add,
    sub_zero, pow_zero, one_mul, Fin.val_zero]
  have h23 := kn_det23 M a Q (x 0) (x 1) hSig.ne'
  set Sig := kerrSigma a (x 0) (x 1)
  set Δ := knDelta M a Q (x 0)
  set A := knA M a Q (x 0) (x 1)
  set ρ := knRho M Q (x 0)
  set s := Real.sin (x 1)
  have hfac : -(Sig / Δ) * (-Sig * -(A * s ^ 2 / Sig) * (1 - ρ / Sig) -
      -Sig * (ρ * a * s ^ 2 / Sig) * (ρ * a * s ^ 2 / Sig)) =
      (Sig ^ 2 / Δ) * (-(A * s ^ 2 / Sig) * (1 - ρ / Sig) - (ρ * a * s ^ 2 / Sig) ^ 2) := by ring
  rw [hfac, h23]
  field_simp [hDel]

private lemma invMetric_gKN (M a Q : ℝ) (x : Point 4) (hch : knChart M a Q x) :
    invMetric (gKN M a Q) x = gKNInv M a Q x := by
  rcases hch with ⟨hSig, hDel, hs⟩
  unfold invMetric
  apply Matrix.inv_eq_right_inv
  have hcs : Real.cos (x 1) ^ 2 = 1 - Real.sin (x 1) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (x 1)]
  ext i j
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> decide
  all_goals
    simp only [gKN, gKNInv, Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons,
      Matrix.empty_val', Fin.sum_univ_four, Fin.reduceEq, ite_true, ite_false,
      zero_mul, mul_zero, add_zero, zero_add]
  all_goals
    field_simp [hSig.ne', hDel, hs]
    try (simp only [knA, kerrSigma, knDelta, knRho]; rw [hcs]; ring)

theorem eqKerrNewmanMetricAndLimits : EqKerrNewmanMetricAndLimits := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro M a Q x
    refine ⟨?_, ?_⟩
    · intro μ ν
      fin_cases μ <;> fin_cases ν <;> simp [gKN]
    · intro hch
      have hdet := det_gKN M a Q x hch
      have hne : (gKN M a Q x).det ≠ 0 := by
        rw [hdet]
        exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hch.1.ne') (pow_ne_zero 2 hch.2.2))
      exact ⟨hdet, hne, invMetric_gKN M a Q x hch⟩
  · intro M a x
    constructor
    · have hD : knDelta M a 0 (x 0) = kerrDelta M a (x 0) := by unfold knDelta kerrDelta; ring
      have hR : knRho M 0 (x 0) = 2 * M * x 0 := by unfold knRho; ring
      have hA : knA M a 0 (x 0) (x 1) = kerrA M a (x 0) (x 1) := by unfold knA kerrA; rw [hD]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [gKN, gKerr, hD, hR, hA]
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [emFieldKN]
  · intro M Q x hr hne
    have hSig : kerrSigma 0 (x 0) (x 1) = x 0 ^ 2 := by unfold kerrSigma; ring
    have hDel : knDelta M 0 Q (x 0) = x 0 ^ 2 * rnFactor (2 * M) Q (x 0) := by
      unfold knDelta rnFactor; field_simp [hr.ne']; ring
    have hDel_ne : knDelta M 0 Q (x 0) ≠ 0 := by rw [hDel]; exact mul_ne_zero (pow_ne_zero 2 hr.ne') hne
    have hA : knA M 0 Q (x 0) (x 1) = x 0 ^ 4 := by unfold knA; ring
    have hR : knRho M Q (x 0) = 2 * M * x 0 - Q ^ 2 := rfl
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [gKN, gRN, hSig, hDel, hA, hR, rnFactor]
      all_goals field_simp [hr.ne', hne, hDel_ne]; try ring
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [emFieldKN, emFieldRN, hSig]
      all_goals field_simp [hr.ne']
  · intro M a Q hM
    refine ⟨?_, ?_, ?_⟩
    · intro hpos hlt
      have hdisc : 0 < M ^ 2 - a ^ 2 - Q ^ 2 := by linarith
      set Δs := Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2)
      have hΔ_pos : 0 < Δs := Real.sqrt_pos.mpr hdisc
      have hΔ2 : Δs ^ 2 = M ^ 2 - a ^ 2 - Q ^ 2 := Real.sq_sqrt hdisc.le
      have hΔ_lt_M : Δs < M := by nlinarith [hΔ2, hpos]
      set rMinus := M - Δs
      set rPlus := M + Δs
      have hfact : ∀ r : ℝ, knDelta M a Q r = (r - rMinus) * (r - rPlus) := by
        intro r; unfold knDelta; dsimp only [rMinus, rPlus]
        have : (r - (M - Δs)) * (r - (M + Δs)) = r ^ 2 - 2 * M * r + (M ^ 2 - Δs ^ 2) := by ring
        rw [this, hΔ2]; ring
      refine ⟨by linarith, by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
      · rw [hfact, sub_self, zero_mul]
      · rw [hfact, sub_self, mul_zero]
      · intro r; rw [hfact, mul_eq_zero, sub_eq_zero, sub_eq_zero]
      · intro r; rw [hfact, mul_neg_iff]
        constructor
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
          · exact ⟨by linarith, by linarith⟩
          · linarith
        · rintro ⟨h1, h2⟩; left; exact ⟨by linarith, by linarith⟩
    · intro heq
      refine ⟨?_, ?_, ?_⟩
      · intro r; unfold knDelta; linarith
      · intro r; unfold knDelta
        have : r ^ 2 - 2 * M * r + a ^ 2 + Q ^ 2 = (r - M) ^ 2 := by linarith
        rw [this, sq_eq_zero_iff, sub_eq_zero]
      · have hd : HasDerivAt (knDelta M a Q) (2 * M - 2 * M) M := by
          unfold knDelta
          convert ((((hasDerivAt_id' M).pow 2).sub ((hasDerivAt_id' M).const_mul (2 * M))).add
            (hasDerivAt_const M (a ^ 2))).add (hasDerivAt_const M (Q ^ 2)) using 1; ring
        rw [hd.deriv]; ring
    · intro hgt r
      unfold knDelta
      nlinarith [sq_nonneg (r - M)]

/-! ## 3. Exact Boyer–Lindquist Christoffel symbols & trace for Kerr–Newman -/

private lemma pderiv_gKN (M a Q : ℝ) (i j c : Fin 4) (x : Point 4) (hch : knChart M a Q x) :
    let r := x 0
    let s := Real.sin (x 1)
    let c1 := Real.cos (x 1)
    let Sig := kerrSigma a r (x 1)
    let Δ := knDelta M a Q r
    let ρ := knRho M Q r
    let P := knP M a Q r (x 1)
    let H := ρ / Sig
    let dHr := 2 * P / Sig ^ 2
    let dHt := 2 * ρ * a ^ 2 * s * c1 / Sig ^ 2
    pderiv (fun z => gKN M a Q z i j) c x =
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
  have hDel_d : DifferentiableAt ℝ (fun z : Point 4 => knDelta M a Q (z 0)) x := by
    unfold knDelta; fun_prop
  have hRho_d : DifferentiableAt ℝ (fun z : Point 4 => knRho M Q (z 0)) x := by
    unfold knRho; fun_prop
  have hA_d : DifferentiableAt ℝ (fun z : Point 4 => knA M a Q (z 0) (z 1)) x := by
    unfold knA knDelta; fun_prop
  have hdSig_r : HasDerivAt (fun r => kerrSigma a r (x 1)) (2 * x 0) (x 0) := by
    unfold kerrSigma
    convert ((hasDerivAt_id' (x 0)).pow 2).add (hasDerivAt_const (x 0) (a ^ 2 * Real.cos (x 1) ^ 2)) using 1; ring
  have hdSig_t : HasDerivAt (fun θ => kerrSigma a (x 0) θ) (-(2 * a ^ 2 * Real.sin (x 1) * Real.cos (x 1))) (x 1) := by
    unfold kerrSigma
    have hcos2 : HasDerivAt (fun θ => Real.cos θ ^ 2) (2 * Real.cos (x 1) * (-Real.sin (x 1))) (x 1) := by
      convert (Real.hasDerivAt_cos (x 1)).pow 2 using 1; ring
    convert (hasDerivAt_const (x 1) (x 0 ^ 2)).add (hcos2.const_mul (a ^ 2)) using 1; ring
  have hdDel_r : HasDerivAt (fun r => knDelta M a Q r) (2 * (x 0 - M)) (x 0) := by
    unfold knDelta
    convert ((((hasDerivAt_id' (x 0)).pow 2).sub ((hasDerivAt_id' (x 0)).const_mul (2 * M))).add
      (hasDerivAt_const (x 0) (a ^ 2))).add (hasDerivAt_const (x 0) (Q ^ 2)) using 1; ring
  have hdRho_r : HasDerivAt (fun r => knRho M Q r) (2 * M) (x 0) := by
    unfold knRho
    convert ((hasDerivAt_id' (x 0)).const_mul (2 * M)).sub (hasDerivAt_const (x 0) (Q ^ 2)) using 1; ring
  have hdH_r : HasDerivAt (fun r => knRho M Q r / kerrSigma a r (x 1))
      (2 * knP M a Q (x 0) (x 1) / kerrSigma a (x 0) (x 1) ^ 2) (x 0) := by
    convert hdRho_r.div hdSig_r hSig.ne' using 1
    unfold kerrSigma knRho knP; field_simp [hSig.ne']; ring
  have hdH_t : HasDerivAt (fun θ => knRho M Q (x 0) / kerrSigma a (x 0) θ)
      (2 * knRho M Q (x 0) * a ^ 2 * Real.sin (x 1) * Real.cos (x 1) / kerrSigma a (x 0) (x 1) ^ 2) (x 1) := by
    convert (hasDerivAt_const (x 1) (knRho M Q (x 0))).div hdSig_t hSig.ne' using 1
    field_simp [hSig.ne']; ring
  have hds2_t : HasDerivAt (fun θ => Real.sin θ ^ 2) (2 * Real.sin (x 1) * Real.cos (x 1)) (x 1) := by
    convert (Real.hasDerivAt_sin (x 1)).pow 2 using 1; ring
  have hds4_t : HasDerivAt (fun θ => Real.sin θ ^ 4) (4 * Real.sin (x 1) ^ 3 * Real.cos (x 1)) (x 1) := by
    convert (Real.hasDerivAt_sin (x 1)).pow 4 using 1
  obtain rfl | rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by fin_cases i <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by fin_cases j <;> decide
  all_goals
    simp only [gKN, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_succ, Matrix.head_cons,
      Matrix.tail_cons, Matrix.empty_val', Fin.reduceEq, and_self, and_false, false_and, and_true,
      true_and, or_false, false_or, true_or, or_true, ite_true, ite_false]
  all_goals
    first
    | exact pderiv_const 0 c x
    | (have hd : DifferentiableAt ℝ (fun z : Point 4 => -(kerrSigma a (z 0) (z 1) / knDelta M a Q (z 0))) x := by
         fun_prop (disch := assumption)
       obtain rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> decide
       · simp only [Fin.reduceEq, ite_true, ite_false]
         refine pderiv_slice_0_72 hd ?_
         simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
         convert (hdSig_r.div hdDel_r hDel).neg using 1
         field_simp [hDel]
       · simp only [Fin.reduceEq, ite_true, ite_false]
         refine pderiv_slice_1_72 hd ?_
         simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
         convert (hdSig_t.div_const (knDelta M a Q (x 0))).neg using 1; try ring
       · simp only [Fin.reduceEq, ite_true, ite_false]
         exact pderiv_slice_2_zero_72 hd (fun _ => by simp)
       · simp only [Fin.reduceEq, ite_true, ite_false]
         exact pderiv_slice_3_zero_72 hd (fun _ => by simp))
    | (have hd : DifferentiableAt ℝ (fun z : Point 4 => -kerrSigma a (z 0) (z 1)) x := hSig_d.neg
       obtain rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> decide
       · simp only [Fin.reduceEq, ite_true, ite_false]
         refine pderiv_slice_0_72 hd ?_
         simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
         exact hdSig_r.neg
       · simp only [Fin.reduceEq, ite_true, ite_false]
         refine pderiv_slice_1_72 hd ?_
         simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
         convert hdSig_t.neg using 1; try ring
       · simp only [Fin.reduceEq, ite_true, ite_false]
         exact pderiv_slice_2_zero_72 hd (fun _ => by simp)
       · simp only [Fin.reduceEq, ite_true, ite_false]
         exact pderiv_slice_3_zero_72 hd (fun _ => by simp))
    | (have hd : DifferentiableAt ℝ (fun z : Point 4 => -(knA M a Q (z 0) (z 1) * Real.sin (z 1) ^ 2 / kerrSigma a (z 0) (z 1))) x := by
         fun_prop (disch := assumption)
       obtain rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> decide
       · simp only [Fin.reduceEq, ite_true, ite_false]
         refine pderiv_slice_0_72 hd ?_
         simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
         have hrew : (fun r => -(knA M a Q r (x 1) * Real.sin (x 1) ^ 2 / kerrSigma a r (x 1))) =ᶠ[nhds (x 0)]
             fun r => -((r ^ 2 + a ^ 2) * Real.sin (x 1) ^ 2 +
               a ^ 2 * Real.sin (x 1) ^ 4 * (knRho M Q r / kerrSigma a r (x 1))) := by
           have hopen : IsOpen {r : ℝ | kerrSigma a r (x 1) ≠ 0} := by
             refine isOpen_ne_fun ?_ continuous_const; unfold kerrSigma; fun_prop
           filter_upwards [hopen.mem_nhds hSig.ne'] with r hrS
           rw [kn_A_alt]; field_simp [hrS]
         refine HasDerivAt.congr_of_eventuallyEq ?_ hrew
         have h1a : HasDerivAt (fun r : ℝ => r ^ 2 + a ^ 2) (2 * x 0) (x 0) := by
           have h := ((hasDerivAt_id' (x 0)).pow 2).add (hasDerivAt_const (x 0) (a ^ 2))
           rw [show (2 : ℕ) * x 0 ^ (2 - 1) * 1 + 0 = 2 * x 0 by ring] at h
           exact h
         have h1 : HasDerivAt (fun r : ℝ => (r ^ 2 + a ^ 2) * Real.sin (x 1) ^ 2) (2 * x 0 * Real.sin (x 1) ^ 2) (x 0) :=
           h1a.mul_const (Real.sin (x 1) ^ 2)
         have h2 : HasDerivAt (fun r : ℝ => a ^ 2 * Real.sin (x 1) ^ 4 * (knRho M Q r / kerrSigma a r (x 1)))
             (a ^ 2 * Real.sin (x 1) ^ 4 * (2 * knP M a Q (x 0) (x 1) / kerrSigma a (x 0) (x 1) ^ 2)) (x 0) :=
           hdH_r.const_mul (a ^ 2 * Real.sin (x 1) ^ 4)
         have hres := (h1.add h2).neg
         have hval : -(2 * x 0 * Real.sin (x 1) ^ 2 +
             a ^ 2 * Real.sin (x 1) ^ 4 * (2 * knP M a Q (x 0) (x 1) / kerrSigma a (x 0) (x 1) ^ 2)) =
             -(2 * x 0 * Real.sin (x 1) ^ 2) -
               a ^ 2 * Real.sin (x 1) ^ 4 * (2 * knP M a Q (x 0) (x 1) / kerrSigma a (x 0) (x 1) ^ 2) := by ring
         rw [← hval]; exact hres
       · simp only [Fin.reduceEq, ite_true, ite_false]
         refine pderiv_slice_1_72 hd ?_
         simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
         have hrew : (fun θ => -(knA M a Q (x 0) θ * Real.sin θ ^ 2 / kerrSigma a (x 0) θ)) =ᶠ[nhds (x 1)]
             fun θ => -((x 0 ^ 2 + a ^ 2) * Real.sin θ ^ 2 +
               a ^ 2 * Real.sin θ ^ 4 * (knRho M Q (x 0) / kerrSigma a (x 0) θ)) := by
           have hopen : IsOpen {θ : ℝ | kerrSigma a (x 0) θ ≠ 0} := by
             refine isOpen_ne_fun ?_ continuous_const; unfold kerrSigma; fun_prop
           filter_upwards [hopen.mem_nhds hSig.ne'] with θ hθS
           rw [kn_A_alt]; field_simp [hθS]
         refine HasDerivAt.congr_of_eventuallyEq ?_ hrew
         have h1 := hds2_t.const_mul (x 0 ^ 2 + a ^ 2)
         have h2 := (hds4_t.const_mul (a ^ 2)).mul hdH_t
         have hres := (h1.add h2).neg
         have hval : -((x 0 ^ 2 + a ^ 2) * (2 * Real.sin (x 1) * Real.cos (x 1)) +
             (a ^ 2 * (4 * Real.sin (x 1) ^ 3 * Real.cos (x 1)) * (knRho M Q (x 0) / kerrSigma a (x 0) (x 1)) +
               a ^ 2 * Real.sin (x 1) ^ 4 * (2 * knRho M Q (x 0) * a ^ 2 * Real.sin (x 1) * Real.cos (x 1) / kerrSigma a (x 0) (x 1) ^ 2))) =
             -(2 * (x 0 ^ 2 + a ^ 2) * Real.sin (x 1) * Real.cos (x 1)) -
               4 * a ^ 2 * Real.sin (x 1) ^ 3 * Real.cos (x 1) * (knRho M Q (x 0) / kerrSigma a (x 0) (x 1)) -
               a ^ 2 * Real.sin (x 1) ^ 4 * (2 * knRho M Q (x 0) * a ^ 2 * Real.sin (x 1) * Real.cos (x 1) / kerrSigma a (x 0) (x 1) ^ 2) := by ring
         rw [← hval]; exact hres
       · simp only [Fin.reduceEq, ite_true, ite_false]
         exact pderiv_slice_2_zero_72 hd (fun _ => by simp)
       · simp only [Fin.reduceEq, ite_true, ite_false]
         exact pderiv_slice_3_zero_72 hd (fun _ => by simp))
    | (have hd : DifferentiableAt ℝ (fun z : Point 4 => knRho M Q (z 0) * a * Real.sin (z 1) ^ 2 / kerrSigma a (z 0) (z 1)) x := by
         fun_prop (disch := assumption)
       obtain rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> decide
       · simp only [Fin.reduceEq, ite_true, ite_false]
         refine pderiv_slice_0_72 hd ?_
         simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
         have hrew : (fun r => knRho M Q r * a * Real.sin (x 1) ^ 2 / kerrSigma a r (x 1)) =
             fun r => (a * Real.sin (x 1) ^ 2) * (knRho M Q r / kerrSigma a r (x 1)) := by funext r; ring
         rw [hrew]; exact hdH_r.const_mul (a * Real.sin (x 1) ^ 2)
       · simp only [Fin.reduceEq, ite_true, ite_false]
         refine pderiv_slice_1_72 hd ?_
         simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
         have hrew : (fun θ => knRho M Q (x 0) * a * Real.sin θ ^ 2 / kerrSigma a (x 0) θ) =
             fun θ => (a * Real.sin θ ^ 2) * (knRho M Q (x 0) / kerrSigma a (x 0) θ) := by funext θ; ring
         rw [hrew]; convert (hds2_t.const_mul a).mul hdH_t using 1; ring
       · simp only [Fin.reduceEq, ite_true, ite_false]
         exact pderiv_slice_2_zero_72 hd (fun _ => by simp)
       · simp only [Fin.reduceEq, ite_true, ite_false]
         exact pderiv_slice_3_zero_72 hd (fun _ => by simp))
    | (have hd : DifferentiableAt ℝ (fun z : Point 4 => 1 - knRho M Q (z 0) / kerrSigma a (z 0) (z 1)) x := by
         fun_prop (disch := assumption)
       obtain rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> decide
       · simp only [Fin.reduceEq, ite_true, ite_false]
         refine pderiv_slice_0_72 hd ?_
         simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
         convert (hasDerivAt_const (x 0) (1 : ℝ)).sub hdH_r using 1; ring
       · simp only [Fin.reduceEq, ite_true, ite_false]
         refine pderiv_slice_1_72 hd ?_
         simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
         convert (hasDerivAt_const (x 1) (1 : ℝ)).sub hdH_t using 1; ring
       · simp only [Fin.reduceEq, ite_true, ite_false]
         exact pderiv_slice_2_zero_72 hd (fun _ => by simp)
       · simp only [Fin.reduceEq, ite_true, ite_false]
         exact pderiv_slice_3_zero_72 hd (fun _ => by simp))

/-- Exact closed-form Boyer–Lindquist Christoffel symbols `Γ^σ_{μν}` for the Kerr–Newman metric. -/
private noncomputable def knChr (M a Q : ℝ) (μ ν σ : Fin 4) (x : Point 4) : ℝ :=
  let r := x 0
  let s := Real.sin (x 1)
  let c := Real.cos (x 1)
  let Sig := kerrSigma a r (x 1)
  let Δ := knDelta M a Q r
  let A := knA M a Q r (x 1)
  let ρ := knRho M Q r
  let P := knP M a Q r (x 1)
  let r2a2 := r ^ 2 + a ^ 2
  if μ = 0 ∧ ν = 0 ∧ σ = 0 then r / Sig - (r - M) / Δ
  else if μ = 0 ∧ ν = 0 ∧ σ = 1 then a ^ 2 * s * c / (Sig * Δ)
  else if ((μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0)) ∧ σ = 0 then -(a ^ 2 * s * c / Sig)
  else if ((μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0)) ∧ σ = 1 then r / Sig
  else if μ = 1 ∧ ν = 1 ∧ σ = 0 then -(r * Δ / Sig)
  else if μ = 1 ∧ ν = 1 ∧ σ = 1 then -(a ^ 2 * s * c / Sig)
  else if ((μ = 0 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 0)) ∧ σ = 3 then -(r2a2 * P / (Sig ^ 2 * Δ))
  else if ((μ = 0 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 0)) ∧ σ = 2 then -(a * P / (Sig ^ 2 * Δ))
  else if ((μ = 1 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 1)) ∧ σ = 3 then -(ρ * a ^ 2 * s * c / Sig ^ 2)
  else if ((μ = 1 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 1)) ∧ σ = 2 then -(ρ * a * c / (Sig ^ 2 * s))
  else if ((μ = 0 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 0)) ∧ σ = 3 then a * s ^ 2 * (P * r2a2 - ρ * r * Sig) / (Sig ^ 2 * Δ)
  else if ((μ = 0 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 0)) ∧ σ = 2 then (r * Sig * (Sig - ρ) + a ^ 2 * s ^ 2 * P) / (Sig ^ 2 * Δ)
  else if ((μ = 1 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 1)) ∧ σ = 3 then ρ * a ^ 3 * s ^ 3 * c / Sig ^ 2
  else if ((μ = 1 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 1)) ∧ σ = 2 then (c / s) * (Sig ^ 2 + ρ * a ^ 2 * s ^ 2) / Sig ^ 2
  else if μ = 3 ∧ ν = 3 ∧ σ = 0 then -(Δ * P / Sig ^ 3)
  else if μ = 3 ∧ ν = 3 ∧ σ = 1 then -(ρ * a ^ 2 * s * c / Sig ^ 3)
  else if ((μ = 2 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 2)) ∧ σ = 0 then a * Δ * s ^ 2 * P / Sig ^ 3
  else if ((μ = 2 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 2)) ∧ σ = 1 then ρ * a * r2a2 * s * c / Sig ^ 3
  else if μ = 2 ∧ ν = 2 ∧ σ = 0 then -(Δ * s ^ 2 * (r * Sig ^ 2 + a ^ 2 * s ^ 2 * P) / Sig ^ 3)
  else if μ = 2 ∧ ν = 2 ∧ σ = 1 then -(s * c * (A * Sig + ρ * a ^ 2 * r2a2 * s ^ 2) / Sig ^ 3)
  else 0

private lemma knChr_sym (M a Q : ℝ) (μ ν σ : Fin 4) (x : Point 4) :
    knChr M a Q μ ν σ x = knChr M a Q ν μ σ x := by
  fin_cases μ <;> fin_cases ν <;> fin_cases σ <;> simp [knChr]

private lemma christoffel2_gKN_eq (M a Q : ℝ) (x : Point 4) (hch : knChart M a Q x) (μ ν σ : Fin 4) :
    christoffel2 (gKN M a Q) μ ν σ x = knChr M a Q μ ν σ x := by
  have hinv := invMetric_gKN M a Q x hch
  rcases hch with ⟨hSig, hDel, hs⟩
  have hch' : knChart M a Q x := ⟨hSig, hDel, hs⟩
  rcases kn_sin_pow_reduce (x 1) with ⟨hs2, hs3, hs4, hs5, hs6, _, _, _, _, _, _, _, _⟩
  unfold christoffel2 christoffel1
  rw [hinv, Fin.sum_univ_four]
  simp_rw [pderiv_gKN M a Q _ _ _ x hch']
  obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3 := by fin_cases σ <;> decide
  all_goals
    simp only [knChr, gKNInv, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, Matrix.empty_val', Fin.reduceEq, and_self, and_false, false_and,
      and_true, true_and, or_false, false_or, true_or, or_true, ite_true, ite_false,
      zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
  all_goals
    field_simp [hSig.ne', hDel, hs]
    try simp only [knA, kerrSigma, knDelta, knRho, knP]
    try ring_nf
    try simp only [hs6, hs5, hs4, hs3, hs2]
    try ring

private lemma pderiv_christoffel2_gKN_eq (M a Q : ℝ) (x : Point 4) (hch : knChart M a Q x) (μ ν σ c : Fin 4) :
    pderiv (christoffel2 (gKN M a Q) μ ν σ) c x = pderiv (knChr M a Q μ ν σ) c x := by
  apply pderiv_congr_nhds
  filter_upwards [(isOpen_knChart M a Q).mem_nhds hch] with z hz
  exact christoffel2_gKN_eq M a Q z hz μ ν σ

/-- Contracted Christoffel trace `∑_ρ Γ^ρ_{μρ} = ∂_μ log(Σ sin θ)` (identical to Kerr!). -/
private noncomputable def knTr (a : ℝ) (μ : Fin 4) (x : Point 4) : ℝ :=
  if μ = 0 then 2 * x 0 / kerrSigma a (x 0) (x 1)
  else if μ = 1 then -(2 * a ^ 2 * Real.sin (x 1) * Real.cos (x 1) / kerrSigma a (x 0) (x 1)) +
      Real.cos (x 1) / Real.sin (x 1)
  else 0

private lemma sum_knChr_trace (M a Q : ℝ) (x : Point 4) (hch : knChart M a Q x) (μ : Fin 4) :
    (∑ ρ : Fin 4, knChr M a Q μ ρ ρ x) = knTr a μ x := by
  rcases hch with ⟨hSig, hDel, hs⟩
  have hs2 : Real.sin (x 1) ^ 2 = 1 - Real.cos (x 1) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (x 1)]
  obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
  all_goals
    simp only [Fin.sum_univ_four, knChr, knTr, Fin.reduceEq, and_self, and_false, false_and,
      and_true, true_and, or_false, false_or, true_or, or_true, ite_true, ite_false, add_zero, zero_add]
  all_goals
    field_simp [hSig.ne', hDel, hs]
    try simp only [kerrSigma, knDelta, knRho, knP]
    try ring_nf
    try simp only [hs2]
    try ring

private lemma diffAt_knChr (M a Q : ℝ) (x : Point 4) (hch : knChart M a Q x) (μ ν σ : Fin 4) :
    DifferentiableAt ℝ (knChr M a Q μ ν σ) x := by
  rcases hch with ⟨hSig, hDel, hs⟩
  have hSig_ne : kerrSigma a (x 0) (x 1) ≠ 0 := hSig.ne'
  have hSig_d : DifferentiableAt ℝ (fun z : Point 4 => kerrSigma a (z 0) (z 1)) x := by unfold kerrSigma; fun_prop
  have hDel_d : DifferentiableAt ℝ (fun z : Point 4 => knDelta M a Q (z 0)) x := by unfold knDelta; fun_prop
  have hRho_d : DifferentiableAt ℝ (fun z : Point 4 => knRho M Q (z 0)) x := by unfold knRho; fun_prop
  have hA_d : DifferentiableAt ℝ (fun z : Point 4 => knA M a Q (z 0) (z 1)) x := by unfold knA knDelta; fun_prop
  have hP_d : DifferentiableAt ℝ (fun z : Point 4 => knP M a Q (z 0) (z 1)) x := by unfold knP; fun_prop
  have hSD : kerrSigma a (x 0) (x 1) * knDelta M a Q (x 0) ≠ 0 := mul_ne_zero hSig.ne' hDel
  have hS2D : kerrSigma a (x 0) (x 1) ^ 2 * knDelta M a Q (x 0) ≠ 0 := mul_ne_zero (pow_ne_zero 2 hSig.ne') hDel
  have hS2 : kerrSigma a (x 0) (x 1) ^ 2 ≠ 0 := pow_ne_zero 2 hSig.ne'
  have hS3 : kerrSigma a (x 0) (x 1) ^ 3 ≠ 0 := pow_ne_zero 3 hSig.ne'
  have hS2s : kerrSigma a (x 0) (x 1) ^ 2 * Real.sin (x 1) ≠ 0 := mul_ne_zero hS2 hs
  obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3 := by fin_cases σ <;> decide
  all_goals
    change DifferentiableAt ℝ (fun z : Point 4 => knChr M a Q _ _ _ z) x
    simp only [knChr, Fin.reduceEq, and_self, and_false, false_and, and_true, true_and,
      or_false, false_or, true_or, or_true, ite_true, ite_false]
  all_goals fun_prop (disch := assumption)

private lemma pderiv_knChr_indep23 (M a Q : ℝ) (x : Point 4) (hch : knChart M a Q x) (μ ν σ : Fin 4) :
    pderiv (knChr M a Q μ ν σ) 2 x = 0 ∧ pderiv (knChr M a Q μ ν σ) 3 x = 0 := by
  have hd := diffAt_knChr M a Q x hch μ ν σ
  refine ⟨pderiv_slice_2_zero_72 hd (fun φ => ?_), pderiv_slice_3_zero_72 hd (fun t => ?_)⟩ <;>
    simp [knChr]

private lemma sum_pderiv_knChr_trace (M a Q : ℝ) (x : Point 4) (hch : knChart M a Q x) (μ ν : Fin 4) :
    (∑ ρ : Fin 4, pderiv (knChr M a Q μ ρ ρ) ν x) = pderiv (knTr a μ) ν x := by
  rw [← pderiv_sum_fin4_72 (fun ρ => diffAt_knChr M a Q x hch μ ρ ρ)]
  apply pderiv_congr_nhds
  filter_upwards [(isOpen_knChart M a Q).mem_nhds hch] with z hz
  exact sum_knChr_trace M a Q z hz μ

/-! ## 4. Curved-space Maxwell electrodynamics (`EqKerrNewmanMaxwell`) -/

/-- Exact closed-form contravariant Faraday tensor `F^{μν}` of Kerr–Newman (independent of `M`!). -/
private noncomputable def knFUp (a Q : ℝ) (μ ν : Fin 4) (x : Point 4) : ℝ :=
  let r := x 0
  let s := Real.sin (x 1)
  let c := Real.cos (x 1)
  let Sig := kerrSigma a r (x 1)
  let K := knK a r (x 1)
  let r2a2 := r ^ 2 + a ^ 2
  if μ = 0 ∧ ν = 3 then -(Q * K * r2a2 / Sig ^ 3)
  else if μ = 3 ∧ ν = 0 then Q * K * r2a2 / Sig ^ 3
  else if μ = 0 ∧ ν = 2 then -(Q * K * a / Sig ^ 3)
  else if μ = 2 ∧ ν = 0 then Q * K * a / Sig ^ 3
  else if μ = 1 ∧ ν = 3 then -(2 * Q * r * a ^ 2 * s * c / Sig ^ 3)
  else if μ = 3 ∧ ν = 1 then 2 * Q * r * a ^ 2 * s * c / Sig ^ 3
  else if μ = 1 ∧ ν = 2 then -(2 * Q * r * a * c / (Sig ^ 3 * s))
  else if μ = 2 ∧ ν = 1 then 2 * Q * r * a * c / (Sig ^ 3 * s)
  else 0

private lemma knFUp_anti (a Q : ℝ) (μ ν : Fin 4) (x : Point 4) :
    knFUp a Q μ ν x = -knFUp a Q ν μ x := by
  fin_cases μ <;> fin_cases ν <;> simp [knFUp]

private lemma emFieldUp_gKN_eq (M a Q : ℝ) (x : Point 4) (hch : knChart M a Q x) (μ ν : Fin 4) :
    emFieldUp (gKN M a Q) (emFieldKN a Q) x μ ν = knFUp a Q μ ν x := by
  have hinv := invMetric_gKN M a Q x hch
  rcases hch with ⟨hSig, hDel, hs⟩
  have hs2 : Real.sin (x 1) ^ 2 = 1 - Real.cos (x 1) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (x 1)]
  have hs4 : Real.sin (x 1) ^ 4 = (1 - Real.cos (x 1) ^ 2) ^ 2 := by
    rw [show Real.sin (x 1) ^ 4 = (Real.sin (x 1) ^ 2) ^ 2 by ring, hs2]
  unfold emFieldUp
  rw [hinv]
  obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
  all_goals
    simp only [Fin.sum_univ_four, gKNInv, emFieldKN, knFUp, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons, Matrix.empty_val', Fin.reduceEq,
      and_self, and_false, false_and, and_true, true_and, ite_true, ite_false,
      zero_mul, mul_zero, add_zero, zero_add]
  all_goals
    field_simp [hSig.ne', hDel, hs]
    try simp only [knA, kerrSigma, knDelta, knRho, knK]
    try ring_nf
    try simp only [hs4, hs2]
    try ring

private lemma diffAt_knFUp (a Q : ℝ) (x : Point 4) (hSig : 0 < kerrSigma a (x 0) (x 1)) (hs : Real.sin (x 1) ≠ 0)
    (μ ν : Fin 4) : DifferentiableAt ℝ (knFUp a Q μ ν) x := by
  have hSig_ne : kerrSigma a (x 0) (x 1) ≠ 0 := hSig.ne'
  have hSig_d : DifferentiableAt ℝ (fun z : Point 4 => kerrSigma a (z 0) (z 1)) x := by unfold kerrSigma; fun_prop
  have hK_d : DifferentiableAt ℝ (fun z : Point 4 => knK a (z 0) (z 1)) x := by unfold knK; fun_prop
  have hS3 : kerrSigma a (x 0) (x 1) ^ 3 ≠ 0 := pow_ne_zero 3 hSig.ne'
  have hS3s : kerrSigma a (x 0) (x 1) ^ 3 * Real.sin (x 1) ≠ 0 := mul_ne_zero hS3 hs
  obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
  all_goals
    change DifferentiableAt ℝ (fun z : Point 4 => knFUp a Q _ _ z) x
    simp only [knFUp, Fin.reduceEq, and_self, and_false, false_and, and_true, true_and, ite_true, ite_false]
  all_goals fun_prop (disch := assumption)

theorem eqKerrNewmanMaxwell : EqKerrNewmanMaxwell := by
  intro M a Q x hch
  rcases hch with ⟨hSig, hDel, hs⟩
  have hch' : knChart M a Q x := ⟨hSig, hDel, hs⟩
  have hSig_ne : kerrSigma a (x 0) (x 1) ≠ 0 := hSig.ne'
  have hS2 : kerrSigma a (x 0) (x 1) ^ 2 ≠ 0 := pow_ne_zero 2 hSig.ne'
  have hSig_d : DifferentiableAt ℝ (fun z : Point 4 => kerrSigma a (z 0) (z 1)) x := by unfold kerrSigma; fun_prop
  have hdSig_r : HasDerivAt (fun r => kerrSigma a r (x 1)) (2 * x 0) (x 0) := by
    unfold kerrSigma
    convert ((hasDerivAt_id' (x 0)).pow 2).add (hasDerivAt_const (x 0) (a ^ 2 * Real.cos (x 1) ^ 2)) using 1; ring
  have hdSig_t : HasDerivAt (fun θ => kerrSigma a (x 0) θ) (-(2 * a ^ 2 * Real.sin (x 1) * Real.cos (x 1))) (x 1) := by
    unfold kerrSigma
    have hcos2 : HasDerivAt (fun θ => Real.cos θ ^ 2) (2 * Real.cos (x 1) * (-Real.sin (x 1))) (x 1) := by
      convert (Real.hasDerivAt_cos (x 1)).pow 2 using 1; ring
    convert (hasDerivAt_const (x 1) (x 0 ^ 2)).add (hcos2.const_mul (a ^ 2)) using 1; ring
  have hdSig2_r : HasDerivAt (fun r => kerrSigma a r (x 1) ^ 2) (2 * kerrSigma a (x 0) (x 1) * (2 * x 0)) (x 0) := by
    convert hdSig_r.pow 2 using 1; ring
  have hdSig2_t : HasDerivAt (fun θ => kerrSigma a (x 0) θ ^ 2)
      (2 * kerrSigma a (x 0) (x 1) * (-(2 * a ^ 2 * Real.sin (x 1) * Real.cos (x 1)))) (x 1) := by
    convert hdSig_t.pow 2 using 1; ring
  have hdK_r : HasDerivAt (fun r => knK a r (x 1)) (-(2 * x 0)) (x 0) := by
    unfold knK
    convert (hasDerivAt_const (x 0) (a ^ 2 * Real.cos (x 1) ^ 2)).sub ((hasDerivAt_id' (x 0)).pow 2) using 1; ring
  have hdK_t : HasDerivAt (fun θ => knK a (x 0) θ) (-(2 * a ^ 2 * Real.sin (x 1) * Real.cos (x 1))) (x 1) := by
    unfold knK
    have hcos2 : HasDerivAt (fun θ => Real.cos θ ^ 2) (2 * Real.cos (x 1) * (-Real.sin (x 1))) (x 1) := by
      convert (Real.hasDerivAt_cos (x 1)).pow 2 using 1; ring
    convert (hcos2.const_mul (a ^ 2)).sub (hasDerivAt_const (x 1) (x 0 ^ 2)) using 1; ring
  have hds2_t : HasDerivAt (fun θ => Real.sin θ ^ 2) (2 * Real.sin (x 1) * Real.cos (x 1)) (x 1) := by
    convert (Real.hasDerivAt_sin (x 1)).pow 2 using 1; ring
  have hd_sc : HasDerivAt (fun θ => Real.sin θ * Real.cos θ) (Real.cos (x 1) ^ 2 - Real.sin (x 1) ^ 2) (x 1) := by
    convert (Real.hasDerivAt_sin (x 1)).mul (Real.hasDerivAt_cos (x 1)) using 1; ring
  have hs2 : Real.sin (x 1) ^ 2 = 1 - Real.cos (x 1) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (x 1)]
  have hs3 : Real.sin (x 1) ^ 3 = Real.sin (x 1) * (1 - Real.cos (x 1) ^ 2) := by
    rw [show Real.sin (x 1) ^ 3 = Real.sin (x 1) * Real.sin (x 1) ^ 2 by ring, hs2]
  -- (1) Antisymmetry
  have hanti : ∀ μ ν : Fin 4, emFieldKN a Q x μ ν = -emFieldKN a Q x ν μ := by
    intro μ ν; fin_cases μ <;> fin_cases ν <;> simp [emFieldKN]
  -- (2) Exterior derivative F_{μν} = ∂_μ A_ν - ∂_ν A_μ
  have hdA2 : DifferentiableAt ℝ (fun z : Point 4 => knPotential a Q z 2) x := by
    have hfn : (fun z : Point 4 => knPotential a Q z 2) =
        fun z => -(Q * z 0 * a * Real.sin (z 1) ^ 2 / kerrSigma a (z 0) (z 1)) := by
      funext z; simp [knPotential]
    rw [hfn]; fun_prop (disch := assumption)
  have hdA3 : DifferentiableAt ℝ (fun z : Point 4 => knPotential a Q z 3) x := by
    have hfn : (fun z : Point 4 => knPotential a Q z 3) =
        fun z => Q * z 0 / kerrSigma a (z 0) (z 1) := by
      funext z; simp [knPotential]
    rw [hfn]; fun_prop (disch := assumption)
  have hpA : ∀ c ν : Fin 4, pderiv (fun z => knPotential a Q z ν) c x =
      if ν = 2 ∧ c = 0 then -(Q * a * Real.sin (x 1) ^ 2 * (a ^ 2 * Real.cos (x 1) ^ 2 - x 0 ^ 2) / kerrSigma a (x 0) (x 1) ^ 2)
      else if ν = 2 ∧ c = 1 then -(2 * Q * x 0 * a * (x 0 ^ 2 + a ^ 2) * Real.sin (x 1) * Real.cos (x 1) / kerrSigma a (x 0) (x 1) ^ 2)
      else if ν = 3 ∧ c = 0 then Q * (a ^ 2 * Real.cos (x 1) ^ 2 - x 0 ^ 2) / kerrSigma a (x 0) (x 1) ^ 2
      else if ν = 3 ∧ c = 1 then 2 * Q * x 0 * a ^ 2 * Real.sin (x 1) * Real.cos (x 1) / kerrSigma a (x 0) (x 1) ^ 2
      else 0 := by
    intro c ν
    obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
    · simp only [knPotential, Matrix.cons_val_zero, Fin.reduceEq, false_and, ite_false]
      exact pderiv_const 0 c x
    · simp only [knPotential, Matrix.cons_val_one, Matrix.head_cons, Fin.reduceEq, false_and, ite_false]
      exact pderiv_const 0 c x
    · obtain rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> decide
      · simp only [Fin.reduceEq, and_self, and_false, ite_true, ite_false]
        refine pderiv_slice_0_72 hdA2 ?_
        have hrew : (fun r => knPotential a Q ![r, x 1, x 2, x 3] 2) =
            fun r => -((Q * a * Real.sin (x 1) ^ 2) * (r / kerrSigma a r (x 1))) := by
          funext r; simp [knPotential]; ring
        rw [hrew]
        convert (((hasDerivAt_id' (x 0)).div hdSig_r hSig.ne').const_mul (Q * a * Real.sin (x 1) ^ 2)).neg using 1
        unfold kerrSigma; field_simp [hSig.ne']; ring
      · simp only [Fin.reduceEq, and_self, and_false, ite_true, ite_false]
        refine pderiv_slice_1_72 hdA2 ?_
        have hrew : (fun θ => knPotential a Q ![x 0, θ, x 2, x 3] 2) =
            fun θ => -((Q * x 0 * a) * (Real.sin θ ^ 2 / kerrSigma a (x 0) θ)) := by
          funext θ; simp [knPotential]; ring
        rw [hrew]
        convert ((hds2_t.div hdSig_t hSig.ne').const_mul (Q * x 0 * a)).neg using 1
        unfold kerrSigma; field_simp [hSig.ne']; rw [hs2]; ring
      · simp only [Fin.reduceEq, and_false, ite_false]
        exact pderiv_slice_2_zero_72 hdA2 (fun _ => by simp [knPotential])
      · simp only [Fin.reduceEq, and_false, ite_false]
        exact pderiv_slice_3_zero_72 hdA2 (fun _ => by simp [knPotential])
    · obtain rfl | rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 ∨ c = 3 := by fin_cases c <;> decide
      · simp only [Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false]
        refine pderiv_slice_0_72 hdA3 ?_
        have hrew : (fun r => knPotential a Q ![r, x 1, x 2, x 3] 3) =
            fun r => Q * (r / kerrSigma a r (x 1)) := by funext r; simp [knPotential]; ring
        rw [hrew]
        convert ((hasDerivAt_id' (x 0)).div hdSig_r hSig.ne').const_mul Q using 1
        unfold kerrSigma; field_simp [hSig.ne']; ring
      · simp only [Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false]
        refine pderiv_slice_1_72 hdA3 ?_
        have hrew : (fun θ => knPotential a Q ![x 0, θ, x 2, x 3] 3) =
            fun θ => (Q * x 0) / kerrSigma a (x 0) θ := by funext θ; simp [knPotential]
        rw [hrew]
        convert (hasDerivAt_const (x 1) (Q * x 0)).div hdSig_t hSig.ne' using 1
        field_simp [hSig.ne']; ring
      · simp only [Fin.reduceEq, and_false, false_and, ite_false]
        exact pderiv_slice_2_zero_72 hdA3 (fun _ => by simp [knPotential])
      · simp only [Fin.reduceEq, and_false, false_and, ite_false]
        exact pderiv_slice_3_zero_72 hdA3 (fun _ => by simp [knPotential])
  have hext : ∀ μ ν : Fin 4,
      emFieldKN a Q x μ ν = pderiv (fun z => knPotential a Q z ν) μ x - pderiv (fun z => knPotential a Q z μ) ν x := by
    intro μ ν
    rw [hpA μ ν, hpA ν μ]
    fin_cases μ <;> fin_cases ν <;> simp [emFieldKN]
  -- (3) Bianchi identity ∂_μ F_{νρ} + ∂_ν F_{ρμ} + ∂_ρ F_{μν} = 0
  have hdF : ∀ α β : Fin 4, DifferentiableAt ℝ (fun z => emFieldKN a Q z α β) x := by
    intro α β
    obtain rfl | rfl | rfl | rfl : α = 0 ∨ α = 1 ∨ α = 2 ∨ α = 3 := by fin_cases α <;> decide
    all_goals obtain rfl | rfl | rfl | rfl : β = 0 ∨ β = 1 ∨ β = 2 ∨ β = 3 := by fin_cases β <;> decide
    all_goals
      simp only [emFieldKN, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_succ,
        Matrix.head_cons, Matrix.tail_cons, Matrix.empty_val']
    all_goals fun_prop (disch := assumption)
  have hpF_23 : ∀ α β : Fin 4,
      pderiv (fun z => emFieldKN a Q z α β) 2 x = 0 ∧ pderiv (fun z => emFieldKN a Q z α β) 3 x = 0 := fun α β =>
    ⟨pderiv_slice_2_zero_72 (hdF α β) (fun _ => by simp [emFieldKN]),
     pderiv_slice_3_zero_72 (hdF α β) (fun _ => by simp [emFieldKN])⟩
  have hpF_anti : ∀ α β c : Fin 4,
      pderiv (fun z => emFieldKN a Q z α β) c x = -pderiv (fun z => emFieldKN a Q z β α) c x := by
    intro α β c
    have hneg : (fun z => emFieldKN a Q z α β) = fun z => -(emFieldKN a Q z β α) := by
      funext z; fin_cases α <;> fin_cases β <;> simp [emFieldKN]
    rw [hneg]
    have h := (hdF β α).hasFDerivAt.neg.fderiv
    simp only [pderiv]
    change fderiv ℝ (-(fun z => emFieldKN a Q z β α)) x (Pi.single c 1) = _
    rw [h]; simp
  have hpF_02_1 : pderiv (fun z => emFieldKN a Q z 0 2) 1 x = pderiv (fun z => emFieldKN a Q z 1 2) 0 x := by
    have hL : pderiv (fun z => emFieldKN a Q z 0 2) 1 x =
        -(Q * a * ((2 * Real.sin (x 1) * Real.cos (x 1) * knK a (x 0) (x 1) +
            Real.sin (x 1) ^ 2 * (-(2 * a ^ 2 * Real.sin (x 1) * Real.cos (x 1)))) * kerrSigma a (x 0) (x 1) ^ 2 -
          Real.sin (x 1) ^ 2 * knK a (x 0) (x 1) *
            (2 * kerrSigma a (x 0) (x 1) * (-(2 * a ^ 2 * Real.sin (x 1) * Real.cos (x 1))))) /
          (kerrSigma a (x 0) (x 1) ^ 2) ^ 2) := by
      refine pderiv_slice_1_72 (hdF 0 2) ?_
      have hrew : (fun θ => emFieldKN a Q ![x 0, θ, x 2, x 3] 0 2) =
          fun θ => -(Q * a * (Real.sin θ ^ 2 * knK a (x 0) θ / kerrSigma a (x 0) θ ^ 2)) := by
        funext θ; simp [emFieldKN, knK]; ring
      rw [hrew]
      convert (((hds2_t.mul hdK_t).div hdSig2_t hS2).const_mul (Q * a)).neg using 1
      dsimp only [Pi.mul_apply]; ring
    have hR : pderiv (fun z => emFieldKN a Q z 1 2) 0 x =
        -(2 * Q * a * Real.sin (x 1) * Real.cos (x 1) *
          (((3 * x 0 ^ 2 + a ^ 2) * kerrSigma a (x 0) (x 1) ^ 2 -
            (x 0 * (x 0 ^ 2 + a ^ 2)) * (2 * kerrSigma a (x 0) (x 1) * (2 * x 0))) /
            (kerrSigma a (x 0) (x 1) ^ 2) ^ 2)) := by
      refine pderiv_slice_0_72 (hdF 1 2) ?_
      have hrew : (fun r => emFieldKN a Q ![r, x 1, x 2, x 3] 1 2) =
          fun r => -(2 * Q * a * Real.sin (x 1) * Real.cos (x 1) *
            (r * (r ^ 2 + a ^ 2) / kerrSigma a r (x 1) ^ 2)) := by
        funext r; simp [emFieldKN]; ring
      rw [hrew]
      have hnum : HasDerivAt (fun r : ℝ => r * (r ^ 2 + a ^ 2)) (3 * x 0 ^ 2 + a ^ 2) (x 0) := by
        have h2 : HasDerivAt (fun r : ℝ => r ^ 2 + a ^ 2) (2 * x 0) (x 0) := by
          convert ((hasDerivAt_id' (x 0)).pow 2).add (hasDerivAt_const (x 0) (a ^ 2)) using 1; ring
        convert (hasDerivAt_id' (x 0)).mul h2 using 1; ring
      convert ((hnum.div hdSig2_r hS2).const_mul (2 * Q * a * Real.sin (x 1) * Real.cos (x 1))).neg using 1
    rw [hL, hR]
    field_simp [hSig.ne']
    unfold kerrSigma knK
    ring_nf
    simp only [hs3, hs2]
    ring
  have hpF_03_1 : pderiv (fun z => emFieldKN a Q z 0 3) 1 x = pderiv (fun z => emFieldKN a Q z 1 3) 0 x := by
    have hL : pderiv (fun z => emFieldKN a Q z 0 3) 1 x =
        Q * ((-(2 * a ^ 2 * Real.sin (x 1) * Real.cos (x 1)) * kerrSigma a (x 0) (x 1) ^ 2 -
          knK a (x 0) (x 1) * (2 * kerrSigma a (x 0) (x 1) * (-(2 * a ^ 2 * Real.sin (x 1) * Real.cos (x 1))))) /
          (kerrSigma a (x 0) (x 1) ^ 2) ^ 2) := by
      refine pderiv_slice_1_72 (hdF 0 3) ?_
      have hrew : (fun θ => emFieldKN a Q ![x 0, θ, x 2, x 3] 0 3) =
          fun θ => Q * (knK a (x 0) θ / kerrSigma a (x 0) θ ^ 2) := by
        funext θ; simp [emFieldKN, knK]; ring
      rw [hrew]
      exact (hdK_t.div hdSig2_t hS2).const_mul Q
    have hR : pderiv (fun z => emFieldKN a Q z 1 3) 0 x =
        2 * Q * a ^ 2 * Real.sin (x 1) * Real.cos (x 1) *
          ((1 * kerrSigma a (x 0) (x 1) ^ 2 - x 0 * (2 * kerrSigma a (x 0) (x 1) * (2 * x 0))) /
            (kerrSigma a (x 0) (x 1) ^ 2) ^ 2) := by
      refine pderiv_slice_0_72 (hdF 1 3) ?_
      have hrew : (fun r => emFieldKN a Q ![r, x 1, x 2, x 3] 1 3) =
          fun r => 2 * Q * a ^ 2 * Real.sin (x 1) * Real.cos (x 1) * (r / kerrSigma a r (x 1) ^ 2) := by
        funext r; simp [emFieldKN]; ring
      rw [hrew]
      exact ((hasDerivAt_id' (x 0)).div hdSig2_r hS2).const_mul (2 * Q * a ^ 2 * Real.sin (x 1) * Real.cos (x 1))
    rw [hL, hR]
    field_simp [hSig.ne']
    unfold kerrSigma knK
    ring
  have hpF_diag0 : ∀ α c : Fin 4, pderiv (fun z => emFieldKN a Q z α α) c x = 0 := by
    intro α c
    have h0 : (fun z => emFieldKN a Q z α α) = fun _ => 0 := by funext z; fin_cases α <;> simp [emFieldKN]
    rw [h0]; exact pderiv_const 0 c x
  have hpF_01_0 : ∀ c : Fin 4, pderiv (fun z => emFieldKN a Q z 0 1) c x = 0 := by
    intro c; have h0 : (fun z => emFieldKN a Q z 0 1) = fun _ => 0 := by funext z; simp [emFieldKN]
    rw [h0]; exact pderiv_const 0 c x
  have hpF_10_0 : ∀ c : Fin 4, pderiv (fun z => emFieldKN a Q z 1 0) c x = 0 := by
    intro c; have h0 : (fun z => emFieldKN a Q z 1 0) = fun _ => 0 := by funext z; simp [emFieldKN]
    rw [h0]; exact pderiv_const 0 c x
  have hpF_23_0 : ∀ c : Fin 4, pderiv (fun z => emFieldKN a Q z 2 3) c x = 0 := by
    intro c; have h0 : (fun z => emFieldKN a Q z 2 3) = fun _ => 0 := by funext z; simp [emFieldKN]
    rw [h0]; exact pderiv_const 0 c x
  have hpF_32_0 : ∀ c : Fin 4, pderiv (fun z => emFieldKN a Q z 3 2) c x = 0 := by
    intro c; have h0 : (fun z => emFieldKN a Q z 3 2) = fun _ => 0 := by funext z; simp [emFieldKN]
    rw [h0]; exact pderiv_const 0 c x
  have hbianchi : ∀ μ ν ρ : Fin 4,
      pderiv (fun z => emFieldKN a Q z ν ρ) μ x +
      pderiv (fun z => emFieldKN a Q z ρ μ) ν x +
      pderiv (fun z => emFieldKN a Q z μ ν) ρ x = 0 := by
    intro μ ν ρ
    have hp2_0 : ∀ α β : Fin 4, pderiv (fun z => emFieldKN a Q z α β) 2 x = 0 := fun α β => (hpF_23 α β).1
    have hp3_0 : ∀ α β : Fin 4, pderiv (fun z => emFieldKN a Q z α β) 3 x = 0 := fun α β => (hpF_23 α β).2
    obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
    all_goals obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
    all_goals obtain rfl | rfl | rfl | rfl : ρ = 0 ∨ ρ = 1 ∨ ρ = 2 ∨ ρ = 3 := by fin_cases ρ <;> decide
    all_goals
      simp only [hpF_diag0, hpF_01_0, hpF_10_0, hpF_23_0, hpF_32_0, hp2_0, hp3_0,
        hpF_anti 2 0, hpF_anti 2 1, hpF_anti 3 0, hpF_anti 3 1, hpF_02_1, hpF_03_1,
        add_zero, zero_add]
      try ring
  -- (4) Voss–Weyl divergence ∑_μ ∂_μ (Σ sin θ · F^{μν}) = 0
  have hvw : ∀ ν : Fin 4,
      ∑ μ : Fin 4,
        pderiv (fun z => kerrSigma a (z 0) (z 1) * Real.sin (z 1) *
          emFieldUp (gKN M a Q) (emFieldKN a Q) z μ ν) μ x = 0 := by
    intro ν
    have hcongr : ∀ μ : Fin 4,
        pderiv (fun z => kerrSigma a (z 0) (z 1) * Real.sin (z 1) *
          emFieldUp (gKN M a Q) (emFieldKN a Q) z μ ν) μ x =
        pderiv (fun z => kerrSigma a (z 0) (z 1) * Real.sin (z 1) * knFUp a Q μ ν z) μ x := by
      intro μ
      apply pderiv_congr_nhds
      filter_upwards [(isOpen_knChart M a Q).mem_nhds hch'] with z hz
      rw [emFieldUp_gKN_eq M a Q z hz μ ν]
    simp_rw [hcongr]
    have hd_prod : ∀ μ : Fin 4,
        DifferentiableAt ℝ (fun z => kerrSigma a (z 0) (z 1) * Real.sin (z 1) * knFUp a Q μ ν z) x := by
      intro μ
      have h1 : DifferentiableAt ℝ (fun z : Point 4 => kerrSigma a (z 0) (z 1) * Real.sin (z 1)) x := by
        unfold kerrSigma; fun_prop
      exact h1.mul (diffAt_knFUp a Q x hSig hs μ ν)
    have hp2 : pderiv (fun z => kerrSigma a (z 0) (z 1) * Real.sin (z 1) * knFUp a Q 2 ν z) 2 x = 0 :=
      pderiv_slice_2_zero_72 (hd_prod 2) (fun _ => by simp [knFUp, kerrSigma])
    have hp3 : pderiv (fun z => kerrSigma a (z 0) (z 1) * Real.sin (z 1) * knFUp a Q 3 ν z) 3 x = 0 :=
      pderiv_slice_3_zero_72 (hd_prod 3) (fun _ => by simp [knFUp, kerrSigma])
    rw [Fin.sum_univ_four, hp2, hp3, add_zero, add_zero]
    obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
    · have h0 : (fun z => kerrSigma a (z 0) (z 1) * Real.sin (z 1) * knFUp a Q 0 0 z) = fun _ => 0 := by
        funext z; simp [knFUp]
      have h1 : (fun z => kerrSigma a (z 0) (z 1) * Real.sin (z 1) * knFUp a Q 1 0 z) = fun _ => 0 := by
        funext z; simp [knFUp]
      rw [h0, h1, pderiv_const, pderiv_const, add_zero]
    · have h0 : (fun z => kerrSigma a (z 0) (z 1) * Real.sin (z 1) * knFUp a Q 0 1 z) = fun _ => 0 := by
        funext z; simp [knFUp]
      have h1 : (fun z => kerrSigma a (z 0) (z 1) * Real.sin (z 1) * knFUp a Q 1 1 z) = fun _ => 0 := by
        funext z; simp [knFUp]
      rw [h0, h1, pderiv_const, pderiv_const, add_zero]
    · -- ν = 2: ∂_0 (-Q a s K / Σ²) + ∂_1 (-2 Q r a c / Σ²) = 0
      have h0 : pderiv (fun z => kerrSigma a (z 0) (z 1) * Real.sin (z 1) * knFUp a Q 0 2 z) 0 x =
          -(Q * a * Real.sin (x 1) *
            ((-(2 * x 0) * kerrSigma a (x 0) (x 1) ^ 2 -
              knK a (x 0) (x 1) * (2 * kerrSigma a (x 0) (x 1) * (2 * x 0))) /
              (kerrSigma a (x 0) (x 1) ^ 2) ^ 2)) := by
        refine pderiv_slice_0_72 (hd_prod 0) ?_
        have hrew : (fun r => kerrSigma a r (x 1) * Real.sin (x 1) * knFUp a Q 0 2 ![r, x 1, x 2, x 3]) =ᶠ[nhds (x 0)]
            fun r => -(Q * a * Real.sin (x 1) * (knK a r (x 1) / kerrSigma a r (x 1) ^ 2)) := by
          have hopen : IsOpen {r : ℝ | kerrSigma a r (x 1) ≠ 0} := by
            refine isOpen_ne_fun ?_ continuous_const; unfold kerrSigma; fun_prop
          filter_upwards [hopen.mem_nhds hSig.ne'] with r hrS
          simp only [knFUp, Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
          field_simp [hrS]
        refine HasDerivAt.congr_of_eventuallyEq ?_ hrew
        exact ((hdK_r.div hdSig2_r hS2).const_mul (Q * a * Real.sin (x 1))).neg
      have h1 : pderiv (fun z => kerrSigma a (z 0) (z 1) * Real.sin (z 1) * knFUp a Q 1 2 z) 1 x =
          -(2 * Q * x 0 * a *
            ((-Real.sin (x 1) * kerrSigma a (x 0) (x 1) ^ 2 -
              Real.cos (x 1) * (2 * kerrSigma a (x 0) (x 1) * (-(2 * a ^ 2 * Real.sin (x 1) * Real.cos (x 1))))) /
              (kerrSigma a (x 0) (x 1) ^ 2) ^ 2)) := by
        refine pderiv_slice_1_72 (hd_prod 1) ?_
        have hrew : (fun θ => kerrSigma a (x 0) θ * Real.sin θ * knFUp a Q 1 2 ![x 0, θ, x 2, x 3]) =ᶠ[nhds (x 1)]
            fun θ => -(2 * Q * x 0 * a * (Real.cos θ / kerrSigma a (x 0) θ ^ 2)) := by
          have hopen1 : IsOpen {θ : ℝ | kerrSigma a (x 0) θ ≠ 0} := by
            refine isOpen_ne_fun ?_ continuous_const; unfold kerrSigma; fun_prop
          have hopen2 : IsOpen {θ : ℝ | Real.sin θ ≠ 0} := isOpen_ne_fun Real.continuous_sin continuous_const
          filter_upwards [(hopen1.inter hopen2).mem_nhds ⟨hSig.ne', hs⟩] with θ ⟨hθS, hθs⟩
          change kerrSigma a (x 0) θ ≠ 0 at hθS
          change Real.sin θ ≠ 0 at hθs
          simp only [knFUp, Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
          field_simp [hθS, hθs]
        refine HasDerivAt.congr_of_eventuallyEq ?_ hrew
        exact (((Real.hasDerivAt_cos (x 1)).div hdSig2_t hS2).const_mul (2 * Q * x 0 * a)).neg
      rw [h0, h1]
      field_simp [hSig.ne']
      unfold kerrSigma knK
      ring
    · -- ν = 3: ∂_0 (-Q s (r²+a²) K / Σ²) + ∂_1 (-2 Q r a² s² c / Σ²) = 0
      have h0 : pderiv (fun z => kerrSigma a (z 0) (z 1) * Real.sin (z 1) * knFUp a Q 0 3 z) 0 x =
          -(Q * Real.sin (x 1) *
            (((2 * x 0 * knK a (x 0) (x 1) + (x 0 ^ 2 + a ^ 2) * (-(2 * x 0))) * kerrSigma a (x 0) (x 1) ^ 2 -
              (x 0 ^ 2 + a ^ 2) * knK a (x 0) (x 1) * (2 * kerrSigma a (x 0) (x 1) * (2 * x 0))) /
              (kerrSigma a (x 0) (x 1) ^ 2) ^ 2)) := by
        refine pderiv_slice_0_72 (hd_prod 0) ?_
        have hrew : (fun r => kerrSigma a r (x 1) * Real.sin (x 1) * knFUp a Q 0 3 ![r, x 1, x 2, x 3]) =ᶠ[nhds (x 0)]
            fun r => -(Q * Real.sin (x 1) * ((r ^ 2 + a ^ 2) * knK a r (x 1) / kerrSigma a r (x 1) ^ 2)) := by
          have hopen : IsOpen {r : ℝ | kerrSigma a r (x 1) ≠ 0} := by
            refine isOpen_ne_fun ?_ continuous_const; unfold kerrSigma; fun_prop
          filter_upwards [hopen.mem_nhds hSig.ne'] with r hrS
          simp only [knFUp, Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
          field_simp [hrS]
        refine HasDerivAt.congr_of_eventuallyEq ?_ hrew
        have hr2a2 : HasDerivAt (fun r : ℝ => r ^ 2 + a ^ 2) (2 * x 0) (x 0) := by
          convert ((hasDerivAt_id' (x 0)).pow 2).add (hasDerivAt_const (x 0) (a ^ 2)) using 1; ring
        convert (((hr2a2.mul hdK_r).div hdSig2_r hS2).const_mul (Q * Real.sin (x 1))).neg using 1
      have h1 : pderiv (fun z => kerrSigma a (z 0) (z 1) * Real.sin (z 1) * knFUp a Q 1 3 z) 1 x =
          -(2 * Q * x 0 * a ^ 2 *
            (((2 * Real.sin (x 1) * Real.cos (x 1) ^ 2 - Real.sin (x 1) ^ 3) * kerrSigma a (x 0) (x 1) ^ 2 -
              Real.sin (x 1) ^ 2 * Real.cos (x 1) *
                (2 * kerrSigma a (x 0) (x 1) * (-(2 * a ^ 2 * Real.sin (x 1) * Real.cos (x 1))))) /
              (kerrSigma a (x 0) (x 1) ^ 2) ^ 2)) := by
        refine pderiv_slice_1_72 (hd_prod 1) ?_
        have hrew : (fun θ => kerrSigma a (x 0) θ * Real.sin θ * knFUp a Q 1 3 ![x 0, θ, x 2, x 3]) =ᶠ[nhds (x 1)]
            fun θ => -(2 * Q * x 0 * a ^ 2 * (Real.sin θ ^ 2 * Real.cos θ / kerrSigma a (x 0) θ ^ 2)) := by
          have hopen : IsOpen {θ : ℝ | kerrSigma a (x 0) θ ≠ 0} := by
            refine isOpen_ne_fun ?_ continuous_const; unfold kerrSigma; fun_prop
          filter_upwards [hopen.mem_nhds hSig.ne'] with θ hθS
          simp only [knFUp, Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
          field_simp [hθS]
        refine HasDerivAt.congr_of_eventuallyEq ?_ hrew
        have hs2c : HasDerivAt (fun θ => Real.sin θ ^ 2 * Real.cos θ)
            (2 * Real.sin (x 1) * Real.cos (x 1) ^ 2 - Real.sin (x 1) ^ 3) (x 1) := by
          convert hds2_t.mul (Real.hasDerivAt_cos (x 1)) using 1; ring
        convert ((hs2c.div hdSig2_t hS2).const_mul (2 * Q * x 0 * a ^ 2)).neg using 1
      rw [h0, h1]
      field_simp [hSig.ne']
      unfold kerrSigma knK
      ring_nf
      simp only [hs3, hs2]
      ring
  -- (5) Full Christoffel covariant divergence ∇_μ F^{μν} = 0
  have hcov : ∀ ν : Fin 4,
      ∑ μ : Fin 4,
        (pderiv (fun z => emFieldUp (gKN M a Q) (emFieldKN a Q) z μ ν) μ x +
          ∑ α : Fin 4, christoffel2 (gKN M a Q) μ α μ x * emFieldUp (gKN M a Q) (emFieldKN a Q) x α ν +
          ∑ α : Fin 4, christoffel2 (gKN M a Q) μ α ν x * emFieldUp (gKN M a Q) (emFieldKN a Q) x μ α) = 0 := by
    intro ν
    have hcongr_F : ∀ μ : Fin 4,
        pderiv (fun z => emFieldUp (gKN M a Q) (emFieldKN a Q) z μ ν) μ x =
        pderiv (knFUp a Q μ ν) μ x := by
      intro μ
      apply pderiv_congr_nhds
      filter_upwards [(isOpen_knChart M a Q).mem_nhds hch'] with z hz
      exact emFieldUp_gKN_eq M a Q z hz μ ν
    simp_rw [hcongr_F, emFieldUp_gKN_eq M a Q x hch', christoffel2_gKN_eq M a Q x hch']
    have hanti_sum : (∑ μ : Fin 4, ∑ α : Fin 4, knChr M a Q μ α ν x * knFUp a Q μ α x) = 0 := by
      have hpair : ∀ μ α : Fin 4, knChr M a Q μ α ν x * knFUp a Q μ α x +
          knChr M a Q α μ ν x * knFUp a Q α μ x = 0 := by
        intro μ α
        rw [knChr_sym M a Q α μ ν x, knFUp_anti a Q α μ x]; ring
      have h2 : 2 * (∑ μ : Fin 4, ∑ α : Fin 4, knChr M a Q μ α ν x * knFUp a Q μ α x) = 0 := by
        have hswap : (∑ μ : Fin 4, ∑ α : Fin 4, knChr M a Q μ α ν x * knFUp a Q μ α x) =
            ∑ μ : Fin 4, ∑ α : Fin 4, knChr M a Q α μ ν x * knFUp a Q α μ x := by
          rw [Finset.sum_comm]
        calc 2 * (∑ μ : Fin 4, ∑ α : Fin 4, knChr M a Q μ α ν x * knFUp a Q μ α x)
            = (∑ μ : Fin 4, ∑ α : Fin 4, knChr M a Q μ α ν x * knFUp a Q μ α x) +
              (∑ μ : Fin 4, ∑ α : Fin 4, knChr M a Q α μ ν x * knFUp a Q α μ x) := by rw [← hswap]; ring
          _ = ∑ μ : Fin 4, ∑ α : Fin 4,
                (knChr M a Q μ α ν x * knFUp a Q μ α x + knChr M a Q α μ ν x * knFUp a Q α μ x) := by
              simp only [← Finset.sum_add_distrib]
          _ = 0 := by simp [hpair]
      linarith
    have htr_sum : (∑ μ : Fin 4, ∑ α : Fin 4, knChr M a Q μ α μ x * knFUp a Q α ν x) =
        ∑ α : Fin 4, knTr a α x * knFUp a Q α ν x := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [← Finset.sum_mul]
      congr 1
      calc ∑ μ : Fin 4, knChr M a Q μ α μ x
          = ∑ μ : Fin 4, knChr M a Q α μ μ x := Finset.sum_congr rfl fun μ _ => knChr_sym M a Q μ α μ x
        _ = knTr a α x := sum_knChr_trace M a Q x hch' α
    have hsplit : (∑ μ : Fin 4,
          (pderiv (knFUp a Q μ ν) μ x +
            ∑ α : Fin 4, knChr M a Q μ α μ x * knFUp a Q α ν x +
            ∑ α : Fin 4, knChr M a Q μ α ν x * knFUp a Q μ α x)) =
        (∑ μ : Fin 4, pderiv (knFUp a Q μ ν) μ x) +
        (∑ μ : Fin 4, ∑ α : Fin 4, knChr M a Q μ α μ x * knFUp a Q α ν x) +
        (∑ μ : Fin 4, ∑ α : Fin 4, knChr M a Q μ α ν x * knFUp a Q μ α x) := by
      simp only [Finset.sum_add_distrib]
    rw [hsplit, hanti_sum, add_zero, htr_sum, ← Finset.sum_add_distrib]
    have hW_d : DifferentiableAt ℝ (fun z : Point 4 => kerrSigma a (z 0) (z 1) * Real.sin (z 1)) x := by
      unfold kerrSigma; fun_prop
    have hpW : ∀ μ : Fin 4,
        pderiv (fun z : Point 4 => kerrSigma a (z 0) (z 1) * Real.sin (z 1)) μ x =
          (kerrSigma a (x 0) (x 1) * Real.sin (x 1)) * knTr a μ x := by
      intro μ
      obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
      · rw [pderiv_slice_0_72 hW_d (hdSig_r.mul_const (Real.sin (x 1)))]
        simp only [knTr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, ite_true]
        field_simp [hSig.ne']
      · rw [pderiv_slice_1_72 hW_d (hdSig_t.mul (Real.hasDerivAt_sin (x 1)))]
        simp only [knTr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Fin.reduceEq, ite_true, ite_false]
        field_simp [hSig.ne', hs]
      · rw [pderiv_slice_2_zero_72 hW_d (fun _ => by simp [kerrSigma])]; simp [knTr]
      · rw [pderiv_slice_3_zero_72 hW_d (fun _ => by simp [kerrSigma])]; simp [knTr]
    have hW_ne : kerrSigma a (x 0) (x 1) * Real.sin (x 1) ≠ 0 := mul_ne_zero hSig.ne' hs
    have hvw' : (kerrSigma a (x 0) (x 1) * Real.sin (x 1)) *
        (∑ μ : Fin 4, (pderiv (knFUp a Q μ ν) μ x + knTr a μ x * knFUp a Q μ ν x)) = 0 := by
      rw [Finset.mul_sum]
      have hterm : ∀ μ : Fin 4,
          (kerrSigma a (x 0) (x 1) * Real.sin (x 1)) *
              (pderiv (knFUp a Q μ ν) μ x + knTr a μ x * knFUp a Q μ ν x) =
            pderiv (fun z => kerrSigma a (z 0) (z 1) * Real.sin (z 1) *
              emFieldUp (gKN M a Q) (emFieldKN a Q) z μ ν) μ x := by
        intro μ
        have hc : pderiv (fun z => kerrSigma a (z 0) (z 1) * Real.sin (z 1) *
              emFieldUp (gKN M a Q) (emFieldKN a Q) z μ ν) μ x =
            pderiv (fun z => kerrSigma a (z 0) (z 1) * Real.sin (z 1) * knFUp a Q μ ν z) μ x := by
          apply pderiv_congr_nhds
          filter_upwards [(isOpen_knChart M a Q).mem_nhds hch'] with z hz
          rw [emFieldUp_gKN_eq M a Q z hz μ ν]
        rw [hc, pderiv_mul_at72 hW_d (diffAt_knFUp a Q x hSig hs μ ν), hpW μ]
        ring
      simp_rw [hterm]
      exact hvw ν
    exact (mul_eq_zero.mp hvw').resolve_left hW_ne
  exact ⟨hanti, hext, hbianchi, hvw, hcov⟩

/-! ## 5. Closed-form electromagnetic stress-energy tensor `8 π T^{EM}_{μν}` & trace-freeness -/

private noncomputable def knStress8Pi (M a Q : ℝ) (μ ν : Fin 4) (x : Point 4) : ℝ :=
  let r := x 0
  let s := Real.sin (x 1)
  let Sig := kerrSigma a r (x 1)
  let Δ := knDelta M a Q r
  let r2a2 := r ^ 2 + a ^ 2
  if μ = 0 ∧ ν = 0 then -(Q ^ 2 / (Sig * Δ))
  else if μ = 1 ∧ ν = 1 then Q ^ 2 / Sig
  else if μ = 3 ∧ ν = 3 then Q ^ 2 * (Δ + a ^ 2 * s ^ 2) / Sig ^ 3
  else if (μ = 2 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 2) then -(Q ^ 2 * a * s ^ 2 * (r2a2 + Δ) / Sig ^ 3)
  else if μ = 2 ∧ ν = 2 then Q ^ 2 * s ^ 2 * (r2a2 ^ 2 + a ^ 2 * Δ * s ^ 2) / Sig ^ 3
  else 0

private lemma kn_F_contract (M a Q : ℝ) (x : Point 4) (hch : knChart M a Q x) :
    (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
      invMetric (gKN M a Q) x α γ * invMetric (gKN M a Q) x β δ *
        emFieldKN a Q x α β * emFieldKN a Q x γ δ) =
    -(2 * Q ^ 2 * (x 0 ^ 4 - 6 * x 0 ^ 2 * a ^ 2 * Real.cos (x 1) ^ 2 + a ^ 4 * Real.cos (x 1) ^ 4) /
      kerrSigma a (x 0) (x 1) ^ 4) := by
  have hrewrite : (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
        invMetric (gKN M a Q) x α γ * invMetric (gKN M a Q) x β δ *
          emFieldKN a Q x α β * emFieldKN a Q x γ δ) =
      ∑ α : Fin 4, ∑ β : Fin 4, emFieldKN a Q x α β * knFUp a Q α β x := by
    refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
    rw [← emFieldUp_gKN_eq M a Q x hch α β]
    unfold emFieldUp
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun γ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun δ _ => ?_
    ring
  rw [hrewrite]
  rcases hch with ⟨hSig, _hDel, hs⟩
  have hs2 : Real.sin (x 1) ^ 2 = 1 - Real.cos (x 1) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (x 1)]
  simp only [Fin.sum_univ_four, emFieldKN, knFUp, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons, Matrix.empty_val', Fin.reduceEq,
    and_self, and_false, false_and, and_true, true_and, ite_true, ite_false,
    zero_mul, mul_zero, add_zero, zero_add]
  field_simp [hSig.ne', hs]
  simp only [kerrSigma, knK]
  ring_nf
  simp only [hs2]
  ring

private lemma eightPi_emStress_eq (M a Q : ℝ) (x : Point 4) (hch : knChart M a Q x) (μ ν : Fin 4) :
    8 * Real.pi * emStressTensor (gKN M a Q) (emFieldKN a Q) x μ ν = knStress8Pi M a Q μ ν x := by
  have hinv := invMetric_gKN M a Q x hch
  have hcon := kn_F_contract M a Q x hch
  rcases hch with ⟨hSig, hDel, hs⟩
  rcases kn_sin_pow_reduce (x 1) with ⟨hs2, hs3, hs4, hs5, hs6, _, _, _, _, _, _, _, _⟩
  unfold emStressTensor
  rw [hcon, hinv]
  have hpi : 8 * Real.pi * (1 / (4 * Real.pi)) = 2 := by field_simp [Real.pi_pos.ne']; ring
  rw [← mul_assoc, hpi]
  obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
  all_goals
    simp only [Fin.sum_univ_four, gKN, gKNInv, emFieldKN, knStress8Pi, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons, Matrix.empty_val', Fin.reduceEq,
      and_self, and_false, false_and, and_true, true_and, or_false, false_or, true_or, or_true,
      ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]
  all_goals
    field_simp [hSig.ne', hDel, hs]
    try simp only [knA, kerrSigma, knDelta, knRho]
    try ring_nf
    try simp only [hs6, hs5, hs4, hs3, hs2]
    try ring

/-! ## 6. Exact Ricci tensor reduction & all 16 Kerr–Newman Einstein–Maxwell equations -/

private lemma ricci_gKN_formula (M a Q : ℝ) (x : Point 4) (hch : knChart M a Q x) (μ ν : Fin 4) :
    ricci (gKN M a Q) x μ ν =
      -pderiv (knChr M a Q μ ν 0) 0 x - pderiv (knChr M a Q μ ν 1) 1 x + pderiv (knTr a μ) ν x +
        (∑ ρ : Fin 4, ∑ α : Fin 4, knChr M a Q μ ρ α x * knChr M a Q α ν ρ x) -
        (knChr M a Q μ ν 0 x * knTr a 0 x + knChr M a Q μ ν 1 x * knTr a 1 x) := by
  unfold ricci riemann
  simp_rw [pderiv_christoffel2_gKN_eq M a Q x hch, christoffel2_gKN_eq M a Q x hch]
  have h1 : (∑ ρ : Fin 4, (-pderiv (knChr M a Q μ ν ρ) ρ x + pderiv (knChr M a Q μ ρ ρ) ν x +
        ∑ α : Fin 4, knChr M a Q μ ρ α x * knChr M a Q α ν ρ x -
        ∑ α : Fin 4, knChr M a Q μ ν α x * knChr M a Q α ρ ρ x)) =
      -(∑ ρ : Fin 4, pderiv (knChr M a Q μ ν ρ) ρ x) + (∑ ρ : Fin 4, pderiv (knChr M a Q μ ρ ρ) ν x) +
      (∑ ρ : Fin 4, ∑ α : Fin 4, knChr M a Q μ ρ α x * knChr M a Q α ν ρ x) -
      (∑ α : Fin 4, knChr M a Q μ ν α x * ∑ ρ : Fin 4, knChr M a Q α ρ ρ x) := by
    simp only [Fin.sum_univ_four]; ring
  rw [h1, sum_pderiv_knChr_trace M a Q x hch μ ν]
  have h23 := pderiv_knChr_indep23 M a Q x hch μ ν 2
  have h33 := pderiv_knChr_indep23 M a Q x hch μ ν 3
  have htr : ∀ α : Fin 4, (∑ ρ : Fin 4, knChr M a Q α ρ ρ x) = knTr a α x :=
    fun α => sum_knChr_trace M a Q x hch α
  simp_rw [htr]
  have htr2 : knTr a 2 x = 0 := by simp [knTr]
  have htr3 : knTr a 3 x = 0 := by simp [knTr]
  simp only [Fin.sum_univ_four, h23.1, h33.2, htr2, htr3, mul_zero, add_zero]
  ring

private lemma kn_trace_derivs (M a Q : ℝ) (x : Point 4) (hch : knChart M a Q x) :
    let r := x 0
    let s := Real.sin (x 1)
    let c := Real.cos (x 1)
    let Sig := kerrSigma a r (x 1)
    let d1Sig := -(2 * a ^ 2 * s * c)
    pderiv (knTr a 0) 0 x = 2 * (Sig - 2 * r ^ 2) / Sig ^ 2 ∧
    pderiv (knTr a 0) 1 x = -(2 * r * d1Sig / Sig ^ 2) ∧
    pderiv (knTr a 1) 0 x = 4 * r * a ^ 2 * s * c / Sig ^ 2 ∧
    pderiv (knTr a 1) 1 x = -(2 * a ^ 2 * ((c ^ 2 - s ^ 2) * Sig - s * c * d1Sig) / Sig ^ 2) - 1 / s ^ 2 ∧
    (∀ μ : Fin 4, pderiv (knTr a μ) 2 x = 0 ∧ pderiv (knTr a μ) 3 x = 0) ∧
    (∀ ν : Fin 4, pderiv (knTr a 2) ν x = 0 ∧ pderiv (knTr a 3) ν x = 0) := by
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
  have hd_tr0 : DifferentiableAt ℝ (knTr a 0) x := by
    have hfn : knTr a 0 = fun z => 2 * z 0 / kerrSigma a (z 0) (z 1) := by funext z; simp [knTr]
    rw [hfn]; fun_prop (disch := assumption)
  have hd_tr1 : DifferentiableAt ℝ (knTr a 1) x := by
    have hfn : knTr a 1 = fun z => -(2 * a ^ 2 * Real.sin (z 1) * Real.cos (z 1) / kerrSigma a (z 0) (z 1)) +
        Real.cos (z 1) / Real.sin (z 1) := by funext z; simp [knTr]
    rw [hfn]; fun_prop (disch := assumption)
  have htr2_eq : knTr a 2 = fun _ => (0 : ℝ) := by funext z; simp [knTr]
  have htr3_eq : knTr a 3 = fun _ => (0 : ℝ) := by funext z; simp [knTr]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact pderiv_slice_0_72 hd_tr0 (by
      have hrew : (fun r => knTr a 0 ![r, x 1, x 2, x 3]) = fun r => 2 * r / kerrSigma a r (x 1) := by
        funext r; simp [knTr]
      rw [hrew]; convert ((hasDerivAt_id' (x 0)).const_mul 2).div hdSig_r hSig.ne' using 1
      field_simp [hSig.ne'])
  · exact pderiv_slice_1_72 hd_tr0 (by
      have hrew : (fun θ => knTr a 0 ![x 0, θ, x 2, x 3]) = fun θ => 2 * x 0 / kerrSigma a (x 0) θ := by
        funext θ; simp [knTr]
      rw [hrew]; convert (hasDerivAt_const (x 1) (2 * x 0)).div hdSig_t hSig.ne' using 1
      field_simp [hSig.ne']; try ring)
  · exact pderiv_slice_0_72 hd_tr1 (by
      have hrew : (fun r => knTr a 1 ![r, x 1, x 2, x 3]) =
          fun r => -(2 * a ^ 2 * Real.sin (x 1) * Real.cos (x 1) / kerrSigma a r (x 1)) +
            Real.cos (x 1) / Real.sin (x 1) := by funext r; simp [knTr]
      rw [hrew]
      convert ((hasDerivAt_const (x 0) (2 * a ^ 2 * Real.sin (x 1) * Real.cos (x 1))).div hdSig_r hSig.ne').neg.add
        (hasDerivAt_const (x 0) (Real.cos (x 1) / Real.sin (x 1))) using 1
      field_simp [hSig.ne']; try ring)
  · exact pderiv_slice_1_72 hd_tr1 (by
      have hrew : (fun θ => knTr a 1 ![x 0, θ, x 2, x 3]) =
          fun θ => -((2 * a ^ 2) * (Real.sin θ * Real.cos θ) / kerrSigma a (x 0) θ) +
            Real.cos θ / Real.sin θ := by funext θ; simp [knTr]; ring
      rw [hrew]
      convert ((hd_sc.const_mul (2 * a ^ 2)).div hdSig_t hSig.ne').neg.add hd_cot using 1
      field_simp [hSig.ne', hs]; try ring)
  · intro μ
    obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
    · exact ⟨pderiv_slice_2_zero_72 hd_tr0 (fun _ => by simp [knTr]),
        pderiv_slice_3_zero_72 hd_tr0 (fun _ => by simp [knTr])⟩
    · exact ⟨pderiv_slice_2_zero_72 hd_tr1 (fun _ => by simp [knTr]),
        pderiv_slice_3_zero_72 hd_tr1 (fun _ => by simp [knTr])⟩
    · rw [htr2_eq]; exact ⟨pderiv_const 0 2 x, pderiv_const 0 3 x⟩
    · rw [htr3_eq]; exact ⟨pderiv_const 0 2 x, pderiv_const 0 3 x⟩
  · intro ν
    rw [htr2_eq, htr3_eq]
    exact ⟨pderiv_const 0 ν x, pderiv_const 0 ν x⟩

private lemma kn_chr_derivs_pair (M a Q : ℝ) (x : Point 4) (hch : knChart M a Q x) :
    let r := x 0
    let s := Real.sin (x 1)
    let c := Real.cos (x 1)
    let Sig := kerrSigma a r (x 1)
    let Δ := knDelta M a Q r
    let A := knA M a Q r (x 1)
    let ρ := knRho M Q r
    let P := knP M a Q r (x 1)
    let r2a2 := r ^ 2 + a ^ 2
    let d0Sig := 2 * r
    let d1Sig := -(2 * a ^ 2 * s * c)
    let d0Δ := 2 * (r - M)
    let d0P := -ρ
    let d1A := -(2 * a ^ 2 * Δ * s * c)
    let P221 := A * Sig + ρ * a ^ 2 * r2a2 * s ^ 2
    let d1P221 := d1A * Sig + A * d1Sig + 2 * ρ * a ^ 2 * r2a2 * s * c
    pderiv (knChr M a Q 0 0 0) 0 x = (Sig - 2 * r ^ 2) / Sig ^ 2 - (Δ - 2 * (r - M) ^ 2) / Δ ^ 2 ∧
    pderiv (knChr M a Q 0 0 1) 1 x = a ^ 2 * ((c ^ 2 - s ^ 2) * Sig - s * c * d1Sig) / (Sig ^ 2 * Δ) ∧
    pderiv (knChr M a Q 0 1 0) 0 x = 2 * r * a ^ 2 * s * c / Sig ^ 2 ∧
    pderiv (knChr M a Q 0 1 1) 1 x = -(r * d1Sig / Sig ^ 2) ∧
    pderiv (knChr M a Q 1 1 0) 0 x = -(((Δ + r * d0Δ) * Sig - r * Δ * d0Sig) / Sig ^ 2) ∧
    pderiv (knChr M a Q 1 1 1) 1 x = -(a ^ 2 * ((c ^ 2 - s ^ 2) * Sig - s * c * d1Sig) / Sig ^ 2) ∧
    pderiv (knChr M a Q 3 3 0) 0 x = -(((d0Δ * P + Δ * d0P) * Sig - 3 * Δ * P * d0Sig) / Sig ^ 4) ∧
    pderiv (knChr M a Q 3 3 1) 1 x = -(ρ * a ^ 2 * ((c ^ 2 - s ^ 2) * Sig - 3 * s * c * d1Sig) / Sig ^ 4) ∧
    pderiv (knChr M a Q 2 3 0) 0 x = a * s ^ 2 * ((d0Δ * P + Δ * d0P) * Sig - 3 * Δ * P * d0Sig) / Sig ^ 4 ∧
    pderiv (knChr M a Q 2 3 1) 1 x = ρ * a * r2a2 * ((c ^ 2 - s ^ 2) * Sig - 3 * s * c * d1Sig) / Sig ^ 4 ∧
    pderiv (knChr M a Q 2 2 0) 0 x = -(s ^ 2 * (((Δ + r * d0Δ) * Sig - r * Δ * d0Sig) / Sig ^ 2 +
      a ^ 2 * s ^ 2 * ((d0Δ * P + Δ * d0P) * Sig - 3 * Δ * P * d0Sig) / Sig ^ 4)) ∧
    pderiv (knChr M a Q 2 2 1) 1 x = -((((c ^ 2 - s ^ 2) * P221 + s * c * d1P221) * Sig - 3 * s * c * P221 * d1Sig) / Sig ^ 4) := by
  rcases hch with ⟨hSig, hDel, hs⟩
  have hch' : knChart M a Q x := ⟨hSig, hDel, hs⟩
  have hdSig_r : HasDerivAt (fun r => kerrSigma a r (x 1)) (2 * x 0) (x 0) := by
    unfold kerrSigma
    convert ((hasDerivAt_id' (x 0)).pow 2).add (hasDerivAt_const (x 0) (a ^ 2 * Real.cos (x 1) ^ 2)) using 1; ring
  have hdSig_t : HasDerivAt (fun θ => kerrSigma a (x 0) θ) (-(2 * a ^ 2 * Real.sin (x 1) * Real.cos (x 1))) (x 1) := by
    unfold kerrSigma
    have hcos2 : HasDerivAt (fun θ => Real.cos θ ^ 2) (2 * Real.cos (x 1) * (-Real.sin (x 1))) (x 1) := by
      convert (Real.hasDerivAt_cos (x 1)).pow 2 using 1; ring
    convert (hasDerivAt_const (x 1) (x 0 ^ 2)).add (hcos2.const_mul (a ^ 2)) using 1; ring
  have hdDel_r : HasDerivAt (fun r => knDelta M a Q r) (2 * (x 0 - M)) (x 0) := by
    unfold knDelta
    convert ((((hasDerivAt_id' (x 0)).pow 2).sub ((hasDerivAt_id' (x 0)).const_mul (2 * M))).add
      (hasDerivAt_const (x 0) (a ^ 2))).add (hasDerivAt_const (x 0) (Q ^ 2)) using 1; ring
  have hdP_r : HasDerivAt (fun r => knP M a Q r (x 1)) (-knRho M Q (x 0)) (x 0) := by
    unfold knP knRho
    have h1 : HasDerivAt (fun r : ℝ => a ^ 2 * Real.cos (x 1) ^ 2 - r ^ 2) (-(2 * x 0)) (x 0) := by
      convert (hasDerivAt_const (x 0) (a ^ 2 * Real.cos (x 1) ^ 2)).sub ((hasDerivAt_id' (x 0)).pow 2) using 1; ring
    convert (h1.const_mul M).add ((hasDerivAt_id' (x 0)).mul_const (Q ^ 2)) using 1; ring
  have hd_sc : HasDerivAt (fun θ => Real.sin θ * Real.cos θ) (Real.cos (x 1) ^ 2 - Real.sin (x 1) ^ 2) (x 1) := by
    convert (Real.hasDerivAt_sin (x 1)).mul (Real.hasDerivAt_cos (x 1)) using 1; ring
  have hd_s2 : HasDerivAt (fun θ => Real.sin θ ^ 2) (2 * Real.sin (x 1) * Real.cos (x 1)) (x 1) := by
    convert (Real.hasDerivAt_sin (x 1)).pow 2 using 1; ring
  have hdA_t : HasDerivAt (fun θ => knA M a Q (x 0) θ)
      (-(2 * a ^ 2 * knDelta M a Q (x 0) * Real.sin (x 1) * Real.cos (x 1))) (x 1) := by
    unfold knA
    convert (hasDerivAt_const (x 1) ((x 0 ^ 2 + a ^ 2) ^ 2)).sub
      (hd_s2.const_mul (a ^ 2 * knDelta M a Q (x 0))) using 1; ring
  have hdSig3_r : HasDerivAt (fun r => kerrSigma a r (x 1) ^ 3)
      (3 * kerrSigma a (x 0) (x 1) ^ 2 * (2 * x 0)) (x 0) := by
    convert hdSig_r.pow 3 using 1
  have hdSig3_t : HasDerivAt (fun θ => kerrSigma a (x 0) θ ^ 3)
      (3 * kerrSigma a (x 0) (x 1) ^ 2 * (-(2 * a ^ 2 * Real.sin (x 1) * Real.cos (x 1)))) (x 1) := by
    convert hdSig_t.pow 3 using 1
  have hdDP_Sig3 : HasDerivAt (fun r => knDelta M a Q r * knP M a Q r (x 1) / kerrSigma a r (x 1) ^ 3)
      (((2 * (x 0 - M) * knP M a Q (x 0) (x 1) + knDelta M a Q (x 0) * (-knRho M Q (x 0))) * kerrSigma a (x 0) (x 1) -
        3 * knDelta M a Q (x 0) * knP M a Q (x 0) (x 1) * (2 * x 0)) / kerrSigma a (x 0) (x 1) ^ 4) (x 0) := by
    convert (hdDel_r.mul hdP_r).div hdSig3_r (pow_ne_zero 3 hSig.ne') using 1
    dsimp only [Pi.mul_apply]; field_simp [hSig.ne']
  have hd_sc_Sig3 : HasDerivAt (fun θ => Real.sin θ * Real.cos θ / kerrSigma a (x 0) θ ^ 3)
      (((Real.cos (x 1) ^ 2 - Real.sin (x 1) ^ 2) * kerrSigma a (x 0) (x 1) -
        3 * Real.sin (x 1) * Real.cos (x 1) * (-(2 * a ^ 2 * Real.sin (x 1) * Real.cos (x 1)))) /
        kerrSigma a (x 0) (x 1) ^ 4) (x 1) := by
    convert hd_sc.div hdSig3_t (pow_ne_zero 3 hSig.ne') using 1
    field_simp [hSig.ne']
  have hd_rDel_Sig : HasDerivAt (fun r => r * knDelta M a Q r / kerrSigma a r (x 1))
      (((knDelta M a Q (x 0) + x 0 * (2 * (x 0 - M))) * kerrSigma a (x 0) (x 1) -
        x 0 * knDelta M a Q (x 0) * (2 * x 0)) / kerrSigma a (x 0) (x 1) ^ 2) (x 0) := by
    convert ((hasDerivAt_id' (x 0)).mul hdDel_r).div hdSig_r hSig.ne' using 1
    dsimp only [Pi.mul_apply]; field_simp [hSig.ne']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact pderiv_slice_0_72 (diffAt_knChr M a Q x hch' 0 0 0) (by
      have hrew : (fun r => knChr M a Q 0 0 0 ![r, x 1, x 2, x 3]) =
          fun r => r / kerrSigma a r (x 1) - (r - M) / knDelta M a Q r := by funext r; simp [knChr]
      rw [hrew]
      have h1 := (hasDerivAt_id' (x 0)).div hdSig_r hSig.ne'
      have h2 := ((hasDerivAt_id' (x 0)).sub_const M).div hdDel_r hDel
      convert h1.sub h2 using 1
      field_simp [hSig.ne', hDel])
  · exact pderiv_slice_1_72 (diffAt_knChr M a Q x hch' 0 0 1) (by
      have hrew : (fun θ => knChr M a Q 0 0 1 ![x 0, θ, x 2, x 3]) =
          fun θ => (a ^ 2 / knDelta M a Q (x 0)) * (Real.sin θ * Real.cos θ / kerrSigma a (x 0) θ) := by
        funext θ; simp [knChr]; ring
      rw [hrew]
      convert (hd_sc.div hdSig_t hSig.ne').const_mul (a ^ 2 / knDelta M a Q (x 0)) using 1
      field_simp [hSig.ne', hDel])
  · exact pderiv_slice_0_72 (diffAt_knChr M a Q x hch' 0 1 0) (by
      have hrew : (fun r => knChr M a Q 0 1 0 ![r, x 1, x 2, x 3]) =
          fun r => -(a ^ 2 * Real.sin (x 1) * Real.cos (x 1) / kerrSigma a r (x 1)) := by funext r; simp [knChr]
      rw [hrew]
      convert ((hasDerivAt_const (x 0) (a ^ 2 * Real.sin (x 1) * Real.cos (x 1))).div hdSig_r hSig.ne').neg using 1
      field_simp [hSig.ne']; ring)
  · exact pderiv_slice_1_72 (diffAt_knChr M a Q x hch' 0 1 1) (by
      have hrew : (fun θ => knChr M a Q 0 1 1 ![x 0, θ, x 2, x 3]) =
          fun θ => x 0 / kerrSigma a (x 0) θ := by funext θ; simp [knChr]
      rw [hrew]
      convert (hasDerivAt_const (x 1) (x 0)).div hdSig_t hSig.ne' using 1
      field_simp [hSig.ne']; ring)
  · exact pderiv_slice_0_72 (diffAt_knChr M a Q x hch' 1 1 0) (by
      have hrew : (fun r => knChr M a Q 1 1 0 ![r, x 1, x 2, x 3]) =
          fun r => -(r * knDelta M a Q r / kerrSigma a r (x 1)) := by funext r; simp [knChr]
      rw [hrew]; exact hd_rDel_Sig.neg)
  · exact pderiv_slice_1_72 (diffAt_knChr M a Q x hch' 1 1 1) (by
      have hrew : (fun θ => knChr M a Q 1 1 1 ![x 0, θ, x 2, x 3]) =
          fun θ => -(a ^ 2 * (Real.sin θ * Real.cos θ / kerrSigma a (x 0) θ)) := by funext θ; simp [knChr]; ring
      rw [hrew]
      convert ((hd_sc.div hdSig_t hSig.ne').const_mul (a ^ 2)).neg using 1
      field_simp [hSig.ne'])
  · exact pderiv_slice_0_72 (diffAt_knChr M a Q x hch' 3 3 0) (by
      have hrew : (fun r => knChr M a Q 3 3 0 ![r, x 1, x 2, x 3]) =
          fun r => -(knDelta M a Q r * knP M a Q r (x 1) / kerrSigma a r (x 1) ^ 3) := by
        funext r; simp [knChr]
      rw [hrew]; exact hdDP_Sig3.neg)
  · exact pderiv_slice_1_72 (diffAt_knChr M a Q x hch' 3 3 1) (by
      have hrew : (fun θ => knChr M a Q 3 3 1 ![x 0, θ, x 2, x 3]) =
          fun θ => -((knRho M Q (x 0) * a ^ 2) * (Real.sin θ * Real.cos θ / kerrSigma a (x 0) θ ^ 3)) := by
        funext θ; simp [knChr]; ring
      rw [hrew]; convert (hd_sc_Sig3.const_mul (knRho M Q (x 0) * a ^ 2)).neg using 1; ring)
  · exact pderiv_slice_0_72 (diffAt_knChr M a Q x hch' 2 3 0) (by
      have hrew : (fun r => knChr M a Q 2 3 0 ![r, x 1, x 2, x 3]) =
          fun r => (a * Real.sin (x 1) ^ 2) * (knDelta M a Q r * knP M a Q r (x 1) / kerrSigma a r (x 1) ^ 3) := by
        funext r; simp [knChr]; ring
      rw [hrew]; convert hdDP_Sig3.const_mul (a * Real.sin (x 1) ^ 2) using 1; ring)
  · exact pderiv_slice_1_72 (diffAt_knChr M a Q x hch' 2 3 1) (by
      have hrew : (fun θ => knChr M a Q 2 3 1 ![x 0, θ, x 2, x 3]) =
          fun θ => (knRho M Q (x 0) * a * (x 0 ^ 2 + a ^ 2)) * (Real.sin θ * Real.cos θ / kerrSigma a (x 0) θ ^ 3) := by
        funext θ; simp [knChr]; ring
      rw [hrew]; convert hd_sc_Sig3.const_mul (knRho M Q (x 0) * a * (x 0 ^ 2 + a ^ 2)) using 1; ring)
  · exact pderiv_slice_0_72 (diffAt_knChr M a Q x hch' 2 2 0) (by
      have hrew : (fun r => knChr M a Q 2 2 0 ![r, x 1, x 2, x 3]) =ᶠ[nhds (x 0)]
          fun r => -(Real.sin (x 1) ^ 2 * (r * knDelta M a Q r / kerrSigma a r (x 1) +
            a ^ 2 * Real.sin (x 1) ^ 2 * (knDelta M a Q r * knP M a Q r (x 1) / kerrSigma a r (x 1) ^ 3))) := by
        have hopen : IsOpen {r : ℝ | kerrSigma a r (x 1) ≠ 0} := by
          refine isOpen_ne_fun ?_ continuous_const; unfold kerrSigma; fun_prop
        filter_upwards [hopen.mem_nhds hSig.ne'] with r hrS
        simp only [knChr, Fin.reduceEq, and_self, and_false, false_and, and_true, true_and,
          or_false, false_or, ite_true, ite_false,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.tail_cons]
        field_simp [hrS]
      refine HasDerivAt.congr_of_eventuallyEq ?_ hrew
      convert ((hd_rDel_Sig.add (hdDP_Sig3.const_mul (a ^ 2 * Real.sin (x 1) ^ 2))).const_mul (Real.sin (x 1) ^ 2)).neg using 1
      ring)
  · exact pderiv_slice_1_72 (diffAt_knChr M a Q x hch' 2 2 1) (by
      have hrew : (fun θ => knChr M a Q 2 2 1 ![x 0, θ, x 2, x 3]) =
          fun θ => -((Real.sin θ * Real.cos θ *
            (knA M a Q (x 0) θ * kerrSigma a (x 0) θ +
              knRho M Q (x 0) * a ^ 2 * (x 0 ^ 2 + a ^ 2) * Real.sin θ ^ 2)) / kerrSigma a (x 0) θ ^ 3) := by
        funext θ; simp [knChr]
      rw [hrew]
      have hdP2 : HasDerivAt (fun θ => knA M a Q (x 0) θ * kerrSigma a (x 0) θ +
            knRho M Q (x 0) * a ^ 2 * (x 0 ^ 2 + a ^ 2) * Real.sin θ ^ 2)
          (-(2 * a ^ 2 * knDelta M a Q (x 0) * Real.sin (x 1) * Real.cos (x 1)) * kerrSigma a (x 0) (x 1) +
            knA M a Q (x 0) (x 1) * (-(2 * a ^ 2 * Real.sin (x 1) * Real.cos (x 1))) +
            2 * knRho M Q (x 0) * a ^ 2 * (x 0 ^ 2 + a ^ 2) * Real.sin (x 1) * Real.cos (x 1)) (x 1) := by
        convert (hdA_t.mul hdSig_t).add (hd_s2.const_mul (knRho M Q (x 0) * a ^ 2 * (x 0 ^ 2 + a ^ 2))) using 1; ring
      convert ((hd_sc.mul hdP2).div hdSig3_t (pow_ne_zero 3 hSig.ne')).neg using 1
      dsimp only [Pi.mul_apply]; field_simp [hSig.ne'])

private lemma kn_ricci_00 (M a Q : ℝ) (x : Point 4) (hch : knChart M a Q x) :
    ricci (gKN M a Q) x 0 0 = -knStress8Pi M a Q 0 0 x := by
  rcases hch with ⟨hSig, hDel, hs⟩
  have hch' : knChart M a Q x := ⟨hSig, hDel, hs⟩
  have htr := kn_trace_derivs M a Q x hch'
  have hcd := kn_chr_derivs_pair M a Q x hch'
  rcases kn_sin_pow_reduce (x 1) with ⟨hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14⟩
  rw [ricci_gKN_formula M a Q x hch' 0 0, hcd.1, hcd.2.1, htr.1]
  simp only [Fin.sum_univ_four, knChr, knTr, knStress8Pi, Fin.reduceEq, and_self, and_false, false_and,
    and_true, true_and, or_false, false_or, true_or, or_true, ite_true, ite_false,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
  field_simp [hSig.ne', hDel, hs]
  simp only [knA, kerrSigma, knDelta, knRho, knP]
  try ring_nf
  simp only [hs14, hs13, hs12, hs11, hs10, hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2]
  ring

private lemma kn_ricci_11 (M a Q : ℝ) (x : Point 4) (hch : knChart M a Q x) :
    ricci (gKN M a Q) x 1 1 = -knStress8Pi M a Q 1 1 x := by
  rcases hch with ⟨hSig, hDel, hs⟩
  have hch' : knChart M a Q x := ⟨hSig, hDel, hs⟩
  have htr := kn_trace_derivs M a Q x hch'
  have hcd := kn_chr_derivs_pair M a Q x hch'
  rcases kn_sin_pow_reduce (x 1) with ⟨hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14⟩
  rw [ricci_gKN_formula M a Q x hch' 1 1, hcd.2.2.2.2.1, hcd.2.2.2.2.2.1, htr.2.2.2.1]
  simp only [Fin.sum_univ_four, knChr, knTr, knStress8Pi, Fin.reduceEq, and_self, and_false, false_and,
    and_true, true_and, or_false, false_or, true_or, or_true, ite_true, ite_false,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
  field_simp [hSig.ne', hDel, hs]
  simp only [knA, kerrSigma, knDelta, knRho, knP]
  try ring_nf
  simp only [hs14, hs13, hs12, hs11, hs10, hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2]
  ring

private lemma kn_ricci_01 (M a Q : ℝ) (x : Point 4) (hch : knChart M a Q x) :
    ricci (gKN M a Q) x 0 1 = -knStress8Pi M a Q 0 1 x := by
  rcases hch with ⟨hSig, hDel, hs⟩
  have hch' : knChart M a Q x := ⟨hSig, hDel, hs⟩
  have htr := kn_trace_derivs M a Q x hch'
  have hcd := kn_chr_derivs_pair M a Q x hch'
  rcases kn_sin_pow_reduce (x 1) with ⟨hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14⟩
  rw [ricci_gKN_formula M a Q x hch' 0 1, hcd.2.2.1, hcd.2.2.2.1, htr.2.1]
  simp only [Fin.sum_univ_four, knChr, knTr, knStress8Pi, Fin.reduceEq, and_self, and_false, false_and,
    and_true, true_and, or_false, false_or, true_or, or_true, ite_true, ite_false,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
  field_simp [hSig.ne', hDel, hs]
  simp only [knA, kerrSigma, knDelta, knRho, knP]
  try ring_nf
  simp only [hs14, hs13, hs12, hs11, hs10, hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2]
  ring

private lemma kn_ricci_10 (M a Q : ℝ) (x : Point 4) (hch : knChart M a Q x) :
    ricci (gKN M a Q) x 1 0 = -knStress8Pi M a Q 1 0 x := by
  rcases hch with ⟨hSig, hDel, hs⟩
  have hch' : knChart M a Q x := ⟨hSig, hDel, hs⟩
  have htr := kn_trace_derivs M a Q x hch'
  have hcd := kn_chr_derivs_pair M a Q x hch'
  rcases kn_sin_pow_reduce (x 1) with ⟨hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14⟩
  have hs0 : knChr M a Q 1 0 0 = knChr M a Q 0 1 0 := by funext z; simp [knChr]
  have hs1 : knChr M a Q 1 0 1 = knChr M a Q 0 1 1 := by funext z; simp [knChr]
  rw [ricci_gKN_formula M a Q x hch' 1 0, hs0, hs1, hcd.2.2.1, hcd.2.2.2.1, htr.2.2.1]
  simp only [Fin.sum_univ_four, knChr, knTr, knStress8Pi, Fin.reduceEq, and_self, and_false, false_and,
    and_true, true_and, or_false, false_or, true_or, or_true, ite_true, ite_false,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
  field_simp [hSig.ne', hDel, hs]
  simp only [knA, kerrSigma, knDelta, knRho, knP]
  try ring_nf
  simp only [hs14, hs13, hs12, hs11, hs10, hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2]
  ring

private lemma kn_ricci_33 (M a Q : ℝ) (x : Point 4) (hch : knChart M a Q x) :
    ricci (gKN M a Q) x 3 3 = -knStress8Pi M a Q 3 3 x := by
  rcases hch with ⟨hSig, hDel, hs⟩
  have hch' : knChart M a Q x := ⟨hSig, hDel, hs⟩
  have htr := kn_trace_derivs M a Q x hch'
  have hcd := kn_chr_derivs_pair M a Q x hch'
  rcases kn_sin_pow_reduce (x 1) with ⟨hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14⟩
  rw [ricci_gKN_formula M a Q x hch' 3 3, hcd.2.2.2.2.2.2.1, hcd.2.2.2.2.2.2.2.1, (htr.2.2.2.2.2 3).2]
  simp only [Fin.sum_univ_four, knChr, knTr, knStress8Pi, Fin.reduceEq, and_self, and_false, false_and,
    and_true, true_and, or_false, false_or, true_or, or_true, ite_true, ite_false,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
  field_simp [hSig.ne', hDel, hs]
  simp only [knA, kerrSigma, knDelta, knRho, knP]
  try ring_nf
  simp only [hs14, hs13, hs12, hs11, hs10, hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2]
  ring

private lemma kn_ricci_23 (M a Q : ℝ) (x : Point 4) (hch : knChart M a Q x) :
    ricci (gKN M a Q) x 2 3 = -knStress8Pi M a Q 2 3 x := by
  rcases hch with ⟨hSig, hDel, hs⟩
  have hch' : knChart M a Q x := ⟨hSig, hDel, hs⟩
  have htr := kn_trace_derivs M a Q x hch'
  have hcd := kn_chr_derivs_pair M a Q x hch'
  rcases kn_sin_pow_reduce (x 1) with ⟨hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14⟩
  rw [ricci_gKN_formula M a Q x hch' 2 3, hcd.2.2.2.2.2.2.2.2.1, hcd.2.2.2.2.2.2.2.2.2.1, (htr.2.2.2.2.2 3).1]
  simp only [Fin.sum_univ_four, knChr, knTr, knStress8Pi, Fin.reduceEq, and_self, and_false, false_and,
    and_true, true_and, or_false, false_or, true_or, or_true, ite_true, ite_false,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
  field_simp [hSig.ne', hDel, hs]
  simp only [knA, kerrSigma, knDelta, knRho, knP]
  try ring_nf
  simp only [hs14, hs13, hs12, hs11, hs10, hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2]
  ring

private lemma kn_ricci_32 (M a Q : ℝ) (x : Point 4) (hch : knChart M a Q x) :
    ricci (gKN M a Q) x 3 2 = -knStress8Pi M a Q 3 2 x := by
  rcases hch with ⟨hSig, hDel, hs⟩
  have hch' : knChart M a Q x := ⟨hSig, hDel, hs⟩
  have htr := kn_trace_derivs M a Q x hch'
  have hcd := kn_chr_derivs_pair M a Q x hch'
  rcases kn_sin_pow_reduce (x 1) with ⟨hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14⟩
  have hs0 : knChr M a Q 3 2 0 = knChr M a Q 2 3 0 := by funext z; simp [knChr]
  have hs1 : knChr M a Q 3 2 1 = knChr M a Q 2 3 1 := by funext z; simp [knChr]
  rw [ricci_gKN_formula M a Q x hch' 3 2, hs0, hs1, hcd.2.2.2.2.2.2.2.2.1, hcd.2.2.2.2.2.2.2.2.2.1, (htr.2.2.2.2.2 2).2]
  simp only [Fin.sum_univ_four, knChr, knTr, knStress8Pi, Fin.reduceEq, and_self, and_false, false_and,
    and_true, true_and, or_false, false_or, true_or, or_true, ite_true, ite_false,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
  field_simp [hSig.ne', hDel, hs]
  simp only [knA, kerrSigma, knDelta, knRho, knP]
  try ring_nf
  simp only [hs14, hs13, hs12, hs11, hs10, hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2]
  ring

private lemma kn_ricci_22 (M a Q : ℝ) (x : Point 4) (hch : knChart M a Q x) :
    ricci (gKN M a Q) x 2 2 = -knStress8Pi M a Q 2 2 x := by
  rcases hch with ⟨hSig, hDel, hs⟩
  have hch' : knChart M a Q x := ⟨hSig, hDel, hs⟩
  have htr := kn_trace_derivs M a Q x hch'
  have hcd := kn_chr_derivs_pair M a Q x hch'
  rcases kn_sin_pow_reduce (x 1) with ⟨hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12, hs13, hs14⟩
  rw [ricci_gKN_formula M a Q x hch' 2 2, hcd.2.2.2.2.2.2.2.2.2.2.1, hcd.2.2.2.2.2.2.2.2.2.2.2, (htr.2.2.2.2.2 2).1]
  simp only [Fin.sum_univ_four, knChr, knTr, knStress8Pi, Fin.reduceEq, and_self, and_false, false_and,
    and_true, true_and, or_false, false_or, true_or, or_true, ite_true, ite_false,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
  field_simp [hSig.ne', hDel, hs]
  simp only [knA, kerrSigma, knDelta, knRho, knP]
  try ring_nf
  simp only [hs14, hs13, hs12, hs11, hs10, hs9, hs8, hs7, hs6, hs5, hs4, hs3, hs2]
  ring

theorem eqKerrNewmanEinsteinMaxwell : EqKerrNewmanEinsteinMaxwell := by
  intro M a Q x hch
  have hric_s : ∀ μ ν : Fin 4, ricci (gKN M a Q) x μ ν = -knStress8Pi M a Q μ ν x := by
    intro μ ν
    have htr := kn_trace_derivs M a Q x hch
    obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
    all_goals obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
    · exact kn_ricci_00 M a Q x hch
    · exact kn_ricci_01 M a Q x hch
    · rw [ricci_gKN_formula M a Q x hch 0 2, (htr.2.2.2.2.1 0).1]
      have h0 : knChr M a Q 0 2 0 = fun _ => 0 := by funext z; simp [knChr]
      have h1 : knChr M a Q 0 2 1 = fun _ => 0 := by funext z; simp [knChr]
      rw [h0, h1, pderiv_const, pderiv_const]
      simp [Fin.sum_univ_four, knChr, knStress8Pi]
    · rw [ricci_gKN_formula M a Q x hch 0 3, (htr.2.2.2.2.1 0).2]
      have h0 : knChr M a Q 0 3 0 = fun _ => 0 := by funext z; simp [knChr]
      have h1 : knChr M a Q 0 3 1 = fun _ => 0 := by funext z; simp [knChr]
      rw [h0, h1, pderiv_const, pderiv_const]
      simp [Fin.sum_univ_four, knChr, knStress8Pi]
    · exact kn_ricci_10 M a Q x hch
    · exact kn_ricci_11 M a Q x hch
    · rw [ricci_gKN_formula M a Q x hch 1 2, (htr.2.2.2.2.1 1).1]
      have h0 : knChr M a Q 1 2 0 = fun _ => 0 := by funext z; simp [knChr]
      have h1 : knChr M a Q 1 2 1 = fun _ => 0 := by funext z; simp [knChr]
      rw [h0, h1, pderiv_const, pderiv_const]
      simp [Fin.sum_univ_four, knChr, knStress8Pi]
    · rw [ricci_gKN_formula M a Q x hch 1 3, (htr.2.2.2.2.1 1).2]
      have h0 : knChr M a Q 1 3 0 = fun _ => 0 := by funext z; simp [knChr]
      have h1 : knChr M a Q 1 3 1 = fun _ => 0 := by funext z; simp [knChr]
      rw [h0, h1, pderiv_const, pderiv_const]
      simp [Fin.sum_univ_four, knChr, knStress8Pi]
    · rw [ricci_gKN_formula M a Q x hch 2 0, (htr.2.2.2.2.2 0).1]
      have h0 : knChr M a Q 2 0 0 = fun _ => 0 := by funext z; simp [knChr]
      have h1 : knChr M a Q 2 0 1 = fun _ => 0 := by funext z; simp [knChr]
      rw [h0, h1, pderiv_const, pderiv_const]
      simp [Fin.sum_univ_four, knChr, knStress8Pi]
    · rw [ricci_gKN_formula M a Q x hch 2 1, (htr.2.2.2.2.2 1).1]
      have h0 : knChr M a Q 2 1 0 = fun _ => 0 := by funext z; simp [knChr]
      have h1 : knChr M a Q 2 1 1 = fun _ => 0 := by funext z; simp [knChr]
      rw [h0, h1, pderiv_const, pderiv_const]
      simp [Fin.sum_univ_four, knChr, knStress8Pi]
    · exact kn_ricci_22 M a Q x hch
    · exact kn_ricci_23 M a Q x hch
    · rw [ricci_gKN_formula M a Q x hch 3 0, (htr.2.2.2.2.2 0).2]
      have h0 : knChr M a Q 3 0 0 = fun _ => 0 := by funext z; simp [knChr]
      have h1 : knChr M a Q 3 0 1 = fun _ => 0 := by funext z; simp [knChr]
      rw [h0, h1, pderiv_const, pderiv_const]
      simp [Fin.sum_univ_four, knChr, knStress8Pi]
    · rw [ricci_gKN_formula M a Q x hch 3 1, (htr.2.2.2.2.2 1).2]
      have h0 : knChr M a Q 3 1 0 = fun _ => 0 := by funext z; simp [knChr]
      have h1 : knChr M a Q 3 1 1 = fun _ => 0 := by funext z; simp [knChr]
      rw [h0, h1, pderiv_const, pderiv_const]
      simp [Fin.sum_univ_four, knChr, knStress8Pi]
    · exact kn_ricci_32 M a Q x hch
    · exact kn_ricci_33 M a Q x hch
  have hric : ∀ μ ν : Fin 4,
      ricci (gKN M a Q) x μ ν = -(8 * Real.pi) * emStressTensor (gKN M a Q) (emFieldKN a Q) x μ ν := by
    intro μ ν
    rw [hric_s μ ν, ← eightPi_emStress_eq M a Q x hch μ ν]
    ring
  have htr_8pi : (∑ μ : Fin 4, ∑ ν : Fin 4, gKNInv M a Q x μ ν * knStress8Pi M a Q μ ν x) = 0 := by
    rcases hch with ⟨hSig, hDel, hs⟩
    have hs2 : Real.sin (x 1) ^ 2 = 1 - Real.cos (x 1) ^ 2 := by linarith [Real.sin_sq_add_cos_sq (x 1)]
    have hs4 : Real.sin (x 1) ^ 4 = (1 - Real.cos (x 1) ^ 2) ^ 2 := by
      rw [show Real.sin (x 1) ^ 4 = (Real.sin (x 1) ^ 2) ^ 2 by ring, hs2]
    simp only [Fin.sum_univ_four, gKNInv, knStress8Pi, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.cons_val_succ, Matrix.head_cons, Matrix.tail_cons, Matrix.empty_val', Fin.reduceEq,
      and_self, and_false, false_and, and_true, true_and, or_false, false_or, true_or, or_true,
      ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]
    field_simp [hSig.ne', hDel, hs]
    simp only [knA, kerrSigma, knDelta, knRho]
    ring
  have htr_T : (∑ μ : Fin 4, ∑ ν : Fin 4,
      invMetric (gKN M a Q) x μ ν * emStressTensor (gKN M a Q) (emFieldKN a Q) x μ ν) = 0 := by
    have h8 : 8 * Real.pi * (∑ μ : Fin 4, ∑ ν : Fin 4,
        invMetric (gKN M a Q) x μ ν * emStressTensor (gKN M a Q) (emFieldKN a Q) x μ ν) = 0 := by
      rw [Finset.mul_sum]
      have hterm : ∀ μ : Fin 4, 8 * Real.pi * (∑ ν : Fin 4,
            invMetric (gKN M a Q) x μ ν * emStressTensor (gKN M a Q) (emFieldKN a Q) x μ ν) =
          ∑ ν : Fin 4, gKNInv M a Q x μ ν * knStress8Pi M a Q μ ν x := by
        intro μ
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [invMetric_gKN M a Q x hch, ← eightPi_emStress_eq M a Q x hch μ ν]
        ring
      simp_rw [hterm]
      exact htr_8pi
    exact (mul_eq_zero.mp h8).resolve_left (by positivity)
  have hscal : ricciScalar (gKN M a Q) x = 0 := by
    unfold ricciScalar
    have hrew : (∑ μ : Fin 4, ∑ ν : Fin 4, invMetric (gKN M a Q) x μ ν * ricci (gKN M a Q) x μ ν) =
        -(∑ μ : Fin 4, ∑ ν : Fin 4, gKNInv M a Q x μ ν * knStress8Pi M a Q μ ν x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ν _ => ?_
      rw [invMetric_gKN M a Q x hch, hric_s μ ν]
      ring
    rw [hrew, htr_8pi, neg_zero]
  refine ⟨htr_T, hscal, hric, fun μ ν => ?_⟩
  unfold einsteinTensor
  rw [hric μ ν, hscal]
  ring

end Einstein1965.KerrNewman
