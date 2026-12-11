import EinsteinFormal.TOV1939.Statements75
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Proofs for Tolman (1939), Oppenheimer–Volkoff (1939), and Buchdahl (1959): Relativistic Stars, leg 75

Proves all three statements of `EinsteinFormal.TOV1939.Statements75`:
* `eqTOVFieldEquationsAndODE`
* `eqTOVSchwarzschildInteriorMatch`
* `eqBuchdahlCompactnessBound`
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Einstein1939.TOV

open Matrix Finset Set Filter Topology
open EinsteinFormal.Core
open Einstein1916.Schwarzschild (gSchw gSchwInt schwIntS schwIntB pSchwInt TfluidStatic)

/-! ## 1. Coordinate partial derivatives, Christoffel symbols, and Einstein tensor of `gTOV A B` -/

private lemma fin4_val_three : ((3 : Fin 4) : ℕ) = 3 := rfl

private lemma fin4_cases {P : Fin 4 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) :
    ∀ i : Fin 4, P i := by
  intro i; fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

private lemma hasDerivAt_sqrt_pos {f : ℝ → ℝ} {f' r : ℝ} (hf : HasDerivAt f f' r) (hpos : 0 < f r) :
    HasDerivAt (fun s => Real.sqrt (f s)) (f' / (2 * Real.sqrt (f r))) r := by
  have hfn : (fun s => Real.sqrt (f s)) = fun s => (f s) ^ ((1 : ℝ) / 2) := by
    funext s; exact Real.sqrt_eq_rpow _
  rw [hfn]
  have hpow : HasDerivAt (fun s => (f s) ^ ((1 : ℝ) / 2))
      ((1 / 2 : ℝ) * (f r) ^ ((1 : ℝ) / 2 - 1) * f') r := by
    convert hf.rpow_const (p := (1 : ℝ) / 2) (Or.inl hpos.ne') using 1; ring
  convert hpow using 1
  have hneg : (f r) ^ ((1 : ℝ) / 2 - 1) = (Real.sqrt (f r))⁻¹ := by
    rw [Real.rpow_sub hpos, Real.rpow_one, ← Real.sqrt_eq_rpow]
    have hsp : 0 < Real.sqrt (f r) := Real.sqrt_pos.mpr hpos
    rw [div_eq_iff hpos.ne', eq_inv_mul_iff_mul_eq₀ hsp.ne', Real.mul_self_sqrt hpos.le]
  rw [hneg]
  have hsp : Real.sqrt (f r) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [hsp]

private lemma diffAt_deriv2 {f : ℝ → ℝ} {r : ℝ} (hf2 : ContDiffAt ℝ 2 f r) :
    DifferentiableAt ℝ (deriv f) r := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) r :=
    (hf2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hclm : DifferentiableAt ℝ (fun s => fderiv ℝ f s 1) r :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp r hfd
  refine hclm.congr_of_eventuallyEq ?_
  filter_upwards [hf2.eventually (by simp)] with s hs
  exact (hs.differentiableAt (by norm_num)).hasFDerivAt.hasDerivAt.deriv

private lemma pderiv_coord_tov (f : ℝ → ℝ) (i c : Fin 4) (x : Point 4) (hf : DifferentiableAt ℝ f (x i)) :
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

private lemma pderiv_mul_tov {f g : Point 4 → ℝ} {c : Fin 4} {x : Point 4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv (fun z => f z * g z) c x = pderiv f c x * g x + f x * pderiv g c x := by
  have h := (hf.hasFDerivAt.fun_mul hg.hasFDerivAt).fderiv
  simp only [pderiv, h, _root_.add_apply, _root_.smul_apply, smul_eq_mul]; ring

private lemma diff_coord_tov (f : ℝ → ℝ) (i : Fin 4) (x : Point 4) (hf : DifferentiableAt ℝ f (x i)) :
    DifferentiableAt ℝ (fun z : Point 4 => f (z i)) x :=
  hf.comp x (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).differentiableAt

private lemma invMetric_gTOV {A B : ℝ → ℝ} {x : Point 4} (hch : tovChart A B x) :
    invMetric (gTOV A B) x = gTOVInv A B x := by
  unfold invMetric
  apply Matrix.inv_eq_right_inv
  ext i j
  have hr : x 0 ≠ 0 := hch.1.ne'
  have hA : A (x 0) ≠ 0 := hch.2.1.ne'
  have hB : B (x 0) ≠ 0 := hch.2.2.1.ne'
  have hs : Real.sin (x 1) ≠ 0 := hch.2.2.2
  fin_cases i <;> fin_cases j <;>
    simp [gTOV, gTOVInv, Matrix.mul_apply, Fin.sum_univ_four] <;>
    field_simp [hr, hA, hB, hs]

private lemma pderiv_gTOV_00 (A B : ℝ → ℝ) (c : Fin 4) (x : Point 4) (hA : DifferentiableAt ℝ A (x 0)) :
    pderiv (fun z => gTOV A B z 0 0) c x = if c = 0 then -deriv A (x 0) else 0 := by
  have hfn : (fun z => gTOV A B z 0 0) = fun z => -(A (z 0)) := by funext z; simp [gTOV]
  rw [hfn, pderiv_neg, pderiv_coord_tov A 0 c x hA]
  split_ifs <;> simp

private lemma pderiv_gTOV_11 (A B : ℝ → ℝ) (c : Fin 4) (x : Point 4) :
    pderiv (fun z => gTOV A B z 1 1) c x = if c = 0 then -(2 * x 0) else 0 := by
  have hfn : (fun z => gTOV A B z 1 1) = fun z => -(z 0 ^ 2) := by funext z; simp [gTOV]
  have hd : HasDerivAt (fun r : ℝ => r ^ 2) (2 * x 0) (x 0) := by
    convert (hasDerivAt_id' (x 0)).pow 2 using 1; ring
  rw [hfn, pderiv_neg, pderiv_coord_tov _ 0 c x hd.differentiableAt, hd.deriv]
  split_ifs <;> simp

private lemma pderiv_gTOV_22 (A B : ℝ → ℝ) (c : Fin 4) (x : Point 4) :
    pderiv (fun z => gTOV A B z 2 2) c x =
      if c = 0 then -(2 * x 0 * Real.sin (x 1) ^ 2)
      else if c = 1 then -(x 0 ^ 2 * (2 * Real.sin (x 1) * Real.cos (x 1)))
      else 0 := by
  have hfn : (fun z => gTOV A B z 2 2) =
      fun z => -((fun w => w 0 ^ 2) z * (fun w => Real.sin (w 1) ^ 2) z) := by
    funext z; simp [gTOV]
  have hd_r2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * x 0) (x 0) := by
    convert (hasDerivAt_id' (x 0)).pow 2 using 1; ring
  have hd_s2 : HasDerivAt (fun θ : ℝ => Real.sin θ ^ 2) (2 * Real.sin (x 1) * Real.cos (x 1)) (x 1) := by
    convert (Real.hasDerivAt_sin (x 1)).fun_pow 2 using 1; ring
  rw [hfn, pderiv_neg,
      pderiv_mul_tov (diff_coord_tov _ 0 x hd_r2.differentiableAt)
        (diff_coord_tov _ 1 x hd_s2.differentiableAt),
      pderiv_coord_tov _ 0 c x hd_r2.differentiableAt,
      pderiv_coord_tov _ 1 c x hd_s2.differentiableAt,
      hd_r2.deriv, hd_s2.deriv]
  fin_cases c <;> simp

private lemma pderiv_gTOV_33 (A B : ℝ → ℝ) (c : Fin 4) (x : Point 4) (hB : DifferentiableAt ℝ B (x 0)) :
    pderiv (fun z => gTOV A B z 3 3) c x = if c = 0 then deriv B (x 0) else 0 := by
  have hfn : (fun z => gTOV A B z 3 3) = fun z => B (z 0) := by funext z; simp [gTOV]
  rw [hfn, pderiv_coord_tov B 0 c x hB]

private lemma pderiv_gTOV_off (A B : ℝ → ℝ) {μ ν : Fin 4} (hne : μ ≠ ν) (c : Fin 4) (x : Point 4) :
    pderiv (fun z => gTOV A B z μ ν) c x = 0 := by
  have hfn : (fun z => gTOV A B z μ ν) = fun _ => (0 : ℝ) := by
    funext z; simp [gTOV, Matrix.diagonal_apply_ne _ hne]
  rw [hfn, pderiv_const]

/-- Exact closed-form Christoffel symbols `Γ^σ_{μν}` of `gTOV A B`. -/
private noncomputable def chrTOV (A B : ℝ → ℝ) (μ ν σ : Fin 4) (x : Point 4) : ℝ :=
  match σ.val, μ.val, ν.val with
  | 0, 0, 0 => deriv A (x 0) / (2 * A (x 0))
  | 0, 1, 1 => -(x 0 / A (x 0))
  | 0, 2, 2 => -(x 0 * Real.sin (x 1) ^ 2 / A (x 0))
  | 0, 3, 3 => deriv B (x 0) / (2 * A (x 0))
  | 1, 0, 1 => (x 0)⁻¹
  | 1, 1, 0 => (x 0)⁻¹
  | 1, 2, 2 => -(Real.sin (x 1) * Real.cos (x 1))
  | 2, 0, 2 => (x 0)⁻¹
  | 2, 2, 0 => (x 0)⁻¹
  | 2, 1, 2 => Real.cos (x 1) / Real.sin (x 1)
  | 2, 2, 1 => Real.cos (x 1) / Real.sin (x 1)
  | 3, 0, 3 => deriv B (x 0) / (2 * B (x 0))
  | 3, 3, 0 => deriv B (x 0) / (2 * B (x 0))
  | _, _, _ => 0

private lemma christoffel2_gTOV_eq (A B : ℝ → ℝ) (x : Point 4)
    (hAd : DifferentiableAt ℝ A (x 0)) (hBd : DifferentiableAt ℝ B (x 0)) (hch : tovChart A B x)
    (μ ν σ : Fin 4) :
    christoffel2 (gTOV A B) μ ν σ x = chrTOV A B μ ν σ x := by
  have hr : x 0 ≠ 0 := hch.1.ne'
  have hA : A (x 0) ≠ 0 := hch.2.1.ne'
  have hB : B (x 0) ≠ 0 := hch.2.2.1.ne'
  have hs : Real.sin (x 1) ≠ 0 := hch.2.2.2
  unfold christoffel2 christoffel1
  rw [invMetric_gTOV hch, Fin.sum_univ_four]
  induction σ using fin4_cases <;> induction μ using fin4_cases <;> induction ν using fin4_cases <;>
    simp only [gTOVInv, chrTOV, Matrix.diagonal_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.reduceEq, ne_eq, not_false_eq_true, reduceCtorEq,
      zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub,
      pderiv_gTOV_00 A B _ x hAd, pderiv_gTOV_11 A B _ x,
      pderiv_gTOV_22 A B _ x, pderiv_gTOV_33 A B _ x hBd,
      pderiv_gTOV_off A B (by decide : (0 : Fin 4) ≠ 1) _ x,
      pderiv_gTOV_off A B (by decide : (0 : Fin 4) ≠ 2) _ x,
      pderiv_gTOV_off A B (by decide : (0 : Fin 4) ≠ 3) _ x,
      pderiv_gTOV_off A B (by decide : (1 : Fin 4) ≠ 0) _ x,
      pderiv_gTOV_off A B (by decide : (1 : Fin 4) ≠ 2) _ x,
      pderiv_gTOV_off A B (by decide : (1 : Fin 4) ≠ 3) _ x,
      pderiv_gTOV_off A B (by decide : (2 : Fin 4) ≠ 0) _ x,
      pderiv_gTOV_off A B (by decide : (2 : Fin 4) ≠ 1) _ x,
      pderiv_gTOV_off A B (by decide : (2 : Fin 4) ≠ 3) _ x,
      pderiv_gTOV_off A B (by decide : (3 : Fin 4) ≠ 0) _ x,
      pderiv_gTOV_off A B (by decide : (3 : Fin 4) ≠ 1) _ x,
      pderiv_gTOV_off A B (by decide : (3 : Fin 4) ≠ 2) _ x,
      ↓reduceIte, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three] <;>
    (field_simp [hr, hA, hB, hs]; try ring)

private lemma christoffel2_gTOV_eventuallyEq (A B : ℝ → ℝ) (x : Point 4)
    (hA2 : ContDiffAt ℝ 2 A (x 0)) (hB2 : ContDiffAt ℝ 2 B (x 0)) (hch : tovChart A B x)
    (μ ν σ : Fin 4) :
    christoffel2 (gTOV A B) μ ν σ =ᶠ[𝓝 x] chrTOV A B μ ν σ := by
  have h1 : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 A (z 0) :=
    (continuous_apply 0).continuousAt.eventually (hA2.eventually (by simp))
  have h2 : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 B (z 0) :=
    (continuous_apply 0).continuousAt.eventually (hB2.eventually (by simp))
  have h3 : ∀ᶠ z in 𝓝 x, 0 < z 0 :=
    (isOpen_Ioi.preimage (continuous_apply 0)).mem_nhds hch.1
  have h4 : ∀ᶠ z in 𝓝 x, 0 < A (z 0) :=
    (hA2.continuousAt.comp (x := x) (continuous_apply 0).continuousAt).eventually (isOpen_Ioi.mem_nhds hch.2.1)
  have h5 : ∀ᶠ z in 𝓝 x, 0 < B (z 0) :=
    (hB2.continuousAt.comp (x := x) (continuous_apply 0).continuousAt).eventually (isOpen_Ioi.mem_nhds hch.2.2.1)
  have h6 : ∀ᶠ z in 𝓝 x, Real.sin (z 1) ≠ 0 :=
    (isOpen_ne.preimage (Real.continuous_sin.comp (continuous_apply 1))).mem_nhds hch.2.2.2
  filter_upwards [h1, h2, h3, h4, h5, h6] with z hz1 hz2 hz3 hz4 hz5 hz6
  exact christoffel2_gTOV_eq A B z (hz1.differentiableAt (by norm_num))
    (hz2.differentiableAt (by norm_num)) ⟨hz3, hz4, hz5, hz6⟩ μ ν σ

private lemma pderiv_chrTOV_zero (A B : ℝ → ℝ) {μ ν σ : Fin 4}
    (h0 : ∀ z, chrTOV A B μ ν σ z = 0) (c : Fin 4) (x : Point 4) :
    pderiv (chrTOV A B μ ν σ) c x = 0 := by
  have : chrTOV A B μ ν σ = fun _ => (0 : ℝ) := funext h0
  rw [this, pderiv_const]

private lemma pderiv_chrTOV_all (A B : ℝ → ℝ) (x : Point 4)
    (hA2 : ContDiffAt ℝ 2 A (x 0)) (hB2 : ContDiffAt ℝ 2 B (x 0)) (hch : tovChart A B x) :
    let r := x 0; let s := Real.sin (x 1); let c := Real.cos (x 1)
    let Av := A r; let Ad := deriv A r; let Add := deriv (deriv A) r
    let Bv := B r; let Bd := deriv B r; let Bdd := deriv (deriv B) r
    (∀ i : Fin 4, pderiv (chrTOV A B 0 0 0) i x =
      if i = 0 then (Add * Av - Ad ^ 2) / (2 * Av ^ 2) else 0) ∧
    (∀ i : Fin 4, pderiv (chrTOV A B 1 1 0) i x =
      if i = 0 then -(Av - r * Ad) / Av ^ 2 else 0) ∧
    (∀ i : Fin 4, pderiv (chrTOV A B 2 2 0) i x =
      if i = 0 then -((Av - r * Ad) / Av ^ 2) * s ^ 2
      else if i = 1 then -(r / Av) * (2 * s * c) else 0) ∧
    (∀ i : Fin 4, pderiv (chrTOV A B 3 3 0) i x =
      if i = 0 then (Bdd * Av - Bd * Ad) / (2 * Av ^ 2) else 0) ∧
    (∀ i : Fin 4, pderiv (chrTOV A B 0 1 1) i x = if i = 0 then -(r ^ 2)⁻¹ else 0) ∧
    (∀ i : Fin 4, pderiv (chrTOV A B 1 0 1) i x = if i = 0 then -(r ^ 2)⁻¹ else 0) ∧
    (∀ i : Fin 4, pderiv (chrTOV A B 2 2 1) i x = if i = 1 then -(c ^ 2 - s ^ 2) else 0) ∧
    (∀ i : Fin 4, pderiv (chrTOV A B 0 2 2) i x = if i = 0 then -(r ^ 2)⁻¹ else 0) ∧
    (∀ i : Fin 4, pderiv (chrTOV A B 2 0 2) i x = if i = 0 then -(r ^ 2)⁻¹ else 0) ∧
    (∀ i : Fin 4, pderiv (chrTOV A B 1 2 2) i x = if i = 1 then -(s ^ 2)⁻¹ else 0) ∧
    (∀ i : Fin 4, pderiv (chrTOV A B 2 1 2) i x = if i = 1 then -(s ^ 2)⁻¹ else 0) ∧
    (∀ i : Fin 4, pderiv (chrTOV A B 0 3 3) i x =
      if i = 0 then (Bdd * Bv - Bd ^ 2) / (2 * Bv ^ 2) else 0) ∧
    (∀ i : Fin 4, pderiv (chrTOV A B 3 0 3) i x =
      if i = 0 then (Bdd * Bv - Bd ^ 2) / (2 * Bv ^ 2) else 0) := by
  have hA1 : DifferentiableAt ℝ A (x 0) := hA2.differentiableAt (by norm_num)
  have hA'1 : DifferentiableAt ℝ (deriv A) (x 0) := diffAt_deriv2 hA2
  have hB1 : DifferentiableAt ℝ B (x 0) := hB2.differentiableAt (by norm_num)
  have hB'1 : DifferentiableAt ℝ (deriv B) (x 0) := diffAt_deriv2 hB2
  have hr : x 0 ≠ 0 := hch.1.ne'
  have hA : A (x 0) ≠ 0 := hch.2.1.ne'
  have hB : B (x 0) ≠ 0 := hch.2.2.1.ne'
  have hs : Real.sin (x 1) ≠ 0 := hch.2.2.2
  have hd_A : HasDerivAt (fun r => deriv A r / (2 * A r))
      ((deriv (deriv A) (x 0) * A (x 0) - deriv A (x 0) ^ 2) / (2 * A (x 0) ^ 2)) (x 0) := by
    convert hA'1.hasDerivAt.div (hA1.hasDerivAt.const_mul 2) (by positivity) using 1
    field_simp [hA]
  have hd_rA : HasDerivAt (fun r => -(r / A r))
      (-(A (x 0) - x 0 * deriv A (x 0)) / A (x 0) ^ 2) (x 0) := by
    convert ((hasDerivAt_id' (x 0)).div hA1.hasDerivAt hA).neg using 1; ring
  have hd_BA : HasDerivAt (fun r => deriv B r / (2 * A r))
      ((deriv (deriv B) (x 0) * A (x 0) - deriv B (x 0) * deriv A (x 0)) / (2 * A (x 0) ^ 2)) (x 0) := by
    convert hB'1.hasDerivAt.div (hA1.hasDerivAt.const_mul 2) (by positivity) using 1
    field_simp [hA]
  have hd_B : HasDerivAt (fun r => deriv B r / (2 * B r))
      ((deriv (deriv B) (x 0) * B (x 0) - deriv B (x 0) ^ 2) / (2 * B (x 0) ^ 2)) (x 0) := by
    convert hB'1.hasDerivAt.div (hB1.hasDerivAt.const_mul 2) (by positivity) using 1
    field_simp [hB]
  have hd_rinv : HasDerivAt (fun r : ℝ => r⁻¹) (-(x 0 ^ 2)⁻¹) (x 0) := by
    convert (hasDerivAt_id' (x 0)).fun_inv hr using 1
    rw [neg_div, one_div]
  have hd_sc : HasDerivAt (fun θ : ℝ => -(Real.sin θ * Real.cos θ))
      (-(Real.cos (x 1) ^ 2 - Real.sin (x 1) ^ 2)) (x 1) := by
    convert ((Real.hasDerivAt_sin (x 1)).mul (Real.hasDerivAt_cos (x 1))).neg using 1; ring
  have hd_cot : HasDerivAt (fun θ : ℝ => Real.cos θ / Real.sin θ) (-(Real.sin (x 1) ^ 2)⁻¹) (x 1) := by
    convert (Real.hasDerivAt_cos (x 1)).div (Real.hasDerivAt_sin (x 1)) hs using 1
    have hpyth := Real.sin_sq_add_cos_sq (x 1)
    field_simp [hs]; linarith
  have hd_s2 : HasDerivAt (fun θ : ℝ => Real.sin θ ^ 2) (2 * Real.sin (x 1) * Real.cos (x 1)) (x 1) := by
    convert (Real.hasDerivAt_sin (x 1)).fun_pow 2 using 1; ring
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    change pderiv (fun z => (fun r => deriv A r / (2 * A r)) (z 0)) i x = _
    rw [pderiv_coord_tov _ 0 i x hd_A.differentiableAt, hd_A.deriv]
  · intro i
    change pderiv (fun z => (fun r => -(r / A r)) (z 0)) i x = _
    rw [pderiv_coord_tov _ 0 i x hd_rA.differentiableAt, hd_rA.deriv]
  · intro i
    have hfn : chrTOV A B 2 2 0 =
        fun z => (fun w => -(w 0 / A (w 0))) z * (fun w => Real.sin (w 1) ^ 2) z := by
      funext z; simp [chrTOV]; ring
    rw [hfn, pderiv_mul_tov (diff_coord_tov _ 0 x hd_rA.differentiableAt)
          (diff_coord_tov _ 1 x hd_s2.differentiableAt),
        pderiv_coord_tov _ 0 i x hd_rA.differentiableAt,
        pderiv_coord_tov _ 1 i x hd_s2.differentiableAt,
        hd_rA.deriv, hd_s2.deriv]
    fin_cases i <;> simp <;> ring
  · intro i
    change pderiv (fun z => (fun r => deriv B r / (2 * A r)) (z 0)) i x = _
    rw [pderiv_coord_tov _ 0 i x hd_BA.differentiableAt, hd_BA.deriv]
  · intro i
    change pderiv (fun z => (fun r => r⁻¹) (z 0)) i x = _
    rw [pderiv_coord_tov _ 0 i x hd_rinv.differentiableAt, hd_rinv.deriv]
  · intro i
    change pderiv (fun z => (fun r => r⁻¹) (z 0)) i x = _
    rw [pderiv_coord_tov _ 0 i x hd_rinv.differentiableAt, hd_rinv.deriv]
  · intro i
    change pderiv (fun z => (fun θ => -(Real.sin θ * Real.cos θ)) (z 1)) i x = _
    rw [pderiv_coord_tov _ 1 i x hd_sc.differentiableAt, hd_sc.deriv]
  · intro i
    change pderiv (fun z => (fun r => r⁻¹) (z 0)) i x = _
    rw [pderiv_coord_tov _ 0 i x hd_rinv.differentiableAt, hd_rinv.deriv]
  · intro i
    change pderiv (fun z => (fun r => r⁻¹) (z 0)) i x = _
    rw [pderiv_coord_tov _ 0 i x hd_rinv.differentiableAt, hd_rinv.deriv]
  · intro i
    change pderiv (fun z => (fun θ => Real.cos θ / Real.sin θ) (z 1)) i x = _
    rw [pderiv_coord_tov _ 1 i x hd_cot.differentiableAt, hd_cot.deriv]
  · intro i
    change pderiv (fun z => (fun θ => Real.cos θ / Real.sin θ) (z 1)) i x = _
    rw [pderiv_coord_tov _ 1 i x hd_cot.differentiableAt, hd_cot.deriv]
  · intro i
    change pderiv (fun z => (fun r => deriv B r / (2 * B r)) (z 0)) i x = _
    rw [pderiv_coord_tov _ 0 i x hd_B.differentiableAt, hd_B.deriv]
  · intro i
    change pderiv (fun z => (fun r => deriv B r / (2 * B r)) (z 0)) i x = _
    rw [pderiv_coord_tov _ 0 i x hd_B.differentiableAt, hd_B.deriv]

/-- Exact closed-form partial derivative `∂_c Γ^σ_{μν}` of `gTOV A B`. -/
private noncomputable def pchrTOV (A B : ℝ → ℝ) (μ ν σ c : Fin 4) (x : Point 4) : ℝ :=
  let r := x 0; let s := Real.sin (x 1); let co := Real.cos (x 1)
  let Av := A r; let Ad := deriv A r; let Add := deriv (deriv A) r
  let Bv := B r; let Bd := deriv B r; let Bdd := deriv (deriv B) r
  if σ = 0 ∧ μ = 0 ∧ ν = 0 ∧ c = 0 then (Add * Av - Ad ^ 2) / (2 * Av ^ 2)
  else if σ = 0 ∧ μ = 1 ∧ ν = 1 ∧ c = 0 then -(Av - r * Ad) / Av ^ 2
  else if σ = 0 ∧ μ = 2 ∧ ν = 2 ∧ c = 0 then -((Av - r * Ad) / Av ^ 2) * s ^ 2
  else if σ = 0 ∧ μ = 2 ∧ ν = 2 ∧ c = 1 then -(r / Av) * (2 * s * co)
  else if σ = 0 ∧ μ = 3 ∧ ν = 3 ∧ c = 0 then (Bdd * Av - Bd * Ad) / (2 * Av ^ 2)
  else if σ = 1 ∧ ((μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0)) ∧ c = 0 then -(r ^ 2)⁻¹
  else if σ = 1 ∧ μ = 2 ∧ ν = 2 ∧ c = 1 then -(co ^ 2 - s ^ 2)
  else if σ = 2 ∧ ((μ = 0 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 0)) ∧ c = 0 then -(r ^ 2)⁻¹
  else if σ = 2 ∧ ((μ = 1 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 1)) ∧ c = 1 then -(s ^ 2)⁻¹
  else if σ = 3 ∧ ((μ = 0 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 0)) ∧ c = 0 then (Bdd * Bv - Bd ^ 2) / (2 * Bv ^ 2)
  else 0

private lemma pderiv_chrTOV_eq (A B : ℝ → ℝ) (x : Point 4)
    (hA2 : ContDiffAt ℝ 2 A (x 0)) (hB2 : ContDiffAt ℝ 2 B (x 0)) (hch : tovChart A B x)
    (μ ν σ c : Fin 4) :
    pderiv (chrTOV A B μ ν σ) c x = pchrTOV A B μ ν σ c x := by
  have hp := pderiv_chrTOV_all A B x hA2 hB2 hch
  induction σ using fin4_cases <;> induction μ using fin4_cases <;> induction ν using fin4_cases <;>
    first
    | (rw [hp.1]; induction c using fin4_cases <;> simp [pchrTOV])
    | (rw [hp.2.1]; induction c using fin4_cases <;> simp [pchrTOV])
    | (rw [hp.2.2.1]; induction c using fin4_cases <;> simp [pchrTOV])
    | (rw [hp.2.2.2.1]; induction c using fin4_cases <;> simp [pchrTOV])
    | (rw [hp.2.2.2.2.1]; induction c using fin4_cases <;> simp [pchrTOV])
    | (rw [hp.2.2.2.2.2.1]; induction c using fin4_cases <;> simp [pchrTOV])
    | (rw [hp.2.2.2.2.2.2.1]; induction c using fin4_cases <;> simp [pchrTOV])
    | (rw [hp.2.2.2.2.2.2.2.1]; induction c using fin4_cases <;> simp [pchrTOV])
    | (rw [hp.2.2.2.2.2.2.2.2.1]; induction c using fin4_cases <;> simp [pchrTOV])
    | (rw [hp.2.2.2.2.2.2.2.2.2.1]; induction c using fin4_cases <;> simp [pchrTOV])
    | (rw [hp.2.2.2.2.2.2.2.2.2.2.1]; induction c using fin4_cases <;> simp [pchrTOV])
    | (rw [hp.2.2.2.2.2.2.2.2.2.2.2.1]; induction c using fin4_cases <;> simp [pchrTOV])
    | (rw [hp.2.2.2.2.2.2.2.2.2.2.2.2]; induction c using fin4_cases <;> simp [pchrTOV])
    | (rw [pderiv_chrTOV_zero A B (fun _ => rfl) c x]; induction c using fin4_cases <;> simp [pchrTOV])

private lemma ricci_gTOV_row (A B : ℝ → ℝ) (x : Point 4) (μ ν : Fin 4)
    (hce : ∀ u v s, christoffel2 (gTOV A B) u v s x = chrTOV A B u v s x)
    (hpd : ∀ u v s c, pderiv (christoffel2 (gTOV A B) u v s) c x = pchrTOV A B u v s c x) :
    ricci (gTOV A B) x μ ν =
      ∑ ρ : Fin 4,
        (-pchrTOV A B μ ν ρ ρ x + pchrTOV A B μ ρ ρ ν x +
          ∑ α : Fin 4, chrTOV A B μ ρ α x * chrTOV A B α ν ρ x -
          ∑ α : Fin 4, chrTOV A B μ ν α x * chrTOV A B α ρ ρ x) := by
  unfold ricci riemann
  refine Finset.sum_congr rfl fun ρ _ => ?_
  simp only [hce, hpd]

private lemma ricci_gTOV_0 (A B : ℝ → ℝ) (x : Point 4)
    (hA2 : ContDiffAt ℝ 2 A (x 0)) (hB2 : ContDiffAt ℝ 2 B (x 0)) (hch : tovChart A B x) (ν : Fin 4) :
    let r := x 0; let Av := A r; let Ad := deriv A r
    let Bv := B r; let Bd := deriv B r; let Bdd := deriv (deriv B) r
    ricci (gTOV A B) x 0 ν =
      if ν = 0 then
        Bdd / (2 * Bv) - Bd ^ 2 / (4 * Bv ^ 2) - Ad * Bd / (4 * Av * Bv) - Ad / (r * Av)
      else 0 := by
  have hA1 : DifferentiableAt ℝ A (x 0) := hA2.differentiableAt (by norm_num)
  have hB1 : DifferentiableAt ℝ B (x 0) := hB2.differentiableAt (by norm_num)
  have hr : x 0 ≠ 0 := hch.1.ne'
  have hA : A (x 0) ≠ 0 := hch.2.1.ne'
  have hB : B (x 0) ≠ 0 := hch.2.2.1.ne'
  have hs : Real.sin (x 1) ≠ 0 := hch.2.2.2
  rw [ricci_gTOV_row A B x 0 ν
    (fun u v s => christoffel2_gTOV_eq A B x hA1 hB1 hch u v s)
    (fun u v s c => by rw [pderiv_congr_nhds (christoffel2_gTOV_eventuallyEq A B x hA2 hB2 hch u v s),
      pderiv_chrTOV_eq A B x hA2 hB2 hch u v s c])]
  induction ν using fin4_cases <;>
    simp only [Fin.sum_univ_four, chrTOV, pchrTOV,
      Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
      and_self, and_false, false_and, or_self, or_false, false_or, true_or, or_true, ↓reduceIte,
      zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;>
    (field_simp [hr, hA, hB, hs]; ring)

private lemma ricci_gTOV_1 (A B : ℝ → ℝ) (x : Point 4)
    (hA2 : ContDiffAt ℝ 2 A (x 0)) (hB2 : ContDiffAt ℝ 2 B (x 0)) (hch : tovChart A B x) (ν : Fin 4) :
    let r := x 0; let Av := A r; let Ad := deriv A r
    let Bv := B r; let Bd := deriv B r
    ricci (gTOV A B) x 1 ν =
      if ν = 1 then
        -1 + 1 / Av - r * Ad / (2 * Av ^ 2) + r * Bd / (2 * Av * Bv)
      else 0 := by
  have hA1 : DifferentiableAt ℝ A (x 0) := hA2.differentiableAt (by norm_num)
  have hB1 : DifferentiableAt ℝ B (x 0) := hB2.differentiableAt (by norm_num)
  have hr : x 0 ≠ 0 := hch.1.ne'
  have hA : A (x 0) ≠ 0 := hch.2.1.ne'
  have hB : B (x 0) ≠ 0 := hch.2.2.1.ne'
  have hs : Real.sin (x 1) ≠ 0 := hch.2.2.2
  rw [ricci_gTOV_row A B x 1 ν
    (fun u v s => christoffel2_gTOV_eq A B x hA1 hB1 hch u v s)
    (fun u v s c => by rw [pderiv_congr_nhds (christoffel2_gTOV_eventuallyEq A B x hA2 hB2 hch u v s),
      pderiv_chrTOV_eq A B x hA2 hB2 hch u v s c])]
  induction ν using fin4_cases <;>
    simp only [Fin.sum_univ_four, chrTOV, pchrTOV,
      Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
      and_self, and_false, false_and, or_self, or_false, false_or, true_or, or_true, ↓reduceIte,
      zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;>
    (field_simp [hr, hA, hB, hs]; (try rw [Real.cos_sq']); ring)

private lemma ricci_gTOV_2 (A B : ℝ → ℝ) (x : Point 4)
    (hA2 : ContDiffAt ℝ 2 A (x 0)) (hB2 : ContDiffAt ℝ 2 B (x 0)) (hch : tovChart A B x) (ν : Fin 4) :
    let r := x 0; let Av := A r; let Ad := deriv A r
    let Bv := B r; let Bd := deriv B r
    ricci (gTOV A B) x 2 ν =
      if ν = 2 then
        Real.sin (x 1) ^ 2 * (-1 + 1 / Av - r * Ad / (2 * Av ^ 2) + r * Bd / (2 * Av * Bv))
      else 0 := by
  have hA1 : DifferentiableAt ℝ A (x 0) := hA2.differentiableAt (by norm_num)
  have hB1 : DifferentiableAt ℝ B (x 0) := hB2.differentiableAt (by norm_num)
  have hr : x 0 ≠ 0 := hch.1.ne'
  have hA : A (x 0) ≠ 0 := hch.2.1.ne'
  have hB : B (x 0) ≠ 0 := hch.2.2.1.ne'
  have hs : Real.sin (x 1) ≠ 0 := hch.2.2.2
  rw [ricci_gTOV_row A B x 2 ν
    (fun u v s => christoffel2_gTOV_eq A B x hA1 hB1 hch u v s)
    (fun u v s c => by rw [pderiv_congr_nhds (christoffel2_gTOV_eventuallyEq A B x hA2 hB2 hch u v s),
      pderiv_chrTOV_eq A B x hA2 hB2 hch u v s c])]
  induction ν using fin4_cases <;>
    simp only [Fin.sum_univ_four, chrTOV, pchrTOV,
      Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
      and_self, and_false, false_and, or_self, or_false, false_or, true_or, or_true, ↓reduceIte,
      zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;>
    (field_simp [hr, hA, hB, hs]; (try rw [Real.cos_sq']); ring)

private lemma ricci_gTOV_3 (A B : ℝ → ℝ) (x : Point 4)
    (hA2 : ContDiffAt ℝ 2 A (x 0)) (hB2 : ContDiffAt ℝ 2 B (x 0)) (hch : tovChart A B x) (ν : Fin 4) :
    let r := x 0; let Av := A r; let Ad := deriv A r
    let Bv := B r; let Bd := deriv B r; let Bdd := deriv (deriv B) r
    ricci (gTOV A B) x 3 ν =
      if ν = 3 then
        -Bdd / (2 * Av) + Bd ^ 2 / (4 * Av * Bv) + Ad * Bd / (4 * Av ^ 2) - Bd / (r * Av)
      else 0 := by
  have hA1 : DifferentiableAt ℝ A (x 0) := hA2.differentiableAt (by norm_num)
  have hB1 : DifferentiableAt ℝ B (x 0) := hB2.differentiableAt (by norm_num)
  have hr : x 0 ≠ 0 := hch.1.ne'
  have hA : A (x 0) ≠ 0 := hch.2.1.ne'
  have hB : B (x 0) ≠ 0 := hch.2.2.1.ne'
  have hs : Real.sin (x 1) ≠ 0 := hch.2.2.2
  rw [ricci_gTOV_row A B x 3 ν
    (fun u v s => christoffel2_gTOV_eq A B x hA1 hB1 hch u v s)
    (fun u v s c => by rw [pderiv_congr_nhds (christoffel2_gTOV_eventuallyEq A B x hA2 hB2 hch u v s),
      pderiv_chrTOV_eq A B x hA2 hB2 hch u v s c])]
  induction ν using fin4_cases <;>
    simp only [Fin.sum_univ_four, chrTOV, pchrTOV,
      Fin.isValue, Fin.reduceEq, Fin.val_zero, Fin.val_one, Fin.val_two, fin4_val_three,
      and_self, and_false, false_and, or_self, or_false, false_or, true_or, or_true, ↓reduceIte,
      zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub, neg_zero] <;>
    (field_simp [hr, hA, hB, hs]; ring)

private lemma ricci_gTOV (A B : ℝ → ℝ) (x : Point 4)
    (hA2 : ContDiffAt ℝ 2 A (x 0)) (hB2 : ContDiffAt ℝ 2 B (x 0)) (hch : tovChart A B x)
    (μ ν : Fin 4) :
    let r := x 0; let Av := A r; let Ad := deriv A r
    let Bv := B r; let Bd := deriv B r; let Bdd := deriv (deriv B) r
    ricci (gTOV A B) x μ ν =
      if μ = 0 ∧ ν = 0 then
        Bdd / (2 * Bv) - Bd ^ 2 / (4 * Bv ^ 2) - Ad * Bd / (4 * Av * Bv) - Ad / (r * Av)
      else if μ = 1 ∧ ν = 1 then
        -1 + 1 / Av - r * Ad / (2 * Av ^ 2) + r * Bd / (2 * Av * Bv)
      else if μ = 2 ∧ ν = 2 then
        Real.sin (x 1) ^ 2 * (-1 + 1 / Av - r * Ad / (2 * Av ^ 2) + r * Bd / (2 * Av * Bv))
      else if μ = 3 ∧ ν = 3 then
        -Bdd / (2 * Av) + Bd ^ 2 / (4 * Av * Bv) + Ad * Bd / (4 * Av ^ 2) - Bd / (r * Av)
      else 0 := by
  induction μ using fin4_cases
  · rw [ricci_gTOV_0 A B x hA2 hB2 hch ν]; simp
  · rw [ricci_gTOV_1 A B x hA2 hB2 hch ν]; simp
  · rw [ricci_gTOV_2 A B x hA2 hB2 hch ν]; simp
  · rw [ricci_gTOV_3 A B x hA2 hB2 hch ν]; simp

private lemma einsteinTensor_gTOV (A B : ℝ → ℝ) (x : Point 4)
    (hA2 : ContDiffAt ℝ 2 A (x 0)) (hB2 : ContDiffAt ℝ 2 B (x 0)) (hch : tovChart A B x)
    (μ ν : Fin 4) :
    let r := x 0; let Av := A r; let Ad := deriv A r
    let Bv := B r; let Bd := deriv B r; let Bdd := deriv (deriv B) r
    einsteinTensor (gTOV A B) x μ ν =
      if μ = 0 ∧ ν = 0 then
        -Bd / (r * Bv) + Av / r ^ 2 - 1 / r ^ 2
      else if μ = 1 ∧ ν = 1 then
        r ^ 2 * (-Bdd / (2 * Av * Bv) + Bd ^ 2 / (4 * Av * Bv ^ 2) +
          Ad * Bd / (4 * Av ^ 2 * Bv) + Ad / (2 * r * Av ^ 2) - Bd / (2 * r * Av * Bv))
      else if μ = 2 ∧ ν = 2 then
        r ^ 2 * Real.sin (x 1) ^ 2 * (-Bdd / (2 * Av * Bv) + Bd ^ 2 / (4 * Av * Bv ^ 2) +
          Ad * Bd / (4 * Av ^ 2 * Bv) + Ad / (2 * r * Av ^ 2) - Bd / (2 * r * Av * Bv))
      else if μ = 3 ∧ ν = 3 then
        Bv * (-Ad / (r * Av ^ 2) - 1 / r ^ 2 + 1 / (r ^ 2 * Av))
      else 0 := by
  have hr : x 0 ≠ 0 := hch.1.ne'
  have hA : A (x 0) ≠ 0 := hch.2.1.ne'
  have hB : B (x 0) ≠ 0 := hch.2.2.1.ne'
  have hs : Real.sin (x 1) ≠ 0 := hch.2.2.2
  have hR : ricciScalar (gTOV A B) x =
      -deriv (deriv B) (x 0) / (A (x 0) * B (x 0)) +
      deriv B (x 0) ^ 2 / (2 * A (x 0) * B (x 0) ^ 2) +
      deriv A (x 0) * deriv B (x 0) / (2 * A (x 0) ^ 2 * B (x 0)) +
      2 * deriv A (x 0) / (x 0 * A (x 0) ^ 2) -
      2 * deriv B (x 0) / (x 0 * A (x 0) * B (x 0)) +
      2 / x 0 ^ 2 - 2 / (x 0 ^ 2 * A (x 0)) := by
    unfold ricciScalar
    rw [invMetric_gTOV hch]
    simp only [Fin.sum_univ_four, gTOVInv, Matrix.diagonal_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.reduceEq, ↓reduceIte,
      zero_mul, mul_zero, add_zero, zero_add]
    rw [ricci_gTOV A B x hA2 hB2 hch 0 0, ricci_gTOV A B x hA2 hB2 hch 1 1,
        ricci_gTOV A B x hA2 hB2 hch 2 2, ricci_gTOV A B x hA2 hB2 hch 3 3]
    simp only [Fin.isValue, Fin.reduceEq, and_self, ↓reduceIte, reduceCtorEq, and_false, false_and]
    field_simp [hr, hA, hB, hs]; ring
  unfold einsteinTensor
  rw [ricci_gTOV A B x hA2 hB2 hch μ ν, hR]
  fin_cases μ <;> fin_cases ν <;>
    simp [gTOV] <;>
    (field_simp [hr, hA, hB, hs]; ring)

private lemma hasDerivAt_tovMass {A : ℝ → ℝ} {r : ℝ} (hAd : DifferentiableAt ℝ A r) (hA : A r ≠ 0) :
    HasDerivAt (tovMass A) ((1 / 2 : ℝ) * (1 - (A r)⁻¹) + (r / 2) * (deriv A r / A r ^ 2)) r := by
  unfold tovMass
  have h1 : HasDerivAt (fun s : ℝ => s / 2) (1 / 2 : ℝ) r := by
    simpa using (hasDerivAt_id' r).div_const (2 : ℝ)
  have h2 : HasDerivAt (fun s : ℝ => 1 - (A s)⁻¹) (deriv A r / A r ^ 2) r := by
    convert (hasDerivAt_const r (1 : ℝ)).fun_sub (hAd.hasDerivAt.fun_inv hA) using 1; ring
  convert h1.mul h2 using 1

/-! ## 2. Proof of `EqTOVFieldEquationsAndODE` -/

theorem eqTOVFieldEquationsAndODE : EqTOVFieldEquationsAndODE := by
  refine ⟨?_, ?_, ?_⟩
  · intro A B ρ p x hA2 hB2 hch
    have hA1 : DifferentiableAt ℝ A (x 0) := hA2.differentiableAt (by norm_num)
    have hr : x 0 ≠ 0 := hch.1.ne'
    have hA : A (x 0) ≠ 0 := hch.2.1.ne'
    have hB : B (x 0) ≠ 0 := hch.2.2.1.ne'
    refine ⟨invMetric_gTOV hch, ?_⟩
    intro hfeq
    have h33 := hfeq 3 3
    have h00 := hfeq 0 0
    rw [einsteinTensor_gTOV A B x hA2 hB2 hch 3 3] at h33
    rw [einsteinTensor_gTOV A B x hA2 hB2 hch 0 0] at h00
    simp [TfluidStatic, gTOV] at h33 h00
    have hmass_val : tovMass A (x 0) = (x 0 / 2) * (1 - (A (x 0))⁻¹) := rfl
    have hr2m : x 0 - 2 * tovMass A (x 0) = x 0 / A (x 0) := by
      rw [hmass_val]; field_simp [hA]; ring
    have hr2m_ne : x 0 - 2 * tovMass A (x 0) ≠ 0 := by rw [hr2m]; exact div_ne_zero hr hA
    refine ⟨?_, ?_⟩
    · unfold TOVMassODE
      rw [(hasDerivAt_tovMass hA1 hA).deriv]
      have h33' : -deriv A (x 0) / (x 0 * A (x 0) ^ 2) - 1 / x 0 ^ 2 + 1 / (x 0 ^ 2 * A (x 0)) =
          -(8 * Real.pi * ρ (x 0)) := by
        field_simp [hr, hA, hB] at h33 ⊢
        linarith
      field_simp [hr, hA] at h33' ⊢
      nlinarith
    · unfold TOVPotentialODE
      rw [hr2m, hmass_val]
      field_simp [hr, hA, hB] at h00 ⊢
      nlinarith
  · intro A B ρ p x hA2 hB2 hp1 hch hev
    have hA1 : DifferentiableAt ℝ A (x 0) := hA2.differentiableAt (by norm_num)
    have hA'1 : DifferentiableAt ℝ (deriv A) (x 0) := diffAt_deriv2 hA2
    have hB1 : DifferentiableAt ℝ B (x 0) := hB2.differentiableAt (by norm_num)
    have hB'1 : DifferentiableAt ℝ (deriv B) (x 0) := diffAt_deriv2 hB2
    have hr : x 0 ≠ 0 := hch.1.ne'
    have hA : A (x 0) ≠ 0 := hch.2.1.ne'
    have hB : B (x 0) ≠ 0 := hch.2.2.1.ne'
    have h33 := (hev.self_of_nhds) 3 3
    have h00 := (hev.self_of_nhds) 0 0
    have h11 := (hev.self_of_nhds) 1 1
    simp only [Function.update_eq_self] at h33 h00 h11
    rw [einsteinTensor_gTOV A B x hA2 hB2 hch 3 3] at h33
    rw [einsteinTensor_gTOV A B x hA2 hB2 hch 0 0] at h00
    rw [einsteinTensor_gTOV A B x hA2 hB2 hch 1 1] at h11
    simp [TfluidStatic, gTOV] at h33 h00 h11
    -- Express 8 π p(r) on a neighborhood of x 0 from G_{00}
    have hp_ev : (fun r => 8 * Real.pi * p r) =ᶠ[𝓝 (x 0)]
        fun r => deriv B r / (r * A r * B r) - 1 / r ^ 2 + 1 / (r ^ 2 * A r) := by
      have hA2_ev : ∀ᶠ r in 𝓝 (x 0), ContDiffAt ℝ 2 A r := hA2.eventually (by simp)
      have hB2_ev : ∀ᶠ r in 𝓝 (x 0), ContDiffAt ℝ 2 B r := hB2.eventually (by simp)
      have hr_ev : ∀ᶠ r in 𝓝 (x 0), 0 < r := isOpen_Ioi.mem_nhds hch.1
      have hAp_ev : ∀ᶠ r in 𝓝 (x 0), 0 < A r := hA2.continuousAt.eventually (isOpen_Ioi.mem_nhds hch.2.1)
      have hBp_ev : ∀ᶠ r in 𝓝 (x 0), 0 < B r := hB2.continuousAt.eventually (isOpen_Ioi.mem_nhds hch.2.2.1)
      filter_upwards [hev, hA2_ev, hB2_ev, hr_ev, hAp_ev, hBp_ev] with r hfe hAr hBr hrp hAp hBp
      have hch_r : tovChart A B (Function.update x 0 r) := by
        refine ⟨by simp [hrp], by simp [hAp], by simp [hBp], ?_⟩
        simpa [Function.update_of_ne (by decide : (1 : Fin 4) ≠ 0)] using hch.2.2.2
      have h00_r := hfe 0 0
      rw [einsteinTensor_gTOV A B (Function.update x 0 r) (by simpa using hAr) (by simpa using hBr) hch_r 0 0] at h00_r
      simp [TfluidStatic, gTOV] at h00_r
      field_simp [hrp.ne', hAp.ne', hBp.ne'] at h00_r ⊢
      linarith
    have hd_lhs : HasDerivAt (fun r => 8 * Real.pi * p r) (8 * Real.pi * deriv p (x 0)) (x 0) :=
      hp1.hasDerivAt.const_mul (8 * Real.pi)
    have hd_t1 : HasDerivAt (fun r => deriv B r / (r * A r * B r))
        ((deriv (deriv B) (x 0) * (x 0 * A (x 0) * B (x 0)) -
          deriv B (x 0) * ((A (x 0) + x 0 * deriv A (x 0)) * B (x 0) + x 0 * A (x 0) * deriv B (x 0))) /
          (x 0 * A (x 0) * B (x 0)) ^ 2) (x 0) := by
      have hden : HasDerivAt (fun r => r * A r * B r)
          ((A (x 0) + x 0 * deriv A (x 0)) * B (x 0) + x 0 * A (x 0) * deriv B (x 0)) (x 0) := by
        have h1 : HasDerivAt (fun r => r * A r) (A (x 0) + x 0 * deriv A (x 0)) (x 0) := by
          convert (hasDerivAt_id' (x 0)).mul hA1.hasDerivAt using 1; ring
        exact h1.mul hB1.hasDerivAt
      have hne : x 0 * A (x 0) * B (x 0) ≠ 0 := mul_ne_zero (mul_ne_zero hr hA) hB
      exact hB'1.hasDerivAt.div hden hne
    have hd_t2 : HasDerivAt (fun r : ℝ => 1 / r ^ 2) (-2 / x 0 ^ 3) (x 0) := by
      have hden : HasDerivAt (fun r : ℝ => r ^ 2) (2 * x 0) (x 0) := by
        convert (hasDerivAt_id' (x 0)).pow 2 using 1; ring
      convert (hasDerivAt_const (x 0) (1 : ℝ)).div hden (pow_ne_zero 2 hr) using 1
      field_simp [hr]; ring
    have hd_t3 : HasDerivAt (fun r : ℝ => 1 / (r ^ 2 * A r))
        (-(2 * x 0 * A (x 0) + x 0 ^ 2 * deriv A (x 0)) / (x 0 ^ 2 * A (x 0)) ^ 2) (x 0) := by
      have hden : HasDerivAt (fun r : ℝ => r ^ 2 * A r)
          (2 * x 0 * A (x 0) + x 0 ^ 2 * deriv A (x 0)) (x 0) := by
        have hr2 : HasDerivAt (fun r : ℝ => r ^ 2) (2 * x 0) (x 0) := by
          convert (hasDerivAt_id' (x 0)).pow 2 using 1; ring
        exact hr2.mul hA1.hasDerivAt
      convert (hasDerivAt_const (x 0) (1 : ℝ)).div hden (mul_ne_zero (pow_ne_zero 2 hr) hA) using 1
      ring
    have hd_rhs := (hd_t1.sub hd_t2).add hd_t3
    have hdp_eq := (hd_lhs.congr_of_eventuallyEq hp_ev.symm).unique hd_rhs
    -- Algebraic Bianchi elimination of B'' using h11, h00, h33
    have hp_val : 8 * Real.pi * p (x 0) =
        deriv B (x 0) / (x 0 * A (x 0) * B (x 0)) - 1 / x 0 ^ 2 + 1 / (x 0 ^ 2 * A (x 0)) := by
      field_simp [hr, hA, hB] at h00 ⊢; linarith
    have hρ_val : 8 * Real.pi * ρ (x 0) =
        deriv A (x 0) / (x 0 * A (x 0) ^ 2) + 1 / x 0 ^ 2 - 1 / (x 0 ^ 2 * A (x 0)) := by
      field_simp [hr, hA, hB] at h33 ⊢
      linarith
    have h11' : -deriv (deriv B) (x 0) / (2 * A (x 0) * B (x 0)) +
        deriv B (x 0) ^ 2 / (4 * A (x 0) * B (x 0) ^ 2) +
        deriv A (x 0) * deriv B (x 0) / (4 * A (x 0) ^ 2 * B (x 0)) +
        deriv A (x 0) / (2 * x 0 * A (x 0) ^ 2) -
        deriv B (x 0) / (2 * x 0 * A (x 0) * B (x 0)) = -(8 * Real.pi * p (x 0)) := by
      have hr2 : x 0 ^ 2 ≠ 0 := pow_ne_zero 2 hr
      have : x 0 ^ 2 * (-deriv (deriv B) (x 0) / (2 * A (x 0) * B (x 0)) +
          deriv B (x 0) ^ 2 / (4 * A (x 0) * B (x 0) ^ 2) +
          deriv A (x 0) * deriv B (x 0) / (4 * A (x 0) ^ 2 * B (x 0)) +
          deriv A (x 0) / (2 * x 0 * A (x 0) ^ 2) -
          deriv B (x 0) / (2 * x 0 * A (x 0) * B (x 0)) + 8 * Real.pi * p (x 0)) = 0 := by linarith
      linarith [(mul_eq_zero.mp this).resolve_left hr2]
    have hdp_B : 8 * Real.pi * deriv p (x 0) =
        -(deriv B (x 0) / (2 * B (x 0))) * (8 * Real.pi * (ρ (x 0) + p (x 0))) := by
      have hsum : 8 * Real.pi * (ρ (x 0) + p (x 0)) =
          deriv A (x 0) / (x 0 * A (x 0) ^ 2) + deriv B (x 0) / (x 0 * A (x 0) * B (x 0)) := by
        linarith [hp_val, hρ_val]
      rw [hsum, hdp_eq]
      rw [hp_val] at h11'
      field_simp [hr, hA, hB] at h11' ⊢
      linear_combination -(1 / 2 : ℝ) * h11'
    have hpot : deriv B (x 0) / (2 * B (x 0)) =
        (tovMass A (x 0) + 4 * Real.pi * x 0 ^ 3 * p (x 0)) / (x 0 * (x 0 - 2 * tovMass A (x 0))) := by
      have hr2m : x 0 - 2 * tovMass A (x 0) = x 0 / A (x 0) := by
        unfold tovMass; field_simp [hA]; ring
      rw [hr2m]; unfold tovMass
      field_simp [hr, hA, hB] at h00 ⊢
      nlinarith
    unfold TOVPressureODE
    rw [mul_div_assoc, ← hpot]
    have h8pi : 8 * Real.pi ≠ 0 := by positivity
    have hmul : 8 * Real.pi * deriv p (x 0) =
        8 * Real.pi * -((ρ (x 0) + p (x 0)) * (deriv B (x 0) / (2 * B (x 0)))) := by
      linarith [hdp_B]
    exact mul_left_cancel₀ h8pi hmul
  · intro m ρ p r hr hm h2m hρ hp htov
    rw [htov]
    have hr2m : 0 < r - 2 * m r := sub_pos.mpr h2m
    have h1 : ρ r * m r < (ρ r + p r) * (m r + 4 * Real.pi * r ^ 3 * p r) := by
      have h4p : 0 < 4 * Real.pi * r ^ 3 * p r := by positivity
      nlinarith
    have h2 : r * (r - 2 * m r) < r ^ 2 := by nlinarith
    have hfrac : ρ r * m r / r ^ 2 <
        (ρ r + p r) * (m r + 4 * Real.pi * r ^ 3 * p r) / (r * (r - 2 * m r)) := by
      rw [div_lt_div_iff₀ (sq_pos_of_pos hr) (mul_pos hr hr2m)]
      have hrm : 0 < ρ r * m r := mul_pos hρ hm
      have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
      have hrr : 0 < r * (r - 2 * m r) := mul_pos hr hr2m
      nlinarith
    linarith

/-! ## 3. Exact Schwarzschild (1916) interior match -/

private lemma one_sub_div_pos {Rc r : ℝ} (hRc : 0 < Rc) (hr0 : 0 ≤ r) (hr : r < Rc) :
    0 < 1 - r ^ 2 / Rc ^ 2 := by
  have hsq : r ^ 2 < Rc ^ 2 := sq_lt_sq' (by linarith) hr
  have hdiv : r ^ 2 / Rc ^ 2 < 1 := (div_lt_one (sq_pos_of_pos hRc)).mpr hsq
  linarith

private lemma hasDerivAt_schwIntS_tov {Rc r : ℝ} (hRc : 0 < Rc) (hr0 : 0 ≤ r) (hr : r < Rc) :
    HasDerivAt (schwIntS Rc) (-r / (Rc ^ 2 * schwIntS Rc r)) r := by
  have hpos := one_sub_div_pos hRc hr0 hr
  have hs : schwIntS Rc r ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hinner : HasDerivAt (fun t : ℝ => 1 - t ^ 2 / Rc ^ 2) (-(2 * r / Rc ^ 2)) r := by
    have h1 : HasDerivAt (fun t : ℝ => t ^ 2 / Rc ^ 2) (2 * r / Rc ^ 2) r := by
      convert ((hasDerivAt_id' r).pow 2).div_const (Rc ^ 2) using 1; ring
    convert (hasDerivAt_const r (1 : ℝ)).sub h1 using 1; ring
  have hcomp : HasDerivAt (schwIntS Rc)
      (-(2 * r / Rc ^ 2) / (2 * schwIntS Rc r)) r := by
    unfold schwIntS
    exact hasDerivAt_sqrt_pos hinner hpos
  convert hcomp using 1
  field_simp [hRc.ne', hs]

private lemma schwIntB_pos_of_buchdahl {Rc Ra r : ℝ} (hRc : 0 < Rc) (hRa : 0 < Ra) (hRaRc : Ra < Rc)
    (hbuch : (9 / 8 : ℝ) * (Ra ^ 3 / Rc ^ 2) < Ra) (hr0 : 0 ≤ r) (hr : r ≤ Ra) :
    0 < schwIntB Rc Ra r := by
  have hSa2 : schwIntS Rc Ra ^ 2 = 1 - Ra ^ 2 / Rc ^ 2 :=
    Real.sq_sqrt (one_sub_div_pos hRc hRa.le hRaRc).le
  have hSr2 : schwIntS Rc r ^ 2 = 1 - r ^ 2 / Rc ^ 2 :=
    Real.sq_sqrt (one_sub_div_pos hRc hr0 (lt_of_le_of_lt hr hRaRc)).le
  have hRa2 : Ra ^ 2 / Rc ^ 2 < 8 / 9 := by
    have hmul : Ra * (Ra ^ 2 / Rc ^ 2) < Ra * (8 / 9 : ℝ) := by
      have : (9 / 8 : ℝ) * (Ra ^ 3 / Rc ^ 2) = (9 / 8 : ℝ) * (Ra * (Ra ^ 2 / Rc ^ 2)) := by ring
      nlinarith
    exact lt_of_mul_lt_mul_left hmul hRa.le
  have hSa_gt : (1 / 3 : ℝ) < schwIntS Rc Ra := by
    have hpos : 0 ≤ schwIntS Rc Ra := Real.sqrt_nonneg _
    nlinarith
  have hSr_le : schwIntS Rc r ≤ 1 := by
    have hle : 1 - r ^ 2 / Rc ^ 2 ≤ 1 := by
      have : 0 ≤ r ^ 2 / Rc ^ 2 := div_nonneg (sq_nonneg r) (sq_nonneg Rc)
      linarith
    exact (Real.sqrt_le_one).mpr hle
  unfold schwIntB; linarith

theorem eqTOVSchwarzschildInteriorMatch : EqTOVSchwarzschildInteriorMatch := by
  intro Rc Ra hRc hRa hRaRc hbuch
  refine ⟨?_, ?_, ?_⟩
  · intro x
    ext i j
    fin_cases i <;> fin_cases j <;> simp [gTOV, gSchwInt]
  · intro r hr hrRa
    have hrRc : r < Rc := lt_trans hrRa hRaRc
    have hpos := one_sub_div_pos hRc hr.le hrRc
    have hSpos : 0 < schwIntS Rc r := Real.sqrt_pos.mpr hpos
    have hS2 : schwIntS Rc r ^ 2 = 1 - r ^ 2 / Rc ^ 2 := Real.sq_sqrt hpos.le
    have hBpos : 0 < schwIntB Rc Ra r := schwIntB_pos_of_buchdahl hRc hRa hRaRc hbuch hr.le hrRa.le
    have htm_all : ∀ s : ℝ, tovMass (fun u => (1 - u ^ 2 / Rc ^ 2)⁻¹) s = s ^ 3 / (2 * Rc ^ 2) := by
      intro s; unfold tovMass; rw [inv_inv]; field_simp [hRc.ne']; ring
    have htm : tovMass (fun u => (1 - u ^ 2 / Rc ^ 2)⁻¹) r = r ^ 3 / (2 * Rc ^ 2) := htm_all r
    have htm_vol : tovMass (fun u => (1 - u ^ 2 / Rc ^ 2)⁻¹) r =
        (4 * Real.pi / 3) * (3 / (8 * Real.pi * Rc ^ 2)) * r ^ 3 := by
      rw [htm]; field_simp [hRc.ne', Real.pi_ne_zero]; ring
    have hmass_ode : TOVMassODE (tovMass (fun u => (1 - u ^ 2 / Rc ^ 2)⁻¹))
        (fun _ => 3 / (8 * Real.pi * Rc ^ 2)) r := by
      unfold TOVMassODE
      have hfn : tovMass (fun u => (1 - u ^ 2 / Rc ^ 2)⁻¹) = fun s => s ^ 3 / (2 * Rc ^ 2) :=
        funext htm_all
      rw [hfn]
      have hd : HasDerivAt (fun s : ℝ => s ^ 3 / (2 * Rc ^ 2)) (3 * r ^ 2 / (2 * Rc ^ 2)) r := by
        convert ((hasDerivAt_id' r).pow 3).div_const (2 * Rc ^ 2) using 1; ring
      rw [hd.deriv]; field_simp [hRc.ne', Real.pi_ne_zero]; norm_num
    have hdB : HasDerivAt (fun s => schwIntB Rc Ra s ^ 2)
        (2 * schwIntB Rc Ra r * (r / (2 * Rc ^ 2 * schwIntS Rc r))) r := by
      have hB1 : HasDerivAt (schwIntB Rc Ra) (r / (2 * Rc ^ 2 * schwIntS Rc r)) r := by
        unfold schwIntB
        convert (hasDerivAt_const r ((3 / 2 : ℝ) * schwIntS Rc Ra)).sub
          ((hasDerivAt_schwIntS_tov hRc hr.le hrRc).const_mul (1 / 2 : ℝ)) using 1; ring
      convert hB1.fun_pow 2 using 1; ring
    have hr2m : r - 2 * tovMass (fun u => (1 - u ^ 2 / Rc ^ 2)⁻¹) r = r * schwIntS Rc r ^ 2 := by
      rw [htm, hS2]; field_simp [hRc.ne']
    have h3S_pos : 0 < 3 * schwIntS Rc Ra - schwIntS Rc r := by
      have : schwIntB Rc Ra r = (3 * schwIntS Rc Ra - schwIntS Rc r) / 2 := by
        unfold schwIntB; ring
      linarith
    have hpot_ode : TOVPotentialODE (fun s => schwIntB Rc Ra s ^ 2)
        (tovMass (fun u => (1 - u ^ 2 / Rc ^ 2)⁻¹))
        (pSchwInt (3 / (8 * Real.pi * Rc ^ 2)) Rc Ra) r := by
      unfold TOVPotentialODE
      rw [hdB.deriv, hr2m, htm]
      unfold pSchwInt schwIntB
      field_simp [hr.ne', hRc.ne', hSpos.ne', hBpos.ne', h3S_pos.ne', Real.pi_ne_zero]
      have hBdef : 2 * ((3 / 2 : ℝ) * schwIntS Rc Ra - 1 / 2 * schwIntS Rc r) =
          3 * schwIntS Rc Ra - schwIntS Rc r := by ring
      nlinarith [hS2]
    have hpres_ode : TOVPressureODE (tovMass (fun u => (1 - u ^ 2 / Rc ^ 2)⁻¹))
        (fun _ => 3 / (8 * Real.pi * Rc ^ 2))
        (pSchwInt (3 / (8 * Real.pi * Rc ^ 2)) Rc Ra) r := by
      unfold TOVPressureODE
      have hdS := hasDerivAt_schwIntS_tov hRc hr.le hrRc
      have hdp : HasDerivAt (pSchwInt (3 / (8 * Real.pi * Rc ^ 2)) Rc Ra)
          ((3 / (8 * Real.pi * Rc ^ 2)) *
            (2 * schwIntS Rc Ra * (-r / (Rc ^ 2 * schwIntS Rc r))) /
            (3 * schwIntS Rc Ra - schwIntS Rc r) ^ 2) r := by
        unfold pSchwInt
        have hnum : HasDerivAt (fun s => (3 / (8 * Real.pi * Rc ^ 2)) * (schwIntS Rc s - schwIntS Rc Ra))
            ((3 / (8 * Real.pi * Rc ^ 2)) * (-r / (Rc ^ 2 * schwIntS Rc r))) r := by
          convert (hdS.fun_sub (hasDerivAt_const r (schwIntS Rc Ra))).const_mul (3 / (8 * Real.pi * Rc ^ 2)) using 1
          ring
        have hden : HasDerivAt (fun s => 3 * schwIntS Rc Ra - schwIntS Rc s)
            (-(-r / (Rc ^ 2 * schwIntS Rc r))) r := by
          convert (hasDerivAt_const r (3 * schwIntS Rc Ra)).fun_sub hdS using 1; ring
        convert hnum.div hden h3S_pos.ne' using 1; ring
      rw [hdp.deriv, hr2m, htm]
      unfold pSchwInt
      field_simp [hr.ne', hRc.ne', hSpos.ne', h3S_pos.ne', Real.pi_ne_zero]
      nlinarith [hS2]
    exact ⟨htm, htm_vol, hmass_ode, hpot_ode, hpres_ode⟩
  · intro x hx
    have htmRa : tovMass (fun u => (1 - u ^ 2 / Rc ^ 2)⁻¹) Ra = Ra ^ 3 / (2 * Rc ^ 2) := by
      unfold tovMass; rw [inv_inv]; field_simp [hRc.ne']; ring
    have hSa2 : schwIntS Rc Ra ^ 2 = 1 - Ra ^ 2 / Rc ^ 2 :=
      Real.sq_sqrt (one_sub_div_pos hRc hRa.le hRaRc).le
    refine ⟨?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [gTOV, gSchw, hx, htmRa, schwIntB]
      · field_simp [hRc.ne', hRa.ne']
      · have hB : (3 / 2 * schwIntS Rc Ra - 2⁻¹ * schwIntS Rc Ra) ^ 2 = schwIntS Rc Ra ^ 2 := by ring
        rw [hB, hSa2]; field_simp [hRc.ne', hRa.ne']
    · unfold pSchwInt; simp

/-! ## 4. Proof of Buchdahl's (1959) compactness bound (`2 M / R < 8/9`) for supplied `m`, `ζ` -/

theorem eqBuchdahlCompactnessBound : EqBuchdahlCompactnessBound := by
  refine ⟨?_, ?_⟩
  · -- Part 1: Buchdahl's differential identity from isotropic pressure G_{00}/A = G_{11}/r²
    intro f ζ x
    dsimp only
    intro hf2 hζ2 hr hf hζ hs hiso
    set A : ℝ → ℝ := fun r => (f r ^ 2)⁻¹
    set B : ℝ → ℝ := fun r => ζ r ^ 2
    have hf1 : DifferentiableAt ℝ f (x 0) := hf2.differentiableAt (by norm_num)
    have hζ1 : DifferentiableAt ℝ ζ (x 0) := hζ2.differentiableAt (by norm_num)
    have hζ'1 : DifferentiableAt ℝ (deriv ζ) (x 0) := diffAt_deriv2 hζ2
    have hA2 : ContDiffAt ℝ 2 A (x 0) := (hf2.pow 2).inv (pow_ne_zero 2 hf.ne')
    have hB2 : ContDiffAt ℝ 2 B (x 0) := hζ2.pow 2
    have hch : tovChart A B x := ⟨hr, inv_pos.mpr (sq_pos_of_pos hf), sq_pos_of_pos hζ, hs⟩
    change einsteinTensor (gTOV A B) x 0 0 / A (x 0) = einsteinTensor (gTOV A B) x 1 1 / x 0 ^ 2 at hiso
    rw [einsteinTensor_gTOV A B x hA2 hB2 hch 0 0,
        einsteinTensor_gTOV A B x hA2 hB2 hch 1 1] at hiso
    simp only [Fin.isValue, Fin.reduceEq, and_self, ↓reduceIte, reduceCtorEq, and_false, false_and] at hiso
    have hdA : deriv A (x 0) = -2 * deriv f (x 0) / f (x 0) ^ 3 := by
      have h : HasDerivAt A (-(2 * f (x 0) * deriv f (x 0)) / (f (x 0) ^ 2) ^ 2) (x 0) := by
        have hsq : HasDerivAt (fun r => f r ^ 2) (2 * f (x 0) * deriv f (x 0)) (x 0) := by
          convert hf1.hasDerivAt.fun_pow 2 using 1; ring
        exact hsq.inv (pow_ne_zero 2 hf.ne')
      rw [h.deriv]; field_simp [hf.ne']
    have hdB_ev : deriv B =ᶠ[𝓝 (x 0)] fun r => 2 * ζ r * deriv ζ r := by
      filter_upwards [hζ2.eventually (by simp)] with r hr2
      have hd : HasDerivAt B (2 * ζ r * deriv ζ r) r := by
        convert (hr2.differentiableAt (by norm_num)).hasDerivAt.fun_pow 2 using 1; ring
      exact hd.deriv
    have hdB : deriv B (x 0) = 2 * ζ (x 0) * deriv ζ (x 0) := hdB_ev.self_of_nhds
    have hd2B : deriv (deriv B) (x 0) = 2 * deriv ζ (x 0) ^ 2 + 2 * ζ (x 0) * deriv (deriv ζ) (x 0) := by
      have h : HasDerivAt (fun r => 2 * ζ r * deriv ζ r)
          (2 * deriv ζ (x 0) ^ 2 + 2 * ζ (x 0) * deriv (deriv ζ) (x 0)) (x 0) := by
        convert (hζ1.hasDerivAt.const_mul 2).mul hζ'1.hasDerivAt using 1; ring
      exact (h.congr_of_eventuallyEq hdB_ev).deriv
    have hd_lhs : HasDerivAt (fun r => f r * deriv ζ r / r)
        (((deriv f (x 0) * deriv ζ (x 0) + f (x 0) * deriv (deriv ζ) (x 0)) * x 0 -
          f (x 0) * deriv ζ (x 0)) / x 0 ^ 2) (x 0) := by
      have hnum : HasDerivAt (fun r => f r * deriv ζ r)
          (deriv f (x 0) * deriv ζ (x 0) + f (x 0) * deriv (deriv ζ) (x 0)) (x 0) :=
        hf1.hasDerivAt.mul hζ'1.hasDerivAt
      convert hnum.div (hasDerivAt_id' (x 0)) hr.ne' using 1; ring
    have htm_eq : (fun r => tovMass A r / r ^ 3) =ᶠ[𝓝 (x 0)] fun r => (1 - f r ^ 2) / (2 * r ^ 2) := by
      filter_upwards [isOpen_Ioi.mem_nhds hr] with r hrp
      have hrp0 : r ≠ 0 := ne_of_gt hrp
      unfold tovMass A
      rw [inv_inv]
      field_simp [hrp0]
    have hd_rhs : HasDerivAt (fun r => (1 - f r ^ 2) / (2 * r ^ 2))
        ((-2 * f (x 0) * deriv f (x 0) * (2 * x 0 ^ 2) - (1 - f (x 0) ^ 2) * (4 * x 0)) /
          (2 * x 0 ^ 2) ^ 2) (x 0) := by
      have hnum : HasDerivAt (fun r => 1 - f r ^ 2) (-(2 * f (x 0) * deriv f (x 0))) (x 0) := by
        have hsq : HasDerivAt (fun r => f r ^ 2) (2 * f (x 0) * deriv f (x 0)) (x 0) := by
          convert hf1.hasDerivAt.fun_pow 2 using 1; ring
        convert (hasDerivAt_const (x 0) (1 : ℝ)).fun_sub hsq using 1; ring
      have hden : HasDerivAt (fun r : ℝ => 2 * r ^ 2) (4 * x 0) (x 0) := by
        convert ((hasDerivAt_id' (x 0)).pow 2).const_mul 2 using 1; ring
      convert hnum.div hden (by positivity) using 1; ring
    rw [hd_lhs.deriv, (hd_rhs.congr_of_eventuallyEq htm_eq).deriv]
    rw [hdA, hdB, hd2B] at hiso
    dsimp only [A, B] at hiso
    field_simp [hr.ne', hf.ne', hζ.ne'] at hiso ⊢
    apply mul_left_cancel₀ hζ.ne'
    linear_combination hiso
  · -- Part 2: Universal Buchdahl compactness bound 2 M / R < 8/9
    intro m ζ R hR hmR h2mR hζ_cont h2m hζ_reg hm_reg hbuch hζR hhR
    set f : ℝ → ℝ := fun r => Real.sqrt (1 - 2 * m r / r)
    set h : ℝ → ℝ := fun r => f r * deriv ζ r / r
    have hf_pos : ∀ r ∈ Ioc 0 R, 0 < f r := by
      intro r hr
      have hsub : 0 < 1 - 2 * m r / r := by
        have : 2 * m r / r < 1 := (div_lt_one hr.1).mpr (h2m r hr)
        linarith
      exact Real.sqrt_pos.mpr hsub
    have hf_sq : ∀ r ∈ Ioc 0 R, f r ^ 2 = 1 - 2 * m r / r := by
      intro r hr
      have hsub : 0 < 1 - 2 * m r / r := by
        have : 2 * m r / r < 1 := (div_lt_one hr.1).mpr (h2m r hr)
        linarith
      exact Real.sq_sqrt hsub.le
    -- Step A: m(r)/r³ is antitone on (0, R], so m(r)/r³ ≥ m(R)/R³
    have hm3_anti : AntitoneOn (fun r => m r / r ^ 3) (Ioc 0 R) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 R)
      · intro r hr
        have hd : DifferentiableAt ℝ (fun s => m s / s ^ 3) r :=
          (hm_reg r hr).1.div (differentiableAt_id.pow 3) (pow_ne_zero 3 hr.1.ne')
        exact hd.continuousAt.continuousWithinAt
      · intro r hr
        rw [interior_Ioc] at hr
        have hr' : r ∈ Ioc 0 R := ⟨hr.1, hr.2.le⟩
        exact ((hm_reg r hr').1.div (differentiableAt_id.pow 3) (pow_ne_zero 3 hr'.1.ne')).differentiableWithinAt
      · intro r hr
        rw [interior_Ioc] at hr
        exact (hm_reg r ⟨hr.1, hr.2.le⟩).2
    -- Step B: h(r) = f(r) ζ'(r) / r is antitone on (0, R], so h(r) ≥ h(R) = m(R) / R³
    have hh_diff : ∀ r ∈ Ioc 0 R, DifferentiableAt ℝ h r := by
      intro r hr
      have hsub : 0 < 1 - 2 * m r / r := by
        have : 2 * m r / r < 1 := (div_lt_one hr.1).mpr (h2m r hr)
        linarith
      have hf_diff : DifferentiableAt ℝ f r := by
        have h1 : DifferentiableAt ℝ (fun s => 1 - 2 * m s / s) r :=
          (differentiableAt_const 1).sub (((hm_reg r hr).1.const_mul 2).div differentiableAt_id hr.1.ne')
        exact (hasDerivAt_sqrt_pos h1.hasDerivAt hsub).differentiableAt
      have hζ'_diff : DifferentiableAt ℝ (deriv ζ) r := diffAt_deriv2 (hζ_reg r hr).1
      exact (hf_diff.mul hζ'_diff).div differentiableAt_id hr.1.ne'
    have hh_anti : AntitoneOn h (Ioc 0 R) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ioc 0 R)
      · intro r hr; exact (hh_diff r hr).continuousAt.continuousWithinAt
      · intro r hr
        rw [interior_Ioc] at hr
        exact (hh_diff r ⟨hr.1, hr.2.le⟩).differentiableWithinAt
      · intro r hr
        rw [interior_Ioc] at hr
        have hr' : r ∈ Ioc 0 R := ⟨hr.1, hr.2.le⟩
        rw [hbuch r hr']
        exact mul_nonpos_of_nonneg_of_nonpos
          (div_nonneg (hζ_reg r hr').2.le (hf_pos r hr').le) (hm_reg r hr').2
    -- Step C: Monotone comparison function g(r) = ζ(r) + (1/2) √(1 − (2 M / R³) r²) has g'(r) ≥ 0 on (0, R)
    set c := 2 * m R / R ^ 3
    have hc_pos : 0 < c := by positivity
    have hcomp_pos : ∀ r ∈ Icc 0 R, 0 < 1 - c * r ^ 2 := by
      intro r hr
      have hcr : c * r ^ 2 ≤ 2 * m R / R := by
        have hr2 : r ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [hr.1]) hr.2
        have h1 : c * r ^ 2 ≤ c * R ^ 2 := mul_le_mul_of_nonneg_left hr2 hc_pos.le
        have h2 : c * R ^ 2 = 2 * m R / R := by dsimp only [c]; field_simp [hR.ne']
        linarith
      have h2mR' : 2 * m R / R < 1 := (div_lt_one hR).mpr h2mR
      linarith
    set g : ℝ → ℝ := fun r => ζ r + (1 / 2 : ℝ) * Real.sqrt (1 - c * r ^ 2)
    have hg_mono : MonotoneOn g (Icc 0 R) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 R)
      · refine hζ_cont.add (continuousOn_const.mul ?_)
        have hc_cont : Continuous (fun r : ℝ => Real.sqrt (1 - c * r ^ 2)) := by fun_prop
        exact hc_cont.continuousOn
      · intro r hr
        rw [interior_Icc] at hr
        have hr' : r ∈ Ioc 0 R := ⟨hr.1, hr.2.le⟩
        have hζ1 : DifferentiableAt ℝ ζ r := (hζ_reg r hr').1.differentiableAt (by norm_num)
        have hpos := hcomp_pos r ⟨hr.1.le, hr.2.le⟩
        have hsq : DifferentiableAt ℝ (fun s => Real.sqrt (1 - c * s ^ 2)) r := by
          have hin : DifferentiableAt ℝ (fun s => 1 - c * s ^ 2) r := by fun_prop
          exact (hasDerivAt_sqrt_pos hin.hasDerivAt hpos).differentiableAt
        exact (hζ1.add (hsq.const_mul (1 / 2 : ℝ))).differentiableWithinAt
      · intro r hr
        rw [interior_Icc] at hr
        have hr' : r ∈ Ioc 0 R := ⟨hr.1, hr.2.le⟩
        have hpos := hcomp_pos r ⟨hr.1.le, hr.2.le⟩
        have hspos : 0 < Real.sqrt (1 - c * r ^ 2) := Real.sqrt_pos.mpr hpos
        have hζ1 : DifferentiableAt ℝ ζ r := (hζ_reg r hr').1.differentiableAt (by norm_num)
        have hd_sqrt : HasDerivAt (fun s => (1 / 2 : ℝ) * Real.sqrt (1 - c * s ^ 2))
            (-(c * r / (2 * Real.sqrt (1 - c * r ^ 2)))) r := by
          have hin : HasDerivAt (fun s : ℝ => 1 - c * s ^ 2) (-(2 * c * r)) r := by
            have h1 : HasDerivAt (fun s : ℝ => c * s ^ 2) (2 * c * r) r := by
              convert ((hasDerivAt_id' r).pow 2).const_mul c using 1; ring
            convert (hasDerivAt_const r (1 : ℝ)).fun_sub h1 using 1; ring
          convert (hasDerivAt_sqrt_pos hin hpos).const_mul (1 / 2 : ℝ) using 1
          field_simp [hspos.ne']
        have hdg : HasDerivAt g (deriv ζ r - c * r / (2 * Real.sqrt (1 - c * r ^ 2))) r := by
          convert hζ1.hasDerivAt.add hd_sqrt using 1
        rw [hdg.deriv]
        -- Use h(r) ≥ h(R) = m R / R³ and f(r) ≤ √(1 − c r²)
        have hh_ge : m R / R ^ 3 ≤ h r := by
          have := hh_anti hr' ⟨hR, le_rfl⟩ hr.2.le
          dsimp only [h] at hhR this ⊢
          linarith
        have hζ'_ge : (m R / R ^ 3) * (r / f r) ≤ deriv ζ r := by
          have hfr : 0 < f r := hf_pos r hr'
          have hmul : (m R / R ^ 3) * r ≤ f r * deriv ζ r := by
            have h1 : (m R / R ^ 3) * r ≤ (f r * deriv ζ r / r) * r :=
              mul_le_mul_of_nonneg_right hh_ge hr.1.le
            have h2 : (f r * deriv ζ r / r) * r = f r * deriv ζ r := by field_simp [hr.1.ne']
            linarith
          rw [mul_div_assoc', div_le_iff₀ hfr]; linarith
        have hf_le : f r ≤ Real.sqrt (1 - c * r ^ 2) := by
          apply Real.sqrt_le_sqrt
          have hm3_ge : m R / R ^ 3 ≤ m r / r ^ 3 := hm3_anti hr' ⟨hR, le_rfl⟩ hr.2.le
          have hmul : c * r ^ 2 ≤ 2 * m r / r := by
            have h1 : (m R / R ^ 3) * (2 * r ^ 2) ≤ (m r / r ^ 3) * (2 * r ^ 2) :=
              mul_le_mul_of_nonneg_right hm3_ge (by positivity)
            have h2 : (m R / R ^ 3) * (2 * r ^ 2) = c * r ^ 2 := by dsimp only [c]; ring
            have h3 : (m r / r ^ 3) * (2 * r ^ 2) = 2 * m r / r := by field_simp [hr.1.ne']
            linarith
          linarith
        have hfrac_le : c * r / (2 * Real.sqrt (1 - c * r ^ 2)) ≤ (m R / R ^ 3) * (r / f r) := by
          have hfr : 0 < f r := hf_pos r hr'
          have hrew : c * r / (2 * Real.sqrt (1 - c * r ^ 2)) =
              (m R / R ^ 3) * (r / Real.sqrt (1 - c * r ^ 2)) := by
            dsimp only [c]; field_simp [hR.ne', hspos.ne']
          rw [hrew]
          have hinv : r / Real.sqrt (1 - c * r ^ 2) ≤ r / f r :=
            div_le_div_of_nonneg_left hr.1.le hfr hf_le
          exact mul_le_mul_of_nonneg_left hinv (by positivity)
        linarith
    -- Step D: Evaluate g(0) ≤ g(R) to obtain ζ(0) ≤ (3/2) √(1 − 2 M/R) − 1/2
    have hg0R : g 0 ≤ g R := hg_mono ⟨le_rfl, hR.le⟩ ⟨hR.le, le_rfl⟩ hR.le
    have hg0 : g 0 = ζ 0 + 1 / 2 := by
      dsimp only [g]; simp
    have hgR : g R = (3 / 2 : ℝ) * Real.sqrt (1 - 2 * m R / R) := by
      dsimp only [g, c]
      have hcr : 2 * m R / R ^ 3 * R ^ 2 = 2 * m R / R := by field_simp [hR.ne']
      rw [hcr, hζR]; ring
    have hbound : ζ 0 ≤ (3 / 2 : ℝ) * Real.sqrt (1 - 2 * m R / R) - 1 / 2 := by linarith
    refine ⟨hbound, ?_⟩
    intro hζ0
    have hsqrt_gt : (1 / 3 : ℝ) < Real.sqrt (1 - 2 * m R / R) := by linarith
    have hsub_nn : 0 ≤ 1 - 2 * m R / R := by
      have : 2 * m R / R < 1 := (div_lt_one hR).mpr h2mR
      linarith
    have hsq : (1 / 3 : ℝ) ^ 2 < Real.sqrt (1 - 2 * m R / R) ^ 2 :=
      sq_lt_sq' (by linarith) hsqrt_gt
    rw [Real.sq_sqrt hsub_nn] at hsq
    linarith

end Einstein1939.TOV
