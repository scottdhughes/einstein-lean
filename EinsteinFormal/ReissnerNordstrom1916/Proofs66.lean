import EinsteinFormal.ReissnerNordstrom1916.Statements66
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Proofs toward Birkhoff's theorem (1923) and for Reissner–Nordström (1916/1918), leg 66

Proves all three statements of `EinsteinFormal.ReissnerNordstrom1916.Statements66`:
* `eqBirkhoffTheorem`
* `eqReissnerNordstrom`
* `eqReissnerNordstromHorizons`
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Einstein1916.ReissnerNordstrom

open Matrix Finset Set Filter Topology
open EinsteinFormal.Core
open Einstein1916.Schwarzschild (gSchw kretschmann)

/-! ## 1. Shared coordinate partial-derivative & `C²` calculus helpers -/

private lemma pderiv_coord66 (f : ℝ → ℝ) (i c : Fin 4) (x : Point 4) (hf : DifferentiableAt ℝ f (x i)) :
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

private lemma diff_coord66 (f : ℝ → ℝ) (i : Fin 4) (x : Point 4) (hf : DifferentiableAt ℝ f (x i)) :
    DifferentiableAt ℝ (fun z : Point 4 => f (z i)) x :=
  hf.comp x (ContinuousLinearMap.proj i : Point 4 →L[ℝ] ℝ).differentiableAt

private lemma pderiv_mul_at66 {f g : Point 4 → ℝ} {c : Fin 4} {x : Point 4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pderiv (fun z => f z * g z) c x = pderiv f c x * g x + f x * pderiv g c x := by
  have h := (hf.hasFDerivAt.mul hg.hasFDerivAt).fderiv
  simp only [pderiv]
  change fderiv ℝ (f * g) x (Pi.single c 1) = _
  rw [h]
  simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul]
  ring

private lemma pderiv_const_mul_at66 {f : Point 4 → ℝ} (k : ℝ) {c : Fin 4} {x : Point 4}
    (hf : DifferentiableAt ℝ f x) :
    pderiv (fun z => k * f z) c x = k * pderiv f c x := by
  rw [pderiv_mul_at66 (differentiableAt_const k) hf, pderiv_const]; ring

private lemma pderiv_div_const_at66 {f : Point 4 → ℝ} (k : ℝ) {c : Fin 4} {x : Point 4}
    (hf : DifferentiableAt ℝ f x) :
    pderiv (fun z => f z / k) c x = pderiv f c x / k := by
  have hfn : (fun z => f z / k) = fun z => k⁻¹ * f z := by funext z; ring
  rw [hfn, pderiv_const_mul_at66 k⁻¹ hf]; ring

private lemma pderiv_inv_at66 {f : Point 4 → ℝ} {c : Fin 4} {x : Point 4}
    (hf : DifferentiableAt ℝ f x) (hne : f x ≠ 0) :
    pderiv (fun z => (f z)⁻¹) c x = -(pderiv f c x / f x ^ 2) := by
  have h1 : HasFDerivAt (fun z => (f z)⁻¹)
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (-(f x ^ 2)⁻¹)).comp (fderiv ℝ f x)) x :=
    (hasDerivAt_inv hne).hasFDerivAt.comp x hf.hasFDerivAt
  simp only [pderiv, h1.fderiv, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, one_apply_eq_self]
  ring

private lemma pderiv_div_at66 {f g : Point 4 → ℝ} {c : Fin 4} {x : Point 4}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) (hne : g x ≠ 0) :
    pderiv (fun z => f z / g z) c x = (pderiv f c x * g x - f x * pderiv g c x) / g x ^ 2 := by
  have hfn : (fun z => f z / g z) = fun z => f z * (g z)⁻¹ := by funext z; rw [div_eq_mul_inv]
  have hinv : DifferentiableAt ℝ (fun z => (g z)⁻¹) x := hg.inv hne
  rw [hfn, pderiv_mul_at66 hf hinv, pderiv_inv_at66 hg hne]
  field_simp [hne]
  ring

private lemma pderiv_sq_at66 {f : Point 4 → ℝ} {c : Fin 4} {x : Point 4}
    (hf : DifferentiableAt ℝ f x) :
    pderiv (fun z => f z ^ 2) c x = 2 * f x * pderiv f c x := by
  have hfn : (fun z => f z ^ 2) = fun z => f z * f z := by funext z; rw [sq]
  rw [hfn, pderiv_mul_at66 hf hf]; ring

private def projRT : Point 4 →L[ℝ] ℝ × ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (0 : Fin 4)).prod (ContinuousLinearMap.proj (R := ℝ) (3 : Fin 4))

private def liftRT (F : ℝ → ℝ → ℝ) : Point 4 → ℝ :=
  fun z => F (z 0) (z 3)

private lemma contDiffAt_liftRT {F : ℝ → ℝ → ℝ} {x : Point 4}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (x 0, x 3)) :
    ContDiffAt ℝ 2 (liftRT F) x :=
  hF.comp x projRT.contDiff.contDiffAt

private lemma diffAt_liftRT {F : ℝ → ℝ → ℝ} {x : Point 4}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (x 0, x 3)) :
    DifferentiableAt ℝ (liftRT F) x :=
  (contDiffAt_liftRT hF).differentiableAt two_ne_zero

private lemma diffAt_pderiv_of_contDiffAt2 {f : Point 4 → ℝ} {x : Point 4}
    (hf : ContDiffAt ℝ 2 f x) (a : Fin 4) :
    DifferentiableAt ℝ (pderiv f a) x := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (le_of_eq one_add_one_eq_two)).differentiableAt one_ne_zero
  exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single a (1 : ℝ))).differentiableAt).comp x hdf

private lemma pderiv_comm_of_contDiffAt2 {f : Point 4 → ℝ} {x : Point 4}
    (hf : ContDiffAt ℝ 2 f x) (a b : Fin 4) :
    pderiv (pderiv f a) b x = pderiv (pderiv f b) a x := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (le_of_eq one_add_one_eq_two)).differentiableAt one_ne_zero
  have h1 : ∀ u v : Fin 4,
      pderiv (pderiv f u) v x = fderiv ℝ (fderiv ℝ f) x (Pi.single v 1) (Pi.single u 1) := by
    intro u v
    let L : (Point 4 →L[ℝ] ℝ) →L[ℝ] ℝ := ContinuousLinearMap.apply ℝ ℝ (Pi.single u (1 : ℝ))
    have hcomp : HasFDerivAt (L ∘ fderiv ℝ f) (L.comp (fderiv ℝ (fderiv ℝ f) x)) x :=
      L.hasFDerivAt.comp x hdf.hasFDerivAt
    have hfn : pderiv f u = L ∘ fderiv ℝ f := rfl
    rw [pderiv, hfn, hcomp.fderiv]
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  rw [h1 a b, h1 b a]
  exact hf.isSymmSndFDerivAt (by simp) (Pi.single b 1) (Pi.single a 1)

private lemma pderiv_liftRT_1 {F : ℝ → ℝ → ℝ} {x : Point 4}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (x 0, x 3)) :
    pderiv (liftRT F) 1 x = 0 := by
  have hcomp : HasFDerivAt ((Function.uncurry F) ∘ projRT)
      ((fderiv ℝ (Function.uncurry F) (x 0, x 3)).comp projRT) x :=
    (hF.differentiableAt two_ne_zero).hasFDerivAt.comp x projRT.hasFDerivAt
  have hfn : liftRT F = (Function.uncurry F) ∘ projRT := rfl
  rw [pderiv, hfn, hcomp.fderiv]
  have hp : projRT (Pi.single (1 : Fin 4) (1 : ℝ)) = 0 := by
    ext <;> simp [projRT, Pi.single_apply]
  simp [ContinuousLinearMap.comp_apply, hp]

private lemma pderiv_liftRT_2 {F : ℝ → ℝ → ℝ} {x : Point 4}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (x 0, x 3)) :
    pderiv (liftRT F) 2 x = 0 := by
  have hcomp : HasFDerivAt ((Function.uncurry F) ∘ projRT)
      ((fderiv ℝ (Function.uncurry F) (x 0, x 3)).comp projRT) x :=
    (hF.differentiableAt two_ne_zero).hasFDerivAt.comp x projRT.hasFDerivAt
  have hfn : liftRT F = (Function.uncurry F) ∘ projRT := rfl
  rw [pderiv, hfn, hcomp.fderiv]
  have hp : projRT (Pi.single (2 : Fin 4) (1 : ℝ)) = 0 := by
    ext <;> simp [projRT, Pi.single_apply]
  simp [ContinuousLinearMap.comp_apply, hp]

private lemma hasDerivAt_liftRT_r {F : ℝ → ℝ → ℝ} {x : Point 4}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (x 0, x 3)) :
    HasDerivAt (fun r => F r (x 3)) (pderiv (liftRT F) 0 x) (x 0) := by
  let emb : ℝ → Point 4 := fun r => x + (r - x 0) • Pi.single (0 : Fin 4) (1 : ℝ)
  have hemb0 : emb (x 0) = x := by simp [emb]
  have hd_emb : HasDerivAt emb (Pi.single (0 : Fin 4) (1 : ℝ)) (x 0) := by
    have h1 : HasDerivAt (fun r : ℝ => (r - x 0) • Pi.single (0 : Fin 4) (1 : ℝ))
        ((1 : ℝ) • Pi.single (0 : Fin 4) (1 : ℝ)) (x 0) :=
      ((hasDerivAt_id' (x 0)).sub_const (x 0)).smul_const _
    simpa [emb] using h1.const_add x
  have hcomp : HasDerivAt (fun r => liftRT F (emb r)) (pderiv (liftRT F) 0 x) (x 0) := by
    have hfd : HasFDerivAt (liftRT F) (fderiv ℝ (liftRT F) x) (emb (x 0)) := by
      rw [hemb0]; exact (diffAt_liftRT hF).hasFDerivAt
    simpa only [Function.comp_def, pderiv] using hfd.comp_hasDerivAt (x 0) hd_emb
  have hfn : (fun r => liftRT F (emb r)) = fun r => F r (x 3) := by
    funext r
    simp [liftRT, emb, Pi.single_apply]
  rwa [hfn] at hcomp

private lemma hasDerivAt_liftRT_t {F : ℝ → ℝ → ℝ} {x : Point 4}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (x 0, x 3)) :
    HasDerivAt (fun t => F (x 0) t) (pderiv (liftRT F) 3 x) (x 3) := by
  let emb : ℝ → Point 4 := fun t => x + (t - x 3) • Pi.single (3 : Fin 4) (1 : ℝ)
  have hemb0 : emb (x 3) = x := by simp [emb]
  have hd_emb : HasDerivAt emb (Pi.single (3 : Fin 4) (1 : ℝ)) (x 3) := by
    have h1 : HasDerivAt (fun t : ℝ => (t - x 3) • Pi.single (3 : Fin 4) (1 : ℝ))
        ((1 : ℝ) • Pi.single (3 : Fin 4) (1 : ℝ)) (x 3) :=
      ((hasDerivAt_id' (x 3)).sub_const (x 3)).smul_const _
    simpa [emb] using h1.const_add x
  have hcomp : HasDerivAt (fun t => liftRT F (emb t)) (pderiv (liftRT F) 3 x) (x 3) := by
    have hfd : HasFDerivAt (liftRT F) (fderiv ℝ (liftRT F) x) (emb (x 3)) := by
      rw [hemb0]; exact (diffAt_liftRT hF).hasFDerivAt
    simpa only [Function.comp_def, pderiv] using hfd.comp_hasDerivAt (x 3) hd_emb
  have hfn : (fun t => liftRT F (emb t)) = fun t => F (x 0) t := by
    funext t
    simp [liftRT, emb, Pi.single_apply]
  rwa [hfn] at hcomp

/-! ## 2. Vacuum reduction in the Jebsen (1921) / Birkhoff (1923) setting -/

private def sphDom (r₁ r₂ t₁ t₂ : ℝ) (x : Point 4) : Prop :=
  x 0 ∈ Ioo r₁ r₂ ∧ x 3 ∈ Ioo t₁ t₂ ∧ Real.sin (x 1) ≠ 0

private lemma isOpen_sphDom (r₁ r₂ t₁ t₂ : ℝ) : IsOpen {x : Point 4 | sphDom r₁ r₂ t₁ t₂ x} := by
  have h1 : IsOpen {x : Point 4 | x 0 ∈ Ioo r₁ r₂} := isOpen_Ioo.preimage (continuous_apply 0)
  have h2 : IsOpen {x : Point 4 | x 3 ∈ Ioo t₁ t₂} := isOpen_Ioo.preimage (continuous_apply 3)
  have h3 : IsOpen {x : Point 4 | Real.sin (x 1) ≠ 0} :=
    isOpen_ne_fun (Real.continuous_sin.comp (continuous_apply 1)) continuous_const
  exact h1.inter (h2.inter h3)

private lemma invMetric_gSphDyn (A B : ℝ → ℝ → ℝ) (x : Point 4)
    (hr : x 0 ≠ 0) (hs : Real.sin (x 1) ≠ 0) (hA : A (x 0) (x 3) ≠ 0) (hB : B (x 0) (x 3) ≠ 0) :
    invMetric (gSphDyn A B) x = gSphDynInv A B x := by
  unfold invMetric
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gSphDyn, gSphDynInv, Matrix.mul_apply, Fin.sum_univ_four]
  all_goals try field_simp [hr, hs, hA, hB]

private lemma pderiv_gSphDyn (A B : ℝ → ℝ → ℝ) (a b c : Fin 4) (x : Point 4)
    (hB : B (x 0) (x 3) ≠ 0)
    (hAC2 : ContDiffAt ℝ 2 (Function.uncurry A) (x 0, x 3))
    (hBC2 : ContDiffAt ℝ 2 (Function.uncurry B) (x 0, x 3)) :
    pderiv (fun z => gSphDyn A B z a b) c x =
      if a = 0 ∧ b = 0 ∧ c = 0 then pderiv (liftRT B) 0 x / B (x 0) (x 3) ^ 2
      else if a = 0 ∧ b = 0 ∧ c = 3 then pderiv (liftRT B) 3 x / B (x 0) (x 3) ^ 2
      else if a = 1 ∧ b = 1 ∧ c = 0 then -(2 * x 0)
      else if a = 2 ∧ b = 2 ∧ c = 0 then -(2 * x 0 * Real.sin (x 1) ^ 2)
      else if a = 2 ∧ b = 2 ∧ c = 1 then -(2 * x 0 ^ 2 * Real.sin (x 1) * Real.cos (x 1))
      else if a = 3 ∧ b = 3 ∧ c = 0 then pderiv (liftRT A) 0 x
      else if a = 3 ∧ b = 3 ∧ c = 3 then pderiv (liftRT A) 3 x
      else 0 := by
  obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by fin_cases b <;> decide
  all_goals
    simp only [gSphDyn, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.reduceEq, and_self, and_false, false_and, and_true, true_and, ite_true, ite_false]
  all_goals
    first
    | exact pderiv_const _ c x
    | (have hfn : (fun z : Point 4 => -(B (z 0) (z 3))⁻¹) = fun z => -((liftRT B z)⁻¹) := rfl
       rw [hfn, pderiv_neg, pderiv_inv_at66 (diffAt_liftRT hBC2) hB]
       fin_cases c
       · simp [liftRT]
       · simp [pderiv_liftRT_1 hBC2]
       · simp [pderiv_liftRT_2 hBC2]
       · simp [liftRT])
    | (have hd : HasDerivAt (fun t : ℝ => -(t ^ 2)) (-(2 * x 0)) (x 0) := by
         convert ((hasDerivAt_id' (x 0)).pow 2).neg using 1; ring
       exact (pderiv_coord66 (fun t : ℝ => -(t ^ 2)) 0 c x hd.differentiableAt).trans (by rw [hd.deriv]))
    | (have hfn : (fun z : Point 4 => -(z 0 ^ 2 * Real.sin (z 1) ^ 2)) =
           fun z => -((fun w : Point 4 => w 0 ^ 2) z * (fun w : Point 4 => Real.sin (w 1) ^ 2) z) := rfl
       have hd0 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x 0) (x 0) := by
         convert (hasDerivAt_id' (x 0)).pow 2 using 1; ring
       have hd1 : HasDerivAt (fun t : ℝ => Real.sin t ^ 2) (2 * Real.sin (x 1) * Real.cos (x 1)) (x 1) := by
         convert (Real.hasDerivAt_sin (x 1)).pow 2 using 1; ring
       rw [hfn, pderiv_neg,
         pderiv_mul_at66 (diff_coord66 _ 0 x hd0.differentiableAt) (diff_coord66 _ 1 x hd1.differentiableAt),
         pderiv_coord66 _ 0 c x hd0.differentiableAt, pderiv_coord66 _ 1 c x hd1.differentiableAt,
         hd0.deriv, hd1.deriv]
       fin_cases c <;> (simp; try ring1))
    | (have hfn : (fun z : Point 4 => A (z 0) (z 3)) = liftRT A := rfl
       rw [hfn]
       fin_cases c
       · simp
       · simp [pderiv_liftRT_1 hAC2]
       · simp [pderiv_liftRT_2 hAC2]
       · simp)

private noncomputable def sphChr (A B : ℝ → ℝ → ℝ) (μ ν σ : Fin 4) (z : Point 4) : ℝ :=
  if μ = 0 ∧ ν = 0 ∧ σ = 0 then -(pderiv (liftRT B) 0 z / (2 * liftRT B z))
  else if ((μ = 0 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 0)) ∧ σ = 0 then -(pderiv (liftRT B) 3 z / (2 * liftRT B z))
  else if μ = 1 ∧ ν = 1 ∧ σ = 0 then -(z 0 * liftRT B z)
  else if μ = 2 ∧ ν = 2 ∧ σ = 0 then -(z 0 * liftRT B z * Real.sin (z 1) ^ 2)
  else if μ = 3 ∧ ν = 3 ∧ σ = 0 then liftRT B z * pderiv (liftRT A) 0 z / 2
  else if ((μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0)) ∧ σ = 1 then 1 / z 0
  else if μ = 2 ∧ ν = 2 ∧ σ = 1 then -Real.sin (z 1) * Real.cos (z 1)
  else if ((μ = 0 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 0)) ∧ σ = 2 then 1 / z 0
  else if ((μ = 1 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 1)) ∧ σ = 2 then Real.cos (z 1) / Real.sin (z 1)
  else if μ = 0 ∧ ν = 0 ∧ σ = 3 then -(pderiv (liftRT B) 3 z / (2 * liftRT A z * liftRT B z ^ 2))
  else if ((μ = 0 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 0)) ∧ σ = 3 then pderiv (liftRT A) 0 z / (2 * liftRT A z)
  else if μ = 3 ∧ ν = 3 ∧ σ = 3 then pderiv (liftRT A) 3 z / (2 * liftRT A z)
  else 0

private lemma christoffel2_gSphDyn_eq (A B : ℝ → ℝ → ℝ) (x : Point 4)
    (hr : x 0 ≠ 0) (hs : Real.sin (x 1) ≠ 0)
    (hA : A (x 0) (x 3) ≠ 0) (hB : B (x 0) (x 3) ≠ 0)
    (hAC2 : ContDiffAt ℝ 2 (Function.uncurry A) (x 0, x 3))
    (hBC2 : ContDiffAt ℝ 2 (Function.uncurry B) (x 0, x 3))
    (μ ν σ : Fin 4) :
    christoffel2 (gSphDyn A B) μ ν σ x = sphChr A B μ ν σ x := by
  have hinv := invMetric_gSphDyn A B x hr hs hA hB
  unfold christoffel2 christoffel1
  rw [hinv, Fin.sum_univ_four]
  simp_rw [pderiv_gSphDyn A B _ _ _ x hB hAC2 hBC2]
  obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3 := by fin_cases σ <;> decide
  all_goals
    simp only [sphChr, liftRT, gSphDynInv, Matrix.diagonal_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons,
      Matrix.tail_cons, Fin.reduceEq, and_self, and_false, false_and, and_true, true_and,
      or_false, false_or, true_or, or_true, ite_true, ite_false,
      zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
  all_goals try field_simp [hr, hs, hA, hB]
  all_goals try ring1

private lemma pderiv_christoffel2_gSphDyn_eq (A B : ℝ → ℝ → ℝ) (r₁ r₂ t₁ t₂ : ℝ)
    (hr₁ : 0 < r₁)
    (hpos : ∀ r ∈ Ioo r₁ r₂, ∀ t ∈ Ioo t₁ t₂, 0 < A r t ∧ 0 < B r t)
    (hC2 : ∀ r ∈ Ioo r₁ r₂, ∀ t ∈ Ioo t₁ t₂,
      ContDiffAt ℝ 2 (Function.uncurry A) (r, t) ∧ ContDiffAt ℝ 2 (Function.uncurry B) (r, t))
    (x : Point 4) (hx : sphDom r₁ r₂ t₁ t₂ x) (μ ν σ c : Fin 4) :
    pderiv (christoffel2 (gSphDyn A B) μ ν σ) c x = pderiv (sphChr A B μ ν σ) c x := by
  apply pderiv_congr_nhds
  filter_upwards [(isOpen_sphDom r₁ r₂ t₁ t₂).mem_nhds hx] with z hz
  have hzr : z 0 ≠ 0 := (lt_trans hr₁ hz.1.1).ne'
  have hzp := hpos (z 0) hz.1 (z 3) hz.2.1
  have hzc := hC2 (z 0) hz.1 (z 3) hz.2.1
  exact christoffel2_gSphDyn_eq A B z hzr hz.2.2 hzp.1.ne' hzp.2.ne' hzc.1 hzc.2 μ ν σ

/-! ### Exact Einstein components `G_{03}`, `G_{33}`, `G_{00}` for `gSphDyn A B` -/

private lemma einstein_gSphDyn_03 (A B : ℝ → ℝ → ℝ) (r₁ r₂ t₁ t₂ : ℝ)
    (hr₁ : 0 < r₁)
    (hpos : ∀ r ∈ Ioo r₁ r₂, ∀ t ∈ Ioo t₁ t₂, 0 < A r t ∧ 0 < B r t)
    (hC2 : ∀ r ∈ Ioo r₁ r₂, ∀ t ∈ Ioo t₁ t₂,
      ContDiffAt ℝ 2 (Function.uncurry A) (r, t) ∧ ContDiffAt ℝ 2 (Function.uncurry B) (r, t))
    (x : Point 4) (hx : sphDom r₁ r₂ t₁ t₂ x) :
    einsteinTensor (gSphDyn A B) x 0 3 = pderiv (liftRT B) 3 x / (x 0 * B (x 0) (x 3)) := by
  have hr : 0 < x 0 := lt_trans hr₁ hx.1.1
  have hs : Real.sin (x 1) ≠ 0 := hx.2.2
  have hp := hpos (x 0) hx.1 (x 3) hx.2.1
  have hc := hC2 (x 0) hx.1 (x 3) hx.2.1
  have hA : A (x 0) (x 3) ≠ 0 := hp.1.ne'
  have hB : B (x 0) (x 3) ≠ 0 := hp.2.ne'
  have hBc2 : ContDiffAt ℝ 2 (liftRT B) x := contDiffAt_liftRT hc.2
  have hdB : DifferentiableAt ℝ (liftRT B) x := diffAt_liftRT hc.2
  have hdBr : DifferentiableAt ℝ (pderiv (liftRT B) 0) x := diffAt_pderiv_of_contDiffAt2 hBc2 0
  have hdBt : DifferentiableAt ℝ (pderiv (liftRT B) 3) x := diffAt_pderiv_of_contDiffAt2 hBc2 3
  have h2B : 2 * liftRT B x ≠ 0 := mul_ne_zero two_ne_zero hB
  -- Key Schwarz symmetry cancellation: -∂_0 Γ^0_{03} + ∂_3 Γ^0_{00} = 0
  have hschwarz : -pderiv (sphChr A B 0 3 0) 0 x + pderiv (sphChr A B 0 0 0) 3 x = 0 := by
    have hf1 : sphChr A B 0 3 0 = fun z => -(pderiv (liftRT B) 3 z / (2 * liftRT B z)) := by
      funext z; simp [sphChr]
    have hf2 : sphChr A B 0 0 0 = fun z => -(pderiv (liftRT B) 0 z / (2 * liftRT B z)) := by
      funext z; simp [sphChr]
    rw [hf1, hf2, pderiv_neg, pderiv_neg,
      pderiv_div_at66 hdBt (hdB.const_mul 2) h2B,
      pderiv_div_at66 hdBr (hdB.const_mul 2) h2B,
      pderiv_const_mul_at66 2 hdB, pderiv_const_mul_at66 2 hdB,
      pderiv_comm_of_contDiffAt2 hBc2 3 0]
    field_simp [hB]
    ring
  have hp10 : pderiv (sphChr A B 0 3 1) 1 x = 0 := by
    have hf : sphChr A B 0 3 1 = fun _ => (0 : ℝ) := by funext z; simp [sphChr]
    rw [hf, pderiv_const]
  have hp20 : pderiv (sphChr A B 0 3 2) 2 x = 0 := by
    have hf : sphChr A B 0 3 2 = fun _ => (0 : ℝ) := by funext z; simp [sphChr]
    rw [hf, pderiv_const]
  have hp11 : pderiv (sphChr A B 0 1 1) 3 x = 0 := by
    have hf : sphChr A B 0 1 1 = fun z => (fun t : ℝ => 1 / t) (z 0) := by funext z; simp [sphChr]
    have hd : HasDerivAt (fun t : ℝ => 1 / t) (-(1 / x 0 ^ 2)) (x 0) := by
      convert (hasDerivAt_const (x 0) (1 : ℝ)).div (hasDerivAt_id' (x 0)) hr.ne' using 1; ring
    rw [hf, pderiv_coord66 _ 0 3 x hd.differentiableAt]; simp
  have hp22 : pderiv (sphChr A B 0 2 2) 3 x = 0 := by
    have hf : sphChr A B 0 2 2 = fun z => (fun t : ℝ => 1 / t) (z 0) := by funext z; simp [sphChr]
    have hd : HasDerivAt (fun t : ℝ => 1 / t) (-(1 / x 0 ^ 2)) (x 0) := by
      convert (hasDerivAt_const (x 0) (1 : ℝ)).div (hasDerivAt_id' (x 0)) hr.ne' using 1; ring
    rw [hf, pderiv_coord66 _ 0 3 x hd.differentiableAt]; simp
  unfold einsteinTensor
  have hg03 : gSphDyn A B x 0 3 = 0 := by simp [gSphDyn]
  rw [hg03, mul_zero, zero_mul, sub_zero]
  unfold ricci riemann
  simp_rw [pderiv_christoffel2_gSphDyn_eq A B r₁ r₂ t₁ t₂ hr₁ hpos hC2 x hx,
    christoffel2_gSphDyn_eq A B x hr.ne' hs hA hB hc.1 hc.2, Fin.sum_univ_four]
  rw [hp10, hp20, hp11, hp22]
  have hcancel3 : -pderiv (sphChr A B 0 3 3) 3 x + pderiv (sphChr A B 0 3 3) 3 x = 0 := by ring
  simp only [sphChr, liftRT, Fin.reduceEq, and_self, and_false, false_and, and_true, true_and,
    or_false, false_or, true_or, or_true, ite_true, ite_false,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
  have hgoal_eq :
      (-pderiv (sphChr A B 0 3 0) 0 x + pderiv (sphChr A B 0 0 0) 3 x) +
      (-pderiv (sphChr A B 0 3 3) 3 x + pderiv (sphChr A B 0 3 3) 3 x) +
      pderiv (liftRT B) 3 x / (x 0 * B (x 0) (x 3)) =
      pderiv (liftRT B) 3 x / (x 0 * B (x 0) (x 3)) := by
    rw [hschwarz, hcancel3]; ring
  rw [← hgoal_eq]
  field_simp [hr.ne', hA, hB]
  ring

private lemma einstein_gSphDyn_00_33 (A B : ℝ → ℝ → ℝ) (r₁ r₂ t₁ t₂ : ℝ)
    (hr₁ : 0 < r₁)
    (hpos : ∀ r ∈ Ioo r₁ r₂, ∀ t ∈ Ioo t₁ t₂, 0 < A r t ∧ 0 < B r t)
    (hC2 : ∀ r ∈ Ioo r₁ r₂, ∀ t ∈ Ioo t₁ t₂,
      ContDiffAt ℝ 2 (Function.uncurry A) (r, t) ∧ ContDiffAt ℝ 2 (Function.uncurry B) (r, t))
    (x : Point 4) (hx : sphDom r₁ r₂ t₁ t₂ x) :
    einsteinTensor (gSphDyn A B) x 3 3 =
      -(A (x 0) (x 3) / x 0 ^ 2) * (1 - B (x 0) (x 3) - x 0 * pderiv (liftRT B) 0 x) ∧
    einsteinTensor (gSphDyn A B) x 0 0 =
      (1 / (B (x 0) (x 3) * x 0 ^ 2)) *
        (1 - B (x 0) (x 3) - x 0 * B (x 0) (x 3) * pderiv (liftRT A) 0 x / A (x 0) (x 3)) := by
  have hr : 0 < x 0 := lt_trans hr₁ hx.1.1
  have hs : Real.sin (x 1) ≠ 0 := hx.2.2
  have hp := hpos (x 0) hx.1 (x 3) hx.2.1
  have hc := hC2 (x 0) hx.1 (x 3) hx.2.1
  have hA : A (x 0) (x 3) ≠ 0 := hp.1.ne'
  have hB : B (x 0) (x 3) ≠ 0 := hp.2.ne'
  have hAc2 : ContDiffAt ℝ 2 (liftRT A) x := contDiffAt_liftRT hc.1
  have hBc2 : ContDiffAt ℝ 2 (liftRT B) x := contDiffAt_liftRT hc.2
  have hdA : DifferentiableAt ℝ (liftRT A) x := diffAt_liftRT hc.1
  have hdB : DifferentiableAt ℝ (liftRT B) x := diffAt_liftRT hc.2
  have hdAr : DifferentiableAt ℝ (pderiv (liftRT A) 0) x := diffAt_pderiv_of_contDiffAt2 hAc2 0
  have hdBt : DifferentiableAt ℝ (pderiv (liftRT B) 3) x := diffAt_pderiv_of_contDiffAt2 hBc2 3
  have hinv := invMetric_gSphDyn A B x hr.ne' hs hA hB
  have hpc := pderiv_christoffel2_gSphDyn_eq A B r₁ r₂ t₁ t₂ hr₁ hpos hC2 x hx
  have hc2 := christoffel2_gSphDyn_eq A B x hr.ne' hs hA hB hc.1 hc.2
  -- Helper: zero Christoffel symbols have zero partial derivatives
  have hzero : ∀ (μ ν σ c : Fin 4), (∀ z, sphChr A B μ ν σ z = 0) → pderiv (sphChr A B μ ν σ) c x = 0 := by
    intro μ ν σ c h0
    have hfn : sphChr A B μ ν σ = fun _ => (0 : ℝ) := funext h0
    rw [hfn, pderiv_const]
  -- Helper: derivatives of elementary spatial Christoffel symbols
  have hp_invR : ∀ (μ ν σ c : Fin 4), (∀ z, sphChr A B μ ν σ z = 1 / z 0) →
      pderiv (sphChr A B μ ν σ) c x = if c = 0 then -(1 / x 0 ^ 2) else 0 := by
    intro μ ν σ c h1
    have hfn : sphChr A B μ ν σ = fun z => (fun t : ℝ => 1 / t) (z 0) := funext h1
    have hd : HasDerivAt (fun t : ℝ => 1 / t) (-(1 / x 0 ^ 2)) (x 0) := by
      convert (hasDerivAt_const (x 0) (1 : ℝ)).div (hasDerivAt_id' (x 0)) hr.ne' using 1; ring
    rw [hfn, pderiv_coord66 _ 0 c x hd.differentiableAt, hd.deriv]
  have hp_110 : pderiv (sphChr A B 1 1 0) 0 x = -(B (x 0) (x 3) + x 0 * pderiv (liftRT B) 0 x) := by
    have hfn : sphChr A B 1 1 0 = fun z => -((fun w : Point 4 => w 0) z * liftRT B z) := by
      funext z; simp [sphChr]
    have hd0 : DifferentiableAt ℝ (fun w : Point 4 => w 0) x :=
      diff_coord66 (fun t : ℝ => t) 0 x (hasDerivAt_id' (x 0)).differentiableAt
    rw [hfn, pderiv_neg, pderiv_mul_at66 hd0 hdB,
      pderiv_coord66 (fun t : ℝ => t) 0 0 x (hasDerivAt_id' (x 0)).differentiableAt,
      (hasDerivAt_id' (x 0)).deriv]
    simp [liftRT]
  have hp_220 : pderiv (sphChr A B 2 2 0) 0 x =
      -(B (x 0) (x 3) + x 0 * pderiv (liftRT B) 0 x) * Real.sin (x 1) ^ 2 := by
    have hfn : sphChr A B 2 2 0 = fun z => sphChr A B 1 1 0 z * (fun w : Point 4 => Real.sin (w 1) ^ 2) z := by
      funext z; simp [sphChr]
    have hd0 : DifferentiableAt ℝ (fun w : Point 4 => w 0) x :=
      diff_coord66 (fun t : ℝ => t) 0 x (hasDerivAt_id' (x 0)).differentiableAt
    have hd110 : DifferentiableAt ℝ (sphChr A B 1 1 0) x := by
      have h1 : sphChr A B 1 1 0 = fun z => -((fun w : Point 4 => w 0) z * liftRT B z) := by
        funext z; simp [sphChr]
      rw [h1]; exact (hd0.mul hdB).neg
    have hdsin : HasDerivAt (fun t : ℝ => Real.sin t ^ 2) (2 * Real.sin (x 1) * Real.cos (x 1)) (x 1) := by
      convert (Real.hasDerivAt_sin (x 1)).pow 2 using 1; ring
    rw [hfn, pderiv_mul_at66 hd110 (diff_coord66 _ 1 x hdsin.differentiableAt),
      hp_110, pderiv_coord66 _ 1 0 x hdsin.differentiableAt]
    simp
  have hp_221 : pderiv (sphChr A B 2 2 1) 1 x = Real.sin (x 1) ^ 2 - Real.cos (x 1) ^ 2 := by
    have hfn : sphChr A B 2 2 1 = fun z => (fun t : ℝ => -Real.sin t * Real.cos t) (z 1) := by
      funext z; simp [sphChr]
    have hd : HasDerivAt (fun t : ℝ => -Real.sin t * Real.cos t)
        (Real.sin (x 1) ^ 2 - Real.cos (x 1) ^ 2) (x 1) := by
      convert (Real.hasDerivAt_sin (x 1)).neg.mul (Real.hasDerivAt_cos (x 1)) using 1
      simp only [Pi.neg_apply]; ring
    rw [hfn, pderiv_coord66 _ 1 1 x hd.differentiableAt, hd.deriv]; simp
  have hp_122 : pderiv (sphChr A B 1 2 2) 1 x = -(1 / Real.sin (x 1) ^ 2) := by
    have hfn : sphChr A B 1 2 2 = fun z => (fun t : ℝ => Real.cos t / Real.sin t) (z 1) := by
      funext z; simp [sphChr]
    have hd : HasDerivAt (fun t : ℝ => Real.cos t / Real.sin t) (-(1 / Real.sin (x 1) ^ 2)) (x 1) := by
      convert (Real.hasDerivAt_cos (x 1)).div (Real.hasDerivAt_sin (x 1)) hs using 1
      field_simp [hs]; nlinarith [Real.sin_sq_add_cos_sq (x 1)]
    rw [hfn, pderiv_coord66 _ 1 1 x hd.differentiableAt, hd.deriv]; simp
  -- Derivatives of the 2nd-order terms entering R^3_{003} and R^0_{330}
  have hp_033_0 : pderiv (sphChr A B 0 3 3) 0 x =
      (pderiv (pderiv (liftRT A) 0) 0 x * A (x 0) (x 3) - pderiv (liftRT A) 0 x ^ 2) /
        (2 * A (x 0) (x 3) ^ 2) := by
    have hfn : sphChr A B 0 3 3 = fun z => pderiv (liftRT A) 0 z / (2 * liftRT A z) := by
      funext z; simp [sphChr]
    rw [hfn, pderiv_div_at66 hdAr (hdA.const_mul 2) (mul_ne_zero two_ne_zero hA),
      pderiv_const_mul_at66 2 hdA]
    simp only [liftRT]; field_simp [hA]
  have hp_330_0 : pderiv (sphChr A B 3 3 0) 0 x =
      (pderiv (liftRT B) 0 x * pderiv (liftRT A) 0 x +
        B (x 0) (x 3) * pderiv (pderiv (liftRT A) 0) 0 x) / 2 := by
    have hfn : sphChr A B 3 3 0 = fun z => (liftRT B z * pderiv (liftRT A) 0 z) / 2 := by
      funext z; simp [sphChr]
    have hmul : DifferentiableAt ℝ (fun z => liftRT B z * pderiv (liftRT A) 0 z) x := hdB.mul hdAr
    rw [hfn, pderiv_div_const_at66 2 hmul, pderiv_mul_at66 hdB hdAr]
    simp only [liftRT]
  have hp_300_3 : pderiv (sphChr A B 3 0 0) 3 x =
      -(pderiv (pderiv (liftRT B) 3) 3 x * B (x 0) (x 3) - pderiv (liftRT B) 3 x ^ 2) /
        (2 * B (x 0) (x 3) ^ 2) := by
    have hfn : sphChr A B 3 0 0 = fun z => -(pderiv (liftRT B) 3 z / (2 * liftRT B z)) := by
      funext z; simp [sphChr]
    rw [hfn, pderiv_neg, pderiv_div_at66 hdBt (hdB.const_mul 2) (mul_ne_zero two_ne_zero hB),
      pderiv_const_mul_at66 2 hdB]
    simp only [liftRT]; field_simp [hB]
  have hp_003_3 : pderiv (sphChr A B 0 0 3) 3 x =
      -(pderiv (pderiv (liftRT B) 3) 3 x * A (x 0) (x 3) * B (x 0) (x 3) -
        pderiv (liftRT B) 3 x * (pderiv (liftRT A) 3 x * B (x 0) (x 3) +
          2 * A (x 0) (x 3) * pderiv (liftRT B) 3 x)) /
        (2 * A (x 0) (x 3) ^ 2 * B (x 0) (x 3) ^ 3) := by
    have hfn : sphChr A B 0 0 3 =
        fun z => -(pderiv (liftRT B) 3 z / (2 * (liftRT A z * liftRT B z ^ 2))) := by
      funext z; simp [sphChr]; ring
    have hmul_ab2 : DifferentiableAt ℝ (fun z => liftRT A z * liftRT B z ^ 2) x := hdA.mul (hdB.pow 2)
    have hden_d : DifferentiableAt ℝ (fun z => 2 * (liftRT A z * liftRT B z ^ 2)) x :=
      hmul_ab2.const_mul 2
    have hden_ne : 2 * (liftRT A x * liftRT B x ^ 2) ≠ 0 := by
      simp only [liftRT]; exact mul_ne_zero two_ne_zero (mul_ne_zero hA (pow_ne_zero 2 hB))
    have hsqB : DifferentiableAt ℝ (fun z => liftRT B z ^ 2) x := hdB.pow 2
    have hp_den : pderiv (fun z => 2 * (liftRT A z * liftRT B z ^ 2)) 3 x =
        2 * (pderiv (liftRT A) 3 x * B (x 0) (x 3) ^ 2 +
          A (x 0) (x 3) * (2 * B (x 0) (x 3) * pderiv (liftRT B) 3 x)) := by
      rw [pderiv_const_mul_at66 2 hmul_ab2, pderiv_mul_at66 hdA hsqB,
        pderiv_sq_at66 hdB]
      simp only [liftRT]
    rw [hfn, pderiv_neg, pderiv_div_at66 hdBt hden_d hden_ne, hp_den]
    simp only [liftRT]; field_simp [hA, hB]
  -- Key Riemann symmetry cancellation: A * B * R^3_{003} + R^0_{330} = 0
  have hcancel_03 : A (x 0) (x 3) * B (x 0) (x 3) * riemann (gSphDyn A B) x 3 0 0 3 +
      riemann (gSphDyn A B) x 0 3 3 0 = 0 := by
    unfold riemann
    simp_rw [hpc, hc2, Fin.sum_univ_four]
    rw [hp_003_3, hp_033_0, hp_330_0, hp_300_3]
    simp only [sphChr, liftRT, Fin.reduceEq, and_self, and_false, false_and, and_true, true_and,
      or_false, false_or, true_or, or_true, ite_true, ite_false,
      zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
    field_simp [hA, hB]
    ring
  -- Compute R_{11}, R_{22}, and the first-derivative parts of R_{00} and R_{33}
  have hR11 : ricci (gSphDyn A B) x 1 1 =
      B (x 0) (x 3) - 1 + x 0 / 2 * (pderiv (liftRT B) 0 x +
        B (x 0) (x 3) * pderiv (liftRT A) 0 x / A (x 0) (x 3)) := by
    unfold ricci riemann
    simp_rw [hpc, hc2, Fin.sum_univ_four]
    rw [hp_110, hp_122,
      hzero 1 0 0 1 (fun z => by simp [sphChr]),
      hzero 1 1 2 2 (fun z => by simp [sphChr]),
      hzero 1 1 3 3 (fun z => by simp [sphChr]),
      hzero 1 3 3 1 (fun z => by simp [sphChr])]
    simp only [sphChr, liftRT, Fin.reduceEq, and_self, and_false, false_and, and_true, true_and,
      or_false, false_or, true_or, or_true, ite_true, ite_false,
      zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
    have hcs : Real.cos (x 1) ^ 2 = 1 - Real.sin (x 1) ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq (x 1)]
    field_simp [hr.ne', hs, hA, hB]
    ring_nf
    rw [hcs]
    ring
  have hR22 : ricci (gSphDyn A B) x 2 2 = Real.sin (x 1) ^ 2 * ricci (gSphDyn A B) x 1 1 := by
    rw [hR11]
    unfold ricci riemann
    simp_rw [hpc, hc2, Fin.sum_univ_four]
    rw [hp_220, hp_221,
      hzero 2 0 0 2 (fun z => by simp [sphChr]),
      hzero 2 1 1 2 (fun z => by simp [sphChr]),
      hzero 2 2 3 3 (fun z => by simp [sphChr]),
      hzero 2 3 3 2 (fun z => by simp [sphChr])]
    simp only [sphChr, liftRT, Fin.reduceEq, and_self, and_false, false_and, and_true, true_and,
      or_false, false_or, true_or, or_true, ite_true, ite_false,
      zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
    field_simp [hr.ne', hs, hA, hB]
    ring
  have hR00 : ricci (gSphDyn A B) x 0 0 =
      riemann (gSphDyn A B) x 3 0 0 3 + pderiv (liftRT B) 0 x / (x 0 * B (x 0) (x 3)) := by
    have hR00_split : ricci (gSphDyn A B) x 0 0 =
        riemann (gSphDyn A B) x 0 0 0 0 + riemann (gSphDyn A B) x 1 0 0 1 +
        riemann (gSphDyn A B) x 2 0 0 2 + riemann (gSphDyn A B) x 3 0 0 3 := by
      unfold ricci; simp [Fin.sum_univ_four]
    rw [hR00_split]
    have h0000 : riemann (gSphDyn A B) x 0 0 0 0 = 0 := by unfold riemann; ring
    have h1001 : riemann (gSphDyn A B) x 1 0 0 1 = pderiv (liftRT B) 0 x / (2 * x 0 * B (x 0) (x 3)) := by
      unfold riemann
      simp_rw [hpc, hc2, Fin.sum_univ_four]
      rw [hzero 0 0 1 1 (fun z => by simp [sphChr]),
        hp_invR 0 1 1 0 (fun z => by simp [sphChr])]
      simp only [sphChr, liftRT, Fin.reduceEq, and_self, and_false, false_and, and_true, true_and,
        or_false, false_or, true_or, or_true, ite_true, ite_false,
        zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
      field_simp [hr.ne', hB]; ring
    have h2002 : riemann (gSphDyn A B) x 2 0 0 2 = pderiv (liftRT B) 0 x / (2 * x 0 * B (x 0) (x 3)) := by
      unfold riemann
      simp_rw [hpc, hc2, Fin.sum_univ_four]
      rw [hzero 0 0 2 2 (fun z => by simp [sphChr]),
        hp_invR 0 2 2 0 (fun z => by simp [sphChr])]
      simp only [sphChr, liftRT, Fin.reduceEq, and_self, and_false, false_and, and_true, true_and,
        or_false, false_or, true_or, or_true, ite_true, ite_false,
        zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
      field_simp [hr.ne', hB]; ring
    rw [h0000, h1001, h2002]; ring
  have hR33 : ricci (gSphDyn A B) x 3 3 =
      riemann (gSphDyn A B) x 0 3 3 0 - B (x 0) (x 3) * pderiv (liftRT A) 0 x / x 0 := by
    have hR33_split : ricci (gSphDyn A B) x 3 3 =
        riemann (gSphDyn A B) x 0 3 3 0 + riemann (gSphDyn A B) x 1 3 3 1 +
        riemann (gSphDyn A B) x 2 3 3 2 + riemann (gSphDyn A B) x 3 3 3 3 := by
      unfold ricci; simp [Fin.sum_univ_four]
    rw [hR33_split]
    have h3333 : riemann (gSphDyn A B) x 3 3 3 3 = 0 := by unfold riemann; ring
    have h1331 : riemann (gSphDyn A B) x 1 3 3 1 = -B (x 0) (x 3) * pderiv (liftRT A) 0 x / (2 * x 0) := by
      unfold riemann
      simp_rw [hpc, hc2, Fin.sum_univ_four]
      rw [hzero 3 3 1 1 (fun z => by simp [sphChr]),
        hzero 3 1 1 3 (fun z => by simp [sphChr])]
      simp only [sphChr, liftRT, Fin.reduceEq, and_self, and_false, false_and, and_true, true_and,
        or_false, false_or, true_or, or_true, ite_true, ite_false,
        zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
      field_simp [hr.ne']; ring
    have h2332 : riemann (gSphDyn A B) x 2 3 3 2 = -B (x 0) (x 3) * pderiv (liftRT A) 0 x / (2 * x 0) := by
      unfold riemann
      simp_rw [hpc, hc2, Fin.sum_univ_four]
      rw [hzero 3 3 2 2 (fun z => by simp [sphChr]),
        hzero 3 2 2 3 (fun z => by simp [sphChr])]
      simp only [sphChr, liftRT, Fin.reduceEq, and_self, and_false, false_and, and_true, true_and,
        or_false, false_or, true_or, or_true, ite_true, ite_false,
        zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
      field_simp [hr.ne']; ring
    rw [h3333, h1331, h2332]; ring
  -- Assemble ricciScalar and G_{33}, G_{00}; R^3_{003} and R^0_{330} cancel identically!
  have hRsc : ricciScalar (gSphDyn A B) x =
      -(B (x 0) (x 3)) * ricci (gSphDyn A B) x 0 0 -
        (x 0 ^ 2)⁻¹ * ricci (gSphDyn A B) x 1 1 -
        (x 0 ^ 2 * Real.sin (x 1) ^ 2)⁻¹ * ricci (gSphDyn A B) x 2 2 +
        (A (x 0) (x 3))⁻¹ * ricci (gSphDyn A B) x 3 3 := by
    unfold ricciScalar
    rw [hinv]
    simp [gSphDynInv, Fin.sum_univ_four]
    ring
  have hR0330_sub : riemann (gSphDyn A B) x 0 3 3 0 =
      -(A (x 0) (x 3) * B (x 0) (x 3) * riemann (gSphDyn A B) x 3 0 0 3) := by linarith
  constructor
  · unfold einsteinTensor
    rw [hRsc, hR00, hR22, hR11, hR33, hR0330_sub]
    simp only [gSphDyn, Matrix.diagonal_apply_eq, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    field_simp [hr.ne', hs, hA, hB]
    ring
  · unfold einsteinTensor
    rw [hRsc, hR00, hR22, hR11, hR33, hR0330_sub]
    simp only [gSphDyn, Matrix.diagonal_apply_eq, Matrix.cons_val_zero]
    field_simp [hr.ne', hs, hA, hB]
    ring

theorem eqBirkhoffTheorem : EqBirkhoffTheorem := by
  intro A B r₁ r₂ t₁ t₂ hr₁ hr₁₂ ht₁₂ hpos hC2 hEin
  -- Point helper at θ = π/2 (sin θ = 1 ≠ 0)
  let pt : ℝ → ℝ → Point 4 := fun r t => ![r, Real.pi / 2, 0, t]
  have hpt_dom : ∀ r ∈ Ioo r₁ r₂, ∀ t ∈ Ioo t₁ t₂, sphDom r₁ r₂ t₁ t₂ (pt r t) := by
    intro r hr t ht
    refine ⟨?_, ?_, ?_⟩
    · simpa [pt] using hr
    · simpa [pt] using ht
    · simp [pt, Real.sin_pi_div_two]
  -- Step 1: G_{03} = 0 implies ∂_t B(r, t) = 0 on (t₁, t₂), so B(r, t) = B(r, t₀)
  let t₀ : ℝ := (t₁ + t₂) / 2
  have ht₀ : t₀ ∈ Ioo t₁ t₂ := ⟨by dsimp only [t₀]; linarith, by dsimp only [t₀]; linarith⟩
  have hBt_zero : ∀ r ∈ Ioo r₁ r₂, ∀ t ∈ Ioo t₁ t₂, deriv (fun s => B r s) t = 0 := by
    intro r hr t ht
    have hdom := hpt_dom r hr t ht
    have hG03 := einstein_gSphDyn_03 A B r₁ r₂ t₁ t₂ hr₁ hpos hC2 (pt r t) hdom
    have h0 := hEin (pt r t) hdom.1 hdom.2.1 hdom.2.2 0 3
    rw [h0] at hG03
    have hBpos := (hpos r hr t ht).2
    have hrpos : 0 < r := lt_trans hr₁ hr.1
    have hden : (pt r t) 0 * B ((pt r t) 0) ((pt r t) 3) ≠ 0 := by
      simp only [pt, Matrix.cons_val_zero, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
      exact mul_ne_zero hrpos.ne' hBpos.ne'
    have hpd0 : pderiv (liftRT B) 3 (pt r t) = 0 := by
      have := (div_eq_zero_iff.mp hG03.symm).resolve_right hden
      exact this
    have hdt := hasDerivAt_liftRT_t (x := pt r t) (hC2 r hr t ht).2
    simpa [pt, hpd0] using hdt.deriv
  have hB_indep : ∀ r ∈ Ioo r₁ r₂, ∀ t ∈ Ioo t₁ t₂, B r t = B r t₀ := by
    intro r hr t ht
    have hdiff : DifferentiableOn ℝ (fun s => B r s) (Ioo t₁ t₂) := fun s hs =>
      ((hasDerivAt_liftRT_t (x := pt r s) (hC2 r hr s hs).2).differentiableAt).differentiableWithinAt
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff
      (fun s hs => hBt_zero r hr s hs) ht ht₀
  -- Step 2: G_{33} = 0 implies ∂_r (r * B(r, t₀) - r) = 0 on (r₁, r₂), so B(r, t) = 1 - α / r
  have hdiff_Br0 : DifferentiableOn ℝ (fun r => r * B r t₀ - r) (Ioo r₁ r₂) := by
    intro r hr
    have hdB : DifferentiableAt ℝ (fun s => B s t₀) r := by
      simpa [pt] using (hasDerivAt_liftRT_r (x := pt r t₀) (hC2 r hr t₀ ht₀).2).differentiableAt
    exact (((differentiableAt_id.mul hdB).sub differentiableAt_id).differentiableWithinAt)
  have hderiv_rB : ∀ r ∈ Ioo r₁ r₂, deriv (fun s => s * B s t₀ - s) r = 0 := by
    intro r hr
    have hdom := hpt_dom r hr t₀ ht₀
    have hG33 := (einstein_gSphDyn_00_33 A B r₁ r₂ t₁ t₂ hr₁ hpos hC2 (pt r t₀) hdom).1
    have h0 := hEin (pt r t₀) hdom.1 hdom.2.1 hdom.2.2 3 3
    rw [h0] at hG33
    have hApos := (hpos r hr t₀ ht₀).1
    have hrpos : 0 < r := lt_trans hr₁ hr.1
    have hfac_ne : -(A r t₀ / r ^ 2) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hApos.ne' (pow_ne_zero 2 hrpos.ne'))
    have hG33' : -(A r t₀ / r ^ 2) * (1 - B r t₀ - r * pderiv (liftRT B) 0 (pt r t₀)) = 0 := by
      simpa [pt] using hG33.symm
    have hode : 1 - B r t₀ - r * pderiv (liftRT B) 0 (pt r t₀) = 0 :=
      (mul_eq_zero.mp hG33').resolve_left hfac_ne
    have hdB : HasDerivAt (fun s => B s t₀) (pderiv (liftRT B) 0 (pt r t₀)) r := by
      simpa [pt] using hasDerivAt_liftRT_r (x := pt r t₀) (hC2 r hr t₀ ht₀).2
    have hcomb : HasDerivAt (fun s => s * B s t₀ - s)
        (1 * B r t₀ + r * pderiv (liftRT B) 0 (pt r t₀) - 1) r :=
      ((hasDerivAt_id' r).mul hdB).sub (hasDerivAt_id' r)
    rw [hcomb.deriv]
    linarith
  obtain ⟨c, hc_const⟩ := isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff_Br0 hderiv_rB
  let α : ℝ := -c
  have hB_eq : ∀ r ∈ Ioo r₁ r₂, ∀ t ∈ Ioo t₁ t₂, B r t = 1 - α / r := by
    intro r hr t ht
    have hrpos : 0 < r := lt_trans hr₁ hr.1
    have h1 : r * B r t₀ - r = c := hc_const r hr
    rw [hB_indep r hr t ht]
    dsimp only [α]
    field_simp [hrpos.ne']
    linarith
  -- Step 3: B * G_{00} + A⁻¹ * G_{33} = 0 implies ∂_r (A(r, t) / B(r, t)) = 0 on (r₁, r₂)
  let r₀ : ℝ := (r₁ + r₂) / 2
  have hr₀ : r₀ ∈ Ioo r₁ r₂ := ⟨by dsimp only [r₀]; linarith, by dsimp only [r₀]; linarith⟩
  let f : ℝ → ℝ := fun t => A r₀ t / B r₀ t
  have hf_pos : ∀ t ∈ Ioo t₁ t₂, 0 < f t := by
    intro t ht
    exact div_pos (hpos r₀ hr₀ t ht).1 (hpos r₀ hr₀ t ht).2
  have hA_eq : ∀ r ∈ Ioo r₁ r₂, ∀ t ∈ Ioo t₁ t₂, A r t = f t * (1 - α / r) := by
    intro r hr t ht
    have hdiff_AB : DifferentiableOn ℝ (fun s => A s t / B s t) (Ioo r₁ r₂) := by
      intro s hs
      have hdA : DifferentiableAt ℝ (fun u => A u t) s := by
        simpa [pt] using (hasDerivAt_liftRT_r (x := pt s t) (hC2 s hs t ht).1).differentiableAt
      have hdB : DifferentiableAt ℝ (fun u => B u t) s := by
        simpa [pt] using (hasDerivAt_liftRT_r (x := pt s t) (hC2 s hs t ht).2).differentiableAt
      exact (hdA.div hdB (hpos s hs t ht).2.ne').differentiableWithinAt
    have hderiv_AB : ∀ s ∈ Ioo r₁ r₂, deriv (fun u => A u t / B u t) s = 0 := by
      intro s hs
      have hdom := hpt_dom s hs t ht
      have hpair := einstein_gSphDyn_00_33 A B r₁ r₂ t₁ t₂ hr₁ hpos hC2 (pt s t) hdom
      have h00 := hEin (pt s t) hdom.1 hdom.2.1 hdom.2.2 0 0
      have h33 := hEin (pt s t) hdom.1 hdom.2.1 hdom.2.2 3 3
      rw [h33] at hpair
      rw [h00] at hpair
      have hApos := (hpos s hs t ht).1
      have hBpos := (hpos s hs t ht).2
      have hspos : 0 < s := lt_trans hr₁ hs.1
      have hG33 : -(A s t / s ^ 2) * (1 - B s t - s * pderiv (liftRT B) 0 (pt s t)) = 0 := by
        simpa [pt] using hpair.1.symm
      have hG00 : (1 / (B s t * s ^ 2)) *
          (1 - B s t - s * B s t * pderiv (liftRT A) 0 (pt s t) / A s t) = 0 := by
        simpa [pt] using hpair.2.symm
      have heq1 : 1 - B s t = s * pderiv (liftRT B) 0 (pt s t) := by
        have := (mul_eq_zero.mp hG33).resolve_left
          (neg_ne_zero.mpr (div_ne_zero hApos.ne' (pow_ne_zero 2 hspos.ne')))
        linarith
      have heq2 : 1 - B s t = s * B s t * pderiv (liftRT A) 0 (pt s t) / A s t := by
        have := (mul_eq_zero.mp hG00).resolve_left
          (div_ne_zero one_ne_zero (mul_ne_zero hBpos.ne' (pow_ne_zero 2 hspos.ne')))
        linarith
      have hcross : pderiv (liftRT A) 0 (pt s t) * B s t - A s t * pderiv (liftRT B) 0 (pt s t) = 0 := by
        have hcomb : s * B s t * pderiv (liftRT A) 0 (pt s t) / A s t = s * pderiv (liftRT B) 0 (pt s t) := by
          linarith
        have hmul : s * (pderiv (liftRT A) 0 (pt s t) * B s t - A s t * pderiv (liftRT B) 0 (pt s t)) = 0 := by
          have := (div_eq_iff hApos.ne').mp hcomb
          linarith
        exact (mul_eq_zero.mp hmul).resolve_left hspos.ne'
      have hdA : HasDerivAt (fun u => A u t) (pderiv (liftRT A) 0 (pt s t)) s := by
        simpa [pt] using hasDerivAt_liftRT_r (x := pt s t) (hC2 s hs t ht).1
      have hdB : HasDerivAt (fun u => B u t) (pderiv (liftRT B) 0 (pt s t)) s := by
        simpa [pt] using hasDerivAt_liftRT_r (x := pt s t) (hC2 s hs t ht).2
      have hdAB : HasDerivAt (fun u => A u t / B u t)
          ((pderiv (liftRT A) 0 (pt s t) * B s t - A s t * pderiv (liftRT B) 0 (pt s t)) / B s t ^ 2) s :=
        hdA.div hdB hBpos.ne'
      rw [hdAB.deriv, hcross, zero_div]
    have hconst := isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo hdiff_AB hderiv_AB hr hr₀
    have hBpos := (hpos r hr t ht).2
    have hAB : A r t = f t * B r t := (div_eq_iff hBpos.ne').mp hconst
    rw [hAB, hB_eq r hr t ht]
  refine ⟨α, f, hf_pos, fun r hr t ht => ⟨hB_eq r hr t ht, hA_eq r hr t ht⟩, ?_⟩
  intro x hxr hxt
  ext i j
  have hBx := hB_eq (x 0) hxr (x 3) hxt
  have hAx := hA_eq (x 0) hxr (x 3) hxt
  have hfx := (hf_pos (x 3) hxt).le
  fin_cases i <;> fin_cases j <;>
    simp [gSchw, gSphDyn, Matrix.mul_apply, Fin.sum_univ_four, hBx, hAx]
  all_goals rw [mul_right_comm, Real.mul_self_sqrt hfx]

/-! ## 3. Reissner (1916) & Nordström (1918) exact Einstein–Maxwell solution -/

private lemma isOpen_rnChart (α Q : ℝ) : IsOpen {x : Point 4 | rnChart α Q x} := by
  have h1 : IsOpen {x : Point 4 | 0 < x 0} := isOpen_lt continuous_const (continuous_apply 0)
  have hc : ContinuousOn (fun x : Point 4 => rnFactor α Q (x 0)) {x : Point 4 | 0 < x 0} := by
    intro x hx
    have hne : x 0 ≠ 0 := hx.ne'
    unfold rnFactor
    exact ((continuousAt_const.sub (continuousAt_const.div (continuous_apply 0).continuousAt hne)).add
      (continuousAt_const.div ((continuous_apply 0).continuousAt.pow 2) (pow_ne_zero 2 hne))).continuousWithinAt
  have hpre : {x : Point 4 | 0 < x 0 ∧ rnFactor α Q (x 0) ≠ 0} =
      {x : Point 4 | 0 < x 0} ∩ (fun x : Point 4 => rnFactor α Q (x 0)) ⁻¹' {y : ℝ | y ≠ 0} := rfl
  have hopen12 : IsOpen {x : Point 4 | 0 < x 0 ∧ rnFactor α Q (x 0) ≠ 0} := by
    rw [hpre]
    exact hc.isOpen_inter_preimage h1 isOpen_ne
  have h3 : IsOpen {x : Point 4 | Real.sin (x 1) ≠ 0} :=
    isOpen_ne_fun (Real.continuous_sin.comp (continuous_apply 1)) continuous_const
  have hset : {x : Point 4 | rnChart α Q x} =
      {x : Point 4 | 0 < x 0 ∧ rnFactor α Q (x 0) ≠ 0} ∩ {x : Point 4 | Real.sin (x 1) ≠ 0} := by
    ext x; simp [rnChart, and_assoc]
  rw [hset]
  exact hopen12.inter h3

private lemma det_gRN (α Q : ℝ) (x : Point 4) (hf : rnFactor α Q (x 0) ≠ 0) :
    (gRN α Q x).det = -(x 0 ^ 4 * Real.sin (x 1) ^ 2) := by
  simp [gRN, Matrix.det_diagonal, Fin.prod_univ_four]
  field_simp [hf]

private lemma invMetric_gRN (α Q : ℝ) (x : Point 4) (hch : rnChart α Q x) :
    invMetric (gRN α Q) x = gRNInv α Q x := by
  rcases hch with ⟨hr, hf, hs⟩
  unfold invMetric
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gRN, gRNInv, Matrix.mul_apply, Fin.sum_univ_four]
  all_goals try field_simp [hr.ne', hf, hs]

private lemma emFieldUp_gRN (α Q : ℝ) (x : Point 4) (hch : rnChart α Q x) (μ ν : Fin 4) :
    emFieldUp (gRN α Q) (emFieldRN Q) x μ ν =
      if μ = 0 ∧ ν = 3 then Q / x 0 ^ 2
      else if μ = 3 ∧ ν = 0 then -(Q / x 0 ^ 2)
      else 0 := by
  have hf : rnFactor α Q (x 0) ≠ 0 := hch.2.1
  unfold emFieldUp
  rw [invMetric_gRN α Q x hch]
  obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
  all_goals
    simp [gRNInv, emFieldRN, Fin.sum_univ_four]
  all_goals try field_simp [hf]

private lemma emStressTensor_gRN (α Q : ℝ) (x : Point 4) (hch : rnChart α Q x) (μ ν : Fin 4) :
    emStressTensor (gRN α Q) (emFieldRN Q) x μ ν =
      if μ = 0 ∧ ν = 0 then -(Q ^ 2 / (8 * Real.pi * x 0 ^ 4 * rnFactor α Q (x 0)))
      else if μ = 1 ∧ ν = 1 then Q ^ 2 / (8 * Real.pi * x 0 ^ 2)
      else if μ = 2 ∧ ν = 2 then Q ^ 2 * Real.sin (x 1) ^ 2 / (8 * Real.pi * x 0 ^ 2)
      else if μ = 3 ∧ ν = 3 then Q ^ 2 * rnFactor α Q (x 0) / (8 * Real.pi * x 0 ^ 4)
      else 0 := by
  rcases hch with ⟨hr, hf, hs⟩
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  unfold emStressTensor
  rw [invMetric_gRN α Q x ⟨hr, hf, hs⟩]
  obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
  all_goals
    simp only [gRN, gRNInv, emFieldRN, Matrix.diagonal_apply, Matrix.of_apply, Matrix.cons_val',
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Matrix.empty_val', Fin.sum_univ_four, Fin.reduceEq,
      and_self, and_false, false_and, and_true, true_and, ite_true, ite_false,
      zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
  all_goals try field_simp [hr.ne', hf, hs, hpi]
  all_goals try ring1

private noncomputable def rnFp (α Q r : ℝ) : ℝ :=
  α / r ^ 2 - 2 * Q ^ 2 / r ^ 3

private noncomputable def rnFpp (α Q r : ℝ) : ℝ :=
  -(2 * α / r ^ 3) + 6 * Q ^ 2 / r ^ 4

private lemma hasDerivAt_rnFactor (α Q r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (rnFactor α Q) (rnFp α Q r) r := by
  have h1 : HasDerivAt (fun t : ℝ => α / t) (-(α / r ^ 2)) r := by
    convert (hasDerivAt_const r α).div (hasDerivAt_id' r) hr using 1; ring
  have h2 : HasDerivAt (fun t : ℝ => Q ^ 2 / t ^ 2) (-(2 * Q ^ 2 / r ^ 3)) r := by
    have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
      convert (hasDerivAt_id' r).pow 2 using 1; ring
    convert (hasDerivAt_const r (Q ^ 2)).div hp (pow_ne_zero 2 hr) using 1
    field_simp [hr]; ring
  have hfn : rnFactor α Q = fun t => 1 - α / t + Q ^ 2 / t ^ 2 := rfl
  rw [hfn]
  convert ((hasDerivAt_const r (1 : ℝ)).sub h1).add h2 using 1
  unfold rnFp; ring

private lemma hasDerivAt_rnFp (α Q r : ℝ) (hr : r ≠ 0) :
    HasDerivAt (rnFp α Q) (rnFpp α Q r) r := by
  have h1 : HasDerivAt (fun t : ℝ => α / t ^ 2) (-(2 * α / r ^ 3)) r := by
    have hp : HasDerivAt (fun t : ℝ => t ^ 2) (2 * r) r := by
      convert (hasDerivAt_id' r).pow 2 using 1; ring
    convert (hasDerivAt_const r α).div hp (pow_ne_zero 2 hr) using 1
    field_simp [hr]; ring
  have h2 : HasDerivAt (fun t : ℝ => 2 * Q ^ 2 / t ^ 3) (-(6 * Q ^ 2 / r ^ 4)) r := by
    have hp : HasDerivAt (fun t : ℝ => t ^ 3) (3 * r ^ 2) r := by
      convert (hasDerivAt_id' r).pow 3 using 1; ring
    convert (hasDerivAt_const r (2 * Q ^ 2)).div hp (pow_ne_zero 3 hr) using 1
    field_simp [hr]; ring
  have hfn : rnFp α Q = fun t => α / t ^ 2 - 2 * Q ^ 2 / t ^ 3 := rfl
  rw [hfn]
  convert h1.sub h2 using 1
  unfold rnFpp; ring

private lemma pderiv_gRN (α Q : ℝ) (a b c : Fin 4) (x : Point 4) (hr : x 0 ≠ 0) (hf : rnFactor α Q (x 0) ≠ 0) :
    pderiv (fun z => gRN α Q z a b) c x =
      if a = 0 ∧ b = 0 ∧ c = 0 then rnFp α Q (x 0) / rnFactor α Q (x 0) ^ 2
      else if a = 1 ∧ b = 1 ∧ c = 0 then -(2 * x 0)
      else if a = 2 ∧ b = 2 ∧ c = 0 then -(2 * x 0 * Real.sin (x 1) ^ 2)
      else if a = 2 ∧ b = 2 ∧ c = 1 then -(2 * x 0 ^ 2 * Real.sin (x 1) * Real.cos (x 1))
      else if a = 3 ∧ b = 3 ∧ c = 0 then rnFp α Q (x 0)
      else 0 := by
  have hdf := hasDerivAt_rnFactor α Q (x 0) hr
  obtain rfl | rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by fin_cases a <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 := by fin_cases b <;> decide
  all_goals
    simp only [gRN, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.reduceEq, and_self, and_false, false_and, and_true, true_and, ite_true, ite_false]
  all_goals
    first
    | exact pderiv_const _ c x
    | (have hd : HasDerivAt (fun t : ℝ => -(rnFactor α Q t)⁻¹) (rnFp α Q (x 0) / rnFactor α Q (x 0) ^ 2) (x 0) := by
         convert (hdf.inv hf).neg using 1; ring
       exact (pderiv_coord66 (fun t : ℝ => -(rnFactor α Q t)⁻¹) 0 c x hd.differentiableAt).trans (by rw [hd.deriv]))
    | (have hd : HasDerivAt (fun t : ℝ => -(t ^ 2)) (-(2 * x 0)) (x 0) := by
         convert ((hasDerivAt_id' (x 0)).pow 2).neg using 1; ring
       exact (pderiv_coord66 (fun t : ℝ => -(t ^ 2)) 0 c x hd.differentiableAt).trans (by rw [hd.deriv]))
    | (have hfn : (fun z : Point 4 => -(z 0 ^ 2 * Real.sin (z 1) ^ 2)) =
           fun z => -((fun w : Point 4 => w 0 ^ 2) z * (fun w : Point 4 => Real.sin (w 1) ^ 2) z) := rfl
       have hd0 : HasDerivAt (fun t : ℝ => t ^ 2) (2 * x 0) (x 0) := by
         convert (hasDerivAt_id' (x 0)).pow 2 using 1; ring
       have hd1 : HasDerivAt (fun t : ℝ => Real.sin t ^ 2) (2 * Real.sin (x 1) * Real.cos (x 1)) (x 1) := by
         convert (Real.hasDerivAt_sin (x 1)).pow 2 using 1; ring
       rw [hfn, pderiv_neg,
         pderiv_mul_at66 (diff_coord66 _ 0 x hd0.differentiableAt) (diff_coord66 _ 1 x hd1.differentiableAt),
         pderiv_coord66 _ 0 c x hd0.differentiableAt, pderiv_coord66 _ 1 c x hd1.differentiableAt,
         hd0.deriv, hd1.deriv]
       fin_cases c <;> (simp; try ring1))
    | exact (pderiv_coord66 (rnFactor α Q) 0 c x hdf.differentiableAt).trans (by rw [hdf.deriv])

private noncomputable def rnChr (α Q : ℝ) (μ ν σ : Fin 4) (x : Point 4) : ℝ :=
  if μ = 0 ∧ ν = 0 ∧ σ = 0 then -(rnFp α Q (x 0) / (2 * rnFactor α Q (x 0)))
  else if μ = 1 ∧ ν = 1 ∧ σ = 0 then -(x 0 * rnFactor α Q (x 0))
  else if μ = 2 ∧ ν = 2 ∧ σ = 0 then -(x 0 * rnFactor α Q (x 0) * Real.sin (x 1) ^ 2)
  else if μ = 3 ∧ ν = 3 ∧ σ = 0 then rnFactor α Q (x 0) * rnFp α Q (x 0) / 2
  else if ((μ = 0 ∧ ν = 1) ∨ (μ = 1 ∧ ν = 0)) ∧ σ = 1 then 1 / x 0
  else if μ = 2 ∧ ν = 2 ∧ σ = 1 then -Real.sin (x 1) * Real.cos (x 1)
  else if ((μ = 0 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 0)) ∧ σ = 2 then 1 / x 0
  else if ((μ = 1 ∧ ν = 2) ∨ (μ = 2 ∧ ν = 1)) ∧ σ = 2 then Real.cos (x 1) / Real.sin (x 1)
  else if ((μ = 0 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 0)) ∧ σ = 3 then rnFp α Q (x 0) / (2 * rnFactor α Q (x 0))
  else 0

private lemma christoffel2_gRN_eq (α Q : ℝ) (x : Point 4) (hch : rnChart α Q x) (μ ν σ : Fin 4) :
    christoffel2 (gRN α Q) μ ν σ x = rnChr α Q μ ν σ x := by
  have hinv := invMetric_gRN α Q x hch
  rcases hch with ⟨hr, hf, hs⟩
  unfold christoffel2 christoffel1
  rw [hinv, Fin.sum_univ_four]
  simp_rw [pderiv_gRN α Q _ _ _ x hr.ne' hf]
  obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3 := by fin_cases σ <;> decide
  all_goals
    simp only [rnChr, gRNInv, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.reduceEq, and_self, and_false, false_and, and_true, true_and,
      or_false, false_or, true_or, or_true, ite_true, ite_false,
      zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
  all_goals try field_simp [hr.ne', hf, hs]
  all_goals try ring1

private lemma pderiv_christoffel2_gRN_eq (α Q : ℝ) (x : Point 4) (hch : rnChart α Q x) (μ ν σ c : Fin 4) :
    pderiv (christoffel2 (gRN α Q) μ ν σ) c x = pderiv (rnChr α Q μ ν σ) c x := by
  apply pderiv_congr_nhds
  filter_upwards [(isOpen_rnChart α Q).mem_nhds hch] with z hz
  exact christoffel2_gRN_eq α Q z hz μ ν σ

private noncomputable def rnChrDeriv (α Q : ℝ) (x : Point 4) (μ ν σ c : Fin 4) : ℝ :=
  let f := rnFactor α Q (x 0)
  let fp := rnFp α Q (x 0)
  let fpp := rnFpp α Q (x 0)
  if μ = 0 ∧ ν = 0 ∧ σ = 0 ∧ c = 0 then -((fpp * f - fp ^ 2) / (2 * f ^ 2))
  else if μ = 1 ∧ ν = 1 ∧ σ = 0 ∧ c = 0 then -(f + x 0 * fp)
  else if μ = 2 ∧ ν = 2 ∧ σ = 0 ∧ c = 0 then -(f + x 0 * fp) * Real.sin (x 1) ^ 2
  else if μ = 2 ∧ ν = 2 ∧ σ = 0 ∧ c = 1 then -(2 * x 0 * f * Real.sin (x 1) * Real.cos (x 1))
  else if μ = 3 ∧ ν = 3 ∧ σ = 0 ∧ c = 0 then (fp ^ 2 + f * fpp) / 2
  else if ((μ = 0 ∧ ν = 1 ∧ σ = 1) ∨ (μ = 1 ∧ ν = 0 ∧ σ = 1) ∨
           (μ = 0 ∧ ν = 2 ∧ σ = 2) ∨ (μ = 2 ∧ ν = 0 ∧ σ = 2)) ∧ c = 0 then -(1 / x 0 ^ 2)
  else if μ = 2 ∧ ν = 2 ∧ σ = 1 ∧ c = 1 then Real.sin (x 1) ^ 2 - Real.cos (x 1) ^ 2
  else if ((μ = 1 ∧ ν = 2 ∧ σ = 2) ∨ (μ = 2 ∧ ν = 1 ∧ σ = 2)) ∧ c = 1 then -(1 / Real.sin (x 1) ^ 2)
  else if ((μ = 0 ∧ ν = 3 ∧ σ = 3) ∨ (μ = 3 ∧ ν = 0 ∧ σ = 3)) ∧ c = 0 then (fpp * f - fp ^ 2) / (2 * f ^ 2)
  else 0

private lemma pderiv_rnChr_eval (α Q : ℝ) (x : Point 4) (hch : rnChart α Q x) (μ ν σ c : Fin 4) :
    pderiv (rnChr α Q μ ν σ) c x = rnChrDeriv α Q x μ ν σ c := by
  rcases hch with ⟨hr, hf, hs⟩
  have hdf := hasDerivAt_rnFactor α Q (x 0) hr.ne'
  have hdfp := hasDerivAt_rnFp α Q (x 0) hr.ne'
  have hd_ratio : HasDerivAt (fun t : ℝ => rnFp α Q t / (2 * rnFactor α Q t))
      ((rnFpp α Q (x 0) * rnFactor α Q (x 0) - rnFp α Q (x 0) ^ 2) / (2 * rnFactor α Q (x 0) ^ 2)) (x 0) := by
    convert hdfp.div (hdf.const_mul 2) (mul_ne_zero two_ne_zero hf) using 1
    field_simp [hf]
  have hd_neg_ratio : HasDerivAt (fun t : ℝ => -(rnFp α Q t / (2 * rnFactor α Q t)))
      (-((rnFpp α Q (x 0) * rnFactor α Q (x 0) - rnFp α Q (x 0) ^ 2) / (2 * rnFactor α Q (x 0) ^ 2))) (x 0) :=
    hd_ratio.neg
  have hd_rf : HasDerivAt (fun t : ℝ => -(t * rnFactor α Q t))
      (-(rnFactor α Q (x 0) + x 0 * rnFp α Q (x 0))) (x 0) := by
    convert ((hasDerivAt_id' (x 0)).mul hdf).neg using 1; ring
  have hd_ffp : HasDerivAt (fun t : ℝ => rnFactor α Q t * rnFp α Q t / 2)
      ((rnFp α Q (x 0) ^ 2 + rnFactor α Q (x 0) * rnFpp α Q (x 0)) / 2) (x 0) := by
    convert (hdf.mul hdfp).div_const 2 using 1; ring
  have hd_invR : HasDerivAt (fun t : ℝ => 1 / t) (-(1 / x 0 ^ 2)) (x 0) := by
    convert (hasDerivAt_const (x 0) (1 : ℝ)).div (hasDerivAt_id' (x 0)) hr.ne' using 1; ring
  have hd_221 : HasDerivAt (fun t : ℝ => -Real.sin t * Real.cos t)
      (Real.sin (x 1) ^ 2 - Real.cos (x 1) ^ 2) (x 1) := by
    convert (Real.hasDerivAt_sin (x 1)).neg.mul (Real.hasDerivAt_cos (x 1)) using 1
    simp only [Pi.neg_apply]; ring
  have hd_cot : HasDerivAt (fun t : ℝ => Real.cos t / Real.sin t) (-(1 / Real.sin (x 1) ^ 2)) (x 1) := by
    convert (Real.hasDerivAt_cos (x 1)).div (Real.hasDerivAt_sin (x 1)) hs using 1
    field_simp [hs]; nlinarith [Real.sin_sq_add_cos_sq (x 1)]
  have hd_sin2 : HasDerivAt (fun t : ℝ => Real.sin t ^ 2) (2 * Real.sin (x 1) * Real.cos (x 1)) (x 1) := by
    convert (Real.hasDerivAt_sin (x 1)).pow 2 using 1; ring
  obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3 := by fin_cases σ <;> decide
  all_goals
    change pderiv (fun z : Point 4 => rnChr α Q _ _ _ z) c x = _
    simp only [rnChr, rnChrDeriv, Fin.reduceEq, and_self, and_false, false_and, and_true, true_and,
      or_false, false_or, true_or, or_true, ite_true, ite_false]
  all_goals
    first
    | exact pderiv_const 0 c x
    | exact (pderiv_coord66 (fun t => -(rnFp α Q t / (2 * rnFactor α Q t))) 0 c x
        hd_neg_ratio.differentiableAt).trans (by rw [hd_neg_ratio.deriv])
    | exact (pderiv_coord66 (fun t => -(t * rnFactor α Q t)) 0 c x
        hd_rf.differentiableAt).trans (by rw [hd_rf.deriv])
    | (have hfn : (fun z : Point 4 => -(z 0 * rnFactor α Q (z 0) * Real.sin (z 1) ^ 2)) =
           fun z => (fun w : Point 4 => -(w 0 * rnFactor α Q (w 0))) z *
             (fun w : Point 4 => Real.sin (w 1) ^ 2) z := by funext z; ring
       rw [hfn,
         pderiv_mul_at66 (diff_coord66 _ 0 x hd_rf.differentiableAt) (diff_coord66 _ 1 x hd_sin2.differentiableAt),
         pderiv_coord66 _ 0 c x hd_rf.differentiableAt, pderiv_coord66 _ 1 c x hd_sin2.differentiableAt,
         hd_rf.deriv, hd_sin2.deriv]
       fin_cases c <;> (simp; try ring1))
    | exact (pderiv_coord66 (fun t => rnFactor α Q t * rnFp α Q t / 2) 0 c x
        hd_ffp.differentiableAt).trans (by rw [hd_ffp.deriv])
    | exact (pderiv_coord66 (fun t => 1 / t) 0 c x
        hd_invR.differentiableAt).trans (by rw [hd_invR.deriv])
    | exact (pderiv_coord66 (fun t => -Real.sin t * Real.cos t) 1 c x
        hd_221.differentiableAt).trans (by rw [hd_221.deriv])
    | exact (pderiv_coord66 (fun t => Real.cos t / Real.sin t) 1 c x
        hd_cot.differentiableAt).trans (by rw [hd_cot.deriv])
    | exact (pderiv_coord66 (fun t => rnFp α Q t / (2 * rnFactor α Q t)) 0 c x
        hd_ratio.differentiableAt).trans (by rw [hd_ratio.deriv])

private noncomputable def rnRiem (α Q : ℝ) (x : Point 4) (ρ μ σ τ : Fin 4) : ℝ :=
  let r := x 0
  let s := Real.sin (x 1)
  let f := rnFactor α Q r
  let fp := rnFp α Q r
  let fpp := rnFpp α Q r
  if ρ = 0 ∧ μ = 1 ∧ σ = 0 ∧ τ = 1 then -(r * fp / 2)
  else if ρ = 0 ∧ μ = 1 ∧ σ = 1 ∧ τ = 0 then r * fp / 2
  else if ρ = 0 ∧ μ = 2 ∧ σ = 0 ∧ τ = 2 then -(r * fp * s ^ 2 / 2)
  else if ρ = 0 ∧ μ = 2 ∧ σ = 2 ∧ τ = 0 then r * fp * s ^ 2 / 2
  else if ρ = 0 ∧ μ = 3 ∧ σ = 0 ∧ τ = 3 then f * fpp / 2
  else if ρ = 0 ∧ μ = 3 ∧ σ = 3 ∧ τ = 0 then -(f * fpp / 2)
  else if ρ = 1 ∧ μ = 0 ∧ σ = 0 ∧ τ = 1 then fp / (2 * r * f)
  else if ρ = 1 ∧ μ = 0 ∧ σ = 1 ∧ τ = 0 then -(fp / (2 * r * f))
  else if ρ = 1 ∧ μ = 2 ∧ σ = 1 ∧ τ = 2 then (1 - f) * s ^ 2
  else if ρ = 1 ∧ μ = 2 ∧ σ = 2 ∧ τ = 1 then -((1 - f) * s ^ 2)
  else if ρ = 1 ∧ μ = 3 ∧ σ = 1 ∧ τ = 3 then f * fp / (2 * r)
  else if ρ = 1 ∧ μ = 3 ∧ σ = 3 ∧ τ = 1 then -(f * fp / (2 * r))
  else if ρ = 2 ∧ μ = 0 ∧ σ = 0 ∧ τ = 2 then fp / (2 * r * f)
  else if ρ = 2 ∧ μ = 0 ∧ σ = 2 ∧ τ = 0 then -(fp / (2 * r * f))
  else if ρ = 2 ∧ μ = 1 ∧ σ = 1 ∧ τ = 2 then -(1 - f)
  else if ρ = 2 ∧ μ = 1 ∧ σ = 2 ∧ τ = 1 then 1 - f
  else if ρ = 2 ∧ μ = 3 ∧ σ = 2 ∧ τ = 3 then f * fp / (2 * r)
  else if ρ = 2 ∧ μ = 3 ∧ σ = 3 ∧ τ = 2 then -(f * fp / (2 * r))
  else if ρ = 3 ∧ μ = 0 ∧ σ = 0 ∧ τ = 3 then fpp / (2 * f)
  else if ρ = 3 ∧ μ = 0 ∧ σ = 3 ∧ τ = 0 then -(fpp / (2 * f))
  else if ρ = 3 ∧ μ = 1 ∧ σ = 1 ∧ τ = 3 then r * fp / 2
  else if ρ = 3 ∧ μ = 1 ∧ σ = 3 ∧ τ = 1 then -(r * fp / 2)
  else if ρ = 3 ∧ μ = 2 ∧ σ = 2 ∧ τ = 3 then r * fp * s ^ 2 / 2
  else if ρ = 3 ∧ μ = 2 ∧ σ = 3 ∧ τ = 2 then -(r * fp * s ^ 2 / 2)
  else 0

private lemma riemann_gRN_rho0 (α Q : ℝ) (x : Point 4) (hch : rnChart α Q x) (μ σ τ : Fin 4) :
    riemann (gRN α Q) x 0 μ σ τ = rnRiem α Q x 0 μ σ τ := by
  have hr := hch.1.ne'; have hf := hch.2.1; have hs := hch.2.2
  unfold riemann
  simp_rw [pderiv_christoffel2_gRN_eq α Q x hch, pderiv_rnChr_eval α Q x hch,
    christoffel2_gRN_eq α Q x hch, Fin.sum_univ_four]
  obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3 := by fin_cases σ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : τ = 0 ∨ τ = 1 ∨ τ = 2 ∨ τ = 3 := by fin_cases τ <;> decide
  all_goals simp only [rnChr, rnChrDeriv, rnRiem, Fin.reduceEq, and_self, and_false, false_and,
    and_true, true_and, or_false, false_or, true_or, or_true, ite_true, ite_false,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
  all_goals try field_simp [hr, hf, hs]
  all_goals try ring1

private lemma riemann_gRN_rho1 (α Q : ℝ) (x : Point 4) (hch : rnChart α Q x) (μ σ τ : Fin 4) :
    riemann (gRN α Q) x 1 μ σ τ = rnRiem α Q x 1 μ σ τ := by
  have hr := hch.1.ne'; have hf := hch.2.1; have hs := hch.2.2
  have hcos : Real.cos (x 1) ^ 2 = 1 - Real.sin (x 1) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 1)]
  unfold riemann
  simp_rw [pderiv_christoffel2_gRN_eq α Q x hch, pderiv_rnChr_eval α Q x hch,
    christoffel2_gRN_eq α Q x hch, Fin.sum_univ_four]
  obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3 := by fin_cases σ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : τ = 0 ∨ τ = 1 ∨ τ = 2 ∨ τ = 3 := by fin_cases τ <;> decide
  all_goals simp only [rnChr, rnChrDeriv, rnRiem, Fin.reduceEq, and_self, and_false, false_and,
    and_true, true_and, or_false, false_or, true_or, or_true, ite_true, ite_false,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
  all_goals try field_simp [hr, hf, hs]
  all_goals try ring1

private lemma riemann_gRN_rho2 (α Q : ℝ) (x : Point 4) (hch : rnChart α Q x) (μ σ τ : Fin 4) :
    riemann (gRN α Q) x 2 μ σ τ = rnRiem α Q x 2 μ σ τ := by
  have hr := hch.1.ne'; have hf := hch.2.1; have hs := hch.2.2
  have hcos : Real.cos (x 1) ^ 2 = 1 - Real.sin (x 1) ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq (x 1)]
  unfold riemann
  simp_rw [pderiv_christoffel2_gRN_eq α Q x hch, pderiv_rnChr_eval α Q x hch,
    christoffel2_gRN_eq α Q x hch, Fin.sum_univ_four]
  obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3 := by fin_cases σ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : τ = 0 ∨ τ = 1 ∨ τ = 2 ∨ τ = 3 := by fin_cases τ <;> decide
  all_goals simp only [rnChr, rnChrDeriv, rnRiem, Fin.reduceEq, and_self, and_false, false_and,
    and_true, true_and, or_false, false_or, true_or, or_true, ite_true, ite_false,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
  all_goals try field_simp [hr, hf, hs]
  all_goals try (ring_nf; rw [hcos]; ring1)
  all_goals try ring1

private lemma riemann_gRN_rho3 (α Q : ℝ) (x : Point 4) (hch : rnChart α Q x) (μ σ τ : Fin 4) :
    riemann (gRN α Q) x 3 μ σ τ = rnRiem α Q x 3 μ σ τ := by
  have hr := hch.1.ne'; have hf := hch.2.1; have hs := hch.2.2
  unfold riemann
  simp_rw [pderiv_christoffel2_gRN_eq α Q x hch, pderiv_rnChr_eval α Q x hch,
    christoffel2_gRN_eq α Q x hch, Fin.sum_univ_four]
  obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : σ = 0 ∨ σ = 1 ∨ σ = 2 ∨ σ = 3 := by fin_cases σ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : τ = 0 ∨ τ = 1 ∨ τ = 2 ∨ τ = 3 := by fin_cases τ <;> decide
  all_goals simp only [rnChr, rnChrDeriv, rnRiem, Fin.reduceEq, and_self, and_false, false_and,
    and_true, true_and, or_false, false_or, true_or, or_true, ite_true, ite_false,
    zero_mul, mul_zero, add_zero, zero_add, sub_zero, neg_zero]
  all_goals try field_simp [hr, hf, hs]
  all_goals try ring1

private lemma riemann_gRN_eq (α Q : ℝ) (x : Point 4) (hch : rnChart α Q x) (ρ μ σ τ : Fin 4) :
    riemann (gRN α Q) x ρ μ σ τ = rnRiem α Q x ρ μ σ τ := by
  fin_cases ρ
  · exact riemann_gRN_rho0 α Q x hch μ σ τ
  · exact riemann_gRN_rho1 α Q x hch μ σ τ
  · exact riemann_gRN_rho2 α Q x hch μ σ τ
  · exact riemann_gRN_rho3 α Q x hch μ σ τ

private lemma ricci_gRN_eq (α Q : ℝ) (x : Point 4) (hch : rnChart α Q x) (μ ν : Fin 4) :
    ricci (gRN α Q) x μ ν =
      if μ = 0 ∧ ν = 0 then Q ^ 2 / (x 0 ^ 4 * rnFactor α Q (x 0))
      else if μ = 1 ∧ ν = 1 then -(Q ^ 2 / x 0 ^ 2)
      else if μ = 2 ∧ ν = 2 then -(Q ^ 2 * Real.sin (x 1) ^ 2 / x 0 ^ 2)
      else if μ = 3 ∧ ν = 3 then -(Q ^ 2 * rnFactor α Q (x 0) / x 0 ^ 4)
      else 0 := by
  rcases hch with ⟨hr, hf, hs⟩
  unfold ricci
  simp_rw [riemann_gRN_eq α Q x ⟨hr, hf, hs⟩, Fin.sum_univ_four]
  obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
  all_goals simp only [rnRiem, Fin.reduceEq, and_self, and_false, false_and, and_true, true_and,
    ite_true, ite_false, add_zero, zero_add]
  all_goals
    try field_simp [hr.ne', hf, hs]
    simp only [rnFactor, rnFp, rnFpp]
    try field_simp [hr.ne', hs]
    try ring1

theorem eqReissnerNordstrom : EqReissnerNordstrom := by
  intro α Q x
  refine ⟨?_, ?_⟩
  · intro μ ν
    unfold gRN
    by_cases h : μ = ν
    · subst h; rfl
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]
  · intro hch
    rcases hch with ⟨hr, hf, hs⟩
    have hch' : rnChart α Q x := ⟨hr, hf, hs⟩
    have hdet : (gRN α Q x).det = -(x 0 ^ 4 * Real.sin (x 1) ^ 2) := det_gRN α Q x hf
    have hdet_ne : (gRN α Q x).det ≠ 0 := by
      rw [hdet]
      exact neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 4 hr.ne') (pow_ne_zero 2 hs))
    have hinv : invMetric (gRN α Q) x = gRNInv α Q x := invMetric_gRN α Q x hch'
    have hmaxwell : ∀ ν : Fin 4,
        ∑ μ : Fin 4, pderiv (fun z => z 0 ^ 2 * Real.sin (z 1) * emFieldUp (gRN α Q) (emFieldRN Q) z μ ν) μ x = 0 := by
      intro ν
      have hterm : ∀ μ : Fin 4,
          pderiv (fun z => z 0 ^ 2 * Real.sin (z 1) * emFieldUp (gRN α Q) (emFieldRN Q) z μ ν) μ x = 0 := by
        intro μ
        have heq_nhds : (fun z => z 0 ^ 2 * Real.sin (z 1) * emFieldUp (gRN α Q) (emFieldRN Q) z μ ν) =ᶠ[nhds x]
            (fun z => if μ = 0 ∧ ν = 3 then Q * Real.sin (z 1)
                      else if μ = 3 ∧ ν = 0 then -(Q * Real.sin (z 1))
                      else 0) := by
          filter_upwards [(isOpen_rnChart α Q).mem_nhds hch'] with z hz
          rw [emFieldUp_gRN α Q z hz μ ν]
          have hzr : z 0 ≠ 0 := hz.1.ne'
          split_ifs
          · field_simp [hzr]
          · field_simp [hzr]
          · ring
        rw [pderiv_congr_nhds heq_nhds]
        obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
        all_goals obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
        all_goals simp only [Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false]
        all_goals
          first
          | exact pderiv_const 0 _ x
          | (have hd : HasDerivAt (fun t : ℝ => Q * Real.sin t) (Q * Real.cos (x 1)) (x 1) :=
               (Real.hasDerivAt_sin (x 1)).const_mul Q
             rw [pderiv_coord66 (fun t => Q * Real.sin t) 1 _ x hd.differentiableAt]; simp)
          | (have hd : HasDerivAt (fun t : ℝ => -(Q * Real.sin t)) (-(Q * Real.cos (x 1))) (x 1) :=
               ((Real.hasDerivAt_sin (x 1)).const_mul Q).neg
             rw [pderiv_coord66 (fun t => -(Q * Real.sin t)) 1 _ x hd.differentiableAt]; simp)
      simp [hterm]
    have htrace : ∑ μ : Fin 4, ∑ ν : Fin 4,
        invMetric (gRN α Q) x μ ν * emStressTensor (gRN α Q) (emFieldRN Q) x μ ν = 0 := by
      rw [hinv]
      simp_rw [emStressTensor_gRN α Q x hch']
      simp [gRNInv, Fin.sum_univ_four]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp [hr.ne', hf, hs, hpi]
      ring
    have hscal : ricciScalar (gRN α Q) x = 0 := by
      unfold ricciScalar
      rw [hinv]
      simp_rw [ricci_gRN_eq α Q x hch']
      simp [gRNInv, Fin.sum_univ_four]
      field_simp [hr.ne', hf, hs]
      ring
    have hein : ∀ μ ν : Fin 4,
        einsteinTensor (gRN α Q) x μ ν = -(8 * Real.pi) * emStressTensor (gRN α Q) (emFieldRN Q) x μ ν := by
      intro μ ν
      unfold einsteinTensor
      rw [hscal, mul_zero, sub_zero, ricci_gRN_eq α Q x hch' μ ν, emStressTensor_gRN α Q x hch' μ ν]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
      all_goals obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
      all_goals simp only [Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false]
      all_goals try ring1
      all_goals field_simp [hr.ne', hf, hs, hpi]
    have hkret : kretschmann (gRN α Q) x =
        12 * α ^ 2 / x 0 ^ 6 - 48 * α * Q ^ 2 / x 0 ^ 7 + 56 * Q ^ 4 / x 0 ^ 8 := by
      have hdiag : kretschmann (gRN α Q) x =
          ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            gRN α Q x a a * gRNInv α Q x b b * gRNInv α Q x c c * gRNInv α Q x d d *
              rnRiem α Q x a b c d ^ 2 := by
        unfold kretschmann
        rw [hinv]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
        rw [Finset.sum_eq_single a
          (fun e _ he => by simp [gRN, Matrix.diagonal_apply_ne _ he.symm]) (by simp)]
        rw [Finset.sum_eq_single b
          (fun j _ hj => by simp [gRNInv, Matrix.diagonal_apply_ne _ hj.symm]) (by simp)]
        rw [Finset.sum_eq_single c
          (fun k _ hk => by simp [gRNInv, Matrix.diagonal_apply_ne _ hk.symm]) (by simp)]
        rw [Finset.sum_eq_single d
          (fun l _ hl => by simp [gRNInv, Matrix.diagonal_apply_ne _ hl.symm]) (by simp)]
        rw [riemann_gRN_eq α Q x hch' a b c d]
        ring
      rw [hdiag, Fin.sum_univ_four]
      have h03 : ∀ a ∈ ({0, 3} : Finset (Fin 4)),
          (∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            gRN α Q x a a * gRNInv α Q x b b * gRNInv α Q x c c * gRNInv α Q x d d *
              rnRiem α Q x a b c d ^ 2) =
            3 * α ^ 2 / x 0 ^ 6 - 16 * α * Q ^ 2 / x 0 ^ 7 + 22 * Q ^ 4 / x 0 ^ 8 := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        all_goals
          simp only [Fin.sum_univ_four, rnRiem, gRN, gRNInv, Matrix.diagonal_apply_eq,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons, Fin.reduceEq, and_self, and_false, false_and,
            and_true, true_and, ite_true, ite_false,
            ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add]
          field_simp [hr.ne', hf, hs]
          simp only [rnFactor, rnFp, rnFpp]
          field_simp [hr.ne', hs]
          ring
      have h12 : ∀ a ∈ ({1, 2} : Finset (Fin 4)),
          (∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
            gRN α Q x a a * gRNInv α Q x b b * gRNInv α Q x c c * gRNInv α Q x d d *
              rnRiem α Q x a b c d ^ 2) =
            3 * α ^ 2 / x 0 ^ 6 - 8 * α * Q ^ 2 / x 0 ^ 7 + 6 * Q ^ 4 / x 0 ^ 8 := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl
        all_goals
          simp only [Fin.sum_univ_four, rnRiem, gRN, gRNInv, Matrix.diagonal_apply_eq,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons, Fin.reduceEq, and_self, and_false, false_and,
            and_true, true_and, ite_true, ite_false,
            ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero, zero_add]
          field_simp [hr.ne', hf, hs]
          simp only [rnFactor, rnFp, rnFpp]
          field_simp [hr.ne', hs]
          ring
      rw [h03 0 (by simp), h12 1 (by simp), h12 2 (by simp), h03 3 (by simp)]
      ring
    exact ⟨hdet, hdet_ne, hinv, hmaxwell, htrace, hscal, hein, hkret⟩

/-! ## 4. Reissner–Nordström horizon classification -/

theorem eqReissnerNordstromHorizons : EqReissnerNordstromHorizons := by
  intro M Q hM
  refine ⟨?_, ?_, ?_⟩
  · intro hQpos hlt
    have hQ2_pos : 0 < Q ^ 2 := by
      have h1 : 0 < |Q| ^ 2 := sq_pos_of_pos hQpos
      simpa [sq_abs] using h1
    have hQ2_lt : Q ^ 2 < M ^ 2 := by
      have h1 : |Q| ^ 2 < M ^ 2 := sq_lt_sq' (by linarith [abs_nonneg Q]) hlt
      simpa [sq_abs] using h1
    have hdisc : 0 < M ^ 2 - Q ^ 2 := by linarith
    set Δ := Real.sqrt (M ^ 2 - Q ^ 2)
    have hΔ_pos : 0 < Δ := Real.sqrt_pos.mpr hdisc
    have hΔ2 : Δ ^ 2 = M ^ 2 - Q ^ 2 := Real.sq_sqrt hdisc.le
    have hΔ_lt_M : Δ < M := by nlinarith [hΔ2, hQ2_pos]
    set rMinus := M - Δ
    set rPlus := M + Δ
    have hrM_pos : 0 < rMinus := by linarith
    have hrP_pos : 0 < rPlus := by linarith
    have hfact : ∀ r : ℝ, 0 < r → rnFactor (2 * M) Q r = (r - rMinus) * (r - rPlus) / r ^ 2 := by
      intro r hr
      unfold rnFactor
      field_simp [hr.ne']
      dsimp only [rMinus, rPlus]
      have : (r - (M - Δ)) * (r - (M + Δ)) = r ^ 2 - 2 * M * r + (M ^ 2 - Δ ^ 2) := by ring
      rw [this, hΔ2]
      ring
    refine ⟨hrM_pos, by linarith, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
    · rw [hfact rMinus hrM_pos, sub_self, zero_mul, zero_div]
    · rw [hfact rPlus hrP_pos, sub_self, mul_zero, zero_div]
    · intro r hr
      rw [hfact r hr, div_eq_zero_iff]
      simp only [pow_eq_zero_iff (by norm_num : 2 ≠ 0), hr.ne', or_false, mul_eq_zero, sub_eq_zero]
    · intro r hr
      rw [hfact r hr, div_neg_iff]
      have hr2 : 0 < r ^ 2 := sq_pos_of_pos hr
      constructor
      · rintro (⟨_, hneg⟩ | ⟨hneg, _⟩)
        · linarith
        · rcases mul_neg_iff.mp hneg with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact ⟨by linarith, by linarith⟩
          · linarith
      · rintro ⟨h1, h2⟩
        right
        exact ⟨mul_neg_of_pos_of_neg (by linarith) (by linarith), hr2⟩
  · intro heq
    have hQ2 : Q ^ 2 = M ^ 2 := by
      have : |Q| ^ 2 = M ^ 2 := by rw [heq]
      simpa [sq_abs] using this
    refine ⟨?_, ?_, ?_⟩
    · intro r hr
      unfold rnFactor
      rw [hQ2]
      field_simp [hr.ne']
      ring
    · intro r hr
      have hsq : rnFactor (2 * M) Q r = (1 - M / r) ^ 2 := by
        unfold rnFactor; rw [hQ2]; field_simp [hr.ne']; ring
      rw [hsq, sq_eq_zero_iff, sub_eq_zero, eq_comm, div_eq_one_iff_eq hr.ne', eq_comm]
    · have hd := hasDerivAt_rnFactor (2 * M) Q M hM.ne'
      rw [hd.deriv]
      unfold rnFp
      rw [hQ2]
      field_simp [hM.ne']
      ring
  · intro hgt r hr
    have hQ2_gt : M ^ 2 < Q ^ 2 := by
      have h1 : M ^ 2 < |Q| ^ 2 := sq_lt_sq' (by linarith) hgt
      simpa [sq_abs] using h1
    unfold rnFactor
    have hnum : 0 < (r - M) ^ 2 + (Q ^ 2 - M ^ 2) := by nlinarith [sq_nonneg (r - M)]
    have heq : 1 - 2 * M / r + Q ^ 2 / r ^ 2 = ((r - M) ^ 2 + (Q ^ 2 - M ^ 2)) / r ^ 2 := by
      field_simp [hr.ne']; ring
    rw [heq]
    exact div_pos hnum (sq_pos_of_pos hr)

end Einstein1916.ReissnerNordstrom
