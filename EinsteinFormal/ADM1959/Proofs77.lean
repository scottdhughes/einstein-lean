import EinsteinFormal.ADM1959.Statements77
import EinsteinFormal.FLRW1935.Proofs74
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Proofs for Arnowitt, Deser, & Misner (1959–1962): 3+1 lapse–shift decomposition, leg 77

Proves all three statements of `EinsteinFormal.ADM1959.Statements77`:
* `eqADMLapseShiftDecomposition`
* `eqADMExtrinsicCurvatureAndConstraints`
* `eqADMSchwarzschildAndFLRWFoliations`
-/

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace Einstein1959.ADM

open Matrix Finset Set Filter Topology
open EinsteinFormal.Core
open Einstein1916.Schwarzschild (gSchw)
open Einstein1935.FLRW (gRW rwChart)

/-! ## 1. Common Fin 3 / Fin 4 and derivative helpers -/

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

private lemma diffAt_deriv_of_contDiff2 {f : ℝ → ℝ} {t : ℝ} (hf2 : ContDiffAt ℝ 2 f t) :
    DifferentiableAt ℝ (deriv f) t := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ f) t :=
    (hf2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hclm : DifferentiableAt ℝ (fun s => fderiv ℝ f s 1) t :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp t hfd
  refine hclm.congr_of_eventuallyEq ?_
  filter_upwards [hf2.eventually (by simp)] with s hs
  exact (hs.differentiableAt (by norm_num)).hasFDerivAt.hasDerivAt.deriv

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

private lemma pderiv_congr_nhds {f g : Point 4 → ℝ} {c : Fin 4} {x : Point 4}
    (h : f =ᶠ[𝓝 x] g) : pderiv f c x = pderiv g c x := by
  unfold pderiv; rw [h.fderiv_eq]

private lemma pderiv_zero_of_const (val : ℝ) (c : Fin 4) (x : Point 4) :
    pderiv (fun _ : Point 4 => val) c x = 0 := pderiv_const val c x

/-! ## 2. ADM 4×4 lapse-shift reconstruction, block congruence determinant, inverse, and normal -/

private lemma admCongruence_det (β : ShiftVec) : (admCongruence β).det = 1 := by
  have hsub : (admCongruence β).submatrix (Fin.succAbove (3 : Fin 4)) (Fin.succAbove (3 : Fin 4)) =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    ext i j
    induction i using fin3_cases <;> induction j using fin3_cases <;>
      simp [admCongruence, Matrix.of_apply, Fin.succAbove]
  have hrow : ∀ j : Fin 4, admCongruence β 3 j = if j = 3 then 1 else 0 := fun j => by
    fin_cases j <;> simp [admCongruence, Matrix.of_apply]
  rw [Matrix.det_succ_row (admCongruence β) (3 : Fin 4), Fin.sum_univ_four, hsub, Matrix.det_one]
  simp [hrow]
  ring

private lemma admBlockDiag_det (N : ℝ) (γ : SpatialMetric) :
    (admBlockDiag N γ).det = -(N ^ 2 * γ.det) := by
  have hsub : (admBlockDiag N γ).submatrix (Fin.succAbove (3 : Fin 4)) (Fin.succAbove (3 : Fin 4)) =
      -γ := by
    ext i j
    induction i using fin3_cases <;> induction j using fin3_cases <;>
      simp [admBlockDiag, Matrix.of_apply, Fin.succAbove]
  rw [Matrix.det_succ_row (admBlockDiag N γ) (3 : Fin 4), Fin.sum_univ_four, hsub, Matrix.det_neg, Fintype.card_fin]
  simp [admBlockDiag, Matrix.of_apply]
  ring

private lemma adm_part1 (N : ℝ) (β : ShiftVec) (γ : SpatialMetric) (hγsym : γᵀ = γ) :
    (gADM N β γ)ᵀ = gADM N β γ ∧
    (admCongruence β)ᵀ * admBlockDiag N γ * admCongruence β = gADM N β γ ∧
    (gADM N β γ).det = -(N ^ 2 * γ.det) := by
  have hsym_entry : ∀ i j : Fin 3, γ i j = γ j i := fun i j => by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hγsym j) i
  have hsym : (gADM N β γ)ᵀ = gADM N β γ := by
    ext μ ν
    induction μ using fin4_cases <;> induction ν using fin4_cases <;>
      simp [gADM, Matrix.transpose_apply] <;>
      try exact (hsym_entry _ _).symm
  have hcong : (admCongruence β)ᵀ * admBlockDiag N γ * admCongruence β = gADM N β γ := by
    have hs01 := hsym_entry 1 0
    have hs02 := hsym_entry 2 0
    have hs12 := hsym_entry 2 1
    ext μ ν
    induction μ using fin4_cases <;> induction ν using fin4_cases <;>
      (simp [admCongruence, admBlockDiag, gADM, lowerShift, shiftNormSq, Matrix.of_apply,
         Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four, Fin.sum_univ_three,
         hs01, hs02, hs12];
       try ring1)
  have hdet : (gADM N β γ).det = -(N ^ 2 * γ.det) := by
    rw [← hcong, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      admCongruence_det β, admBlockDiag_det N γ]
    ring
  exact ⟨hsym, hcong, hdet⟩

theorem eqADMLapseShiftDecomposition : EqADMLapseShiftDecomposition := by
  refine ⟨?_, ?_, ?_⟩
  · intro N β γ hγsym
    exact adm_part1 N β γ hγsym
  · intro N β γ γInv hN hγsym hγInvsym hmul
    have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    have hmk0 : ∀ h : (0 : ℕ) < 3, (⟨0, h⟩ : Fin 3) = 0 := fun _ => rfl
    have hmk1 : ∀ h : (1 : ℕ) < 3, (⟨1, h⟩ : Fin 3) = 1 := fun _ => rfl
    have hmk2 : ∀ h : (2 : ℕ) < 3, (⟨2, h⟩ : Fin 3) = 2 := fun _ => rfl
    have hLInv : admCongruence β * admCongruence (fun i => -β i) = 1 := by
      ext μ ν
      induction μ using fin4_cases <;> induction ν using fin4_cases <;>
        simp [admCongruence, Matrix.of_apply, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]
    let sub3 : Fin 4 → Fin 3 := ![0, 1, 2, 0]
    let BInv : Matrix (Fin 4) (Fin 4) ℝ := fun μ ν =>
      if μ = 3 then (if ν = 3 then 1 / N ^ 2 else 0)
      else if ν = 3 then 0 else -(γInv (sub3 μ) (sub3 ν))
    have hmul_entry : ∀ i j : Fin 3, (∑ k : Fin 3, γ i k * γInv k j) = if i = j then 1 else 0 :=
      fun i j => by
        have h := congrFun (congrFun hmul i) j
        simpa [Matrix.mul_apply, Matrix.one_apply] using h
    have h00 : γ 0 0 * γInv 0 0 + γ 0 1 * γInv 1 0 + γ 0 2 * γInv 2 0 = 1 := by
      simpa [Fin.sum_univ_three] using hmul_entry 0 0
    have h01 : γ 0 0 * γInv 0 1 + γ 0 1 * γInv 1 1 + γ 0 2 * γInv 2 1 = 0 := by
      simpa [Fin.sum_univ_three] using hmul_entry 0 1
    have h02 : γ 0 0 * γInv 0 2 + γ 0 1 * γInv 1 2 + γ 0 2 * γInv 2 2 = 0 := by
      simpa [Fin.sum_univ_three] using hmul_entry 0 2
    have h10 : γ 1 0 * γInv 0 0 + γ 1 1 * γInv 1 0 + γ 1 2 * γInv 2 0 = 0 := by
      simpa [Fin.sum_univ_three] using hmul_entry 1 0
    have h11 : γ 1 0 * γInv 0 1 + γ 1 1 * γInv 1 1 + γ 1 2 * γInv 2 1 = 1 := by
      simpa [Fin.sum_univ_three] using hmul_entry 1 1
    have h12 : γ 1 0 * γInv 0 2 + γ 1 1 * γInv 1 2 + γ 1 2 * γInv 2 2 = 0 := by
      simpa [Fin.sum_univ_three] using hmul_entry 1 2
    have h20 : γ 2 0 * γInv 0 0 + γ 2 1 * γInv 1 0 + γ 2 2 * γInv 2 0 = 0 := by
      simpa [Fin.sum_univ_three] using hmul_entry 2 0
    have h21 : γ 2 0 * γInv 0 1 + γ 2 1 * γInv 1 1 + γ 2 2 * γInv 2 1 = 0 := by
      simpa [Fin.sum_univ_three] using hmul_entry 2 1
    have h22 : γ 2 0 * γInv 0 2 + γ 2 1 * γInv 1 2 + γ 2 2 * γInv 2 2 = 1 := by
      simpa [Fin.sum_univ_three] using hmul_entry 2 2
    have hBInv : admBlockDiag N γ * BInv = 1 := by
      ext μ ν
      induction μ using fin4_cases <;> induction ν using fin4_cases <;>
        (simp only [Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four];
         simp only [admBlockDiag, BInv, sub3, Matrix.of_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
           Matrix.head_cons, Matrix.tail_cons,
           Fin.isValue, Fin.reduceEq,
           Fin.val_zero, Fin.val_one, Fin.val_two, hv3, hmk0, hmk1, hmk2,
           ite_true, ite_false,
           if_pos (by decide : (0 : ℕ) < 3), if_pos (by decide : (1 : ℕ) < 3),
           if_pos (by decide : (2 : ℕ) < 3), if_neg (by decide : ¬ (3 : ℕ) < 3),
           dif_pos (by decide : (0 : ℕ) < 3), dif_pos (by decide : (1 : ℕ) < 3),
           dif_pos (by decide : (2 : ℕ) < 3), dif_neg (by decide : ¬ (3 : ℕ) < 3),
           neg_mul, mul_neg, neg_neg, zero_mul, mul_zero, add_zero, zero_add];
         first
         | done
         | exact h00 | exact h01 | exact h02
         | exact h10 | exact h11 | exact h12
         | exact h20 | exact h21 | exact h22
         | ring1
         | (field_simp [hN]; try ring1))
    have hGInv : admCongruence (fun i => -β i) * BInv * (admCongruence (fun i => -β i))ᵀ = gADMInv N β γInv := by
      ext μ ν
      induction μ using fin4_cases <;> induction ν using fin4_cases <;>
        (simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four];
         simp [admCongruence, BInv, sub3, gADMInv, Matrix.of_apply,
           Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, hv3, hmk0, hmk1, hmk2];
         (try field_simp [hN]); try ring1)
    have hcong := (adm_part1 N β γ hγsym).2.1
    calc gADM N β γ * gADMInv N β γInv
      _ = ((admCongruence β)ᵀ * admBlockDiag N γ * admCongruence β) *
            (admCongruence (fun i => -β i) * BInv * (admCongruence (fun i => -β i))ᵀ) := by
          rw [hcong, hGInv]
      _ = (admCongruence β)ᵀ * (admBlockDiag N γ * (admCongruence β * admCongruence (fun i => -β i)) * BInv) *
            (admCongruence (fun i => -β i))ᵀ := by noncomm_ring
      _ = (admCongruence β)ᵀ * (admBlockDiag N γ * BInv) * (admCongruence (fun i => -β i))ᵀ := by
          rw [hLInv, mul_one]
      _ = (admCongruence β)ᵀ * (admCongruence (fun i => -β i))ᵀ := by rw [hBInv, mul_one]
      _ = 1 := by
          rw [← Matrix.transpose_mul]
          have h2 : admCongruence (fun i => -β i) * admCongruence β = 1 := by
            ext μ ν
            induction μ using fin4_cases <;> induction ν using fin4_cases <;>
              simp [admCongruence, Matrix.of_apply, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]
          rw [h2, Matrix.transpose_one]
  · intro N β γ hN hγsym
    have hv3 : ((3 : Fin 4) : ℕ) = 3 := rfl
    have hmk0 : ∀ h : (0 : ℕ) < 3, (⟨0, h⟩ : Fin 3) = 0 := fun _ => rfl
    have hmk1 : ∀ h : (1 : ℕ) < 3, (⟨1, h⟩ : Fin 3) = 1 := fun _ => rfl
    have hmk2 : ∀ h : (2 : ℕ) < 3, (⟨2, h⟩ : Fin 3) = 2 := fun _ => rfl
    have hγ_entry : ∀ i j : Fin 3, γ i j = γ j i := fun i j => by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hγsym j) i
    refine ⟨?_, ?_⟩
    · simp [Fin.sum_univ_four, gADM, admNormal, lowerShift, shiftNormSq, Fin.sum_univ_three,
        Fin.val_zero, Fin.val_one, Fin.val_two, hv3, hmk0, hmk1, hmk2]
      have hs01 := hγ_entry 1 0; have hs02 := hγ_entry 2 0; have hs12 := hγ_entry 2 1
      field_simp [hN]; rw [hs01, hs02, hs12]; ring
    · intro i
      induction i using fin3_cases <;>
        (simp [Fin.sum_univ_four, Fin.castSucc, Fin.val_castSucc, gADM, admNormal, lowerShift, Fin.sum_univ_three,
           Fin.val_zero, Fin.val_one, Fin.val_two, hv3, hmk0, hmk1, hmk2];
         field_simp [hN];
         simp only [hγ_entry 1 0, hγ_entry 2 0, hγ_entry 2 1];
         ring)

/-! ## 3. Canonical momentum Legendre duality and the Bianchi I normal projection `−2 G_{μν} n^μ n^ν` -/

private lemma symm_mul_left_right (γ γInv : SpatialMetric)
    (hmul : γ * γInv = 1) (hγ : γᵀ = γ) (hγInv : γInvᵀ = γInv) :
    γInv * γ = 1 := by
  have ht := congrArg Matrix.transpose hmul
  simpa [Matrix.transpose_mul, hγ, hγInv, Matrix.transpose_one] using ht

private noncomputable def chrH (N a₁ a₂ a₃ : ℝ → ℝ) (μ ν σ : Fin 4) (z : Point 4) : ℝ :=
  if (σ = 0 ∧ ((μ = 0 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 0))) then deriv a₁ (z 3) / a₁ (z 3)
  else if (σ = 1 ∧ ((μ = 1 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 1))) then deriv a₂ (z 3) / a₂ (z 3)
  else if (σ = 2 ∧ ((μ = 2 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 2))) then deriv a₃ (z 3) / a₃ (z 3)
  else if σ = 3 ∧ μ = 0 ∧ ν = 0 then a₁ (z 3) * deriv a₁ (z 3) / N (z 3) ^ 2
  else if σ = 3 ∧ μ = 1 ∧ ν = 1 then a₂ (z 3) * deriv a₂ (z 3) / N (z 3) ^ 2
  else if σ = 3 ∧ μ = 2 ∧ ν = 2 then a₃ (z 3) * deriv a₃ (z 3) / N (z 3) ^ 2
  else if σ = 3 ∧ μ = 3 ∧ ν = 3 then deriv N (z 3) / N (z 3)
  else 0

private noncomputable def dLogH (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  (deriv (deriv f) t * f t - deriv f t ^ 2) / f t ^ 2

private noncomputable def dQuadH (N f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ((deriv f t ^ 2 + f t * deriv (deriv f) t) * N t - 2 * f t * deriv f t * deriv N t) / N t ^ 3

private noncomputable def pchrH (N a₁ a₂ a₃ : ℝ → ℝ) (t : ℝ) (μ ν σ c : Fin 4) : ℝ :=
  if c = 3 then
    if (σ = 0 ∧ ((μ = 0 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 0))) then dLogH a₁ t
    else if (σ = 1 ∧ ((μ = 1 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 1))) then dLogH a₂ t
    else if (σ = 2 ∧ ((μ = 2 ∧ ν = 3) ∨ (μ = 3 ∧ ν = 2))) then dLogH a₃ t
    else if σ = 3 ∧ μ = 0 ∧ ν = 0 then dQuadH N a₁ t
    else if σ = 3 ∧ μ = 1 ∧ ν = 1 then dQuadH N a₂ t
    else if σ = 3 ∧ μ = 2 ∧ ν = 2 then dQuadH N a₃ t
    else if σ = 3 ∧ μ = 3 ∧ ν = 3 then dLogH N t
    else 0
  else 0

theorem eqADMExtrinsicCurvatureAndConstraints : EqADMExtrinsicCurvatureAndConstraints := by
  refine ⟨?_, ?_⟩
  · intro sqrtDet γ γInv K hdet hγ hγInv hK hmul
    have hmul' : γInv * γ = 1 := symm_mul_left_right γ γInv hmul hγ hγInv
    have htr3 : ∑ i : Fin 3, ∑ j : Fin 3, γ i j * γInv i j = 3 := by
      have hdiag : ∀ i : Fin 3, (γ * γInv) i i = 1 := fun i => by rw [hmul]; simp
      have h1 : (∑ i : Fin 3, ∑ j : Fin 3, γ i j * γInv j i) = 3 := by
        simp_rw [← Matrix.mul_apply, hdiag]; norm_num
      have hγInv_e : ∀ i j : Fin 3, γInv i j = γInv j i := fun i j => by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hγInv j) i
      simpa [hγInv_e] using h1
    have hKtrace : admMomentumTrace γ (admMomentum sqrtDet γInv K) = -(2 * sqrtDet * meanCurv γInv K) := by
      unfold admMomentumTrace admMomentum raiseCurv meanCurv
      have hsimp : ∑ i : Fin 3, ∑ j : Fin 3, γ i j * (γInv * K * γInv) i j =
          ∑ i : Fin 3, ∑ j : Fin 3, γInv i j * K i j := by
        have htr : ∑ i : Fin 3, (γ * (γInv * K * γInv)) i i = ∑ i : Fin 3, (K * γInv) i i := by
          have hmat : γ * (γInv * K * γInv) = K * γInv := by
            calc γ * (γInv * K * γInv)
              _ = (γ * γInv) * (K * γInv) := by noncomm_ring
              _ = 1 * (K * γInv) := by rw [hmul]
              _ = K * γInv := one_mul _
          rw [hmat]
        have hγ_e : ∀ i j : Fin 3, γ i j = γ j i := fun i j => by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hγ j) i
        have hγInv_e : ∀ i j : Fin 3, γInv i j = γInv j i := fun i j => by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hγInv j) i
        calc ∑ i : Fin 3, ∑ j : Fin 3, γ i j * (γInv * K * γInv) i j
          _ = ∑ i : Fin 3, ∑ j : Fin 3, γ i j * (γInv * K * γInv) j i := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            have hT : (γInv * K * γInv)ᵀ = γInv * K * γInv := by
              simp [Matrix.transpose_mul, hγInv, hK, Matrix.mul_assoc]
            have he := congrFun (congrFun hT i) j
            have he' : (γInv * K * γInv) j i = (γInv * K * γInv) i j := by
              simpa [Matrix.transpose_apply] using he
            rw [he']
          _ = ∑ i : Fin 3, (γ * (γInv * K * γInv)) i i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            simp [Matrix.mul_apply]
          _ = ∑ i : Fin 3, (K * γInv) i i := htr
          _ = ∑ i : Fin 3, ∑ j : Fin 3, K i j * γInv j i := by
            simp [Matrix.mul_apply]
          _ = ∑ i : Fin 3, ∑ j : Fin 3, γInv i j * K i j := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hγInv_e j i, mul_comm]
      have h1 :
          (∑ i : Fin 3, ∑ j : Fin 3, γ i j * (sqrtDet * ((γInv * K * γInv) i j -
              (∑ a : Fin 3, ∑ b : Fin 3, γInv a b * K a b) * γInv i j))) =
          sqrtDet * ((∑ i : Fin 3, ∑ j : Fin 3, γ i j * (γInv * K * γInv) i j) -
            (∑ a : Fin 3, ∑ b : Fin 3, γInv a b * K a b) *
              (∑ i : Fin 3, ∑ j : Fin 3, γ i j * γInv i j)) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib]
        have ha : (∑ i : Fin 3, ∑ j : Fin 3, γ i j * (sqrtDet * (γInv * K * γInv) i j)) =
            sqrtDet * ∑ i : Fin 3, ∑ j : Fin 3, γ i j * (γInv * K * γInv) i j := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        have hb : (∑ i : Fin 3, ∑ j : Fin 3,
              γ i j * (sqrtDet * ((∑ a : Fin 3, ∑ b : Fin 3, γInv a b * K a b) * γInv i j))) =
            sqrtDet * ((∑ a : Fin 3, ∑ b : Fin 3, γInv a b * K a b) *
              ∑ i : Fin 3, ∑ j : Fin 3, γ i j * γInv i j) := by
          rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
        rw [ha, hb]
      rw [h1, hsimp, htr3]
      ring
    have hrec : recoverExtrinsicCurv sqrtDet γ (admMomentum sqrtDet γInv K) = K := by
      have hmat1 : γ * (sqrtDet • (γInv * K * γInv - meanCurv γInv K • γInv)) * γ =
          sqrtDet • (K - meanCurv γInv K • γ) := by
        calc γ * (sqrtDet • (γInv * K * γInv - meanCurv γInv K • γInv)) * γ
          _ = sqrtDet • (γ * (γInv * K * γInv - meanCurv γInv K • γInv) * γ) := by
            simp [Matrix.mul_smul, Matrix.smul_mul]
          _ = sqrtDet • ((γ * γInv) * K * (γInv * γ) - meanCurv γInv K • ((γ * γInv) * γ)) := by
            simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
          _ = sqrtDet • (K - meanCurv γInv K • γ) := by
            rw [hmul, hmul', one_mul, mul_one, one_mul]
      have hπeq : admMomentum sqrtDet γInv K = sqrtDet • (γInv * K * γInv - meanCurv γInv K • γInv) := by
        ext i j; simp [admMomentum, raiseCurv, smul_eq_mul]
      ext i j
      unfold recoverExtrinsicCurv
      rw [hπeq, hmat1, ← hπeq, hKtrace]
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      field_simp [hdet]; ring
    refine ⟨hKtrace, hrec, ?_⟩
    have hT_K : (raiseCurv γInv K)ᵀ = raiseCurv γInv K := by
      unfold raiseCurv; simp [Matrix.transpose_mul, hγInv, hK, Matrix.mul_assoc]
    have hπ_sym : (admMomentum sqrtDet γInv K)ᵀ = admMomentum sqrtDet γInv K := by
      ext i j
      simp only [Matrix.transpose_apply, admMomentum, hγInv]
      have hre : raiseCurv γInv K j i = raiseCurv γInv K i j := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hT_K i) j
      have hge : γInv j i = γInv i j := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hγInv i) j
      rw [hre, hge]
    have hquad :
        ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
          γ i k * γ j l * admMomentum sqrtDet γInv K i j * admMomentum sqrtDet γInv K k l =
        sqrtDet ^ 2 * ((∑ i : Fin 3, ∑ j : Fin 3, K i j * raiseCurv γInv K i j) +
          meanCurv γInv K ^ 2) := by
      have hπrec : (γ * admMomentum sqrtDet γInv K * γ) =
          sqrtDet • (K - meanCurv γInv K • γ) := by
        have hπeq : admMomentum sqrtDet γInv K = sqrtDet • (γInv * K * γInv - meanCurv γInv K • γInv) := by
          ext i j; simp [admMomentum, raiseCurv, smul_eq_mul]
        rw [hπeq]
        calc γ * (sqrtDet • (γInv * K * γInv - meanCurv γInv K • γInv)) * γ
          _ = sqrtDet • ((γ * γInv) * K * (γInv * γ) - meanCurv γInv K • ((γ * γInv) * γ)) := by
            simp [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
          _ = sqrtDet • (K - meanCurv γInv K • γ) := by rw [hmul, hmul', one_mul, mul_one, one_mul]
      have hlhs :
          (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
            γ i k * γ j l * admMomentum sqrtDet γInv K i j * admMomentum sqrtDet γInv K k l) =
          ∑ k : Fin 3, ∑ l : Fin 3,
            (γ * admMomentum sqrtDet γInv K * γ) k l * admMomentum sqrtDet γInv K k l := by
        have hγ_e : ∀ a b : Fin 3, γ a b = γ b a := fun a b => by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hγ b) a
        calc ∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3,
              γ i k * γ j l * admMomentum sqrtDet γInv K i j * admMomentum sqrtDet γInv K k l
          _ = ∑ k : Fin 3, ∑ l : Fin 3,
                (∑ i : Fin 3, ∑ j : Fin 3, γ k i * admMomentum sqrtDet γInv K i j * γ j l) *
                  admMomentum sqrtDet γInv K k l := by
            have hs1 : ∀ f : Fin 3 → Fin 3 → Fin 3 → Fin 3 → ℝ,
                (∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, f i j k l) =
                ∑ k : Fin 3, ∑ l : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3, f i j k l := by
              intro f
              calc ∑ i, ∑ j, ∑ k, ∑ l, f i j k l
                _ = ∑ i, ∑ k, ∑ l, ∑ j, f i j k l := Finset.sum_congr rfl fun i _ => by
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
                _ = ∑ k, ∑ l, ∑ i, ∑ j, f i j k l := by
                  rw [Finset.sum_comm]
                  exact Finset.sum_congr rfl fun k _ => Finset.sum_comm
            rw [hs1]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
            simp_rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            rw [hγ_e k i]; ring
          _ = ∑ k : Fin 3, ∑ l : Fin 3,
                (γ * admMomentum sqrtDet γInv K * γ) k l * admMomentum sqrtDet γInv K k l := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
            congr 1
            simp only [Matrix.mul_apply, Finset.sum_mul]
            rw [Finset.sum_comm]
      rw [hlhs, hπrec]
      have hterm2 : (∑ k : Fin 3, ∑ l : Fin 3, K k l * γInv k l) = meanCurv γInv K := by
        unfold meanCurv
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        rw [mul_comm]
      have hterm3 : (∑ k : Fin 3, ∑ l : Fin 3, γ k l * raiseCurv γInv K k l) = meanCurv γInv K := by
        have hmat : γ * (γInv * K * γInv) = K * γInv := by
          calc γ * (γInv * K * γInv)
            _ = (γ * γInv) * (K * γInv) := by noncomm_ring
            _ = K * γInv := by rw [hmul, one_mul]
        have hγInv_e : ∀ i j : Fin 3, γInv i j = γInv j i := fun i j => by
          simpa [Matrix.transpose_apply] using congrFun (congrFun hγInv j) i
        calc ∑ k : Fin 3, ∑ l : Fin 3, γ k l * raiseCurv γInv K k l
          _ = ∑ k : Fin 3, ∑ l : Fin 3, γ k l * (γInv * K * γInv) l k := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
            have he := congrFun (congrFun hT_K l) k
            simpa [Matrix.transpose_apply, raiseCurv] using congrArg (γ k l * ·) he
          _ = ∑ k : Fin 3, (K * γInv) k k := by
            rw [← hmat]; simp [Matrix.mul_apply]
          _ = meanCurv γInv K := by
            unfold meanCurv; simp only [Matrix.mul_apply]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
            rw [hγInv_e l k, mul_comm]
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, admMomentum]
      have hsum_expand :
          (∑ k : Fin 3, ∑ l : Fin 3,
            sqrtDet * (K k l - meanCurv γInv K * γ k l) *
              (sqrtDet * (raiseCurv γInv K k l - meanCurv γInv K * γInv k l))) =
          sqrtDet ^ 2 *
            ((∑ k : Fin 3, ∑ l : Fin 3, K k l * raiseCurv γInv K k l) -
             meanCurv γInv K * (∑ k : Fin 3, ∑ l : Fin 3, K k l * γInv k l) -
             meanCurv γInv K * (∑ k : Fin 3, ∑ l : Fin 3, γ k l * raiseCurv γInv K k l) +
             meanCurv γInv K ^ 2 * (∑ k : Fin 3, ∑ l : Fin 3, γ k l * γInv k l)) := by
        calc ∑ k : Fin 3, ∑ l : Fin 3,
              sqrtDet * (K k l - meanCurv γInv K * γ k l) *
                (sqrtDet * (raiseCurv γInv K k l - meanCurv γInv K * γInv k l))
          _ = (∑ k, ∑ l, sqrtDet ^ 2 * (K k l * raiseCurv γInv K k l)) -
              (∑ k, ∑ l, (sqrtDet ^ 2 * meanCurv γInv K) * (K k l * γInv k l)) -
              (∑ k, ∑ l, (sqrtDet ^ 2 * meanCurv γInv K) * (γ k l * raiseCurv γInv K k l)) +
              (∑ k, ∑ l, (sqrtDet ^ 2 * meanCurv γInv K ^ 2) * (γ k l * γInv k l)) := by
            simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
            ring
          _ = sqrtDet ^ 2 *
                ((∑ k, ∑ l, K k l * raiseCurv γInv K k l) -
                 meanCurv γInv K * (∑ k, ∑ l, K k l * γInv k l) -
                 meanCurv γInv K * (∑ k, ∑ l, γ k l * raiseCurv γInv K k l) +
                 meanCurv γInv K ^ 2 * (∑ k, ∑ l, γ k l * γInv k l)) := by
            simp_rw [← Finset.mul_sum]; try ring1
      rw [hsum_expand, hterm2, hterm3, htr3]
      ring
    unfold admKineticMomentum admKineticCurv
    rw [hquad, hKtrace]
    field_simp [hdet]; ring
  · -- Gauss–Codazzi Hamiltonian constraint for spatially homogeneous Bianchi I / Kasner `gHomog31`
    intro N a₁ a₂ a₃ x hN2 ha12 ha22 ha32 hN ha1 ha2 ha3
    let t := x 3
    let g := gHomog31 N a₁ a₂ a₃
    have hN1 : DifferentiableAt ℝ N t := hN2.differentiableAt (by norm_num)
    have ha11 : DifferentiableAt ℝ a₁ t := ha12.differentiableAt (by norm_num)
    have ha21 : DifferentiableAt ℝ a₂ t := ha22.differentiableAt (by norm_num)
    have ha31 : DifferentiableAt ℝ a₃ t := ha32.differentiableAt (by norm_num)
    let gInv : MetricField 4 := fun z =>
      Matrix.diagonal ![-(a₁ (z 3) ^ 2)⁻¹, -(a₂ (z 3) ^ 2)⁻¹, -(a₃ (z 3) ^ 2)⁻¹, (N (z 3) ^ 2)⁻¹]
    have hinv_at : ∀ z : Point 4, N (z 3) ≠ 0 → a₁ (z 3) ≠ 0 → a₂ (z 3) ≠ 0 → a₃ (z 3) ≠ 0 →
        invMetric g z = gInv z := by
      intro z hNz h1z h2z h3z
      unfold invMetric
      apply Matrix.inv_eq_right_inv
      ext i j
      induction i using fin4_cases <;> induction j using fin4_cases <;>
        simp [g, gHomog31, gInv, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.tail_cons, Fin.sum_univ_four] <;>
        field_simp [hNz, h1z, h2z, h3z]
    have hp_diag : ∀ i : Fin 4, ∀ c : Fin 4, ∀ z : Point 4,
        DifferentiableAt ℝ N (z 3) → DifferentiableAt ℝ a₁ (z 3) →
        DifferentiableAt ℝ a₂ (z 3) → DifferentiableAt ℝ a₃ (z 3) →
        pderiv (fun w => g w i i) c z =
          if c = 3 then
            if i = 0 then -(2 * a₁ (z 3) * deriv a₁ (z 3))
            else if i = 1 then -(2 * a₂ (z 3) * deriv a₂ (z 3))
            else if i = 2 then -(2 * a₃ (z 3) * deriv a₃ (z 3))
            else 2 * N (z 3) * deriv N (z 3)
          else 0 := by
      intro i c z hNz h1z h2z h3z
      induction i using fin4_cases
      · have hfn : (fun w => g w 0 0) = fun w => (fun s : ℝ => -(a₁ s ^ 2)) (w 3) := by
          funext w; simp [g, gHomog31]
        have hd : HasDerivAt (fun s : ℝ => -(a₁ s ^ 2)) (-(2 * a₁ (z 3) * deriv a₁ (z 3))) (z 3) := by
          convert (h1z.hasDerivAt.pow 2).neg using 1; ring
        rw [hfn, pderiv_coord4 _ 3 c z hd.differentiableAt, hd.deriv]
        simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false]
      · have hfn : (fun w => g w 1 1) = fun w => (fun s : ℝ => -(a₂ s ^ 2)) (w 3) := by
          funext w; simp [g, gHomog31]
        have hd : HasDerivAt (fun s : ℝ => -(a₂ s ^ 2)) (-(2 * a₂ (z 3) * deriv a₂ (z 3))) (z 3) := by
          convert (h2z.hasDerivAt.pow 2).neg using 1; ring
        rw [hfn, pderiv_coord4 _ 3 c z hd.differentiableAt, hd.deriv]
        simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false]
      · have hfn : (fun w => g w 2 2) = fun w => (fun s : ℝ => -(a₃ s ^ 2)) (w 3) := by
          funext w; simp [g, gHomog31]
        have hd : HasDerivAt (fun s : ℝ => -(a₃ s ^ 2)) (-(2 * a₃ (z 3) * deriv a₃ (z 3))) (z 3) := by
          convert (h3z.hasDerivAt.pow 2).neg using 1; ring
        rw [hfn, pderiv_coord4 _ 3 c z hd.differentiableAt, hd.deriv]
        simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false]
      · have hfn : (fun w => g w 3 3) = fun w => (fun s : ℝ => N s ^ 2) (w 3) := by
          funext w; simp [g, gHomog31]
        have hd : HasDerivAt (fun s : ℝ => N s ^ 2) (2 * N (z 3) * deriv N (z 3)) (z 3) := by
          convert hNz.hasDerivAt.pow 2 using 1; ring
        rw [hfn, pderiv_coord4 _ 3 c z hd.differentiableAt, hd.deriv]
        simp only [Fin.isValue, Fin.reduceEq, ite_true, ite_false]
    have hp_off : ∀ {i j : Fin 4}, i ≠ j → ∀ c : Fin 4, ∀ z : Point 4,
        pderiv (fun w => g w i j) c z = 0 := by
      intro i j hij c z
      have hfn : (fun w => g w i j) = fun _ => (0 : ℝ) := by
        funext w; simp [g, gHomog31, Matrix.diagonal_apply_ne _ hij]
      rw [hfn, pderiv_const]
    have hchr_eq : ∀ z : Point 4,
        DifferentiableAt ℝ N (z 3) → DifferentiableAt ℝ a₁ (z 3) →
        DifferentiableAt ℝ a₂ (z 3) → DifferentiableAt ℝ a₃ (z 3) →
        N (z 3) ≠ 0 → a₁ (z 3) ≠ 0 → a₂ (z 3) ≠ 0 → a₃ (z 3) ≠ 0 →
        ∀ μ ν σ : Fin 4, christoffel2 g μ ν σ z = chrH N a₁ a₂ a₃ μ ν σ z := by
      intro z hNz h1z h2z h3z hNne h1ne h2ne h3ne μ ν σ
      unfold christoffel2 christoffel1
      rw [hinv_at z hNne h1ne h2ne h3ne, Fin.sum_univ_four]
      induction σ using fin4_cases <;> induction μ using fin4_cases <;> induction ν using fin4_cases <;>
        (simp only [gInv, chrH, Matrix.diagonal_apply,
           Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
           Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.reduceEq, ne_eq, not_false_eq_true, reduceCtorEq,
           and_self, and_false, false_and, and_true, true_and, or_self, or_false, false_or, true_or, or_true,
           ite_true, ite_false,
           zero_mul, mul_zero, add_zero, zero_add, sub_zero, zero_sub,
           hp_diag 0 _ z hNz h1z h2z h3z, hp_diag 1 _ z hNz h1z h2z h3z,
           hp_diag 2 _ z hNz h1z h2z h3z, hp_diag 3 _ z hNz h1z h2z h3z,
           hp_off (by decide : (0 : Fin 4) ≠ 1) _ z, hp_off (by decide : (0 : Fin 4) ≠ 2) _ z,
           hp_off (by decide : (0 : Fin 4) ≠ 3) _ z, hp_off (by decide : (1 : Fin 4) ≠ 0) _ z,
           hp_off (by decide : (1 : Fin 4) ≠ 2) _ z, hp_off (by decide : (1 : Fin 4) ≠ 3) _ z,
           hp_off (by decide : (2 : Fin 4) ≠ 0) _ z, hp_off (by decide : (2 : Fin 4) ≠ 1) _ z,
           hp_off (by decide : (2 : Fin 4) ≠ 3) _ z, hp_off (by decide : (3 : Fin 4) ≠ 0) _ z,
           hp_off (by decide : (3 : Fin 4) ≠ 1) _ z, hp_off (by decide : (3 : Fin 4) ≠ 2) _ z];
         try (field_simp [hNne, h1ne, h2ne, h3ne]; try ring1))
    have hev_chr : ∀ μ ν σ : Fin 4, christoffel2 g μ ν σ =ᶠ[𝓝 x] chrH N a₁ a₂ a₃ μ ν σ := by
      intro μ ν σ
      have hc0 := (continuous_apply (3 : Fin 4)).continuousAt (x := x)
      have hN_nh : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 N (z 3) := hc0.eventually (hN2.eventually (by simp))
      have h1_nh : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 a₁ (z 3) := hc0.eventually (ha12.eventually (by simp))
      have h2_nh : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 a₂ (z 3) := hc0.eventually (ha22.eventually (by simp))
      have h3_nh : ∀ᶠ z in 𝓝 x, ContDiffAt ℝ 2 a₃ (z 3) := hc0.eventually (ha32.eventually (by simp))
      have hN_ne : ∀ᶠ z in 𝓝 x, N (z 3) ≠ 0 :=
        (ContinuousAt.comp (g := N) (f := fun p : Point 4 => p 3) hN2.continuousAt hc0).eventually_ne hN
      have h1_ne : ∀ᶠ z in 𝓝 x, a₁ (z 3) ≠ 0 :=
        (ContinuousAt.comp (g := a₁) (f := fun p : Point 4 => p 3) ha12.continuousAt hc0).eventually_ne ha1
      have h2_ne : ∀ᶠ z in 𝓝 x, a₂ (z 3) ≠ 0 :=
        (ContinuousAt.comp (g := a₂) (f := fun p : Point 4 => p 3) ha22.continuousAt hc0).eventually_ne ha2
      have h3_ne : ∀ᶠ z in 𝓝 x, a₃ (z 3) ≠ 0 :=
        (ContinuousAt.comp (g := a₃) (f := fun p : Point 4 => p 3) ha32.continuousAt hc0).eventually_ne ha3
      filter_upwards [hN_nh, h1_nh, h2_nh, h3_nh, hN_ne, h1_ne, h2_ne, h3_ne] with z
        hzN hz1 hz2 hz3 hzN0 hz10 hz20 hz30
      exact hchr_eq z (hzN.differentiableAt (by norm_num)) (hz1.differentiableAt (by norm_num))
        (hz2.differentiableAt (by norm_num)) (hz3.differentiableAt (by norm_num))
        hzN0 hz10 hz20 hz30 μ ν σ
    have hpd_log : ∀ f : ℝ → ℝ, ContDiffAt ℝ 2 f t → f t ≠ 0 → ∀ c : Fin 4,
        pderiv (fun z : Point 4 => deriv f (z 3) / f (z 3)) c x =
          if c = 3 then dLogH f t else 0 := by
      intro f hf2 hft c
      have hf1 := hf2.differentiableAt (by norm_num)
      have hf1' := diffAt_deriv_of_contDiff2 hf2
      have hq : HasDerivAt (fun s : ℝ => deriv f s / f s) (dLogH f t) t := by
        unfold dLogH
        convert hf1'.hasDerivAt.div hf1.hasDerivAt hft using 1; ring
      rw [pderiv_coord4 _ 3 c x hq.differentiableAt, hq.deriv]
    have hpd_quad : ∀ f : ℝ → ℝ, ContDiffAt ℝ 2 f t → f t ≠ 0 → ∀ c : Fin 4,
        pderiv (fun z : Point 4 => f (z 3) * deriv f (z 3) / N (z 3) ^ 2) c x =
          if c = 3 then dQuadH N f t else 0 := by
      intro f hf2 hft c
      have hf1 := hf2.differentiableAt (by norm_num)
      have hf1' := diffAt_deriv_of_contDiff2 hf2
      have hnum : HasDerivAt (fun s : ℝ => f s * deriv f s)
          (deriv f t ^ 2 + f t * deriv (deriv f) t) t := by
        convert hf1.hasDerivAt.mul hf1'.hasDerivAt using 1; ring
      have hden : HasDerivAt (fun s : ℝ => N s ^ 2) (2 * N t * deriv N t) t := by
        convert hN1.hasDerivAt.pow 2 using 1; ring
      have hq : HasDerivAt (fun s : ℝ => f s * deriv f s / N s ^ 2) (dQuadH N f t) t := by
        unfold dQuadH
        convert hnum.div hden (pow_ne_zero 2 hN) using 1
        field_simp [hN]; try ring1
      rw [pderiv_coord4 _ 3 c x hq.differentiableAt, hq.deriv]
    have hp_chrH : ∀ μ ν σ c : Fin 4,
        pderiv (christoffel2 g μ ν σ) c x = pchrH N a₁ a₂ a₃ t μ ν σ c := by
      intro μ ν σ c
      rw [pderiv_congr_nhds (hev_chr μ ν σ)]
      have hfun : ∀ u v s : Fin 4,
          pderiv (chrH N a₁ a₂ a₃ u v s) c x = pderiv (fun z => chrH N a₁ a₂ a₃ u v s z) c x :=
        fun _ _ _ => rfl
      rw [hfun]
      induction σ using fin4_cases <;> induction μ using fin4_cases <;> induction ν using fin4_cases <;>
        (simp only [chrH, pchrH, Fin.isValue, Fin.reduceEq, and_self, and_false, false_and,
           and_true, true_and, or_self, or_false, false_or, true_or, or_true, ite_true, ite_false];
         first
         | (rw [pderiv_const]; exact (ite_self _).symm)
         | exact hpd_log a₁ ha12 ha1 c
         | exact hpd_log a₂ ha22 ha2 c
         | exact hpd_log a₃ ha32 ha3 c
         | exact hpd_quad a₁ ha12 ha1 c
         | exact hpd_quad a₂ ha22 ha2 c
         | exact hpd_quad a₃ ha32 ha3 c
         | exact hpd_log N hN2 hN c)
    have hric_eval : ∀ μ ν : Fin 4,
        ricci g x μ ν =
          ∑ ρ : Fin 4,
            (-pchrH N a₁ a₂ a₃ t μ ν ρ ρ + pchrH N a₁ a₂ a₃ t μ ρ ρ ν +
              ∑ a : Fin 4, chrH N a₁ a₂ a₃ μ ρ a x * chrH N a₁ a₂ a₃ a ν ρ x -
              ∑ a : Fin 4, chrH N a₁ a₂ a₃ μ ν a x * chrH N a₁ a₂ a₃ a ρ ρ x) := by
      intro μ ν
      unfold ricci riemann
      refine Finset.sum_congr rfl fun ρ _ => ?_
      simp only [hp_chrH, hchr_eq x hN1 ha11 ha21 ha31 hN ha1 ha2 ha3]
    have hR00 : ricci g x 0 0 =
        -(dQuadH N a₁ t + chrH N a₁ a₂ a₃ 0 0 3 x *
            (chrH N a₁ a₂ a₃ 0 3 0 x + chrH N a₁ a₂ a₃ 1 3 1 x + chrH N a₁ a₂ a₃ 2 3 2 x + chrH N a₁ a₂ a₃ 3 3 3 x) -
          2 * chrH N a₁ a₂ a₃ 0 3 0 x * chrH N a₁ a₂ a₃ 0 0 3 x) := by
      rw [hric_eval 0 0]
      simp only [Fin.sum_univ_four, chrH, pchrH, Fin.isValue, Fin.reduceEq,
        and_self, and_false, false_and, and_true, true_and, or_self, or_false, false_or, true_or, or_true,
        ite_true, ite_false, neg_zero, add_zero, zero_add, mul_zero, zero_mul, sub_zero, zero_sub]
      ring
    have hR11 : ricci g x 1 1 =
        -(dQuadH N a₂ t + chrH N a₁ a₂ a₃ 1 1 3 x *
            (chrH N a₁ a₂ a₃ 0 3 0 x + chrH N a₁ a₂ a₃ 1 3 1 x + chrH N a₁ a₂ a₃ 2 3 2 x + chrH N a₁ a₂ a₃ 3 3 3 x) -
          2 * chrH N a₁ a₂ a₃ 1 3 1 x * chrH N a₁ a₂ a₃ 1 1 3 x) := by
      rw [hric_eval 1 1]
      simp only [Fin.sum_univ_four, chrH, pchrH, Fin.isValue, Fin.reduceEq,
        and_self, and_false, false_and, and_true, true_and, or_self, or_false, false_or, true_or, or_true,
        ite_true, ite_false, neg_zero, add_zero, zero_add, mul_zero, zero_mul, sub_zero, zero_sub]
      ring
    have hR22 : ricci g x 2 2 =
        -(dQuadH N a₃ t + chrH N a₁ a₂ a₃ 2 2 3 x *
            (chrH N a₁ a₂ a₃ 0 3 0 x + chrH N a₁ a₂ a₃ 1 3 1 x + chrH N a₁ a₂ a₃ 2 3 2 x + chrH N a₁ a₂ a₃ 3 3 3 x) -
          2 * chrH N a₁ a₂ a₃ 2 3 2 x * chrH N a₁ a₂ a₃ 2 2 3 x) := by
      rw [hric_eval 2 2]
      simp only [Fin.sum_univ_four, chrH, pchrH, Fin.isValue, Fin.reduceEq,
        and_self, and_false, false_and, and_true, true_and, or_self, or_false, false_or, true_or, or_true,
        ite_true, ite_false, neg_zero, add_zero, zero_add, mul_zero, zero_mul, sub_zero, zero_sub]
      ring
    have hR33 : ricci g x 3 3 =
        dLogH a₁ t + dLogH a₂ t + dLogH a₃ t + chrH N a₁ a₂ a₃ 0 3 0 x ^ 2 + chrH N a₁ a₂ a₃ 1 3 1 x ^ 2 + chrH N a₁ a₂ a₃ 2 3 2 x ^ 2 -
          chrH N a₁ a₂ a₃ 3 3 3 x * (chrH N a₁ a₂ a₃ 0 3 0 x + chrH N a₁ a₂ a₃ 1 3 1 x + chrH N a₁ a₂ a₃ 2 3 2 x) := by
      rw [hric_eval 3 3]
      simp only [Fin.sum_univ_four, chrH, pchrH, Fin.isValue, Fin.reduceEq,
        and_self, and_false, false_and, and_true, true_and, or_self, or_false, false_or, true_or, or_true,
        ite_true, ite_false, neg_zero, add_zero, zero_add, mul_zero, zero_mul, sub_zero, zero_sub]
      ring
    have hn_sum :
        (∑ μ' : Fin 4, ∑ ν' : Fin 4, einsteinTensor g x μ' ν' * admNormal (N (x 3)) 0 μ' * admNormal (N (x 3)) 0 ν') =
          einsteinTensor g x 3 3 / N (x 3) ^ 2 := by
      simp [admNormal, Fin.sum_univ_four]; ring
    dsimp only
    change -(2 : ℝ) * (∑ μ' : Fin 4, ∑ ν' : Fin 4, einsteinTensor g x μ' ν' * admNormal (N (x 3)) 0 μ' * admNormal (N (x 3)) 0 ν') = _
    rw [hn_sum]
    have hinv_x : invMetric g x = gInv x := hinv_at x hN ha1 ha2 ha3
    have hscal : ricciScalar g x =
        gInv x 0 0 * ricci g x 0 0 + gInv x 1 1 * ricci g x 1 1 +
          gInv x 2 2 * ricci g x 2 2 + gInv x 3 3 * ricci g x 3 3 := by
      unfold ricciScalar
      rw [hinv_x]
      simp only [Fin.sum_univ_four, gInv, Matrix.diagonal_apply,
        Fin.isValue, Fin.reduceEq, ↓reduceIte, zero_mul, add_zero, zero_add]
    unfold einsteinTensor
    rw [hscal, hR00, hR11, hR22, hR33]
    simp only [g, gHomog31, gInv, chrH, dLogH, dQuadH, Matrix.diagonal_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
      Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.reduceEq,
      and_self, and_false, false_and, or_self, or_false, false_or, true_or, or_true, ↓reduceIte]
    dsimp only [t]
    field_simp [hN, ha1, ha2, ha3]; ring

/-! ## 4. Static Schwarzschild, Painlevé–Gullstrand, and FLRW 3+1 ADM foliations -/

theorem eqADMSchwarzschildAndFLRWFoliations : EqADMSchwarzschildAndFLRWFoliations := by
  refine ⟨?_, ?_, ?_⟩
  · intro α x hα hx
    have hf : 0 < 1 - α / x 0 := by
      rw [sub_pos, div_lt_one (by linarith)]
      exact hx
    ext i j
    induction i using fin4_cases <;> induction j using fin4_cases <;>
      simp [gSchw, gADM, lowerShift, shiftNormSq, Real.sq_sqrt hf.le]
  · intro α x hα hx
    have hdiv : 0 ≤ α / x 0 := div_nonneg hα hx.le
    have hsq : Real.sqrt (α / x 0) ^ 2 = α / x 0 := Real.sq_sqrt hdiv
    have hsq' : Real.sqrt (α * (x 0)⁻¹) ^ 2 = α * (x 0)⁻¹ := by
      simpa [div_eq_mul_inv] using hsq
    have hmul_rt : Real.sqrt (α / x 0) * Real.sqrt (α / x 0) = α / x 0 := Real.mul_self_sqrt hdiv
    have hg : gPG α x = gADM 1 (βPG α x) (γFlatSph x) := by
      ext i j
      induction i using fin4_cases <;> induction j using fin4_cases <;>
        (simp [gPG, gADM, βPG, γFlatSph, lowerShift, shiftNormSq, Matrix.of_apply,
           Fin.sum_univ_three];
         (try rw [hmul_rt]); (try rw [hsq]); (try rw [hsq']); try ring1)
    have hγsym : (γFlatSph x)ᵀ = γFlatSph x := by
      ext i j; induction i using fin3_cases <;> induction j using fin3_cases <;> simp [γFlatSph]
    have hdet : (gPG α x).det = -(x 0 ^ 4 * Real.sin (x 1) ^ 2) := by
      rw [hg, (eqADMLapseShiftDecomposition.1 1 (βPG α x) (γFlatSph x) hγsym).2.2]
      simp [γFlatSph, Matrix.det_diagonal, Fin.prod_univ_three]
      ring
    refine ⟨hg, hdet, ?_⟩
    intro hs
    have hr : x 0 ≠ 0 := hx.ne'
    have hrt : Real.sqrt (α / x 0 ^ 3) = Real.sqrt (α / x 0) / x 0 := by
      have h1 : α / x 0 ^ 3 = (α / x 0) / x 0 ^ 2 := by field_simp [hr]
      rw [h1, Real.sqrt_div hdiv, Real.sqrt_sq hx.le]
    unfold admKineticCurv raiseCurv meanCurv
    simp only [γFlatSphInv, curvPG, Matrix.of_apply, Matrix.mul_apply, Matrix.diagonal_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_three,
      Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add, hrt]
    field_simp [hr, hs]
    rw [hsq]
    ring
  · intro k a x ha2 ha hch
    have ha1 : DifferentiableAt ℝ a (x 3) := ha2.differentiableAt (by norm_num)
    have hr : x 0 ≠ 0 := hch.1
    have hf : 1 - k * x 0 ^ 2 ≠ 0 := hch.2.1
    have hs : Real.sin (x 1) ≠ 0 := hch.2.2
    have hg : gRW k a x = gADM 1 0 (γRW k a x) := by
      ext i j
      induction i using fin4_cases <;> induction j using fin4_cases <;>
        simp [gRW, gADM, γRW, lowerShift, shiftNormSq]
    have hkin : -(admKineticCurv (γRWInv k a x) (curvRW k a x)) =
        6 * (deriv a (x 3) / a (x 3)) ^ 2 := by
      simp only [admKineticCurv, raiseCurv, meanCurv, curvRW, γRWInv, γRW,
        Matrix.mul_apply, Matrix.diagonal_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, Fin.sum_univ_three,
        Fin.isValue, Fin.reduceEq, ite_true, ite_false, zero_mul, mul_zero, add_zero, zero_add]
      field_simp [ha, hr, hf, hs]; ring
    refine ⟨hg, hkin, ?_⟩
    let ρ : ℝ → ℝ := fun t => 3 * ((deriv a t) ^ 2 + k) / a t ^ 2
    let p : ℝ → ℝ := fun t => -(2 * deriv (deriv a) t / a t + ((deriv a t) ^ 2 + k) / a t ^ 2)
    have hrw := (Einstein1935.FLRW.eqRWEinsteinEquations.1 k 1 0 a ρ p x ha2 ha hch).2.2
    have h1 : Einstein1935.FLRW.RWEq1 1 0 k a ρ (x 3) := by
      unfold Einstein1935.FLRW.RWEq1; dsimp [ρ]; ring
    have h2 : Einstein1935.FLRW.RWEq2 1 0 k a p (x 3) := by
      unfold Einstein1935.FLRW.RWEq2; dsimp [p]; ring
    have hfield := (hrw.mpr ⟨h1, h2⟩) 3 3
    have hein_eq : einsteinWithLambda 0 (gRW k a) x 3 3 = einsteinTensor (gRW k a) x 3 3 := by
      unfold einsteinWithLambda einsteinTensor; ring
    rw [hein_eq] at hfield
    simp only [Einstein1935.FLRW.TfluidRW, Matrix.diagonal_apply, Matrix.cons_val_three,
      Matrix.cons_val_zero, Matrix.head_cons, Matrix.tail_cons, ite_true, ρ] at hfield
    have hpos_rhs : einsteinTensor (gRW k a) x 3 3 =
        -(3 * ((deriv a (x 3)) ^ 2 + k) / a (x 3) ^ 2) := by
      linarith
    rw [hpos_rhs, show 6 * k / a (x 3) ^ 2 - admKineticCurv (γRWInv k a x) (curvRW k a x) =
      6 * k / a (x 3) ^ 2 + -(admKineticCurv (γRWInv k a x) (curvRW k a x)) from by ring, hkin]
    field_simp [ha]; ring

end Einstein1959.ADM
