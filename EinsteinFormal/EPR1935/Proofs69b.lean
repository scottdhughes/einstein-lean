import EinsteinFormal.EPR1935.Statements69b
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Proofs for General Ordered ★-Algebra & Mathlib CHSH Tsirelson Bridge, leg 69b

Proves `eqGeneralStarAlgebraTsirelson` and `eqMatrixCHSHTupleAndSingletRecovery` of
`Einstein1935.EPR.Statements69b` directly from Mathlib's `tsirelson_inequality` and `CHSH_inequality_of_comm`.
-/

set_option autoImplicit false

namespace Einstein1935.EPR

open Matrix Finset
open scoped MatrixOrder

private lemma isCHSHTuple_swap_neg {R : Type*} [Ring R] [StarRing R] {A₀ A₁ B₀ B₁ : R}
    (T : IsCHSHTuple A₀ A₁ B₀ B₁) :
    IsCHSHTuple A₁ A₀ B₀ B₁ ∧ IsCHSHTuple A₁ A₀ (-B₀) (-B₁) := by
  refine ⟨?_, ?_⟩
  · exact
      { A₀_inv := T.A₁_inv
        A₁_inv := T.A₀_inv
        B₀_inv := T.B₀_inv
        B₁_inv := T.B₁_inv
        A₀_sa := T.A₁_sa
        A₁_sa := T.A₀_sa
        B₀_sa := T.B₀_sa
        B₁_sa := T.B₁_sa
        A₀B₀_commutes := T.A₁B₀_commutes
        A₀B₁_commutes := T.A₁B₁_commutes
        A₁B₀_commutes := T.A₀B₀_commutes
        A₁B₁_commutes := T.A₀B₁_commutes }
  · refine
      { A₀_inv := T.A₁_inv
        A₁_inv := T.A₀_inv
        B₀_inv := by simpa using T.B₀_inv
        B₁_inv := by simpa using T.B₁_inv
        A₀_sa := T.A₁_sa
        A₁_sa := T.A₀_sa
        B₀_sa := by rw [star_neg, T.B₀_sa]
        B₁_sa := by rw [star_neg, T.B₁_sa]
        A₀B₀_commutes := by rw [neg_mul, mul_neg, T.A₁B₀_commutes]
        A₀B₁_commutes := by rw [neg_mul, mul_neg, T.A₁B₁_commutes]
        A₁B₀_commutes := by rw [neg_mul, mul_neg, T.A₀B₀_commutes]
        A₁B₁_commutes := by rw [neg_mul, mul_neg, T.A₀B₁_commutes] }

private lemma sqrt_two_cube : Real.sqrt 2 ^ 3 = 2 * Real.sqrt 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc Real.sqrt 2 ^ 3 = Real.sqrt 2 ^ 2 * Real.sqrt 2 := by ring
    _ = 2 * Real.sqrt 2 := by rw [h2]

private lemma abs_state_le_of_operator_bounds {R : Type*} [Ring R] [PartialOrder R] [IsOrderedAddMonoid R]
    [Algebra ℝ R] {S : R} {c : ℝ} (hc_lo : -(c • (1 : R)) ≤ S) (hc_hi : S ≤ c • (1 : R))
    (ω : R →ₗ[ℝ] ℝ) (hω : IsQuantumState ω) : |ω S| ≤ c := by
  have h1 : 0 ≤ c • (1 : R) - S := sub_nonneg.mpr hc_hi
  have h2 : 0 ≤ S + c • (1 : R) := by
    have := sub_nonneg.mpr hc_lo
    simpa [sub_neg_eq_add] using this
  have hω1 : 0 ≤ ω (c • (1 : R) - S) := hω.1 _ h1
  have hω2 : 0 ≤ ω (S + c • (1 : R)) := hω.1 _ h2
  rw [map_sub, map_smul, smul_eq_mul, hω.2, mul_one] at hω1
  rw [map_add, map_smul, smul_eq_mul, hω.2, mul_one] at hω2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem eqGeneralStarAlgebraTsirelson : EqGeneralStarAlgebraTsirelson := by
  refine ⟨?_, ?_⟩
  · -- 1. Noncommutative ordered ★-algebra Tsirelson inequality
    intro R _ _ _ _ _ _ _ A₀ A₁ B₀ B₁ T
    obtain ⟨Tpos, Tneg⟩ := isCHSHTuple_swap_neg T
    have hhi_raw := tsirelson_inequality A₁ A₀ B₀ B₁ Tpos
    have hlo_raw := tsirelson_inequality A₁ A₀ (-B₀) (-B₁) Tneg
    have hpow : Real.sqrt 2 ^ 3 • (1 : R) = (2 * Real.sqrt 2) • (1 : R) := by
      rw [sqrt_two_cube]
    have heq_pos : A₁ * B₀ + A₁ * B₁ + A₀ * B₀ - A₀ * B₁ = chshOperator A₀ A₁ B₀ B₁ := by
      unfold chshOperator; abel
    have heq_neg : A₁ * (-B₀) + A₁ * (-B₁) + A₀ * (-B₀) - A₀ * (-B₁) = -chshOperator A₀ A₁ B₀ B₁ := by
      unfold chshOperator
      simp only [mul_neg]
      abel
    rw [heq_pos, hpow] at hhi_raw
    rw [heq_neg, hpow] at hlo_raw
    have hlo : -((2 * Real.sqrt 2) • (1 : R)) ≤ chshOperator A₀ A₁ B₀ B₁ := neg_le.mp hlo_raw
    refine ⟨⟨hlo, hhi_raw⟩, ?_⟩
    intro ω hω
    exact abs_state_le_of_operator_bounds hlo hhi_raw ω hω
  · -- 2. Commutative classical Bell–CHSH corollary
    intro R _ _ _ _ _ _ A₀ A₁ B₀ B₁ T ω hω
    obtain ⟨Tpos, Tneg⟩ := isCHSHTuple_swap_neg T
    have hhi_raw := CHSH_inequality_of_comm A₁ A₀ B₀ B₁ Tpos
    have hlo_raw := CHSH_inequality_of_comm A₁ A₀ (-B₀) (-B₁) Tneg
    have heq_pos : A₁ * B₀ + A₁ * B₁ + A₀ * B₀ - A₀ * B₁ = chshOperator A₀ A₁ B₀ B₁ := by
      unfold chshOperator; abel
    have heq_neg : A₁ * (-B₀) + A₁ * (-B₁) + A₀ * (-B₀) - A₀ * (-B₁) = -chshOperator A₀ A₁ B₀ B₁ := by
      unfold chshOperator
      simp only [mul_neg]
      abel
    rw [heq_pos] at hhi_raw
    rw [heq_neg] at hlo_raw
    have h2eq : (2 : R) = (2 : ℝ) • (1 : R) := by
      rw [Algebra.smul_def, mul_one, map_ofNat]
    rw [h2eq] at hhi_raw hlo_raw
    have hlo : -((2 : ℝ) • (1 : R)) ≤ chshOperator A₀ A₁ B₀ B₁ := neg_le.mp hlo_raw
    exact abs_state_le_of_operator_bounds hlo hhi_raw ω hω

private lemma pauliDir_sq_one (θ : ℝ) : pauliDir θ * pauliDir θ = 1 := by
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliDir, Matrix.mul_apply, Fin.sum_univ_two] <;>
    nlinarith

private lemma kron2_eq_vec {A B : Matrix (Fin 2) (Fin 2) ℝ} :
    kron2 A B = kron2 A B := rfl

private lemma kron2_mul (A₁ A₂ B₁ B₂ : Matrix (Fin 2) (Fin 2) ℝ) :
    kron2 A₁ B₁ * kron2 A₂ B₂ = kron2 (A₁ * A₂) (B₁ * B₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [kron2, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;> ring

private lemma kron2_transpose (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    (kron2 A B)ᵀ = kron2 Aᵀ Bᵀ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kron2]

private lemma kron2_id_id : kron2 id2 id2 = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [kron2, id2]

private lemma pauliDir_transpose (θ : ℝ) : (pauliDir θ)ᵀ = pauliDir θ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliDir]

private lemma id2_mul_self : id2 * id2 = id2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [id2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma id2_transpose : id2ᵀ = id2 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [id2]

private lemma id2_mul_left (A : Matrix (Fin 2) (Fin 2) ℝ) : id2 * A = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [id2, Matrix.mul_apply, Fin.sum_univ_two]

private lemma mul_id2_right (A : Matrix (Fin 2) (Fin 2) ℝ) : A * id2 = A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [id2, Matrix.mul_apply, Fin.sum_univ_two]

theorem eqMatrixCHSHTupleAndSingletRecovery : EqMatrixCHSHTupleAndSingletRecovery := by
  have hunit_state : ∀ ψ : Fin 4 → ℝ, (∑ i : Fin 4, ψ i ^ 2 = 1) →
      IsQuantumState (vecExpectLinear ψ) := by
    intro ψ hψ
    refine ⟨?_, ?_⟩
    · intro M hM
      have hpsd : M.PosSemidef := hM.posSemidef
      have hnonneg : 0 ≤ star ψ ⬝ᵥ (M *ᵥ ψ) := hpsd.dotProduct_mulVec_nonneg ψ
      have heq : vecExpectLinear ψ M = star ψ ⬝ᵥ (M *ᵥ ψ) := by
        simp only [vecExpectLinear, LinearMap.coe_mk, AddHom.coe_mk, dotProduct, mulVec,
          star_trivial, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rw [heq]
      exact hnonneg
    · simp only [vecExpectLinear, LinearMap.coe_mk, AddHom.coe_mk, Matrix.one_apply,
        mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [← hψ]
      refine Finset.sum_congr rfl fun i _ => by ring
  have hchsh_tuple : ∀ a a' b b' : ℝ,
      IsCHSHTuple (kron2 (pauliDir a) id2) (kron2 (pauliDir a') id2)
        (kron2 id2 (pauliDir b)) (kron2 id2 (pauliDir b')) := by
    intro a a' b b'
    have hsqA : ∀ θ : ℝ, kron2 (pauliDir θ) id2 ^ 2 = (1 : Matrix (Fin 4) (Fin 4) ℝ) := fun θ => by
      rw [sq, kron2_mul, pauliDir_sq_one, id2_mul_self]
      have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) = id2 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [id2]
      rw [h1, kron2_id_id]
    have hsqB : ∀ θ : ℝ, kron2 id2 (pauliDir θ) ^ 2 = (1 : Matrix (Fin 4) (Fin 4) ℝ) := fun θ => by
      rw [sq, kron2_mul, id2_mul_self, pauliDir_sq_one]
      have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) = id2 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [id2]
      rw [h1, kron2_id_id]
    have hsaA : ∀ θ : ℝ, star (kron2 (pauliDir θ) id2) = kron2 (pauliDir θ) id2 := fun θ => by
      show (kron2 (pauliDir θ) id2)ᵀ = kron2 (pauliDir θ) id2
      rw [kron2_transpose, pauliDir_transpose, id2_transpose]
    have hsaB : ∀ θ : ℝ, star (kron2 id2 (pauliDir θ)) = kron2 id2 (pauliDir θ) := fun θ => by
      show (kron2 id2 (pauliDir θ))ᵀ = kron2 id2 (pauliDir θ)
      rw [kron2_transpose, id2_transpose, pauliDir_transpose]
    have hcomm : ∀ α β : ℝ,
        kron2 (pauliDir α) id2 * kron2 id2 (pauliDir β) =
        kron2 id2 (pauliDir β) * kron2 (pauliDir α) id2 := fun α β => by
      rw [kron2_mul, kron2_mul, mul_id2_right, id2_mul_left, id2_mul_left, mul_id2_right]
    exact
      { A₀_inv := hsqA a
        A₁_inv := hsqA a'
        B₀_inv := hsqB b
        B₁_inv := hsqB b'
        A₀_sa := hsaA a
        A₁_sa := hsaA a'
        B₀_sa := hsaB b
        B₁_sa := hsaB b'
        A₀B₀_commutes := hcomm a b
        A₀B₁_commutes := hcomm a b'
        A₁B₀_commutes := hcomm a' b
        A₁B₁_commutes := hcomm a' b' }
  have hmul_eq : ∀ a b : ℝ,
      kron2 (pauliDir a) id2 * kron2 id2 (pauliDir b) = kron2 (pauliDir a) (pauliDir b) := fun a b => by
    rw [kron2_mul, mul_id2_right, id2_mul_left]
  refine ⟨hunit_state, ?_, hchsh_tuple, hmul_eq, ?_, ?_⟩
  · intro M; rfl
  · intro ψ hψ a a' b b'
    have hmain := (eqGeneralStarAlgebraTsirelson.1 (Matrix (Fin 4) (Fin 4) ℝ)
      (kron2 (pauliDir a) id2) (kron2 (pauliDir a') id2)
      (kron2 id2 (pauliDir b)) (kron2 id2 (pauliDir b')) (hchsh_tuple a a' b b')).2
      (vecExpectLinear ψ) (hunit_state ψ hψ)
    have hchsh_eq : vecExpectLinear ψ (chshOperator (kron2 (pauliDir a) id2) (kron2 (pauliDir a') id2)
          (kron2 id2 (pauliDir b)) (kron2 id2 (pauliDir b'))) =
        chshVal (fun α β => vecExpectLinear ψ (kron2 (pauliDir α) (pauliDir β))) a a' b b' := by
      unfold chshOperator chshVal
      rw [hmul_eq a b, hmul_eq a b', hmul_eq a' b, hmul_eq a' b',
        map_add, map_add, map_sub]
    rwa [hchsh_eq] at hmain
  · intro a a' b b'
    have hpsi : ∑ i : Fin 4, psiSinglet i ^ 2 = 1 := by
      rw [Fin.sum_univ_four]
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      simp only [psiSinglet, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.cons_val_three, inv_pow, hsq]
      norm_num
    have hmain := (eqGeneralStarAlgebraTsirelson.1 (Matrix (Fin 4) (Fin 4) ℝ)
      (kron2 (pauliDir a) id2) (kron2 (pauliDir a') id2)
      (kron2 id2 (pauliDir b)) (kron2 id2 (pauliDir b')) (hchsh_tuple a a' b b')).2
      (vecExpectLinear psiSinglet) (hunit_state psiSinglet hpsi)
    have hchsh_eq : vecExpectLinear psiSinglet (chshOperator (kron2 (pauliDir a) id2) (kron2 (pauliDir a') id2)
          (kron2 id2 (pauliDir b)) (kron2 id2 (pauliDir b'))) =
        chshVal singletCorr a a' b b' := by
      unfold chshOperator chshVal singletCorr singletExpect
      rw [hmul_eq a b, hmul_eq a b', hmul_eq a' b, hmul_eq a' b',
        map_add, map_add, map_sub]
      rfl
    rwa [hchsh_eq] at hmain

end Einstein1935.EPR
