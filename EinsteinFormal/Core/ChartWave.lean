import EinsteinFormal.Core.ChartAlgebra

/-!
# The wave equation for the volume of a wave-harmonic map

`f : Fin 4 → ℝ[x₁, …, x₄]`, `M = (∂ⱼfⁱ)`, `□ = Σ sⱼ ∂ⱼ∂ⱼ` with constants `sⱼ`, `u` a polynomial. If up to degree 22 (`ordI 23` are the polynomials
without terms of degree below 23)

  `□fⁱ + 2 Σ sⱼ ∂ⱼu ∂ⱼfⁱ = 0`  and  `tr(M⁻¹ ∂ⱼM) = 4 ∂ⱼu`,

then up to degree 21 `6 □u + 8 Σ sⱼ (∂ⱼu)² + Σ sⱼ tr(M⁻¹ ∂ⱼM M⁻¹ ∂ⱼM) = 0` (`wave_volume`). The inverse `M⁻¹` is any matrix `N` of polynomials with
`N M = M N = 1` up to degree 23. `trace_of_det`: the second equation from `D (4 D ∂ⱼu − ∂ⱼD) = 0`, `D = det M`, through Jacobi's formula
(`pderiv_det`).
-/

namespace EinsteinCore.Wave

open MvPolynomial Finset Matrix

section Jacobi

variable {R : Type*} [CommRing R]

/-- Jacobi's formula: `∂(det M) = tr(adj M · ∂M)`. -/
theorem pderiv_det (M : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) R)) (j : Fin 4) :
    pderiv j M.det = (M.adjugate * M.map (pderiv j)).trace := by
  have h : ∀ σ : Equiv.Perm (Fin 4), pderiv j (∏ i, M (σ i) i) = ∑ i, (∏ k, (M.updateCol i fun a => pderiv j (M a i)) (σ k) k) := fun σ => by
    simp only [Fin.prod_univ_four, Fin.sum_univ_four, pderiv_mul, updateCol_apply]
    simp
    ring
  have h1 : pderiv j M.det = ∑ i, (M.updateCol i fun a => pderiv j (M a i)).det := by
    simp only [Matrix.det_apply', map_sum]
    rw [sum_comm]
    refine sum_congr rfl fun σ _ => ?_
    rw [pderiv_mul, h, mul_sum]
    have : pderiv j ((Equiv.Perm.sign σ : ℤ) : MvPolynomial (Fin 4) R) = 0 := by
      rw [← map_intCast (C : R →+* MvPolynomial (Fin 4) R), pderiv_C]
    rw [this, zero_mul, zero_add]
  rw [h1, Matrix.trace]
  refine sum_congr rfl fun i _ => ?_
  rw [← cramer_apply, cramer_eq_adjugate_mulVec, Matrix.diag_apply, Matrix.mul_apply]
  rfl

end Jacobi

section volume

variable {f : Fin 4 → MvPolynomial (Fin 4) ℝ} {u : MvPolynomial (Fin 4) ℝ} {s : Fin 4 → ℝ}
  {N : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) ℝ)}

/-- `∂ⱼM`, `M = (∂ₖfᵃ)`. -/
noncomputable def D2 (f : Fin 4 → MvPolynomial (Fin 4) ℝ) (j : Fin 4) : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) ℝ) :=
  (DM f).map (pderiv j)

theorem two_eq_C : (2 : MvPolynomial (Fin 4) ℝ) = C 2 := (map_ofNat C 2).symm

theorem four_eq_C : (4 : MvPolynomial (Fin 4) ℝ) = C 4 := (map_ofNat C 4).symm

section quotient

variable {Q : Type*} [CommRing Q] (q : MvPolynomial (Fin 4) ℝ →+* Q)

theorem map_trace (A : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) ℝ)) : q A.trace = (A.map q).trace := by
  simp [Matrix.trace]

theorem trace_of_det_aux (e2 : (DM f).map q * N.map q = 1) (j : Fin 4)
    (e7 : q ((DM f).det * (4 * (DM f).det * pderiv j u - pderiv j (DM f).det)) = 0) :
    q ((N * D2 f j).trace - 4 * pderiv j u) = 0 := by
  have e3 : ((DM f).map q).det * (N.map q).det = 1 := by rw [← det_mul, e2, det_one]
  have e4 : ((DM f).map q).adjugate = ((DM f).map q).det • N.map q := by
    calc _ = ((DM f).map q).adjugate * ((DM f).map q * N.map q) := by rw [e2, Matrix.mul_one]
      _ = _ := by rw [← Matrix.mul_assoc, adjugate_mul, Matrix.smul_mul, Matrix.one_mul]
  have e5 : q (pderiv j (DM f).det) = ((DM f).map q).det * (N.map q * (D2 f j).map q).trace := by
    have k : (DM f).adjugate.map q = ((DM f).map q).adjugate := RingHom.map_adjugate q (DM f)
    rw [pderiv_det, map_trace, Matrix.map_mul, k, e4, Matrix.smul_mul, trace_smul, smul_eq_mul]; rfl
  have e6 : q (DM f).det = ((DM f).map q).det := RingHom.map_det q (DM f)
  have e8 : q (N * D2 f j).trace = (N.map q * (D2 f j).map q).trace := by rw [map_trace, Matrix.map_mul]
  simp only [map_mul, map_sub, map_ofNat, e5, e6] at e7
  simp only [map_sub, map_mul, map_ofNat, e8]
  generalize ((DM f).map q).det = d at *
  generalize (N.map q).det = n at *
  generalize (N.map q * (D2 f j).map q).trace = t at *
  generalize q (pderiv j u) = v at *
  linear_combination (-n ^ 2) * e7 + (4 * v - t) * (d * n + 1) * e3

theorem wave_volume_aux (e1 : N.map q * (DM f).map q = 1) (e2 : (DM f).map q * N.map q = 1)
    (m1 : ∀ j a b, q (pderiv j ((N * DM f) a b)) = 0)
    (hT : ∀ j, q ((N * D2 f j).trace - 4 * pderiv j u) = 0) (hT' : ∀ j, q (pderiv j ((N * D2 f j).trace - 4 * pderiv j u)) = 0)
    (hH : ∀ a k, q (pderiv k (∑ j, C (s j) * pderiv j (pderiv j (f a)) + 2 * ∑ j, C (s j) * (pderiv j u * pderiv j (f a)))) = 0) :
    q (6 * ∑ j, C (s j) * pderiv j (pderiv j u) + (8 * ∑ j, C (s j) * pderiv j u ^ 2
      + ∑ j, C (s j) * (N * D2 f j * (N * D2 f j)).trace)) = 0 := by
  have e3 : ∀ j, (N.map (pderiv j)).map q = -(N.map q * (D2 f j).map q * N.map q) := fun j => by
    have k : (N.map (pderiv j)).map q * (DM f).map q + N.map q * (D2 f j).map q = 0 := by
      ext a b
      have h := m1 j a b
      simp only [Matrix.mul_apply, map_sum, pderiv_mul, map_add, map_mul, sum_add_distrib] at h
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, Matrix.map_apply, D2]
      exact h
    calc _ = (N.map (pderiv j)).map q * ((DM f).map q * N.map q) := by rw [e2, Matrix.mul_one]
      _ = ((N.map (pderiv j)).map q * (DM f).map q + N.map q * (D2 f j).map q) * N.map q - N.map q * (D2 f j).map q * N.map q := by
          rw [Matrix.add_mul, Matrix.mul_assoc]; abel
      _ = _ := by rw [k, Matrix.zero_mul, zero_sub]
  have e4 : ∀ j, q (N * D2 f j).trace = 4 * q (pderiv j u) := fun j => by
    have h := hT j
    rwa [map_sub, map_mul, map_ofNat, sub_eq_zero] at h
  have e5 : ∀ j, ((N.map (pderiv j)).map q * (D2 f j).map q).trace + ∑ k, ∑ a, q (N k a) * q (pderiv j (pderiv j (pderiv k (f a))))
      = 4 * q (pderiv j (pderiv j u)) := fun j => by
    have h := hT' j
    rw [map_sub, four_eq_C, pderiv_C_mul, ← four_eq_C, map_sub, map_mul, map_ofNat, sub_eq_zero] at h
    rw [← h]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, map_sum, pderiv_mul, map_add, map_mul, Matrix.map_apply, sum_add_distrib,
      D2, DM_apply]
  have e6 : ∀ a k, ∑ j, q (C (s j)) * q (pderiv j (pderiv j (pderiv k (f a))))
      = -2 * ∑ j, q (C (s j)) * (q (pderiv k (pderiv j u)) * q (DM f a j) + q (pderiv j u) * q (D2 f j a k)) := fun a k => by
    have h := hH a k
    have k2 : ∀ j, pderiv k (C (s j) * pderiv j (pderiv j (f a))) = C (s j) * pderiv j (pderiv j (pderiv k (f a))) := fun j => by
      rw [pderiv_C_mul, pderiv_comm k j, pderiv_comm k j]
    have k3 : ∀ j, pderiv k (C (s j) * (pderiv j u * pderiv j (f a)))
        = C (s j) * (pderiv k (pderiv j u) * DM f a j + pderiv j u * D2 f j a k) := fun j => by
      rw [pderiv_C_mul, pderiv_mul, pderiv_comm k j (f a)]; rfl
    rw [map_add, two_eq_C, pderiv_C_mul, ← two_eq_C, map_sum, map_sum] at h
    simp only [k2, k3, map_mul, map_add, map_sum, map_ofNat] at h
    linear_combination h
  have e7 : ∑ j, q (C (s j)) * ∑ k, ∑ a, q (N k a) * q (pderiv j (pderiv j (pderiv k (f a))))
      = -2 * ∑ j, q (C (s j)) * (q (pderiv j (pderiv j u)) + 4 * q (pderiv j u) ^ 2) := by
    have k0 : ∀ j k, ∑ a, q (N k a) * q (DM f a j) = if k = j then 1 else 0 := fun j k => by
      have := congrFun (congrFun e1 k) j
      rwa [Matrix.mul_apply, Matrix.one_apply] at this
    have k1 : ∀ j, ∑ k, ∑ a, q (N k a) * q (D2 f j a k) = 4 * q (pderiv j u) := fun j => by
      rw [← e4 j]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, map_sum, map_mul]
    calc _ = ∑ k, ∑ a, q (N k a) * ∑ j, q (C (s j)) * q (pderiv j (pderiv j (pderiv k (f a)))) := by
          simp only [mul_sum]
          rw [sum_comm]
          refine sum_congr rfl fun k _ => ?_
          rw [sum_comm]
          exact sum_congr rfl fun a _ => sum_congr rfl fun j _ => by ring
      _ = -2 * ∑ j, q (C (s j)) * (∑ k, q (pderiv k (pderiv j u)) * ∑ a, q (N k a) * q (DM f a j)
            + q (pderiv j u) * ∑ k, ∑ a, q (N k a) * q (D2 f j a k)) := by
          simp only [e6, Fin.sum_univ_four]; ring
      _ = _ := by
          simp only [k0, k1, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
          exact congrArg (-2 * ·) (sum_congr rfl fun j _ => by ring)
  have e8 : ∀ j, ((N.map (pderiv j)).map q * (D2 f j).map q).trace = -q (N * D2 f j * (N * D2 f j)).trace := fun j => by
    rw [e3, Matrix.neg_mul, trace_neg, map_trace, Matrix.map_mul, Matrix.map_mul, Matrix.mul_assoc]
  have e9 : ∑ j, q (C (s j)) * (4 * q (pderiv j (pderiv j u)) + q (N * D2 f j * (N * D2 f j)).trace)
      = -2 * ∑ j, q (C (s j)) * (q (pderiv j (pderiv j u)) + 4 * q (pderiv j u) ^ 2) := by
    rw [← e7]
    refine sum_congr rfl fun j _ => ?_
    rw [← e5 j, e8 j]; ring
  simp only [map_add, map_mul, map_pow, map_ofNat, Fin.sum_univ_four] at e9 ⊢
  linear_combination e9

end quotient

/-- Matrix congruence modulo an ideal as an equation over the quotient. -/
theorem map_mk_eq_one {I : Ideal (MvPolynomial (Fin 4) ℝ)} {A B : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) ℝ)}
    (h : ∀ a b, (A * B - 1) a b ∈ I) : A.map (Ideal.Quotient.mk I) * B.map (Ideal.Quotient.mk I) = 1 := by
  rw [← Matrix.map_mul]
  ext a b
  have h1 := Ideal.Quotient.eq_zero_iff_mem.2 (h a b)
  rw [Matrix.sub_apply, map_sub, sub_eq_zero] at h1
  rw [Matrix.map_apply, h1, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp

theorem trace_of_det (h2 : ∀ a b, (DM f * N - 1) a b ∈ ordI (Fin 4) ℝ 23)
    (hD : ∀ j, (DM f).det * (4 * (DM f).det * pderiv j u - pderiv j (DM f).det) ∈ ordI (Fin 4) ℝ 23) (j : Fin 4) :
    (N * D2 f j).trace - 4 * pderiv j u ∈ ordI (Fin 4) ℝ 23 :=
  Ideal.Quotient.eq_zero_iff_mem.1 (trace_of_det_aux _ (map_mk_eq_one h2) j (Ideal.Quotient.eq_zero_iff_mem.2 (hD j)))

theorem wave_volume (h1 : ∀ a b, (N * DM f - 1) a b ∈ ordI (Fin 4) ℝ 23) (h2 : ∀ a b, (DM f * N - 1) a b ∈ ordI (Fin 4) ℝ 23)
    (hH : ∀ a, ∑ j, C (s j) * pderiv j (pderiv j (f a)) + 2 * ∑ j, C (s j) * (pderiv j u * pderiv j (f a)) ∈ ordI (Fin 4) ℝ 23)
    (hT : ∀ j, (N * D2 f j).trace - 4 * pderiv j u ∈ ordI (Fin 4) ℝ 23) :
    6 * ∑ j, C (s j) * pderiv j (pderiv j u) + (8 * ∑ j, C (s j) * pderiv j u ^ 2 + ∑ j, C (s j) * (N * D2 f j * (N * D2 f j)).trace)
      ∈ ordI (Fin 4) ℝ 22 := by
  have le : ordI (Fin 4) ℝ 23 ≤ ordI (Fin 4) ℝ 22 := ordI_mono (by norm_num)
  refine Ideal.Quotient.eq_zero_iff_mem.1 (wave_volume_aux _ (map_mk_eq_one fun a b => le (h1 a b)) (map_mk_eq_one fun a b => le (h2 a b))
    (fun j a b => ?_) (fun j => Ideal.Quotient.eq_zero_iff_mem.2 (le (hT j)))
    (fun j => Ideal.Quotient.eq_zero_iff_mem.2 (pderiv_mem_ordI (by norm_num) (hT j) j))
    fun a k => Ideal.Quotient.eq_zero_iff_mem.2 (pderiv_mem_ordI (by norm_num) (hH a) k))
  have h := pderiv_mem_ordI (b := 22) (by norm_num) (h1 a b) j
  rw [Matrix.sub_apply, map_sub, Matrix.one_apply] at h
  have k0 : pderiv j (if a = b then (1 : MvPolynomial (Fin 4) ℝ) else 0) = 0 := by split_ifs <;> simp
  rw [k0, sub_zero] at h
  exact Ideal.Quotient.eq_zero_iff_mem.2 h

end volume

end EinsteinCore.Wave
