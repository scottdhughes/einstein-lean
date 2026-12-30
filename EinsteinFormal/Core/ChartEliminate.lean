import EinsteinFormal.Core.ChartKnown
import EinsteinFormal.Core.ChartWave

/-!
# The coefficients of the volume are polynomials in fewer numbers

Let `s 3 ≠ 0`, and let `f`, `u` be polynomials depending on a parameter, `f = x + O(3)`, `u = O(2)`, such that up to degree 22
`□fᵃ + 2 Σ sⱼ ∂ⱼu ∂ⱼfᵃ = 0` and `D (4 D ∂ⱼu − ∂ⱼD) = 0`, `D = det (∂ⱼfⁱ)`, for all `a`, `j`. If an algebra `A` of functions of the parameter contains the
coefficients of `fᵃ` of the degrees 3, …, 19 with `x₄`-exponent 0 or 1 and those of `u` of the degrees `18 + n`, `n = 1, …, 5`, with `x₄`-exponent
less than `2 n`, it contains all coefficients of `u` of degree at most 23 (`kn_volume`).
-/

namespace EinsteinCore.Wave

open MvPolynomial Finset

section matrix

variable {T : Type*} {S : Subalgebra ℝ (T → MvPolynomial (Fin 4) ℝ)} {M N : T → Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) ℝ)}

/-- All entries of a family of matrices lie in `S`. -/
def MemM (S : Subalgebra ℝ (T → MvPolynomial (Fin 4) ℝ)) (M : T → Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) ℝ)) : Prop :=
  ∀ a b, (fun t => M t a b) ∈ S

theorem fam_sum {κ : Type*} {s : Finset κ} {F : κ → T → MvPolynomial (Fin 4) ℝ} (h : ∀ i ∈ s, F i ∈ S) : (fun t => ∑ i ∈ s, F i t) ∈ S := by
  have : (fun t => ∑ i ∈ s, F i t) = ∑ i ∈ s, F i := by funext t; simp
  rw [this]; exact S.sum_mem h

theorem fam_C (c : ℝ) : (fun _ : T => (C c : MvPolynomial (Fin 4) ℝ)) ∈ S := S.algebraMap_mem c

theorem fam_four : (fun _ : T => (4 : MvPolynomial (Fin 4) ℝ)) ∈ S := by simpa only [map_ofNat] using fam_C (S := S) 4

theorem fam_mul {p q : T → MvPolynomial (Fin 4) ℝ} (hp : p ∈ S) (hq : q ∈ S) : (fun t => p t * q t) ∈ S := S.mul_mem hp hq

theorem fam_add {p q : T → MvPolynomial (Fin 4) ℝ} (hp : p ∈ S) (hq : q ∈ S) : (fun t => p t + q t) ∈ S := S.add_mem hp hq

theorem fam_sub {p q : T → MvPolynomial (Fin 4) ℝ} (hp : p ∈ S) (hq : q ∈ S) : (fun t => p t - q t) ∈ S := S.sub_mem hp hq

theorem memM_one : MemM S fun _ => 1 := fun a b => by
  by_cases h : a = b
  · subst h; simpa using fam_C (S := S) 1
  · simpa [Matrix.one_apply_ne h] using fam_C (S := S) 0

theorem MemM.mul (hM : MemM S M) (hN : MemM S N) : MemM S fun t => M t * N t := fun a b => by
  simp only [Matrix.mul_apply]
  exact fam_sum fun c _ => fam_mul (hM a c) (hN c b)

theorem MemM.neg (hM : MemM S M) : MemM S fun t => -M t := fun a b => S.neg_mem (hM a b)

theorem MemM.add (hM : MemM S M) (hN : MemM S N) : MemM S fun t => M t + N t := fun a b => S.add_mem (hM a b) (hN a b)

theorem MemM.pow (hM : MemM S M) : ∀ n : ℕ, MemM S fun t => M t ^ n
  | 0 => by simpa using memM_one
  | n + 1 => by simpa only [pow_succ] using (hM.pow n).mul hM

theorem MemM.sum {n : ℕ} {F : ℕ → T → Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) ℝ)} (h : ∀ i, MemM S (F i)) :
    MemM S fun t => ∑ i ∈ range n, F i t := fun a b => by
  simp only [Matrix.sum_apply]
  exact fam_sum fun i _ => h i a b

theorem MemM.trace (hM : MemM S M) : (fun t => (M t).trace) ∈ S := fam_sum fun a _ => hM a a

end matrix

section inverse

variable {W : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) ℝ)}

theorem pow_ord (hW : ∀ a b, W a b ∈ ordI (Fin 4) ℝ 2) : ∀ n a b, (W ^ n) a b ∈ ordI (Fin 4) ℝ (2 * n)
  | 0, _, _ => mem_ordI_zero _
  | n + 1, a, b => by
    rw [pow_succ, Matrix.mul_apply]
    exact Ideal.sum_mem _ fun c _ => mul_mem_ordI (by omega) (pow_ord hW n a c) (hW c b)

/-- `Σ (−W)ᵏ`, `k < 12`: the inverse of `1 + W` up to degree 23 if `W = O(2)`. -/
noncomputable def nInv (W : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) ℝ)) : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) ℝ) :=
  ∑ k ∈ range 12, (-W) ^ k

theorem neg_ord (hW : ∀ a b, W a b ∈ ordI (Fin 4) ℝ 2) (a b : Fin 4) : (-W) a b ∈ ordI (Fin 4) ℝ 2 := (ordI (Fin 4) ℝ 2).neg_mem (hW a b)

theorem nInv_mul (hW : ∀ a b, W a b ∈ ordI (Fin 4) ℝ 2) (a b : Fin 4) : (nInv W * (1 + W) - 1) a b ∈ ordI (Fin 4) ℝ 23 := by
  have h : nInv W * (1 + W) - 1 = -(-W) ^ 12 := by
    have := geom_sum_mul (-W) 12
    rw [nInv, show (1 + W : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) ℝ)) = -(-W - 1) by abel, Matrix.mul_neg, this]; abel
  rw [h]; exact (ordI (Fin 4) ℝ 23).neg_mem (ordI_mono (by norm_num) (pow_ord (neg_ord hW) 12 a b))

theorem mul_nInv (hW : ∀ a b, W a b ∈ ordI (Fin 4) ℝ 2) (a b : Fin 4) : ((1 + W) * nInv W - 1) a b ∈ ordI (Fin 4) ℝ 23 := by
  have h : (1 + W) * nInv W - 1 = -(-W) ^ 12 := by
    have := mul_geom_sum (-W) 12
    rw [nInv, show (1 + W : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) ℝ)) = -(-W - 1) by abel, Matrix.neg_mul, this]; abel
  rw [h]; exact (ordI (Fin 4) ℝ 23).neg_mem (ordI_mono (by norm_num) (pow_ord (neg_ord hW) 12 a b))

theorem nInv_sub_one (hW : ∀ a b, W a b ∈ ordI (Fin 4) ℝ 2) (a b : Fin 4) : (nInv W - 1) a b ∈ ordI (Fin 4) ℝ 2 := by
  have h : nInv W - 1 = ∑ k ∈ range 11, (-W) ^ (k + 1) := by rw [nInv, sum_range_succ', pow_zero, add_sub_cancel_right]
  rw [h, Matrix.sum_apply]
  exact Ideal.sum_mem _ fun k _ => ordI_mono (by omega) (pow_ord (neg_ord hW) (k + 1) a b)

theorem memM_nInv {T : Type*} {S : Subalgebra ℝ (T → MvPolynomial (Fin 4) ℝ)} {W : T → Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) ℝ)}
    (h : MemM S W) : MemM S fun t => nInv (W t) := MemM.sum fun i => h.neg.pow i

attribute [irreducible] nInv

end inverse

section main

variable {T : Type*} {A : Subalgebra ℝ (T → ℝ)} {s : Fin 4 → ℝ} {f : T → Fin 4 → MvPolynomial (Fin 4) ℝ} {u : T → MvPolynomial (Fin 4) ℝ}

/-- `8 Σ sⱼ (∂ⱼu)² + Σ sⱼ tr(M⁻¹ ∂ⱼM M⁻¹ ∂ⱼM)`. -/
noncomputable def rhs (s : Fin 4 → ℝ) (f : Fin 4 → MvPolynomial (Fin 4) ℝ) (u : MvPolynomial (Fin 4) ℝ) : MvPolynomial (Fin 4) ℝ :=
  8 * ∑ j, C (s j) * pderiv j u ^ 2 + ∑ j, C (s j) * (nInv (DM f - 1) * D2 f j * (nInv (DM f - 1) * D2 f j)).trace

theorem rhs_mem {S : Subalgebra ℝ (T → MvPolynomial (Fin 4) ℝ)} (h0 : ∀ j, (fun t => pderiv j (u t)) ∈ S) (h1 : MemM S fun t => DM (f t) - 1)
    (h2 : ∀ j, MemM S fun t => D2 (f t) j) : (fun t => rhs s (f t) (u t)) ∈ S := by
  have hN := memM_nInv h1
  refine fam_add (fam_mul (by simpa only [map_ofNat] using fam_C (S := S) 8) (fam_sum fun j _ => fam_mul (fam_C _) ?_))
    (fam_sum fun j _ => fam_mul (fam_C _) ?_)
  · simpa only [pow_two] using fam_mul (h0 j) (h0 j)
  · exact ((hN.mul (h2 j)).mul (hN.mul (h2 j))).trace

variable (hf : ∀ t a, f t a - X a ∈ ordI (Fin 4) ℝ 3)
include hf

theorem dm_ord (t : T) (a b : Fin 4) : (DM (f t) - 1) a b ∈ ordI (Fin 4) ℝ 2 := by
  have h := pderiv_mem_ordI (b := 2) (by norm_num) (hf t a) b
  rw [map_sub, pderiv_X] at h
  rw [Matrix.sub_apply, DM_apply, Matrix.one_apply]
  simpa [Pi.single_apply, eq_comm] using h

theorem d2_ord (t : T) (j a b : Fin 4) : D2 (f t) j a b ∈ ordI (Fin 4) ℝ 1 := by
  have h := pderiv_mem_ordI (b := 1) (by norm_num) (dm_ord hf t a b) j
  rw [Matrix.sub_apply, map_sub, Matrix.one_apply] at h
  have k0 : pderiv j (if a = b then (1 : MvPolynomial (Fin 4) ℝ) else 0) = 0 := by split_ifs <;> simp
  rwa [k0, sub_zero] at h

variable (hH : ∀ t a, ∑ j, C (s j) * pderiv j (pderiv j (f t a)) + 2 * ∑ j, C (s j) * (pderiv j (u t) * pderiv j (f t a)) ∈ ordI (Fin 4) ℝ 23)
  (hD : ∀ t j, (DM (f t)).det * (4 * (DM (f t)).det * pderiv j (u t) - pderiv j (DM (f t)).det) ∈ ordI (Fin 4) ℝ 23)
include hD

theorem trace_eq (t : T) (j : Fin 4) : (nInv (DM (f t) - 1) * D2 (f t) j).trace - 4 * pderiv j (u t) ∈ ordI (Fin 4) ℝ 23 := by
  have h := mul_nInv (dm_ord hf t)
  rw [add_sub_cancel] at h
  exact trace_of_det h (hD t) j

include hH

theorem box_u_eq (t : T) : 6 * box (Matrix.diagonal s) (u t) + rhs s (f t) (u t) ∈ ordI (Fin 4) ℝ 22 := by
  have h1 := nInv_mul (dm_ord hf t)
  have h2 := mul_nInv (dm_ord hf t)
  rw [add_sub_cancel] at h1 h2
  rw [box_diag, rhs]
  exact wave_volume h1 h2 (hH t) (trace_eq hf hD t)

/-- `□u` lies in every one of the algebras in which the right side does. -/
theorem box_u_mem {S : Subalgebra ℝ (T → MvPolynomial (Fin 4) ℝ)} (hS : ∀ p : T → MvPolynomial (Fin 4) ℝ, (∀ t, p t ∈ ordI (Fin 4) ℝ 22) → p ∈ S)
    (hr : (fun t => rhs s (f t) (u t)) ∈ S) : (fun t => box (Matrix.diagonal s) (u t)) ∈ S := by
  have h := fam_mul (fam_C (S := S) (1 / 6)) (fam_sub (hS _ (box_u_eq hf hH hD)) hr)
  refine (congrArg (· ∈ S) (funext fun t => ?_)).mp h
  have : (C (1 / 6) : MvPolynomial (Fin 4) ℝ) * 6 = 1 := by
    rw [show (6 : MvPolynomial (Fin 4) ℝ) = C 6 from (map_ofNat C 6).symm, ← map_mul]; norm_num
  linear_combination box (Matrix.diagonal s) (u t) * this

variable (hs : s 3 ≠ 0)
  (d1 : ∀ a, ∀ k : Fin 4 →₀ ℕ, 3 ≤ k.degree → k.degree ≤ 19 → k 3 < 2 → (fun t => (f t a).coeff k) ∈ A)
  (d2 : ∀ k : Fin 4 →₀ ℕ, 19 ≤ k.degree → k.degree ≤ 23 → k 3 < 2 * (k.degree - 18) → (fun t => (u t).coeff k) ∈ A)
include hs d1

/-- One degree of `u` and of `f`, up to degree 18 of `u`. -/
theorem step_low {d : ℕ} (h2 : 2 ≤ d) (h18 : d ≤ 18) (ku : Kn A d u) (kf : ∀ a, Kn A (d + 1) fun t => f t a) :
    Kn A (d + 1) u ∧ ∀ a, Kn A (d + 2) fun t => f t a := by
  have hB : (Matrix.diagonal s).IsSymm := Matrix.isSymm_diagonal s
  have hW : MemM (znAlg A (Matrix.diagonal s) hB 0 d) fun t => DM (f t) - 1 := fun a b =>
    fam_sub (S := znAlg A (Matrix.diagonal s) hB 0 d) ((kf a).pd b) (memM_one a b)
  have mo : ∀ {p : T → MvPolynomial (Fin 4) ℝ}, p ∈ znAlg A (Matrix.diagonal s) hB 0 d → p ∈ znAlg A (Matrix.diagonal s) hB 0 (d - 1) :=
    fun hp => Kn.mono hp (Nat.sub_le d 1)
  have hD2 : ∀ j, MemM (znAlg A (Matrix.diagonal s) hB 0 (d - 1)) fun t => D2 (f t) j := fun j a b => ((kf a).pd b).pd j
  have hdu : ∀ j, Kn A (d - 1) fun t => pderiv j (u t) := fun j => ku.pd j
  have hN : MemM (znAlg A (Matrix.diagonal s) hB 0 d) fun t => nInv (DM (f t) - 1) - 1 := fun a b =>
    fam_sub (S := znAlg A (Matrix.diagonal s) hB 0 d) (memM_nInv hW a b) (memM_one a b)
  have hbu : Kn A (d - 1) fun t => box (Matrix.diagonal s) (u t) :=
    box_u_mem hf hH hD (S := znAlg A (Matrix.diagonal s) hB 0 (d - 1)) (fun p hp => kn_of_ord hp (by omega))
      (rhs_mem hdu (fun a b => mo (hW a b)) hD2)
  -- 4u − div f
  have hdf : Kn A d fun t => dv (f t) := by
    simp only [dv_apply]
    exact fam_sum (S := znAlg A (Matrix.diagonal s) hB 0 d) fun a _ => (kf a).pd a
  have hp : Kn A (d + 1) fun t => 4 * u t - dv (f t) := by
    refine kn_of_pd ?_ fun j => ?_
    · refine Kn.mono ?_ (by omega : 1 ≤ d)
      exact fam_sub (S := znAlg A (Matrix.diagonal s) hB 0 d) (fam_mul fam_four ku) hdf
    · have e : (fun t => pderiv j (4 * u t - dv (f t))) = fun t => (∑ a, ∑ b, (nInv (DM (f t) - 1) - 1) a b * D2 (f t) j b a)
          - ((nInv (DM (f t) - 1) * D2 (f t) j).trace - 4 * pderiv j (u t)) := funext fun t => by
        have e1 : (nInv (DM (f t) - 1) * D2 (f t) j).trace = ∑ a, ∑ b, (nInv (DM (f t) - 1) - 1) a b * D2 (f t) j b a + (D2 (f t) j).trace := by
          have : nInv (DM (f t) - 1) * D2 (f t) j = (nInv (DM (f t) - 1) - 1) * D2 (f t) j + D2 (f t) j := by
            rw [Matrix.sub_mul, Matrix.one_mul, sub_add_cancel]
          rw [this, Matrix.trace_add]; rfl
        have e2 : pderiv j (dv (f t)) = (D2 (f t) j).trace := by rw [dv_apply, map_sum]; rfl
        have e3 : pderiv j (4 * u t) = 4 * pderiv j (u t) := by rw [four_eq_C, pderiv_C_mul]
        rw [e1, map_sub, e2, e3]; ring
      rw [e]
      refine fam_sub (S := znAlg A (Matrix.diagonal s) hB 0 d) (fam_sum fun a _ => fam_sum fun b _ => ?_)
        (kn_of_ord (trace_eq hf hD · j) (by omega))
      have o1 : ∀ t, (nInv (DM (f t) - 1) - 1) a b ∈ ordI (Fin 4) ℝ 2 := fun t => nInv_sub_one (W := DM (f t) - 1) (dm_ord hf t) a b
      exact Kn.mul_ord (p := fun t => (nInv (DM (f t) - 1) - 1) a b) (r := fun t => D2 (f t) j b a) (α := 2) (β := 1) (hN a b) (hD2 j b a) o1
        (fun t => d2_ord hf t j b a) (by omega) (by omega)
  -- □f + 2 s ∂u
  have hq : ∀ a, Kn A d fun t => box (Matrix.diagonal s) (f t a) + C (2 * s a) * pderiv a (u t) := fun a => by
    have e : (fun t => box (Matrix.diagonal s) (f t a) + C (2 * s a) * pderiv a (u t)) = fun t =>
        (∑ j, C (s j) * pderiv j (pderiv j (f t a)) + 2 * ∑ j, C (s j) * (pderiv j (u t) * pderiv j (f t a)))
          - ∑ j, C (2 * s j) * (pderiv j (u t) * (DM (f t) - 1) a j) := funext fun t => by
      have e1 : ∀ j, C (2 * s j) * (pderiv j (u t) * (DM (f t) - 1) a j)
          = 2 * (C (s j) * (pderiv j (u t) * pderiv j (f t a))) - (if a = j then C (2 * s j) * pderiv j (u t) else 0) := fun j => by
        rw [Matrix.sub_apply, Matrix.one_apply, DM_apply, map_mul, map_ofNat]; split_ifs <;> ring
      rw [box_diag, sum_congr rfl fun j _ => e1 j, sum_sub_distrib, sum_ite_eq, ite_eq_left (mem_univ a), ← mul_sum]; ring
    rw [e]
    refine fam_sub (S := znAlg A (Matrix.diagonal s) hB 0 d) (kn_of_ord (hH · a) (by omega)) (fam_sum fun j _ => fam_mul (fam_C _) ?_)
    exact Kn.mul_ord (α := 0) (β := 2) (hdu j) (hW a j) (fun _ => mem_ordI_zero _) (fun t => dm_ord hf t a j) (by omega) (by omega)
  -- the coefficients of u of degree d with exponent 0 or 1
  have cp : ∀ k : Fin 4 →₀ ℕ, k.degree = d → (4 : ℝ) • (fun t => (u t).coeff k) -
      ∑ a, ((k a : ℝ) + 1) • (fun t => (f t a).coeff (k + Finsupp.single a 1)) ∈ A :=
    fun k hk => by
      refine (congrArg (· ∈ A) (funext fun t => ?_)).mp (hp k (by omega))
      have e1 : (4 * u t).coeff k = 4 * (u t).coeff k := by rw [four_eq_C, coeff_C_mul]
      have e2 : (4 * u t - dv (f t)).coeff k = (4 * u t).coeff k - (dv (f t)).coeff k := by simp
      beta_reduce
      rw [e2, e1, dv_apply, coeff_sum]
      simp [coeff_pderiv, Finset.sum_apply, mul_comm]
  have low : ∀ k : Fin 4 →₀ ℕ, k.degree = d → k 3 < 2 → (fun t => (u t).coeff k) ∈ A := fun k hk hk3 => by
    have h3 : ∀ a : Fin 3, (fun t => (f t a.castSucc).coeff (k + Finsupp.single a.castSucc 1)) ∈ A := fun a => by
      have ha : (Finsupp.single a.castSucc 1 : Fin 4 →₀ ℕ) 3 = 0 := Finsupp.single_eq_of_ne (by fin_cases a <;> decide)
      exact d1 _ _ (by rw [map_add, Finsupp.degree_single]; omega) (by rw [map_add, Finsupp.degree_single]; omega)
        (by rw [add_apply, ha]; omega)
    have h4' : ∑ a : Fin 3, ((k a.castSucc : ℝ) + 1) • (fun t => (f t a.castSucc).coeff (k + Finsupp.single a.castSucc 1)) ∈ A :=
      A.sum_mem fun a _ => A.smul_mem (h3 a) _
    have h4 := A.add_mem (cp k hk) h4'
    rw [Fin.sum_univ_castSucc, show Fin.last 3 = (3 : Fin 4) from rfl] at h4
    rcases (by omega : k 3 = 0 ∨ k 3 = 1) with h0 | h1
    · have h5 := d1 3 (k + Finsupp.single 3 1) (by rw [map_add, Finsupp.degree_single]; omega) (by rw [map_add, Finsupp.degree_single]; omega)
        (by rw [add_apply, Finsupp.single_eq_same]; omega)
      refine (congrArg (· ∈ A) ?_).mp (A.smul_mem (A.add_mem h4 (A.smul_mem h5 ((k 3 : ℝ) + 1))) (1 / 4 : ℝ))
      funext t
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul]; ring
    · -- through the wave equation for f³
      have e1 : k - Finsupp.single 3 1 + Finsupp.single 3 1 = k := tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (by omega))
      generalize k - Finsupp.single 3 1 = l at e1
      have l3 : l 3 = 0 := by have := congrArg (· 3) e1; simp at this; omega
      have ld : l.degree + 1 = d := by rw [← hk, ← e1, map_add, Finsupp.degree_single]
      have e2 : l + Finsupp.single 3 2 = k + Finsupp.single 3 1 := by rw [← e1, add_assoc, ← Finsupp.single_add]
      have h5 := hq 3 l (by omega)
      have h6 : ∀ a : Fin 3, (fun t => (f t 3).coeff (l + Finsupp.single a.castSucc 2)) ∈ A := fun a => by
        have ha : (Finsupp.single a.castSucc 2 : Fin 4 →₀ ℕ) 3 = 0 := Finsupp.single_eq_of_ne (by fin_cases a <;> decide)
        exact d1 _ _ (by rw [map_add, Finsupp.degree_single]; omega) (by rw [map_add, Finsupp.degree_single]; omega)
          (by rw [add_apply, ha]; omega)
      have h7' : ∑ a : Fin 3, (s a.castSucc * (((l a.castSucc : ℝ) + 1) * (l a.castSucc + 2))) •
          (fun t => (f t 3).coeff (l + Finsupp.single a.castSucc 2)) ∈ A := A.sum_mem fun a _ => A.smul_mem (h6 a) _
      have h7 := A.sub_mem h5 h7'
      have h8 : ∀ t, (box (Matrix.diagonal s) (f t 3) + C (2 * s 3) * pderiv 3 (u t)).coeff l
          = ∑ a : Fin 3, (s a.castSucc * (((l a.castSucc : ℝ) + 1) * (l a.castSucc + 2))) * (f t 3).coeff (l + Finsupp.single a.castSucc 2)
            + 2 * s 3 * (f t 3).coeff (k + Finsupp.single 3 1) + 2 * s 3 * (u t).coeff k := fun t => by
        have h9 : (box (Matrix.diagonal s) (f t 3) + C (2 * s 3) * pderiv 3 (u t)).coeff l
            = (box (Matrix.diagonal s) (f t 3)).coeff l + (C (2 * s 3) * pderiv 3 (u t)).coeff l := by simp
        rw [h9, coeff_box, coeff_C_mul, coeff_pderiv, e1, Fin.sum_univ_castSucc, show Fin.last 3 = (3 : Fin 4) from rfl, e2, l3]
        push_cast; ring
      refine (congrArg (· ∈ A) ?_).mp (A.smul_mem (A.add_mem h4 (A.smul_mem h7 (s 3)⁻¹)) (1 / 6 : ℝ))
      funext t
      have h10 : ∀ x y : ℝ, (s 3)⁻¹ * (2 * s 3 * x + 2 * s 3 * y) = 2 * x + 2 * y := fun x y => by field_simp
      simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Finset.sum_apply, smul_eq_mul, h8, h1]
      rw [add_assoc (∑ a : Fin 3, _), add_sub_cancel_left, h10]
      push_cast; ring
  have du : Dg A d u := by
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
    exact dg_of_box_one hs low (hbu.dg (by omega))
  have ku' := ku.succ du
  refine ⟨ku', fun a => (kf a).succ ?_⟩
  obtain ⟨e, rfl⟩ : ∃ e, d = e + 1 := ⟨d - 1, by omega⟩
  refine dg_of_box_one (e := e) hs (fun k hk hk3 => d1 a k (by omega) (by omega) hk3) ?_
  have h := fam_sub (S := znAlg A (Matrix.diagonal s) hB 0 (e + 1)) (hq a) (fam_mul (fam_C (2 * s a)) (ku'.pd a))
  refine Kn.dg ((congrArg (Kn A (e + 1)) (funext fun t => ?_)).mp h) (Nat.lt_succ_self e)
  ring

omit d1 in
include d2 in
/-- One degree of `u` from degree 19 on, with `f` known to degree 19. -/
theorem step_high {n : ℕ} (h1 : 1 ≤ n) (h5 : n ≤ 5) (ku : Kn A (18 + n) u) (kf : ∀ a, Kn A 20 fun t => f t a) : Kn A (18 + n + 1) u := by
  have hB : (Matrix.diagonal s).IsSymm := Matrix.isSymm_diagonal s
  have zf : ∀ r, r + 1 ≤ n → ∀ a, Zn A (Matrix.diagonal s) r 20 fun t => f t a := by
    intro r
    induction r with
    | zero => exact fun _ a => kf a
    | succ r ih =>
      intro hr a
      refine ⟨kf a, ?_⟩
      have zu : Zn A (Matrix.diagonal s) r 20 u := zn_of_kn (ku.mono (by omega))
      have e : (fun t => box (Matrix.diagonal s) (f t a)) = fun t =>
          (∑ j, C (s j) * pderiv j (pderiv j (f t a)) + 2 * ∑ j, C (s j) * (pderiv j (u t) * pderiv j (f t a)))
            - 2 * ∑ j, C (s j) * (pderiv j (u t) * pderiv j (f t a)) := funext fun t => by rw [box_diag]; ring
      rw [e]
      refine fam_sub (S := znAlg A (Matrix.diagonal s) hB r 19) (zn_of_kn (kn_of_ord (hH · a) (by omega)))
        (fam_mul (by simpa only [map_ofNat] using fam_C (S := znAlg A (Matrix.diagonal s) hB r 19) 2)
          (fam_sum fun j _ => fam_mul (fam_C _) (fam_mul (zu.pd j) ((ih (by omega) a).pd j))))
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  have zf' := zf r le_rfl
  have zu : Zn A (Matrix.diagonal s) r 19 u := zn_of_kn (ku.mono (by omega))
  have hr : (fun t => rhs s (f t) (u t)) ∈ znAlg A (Matrix.diagonal s) hB r 18 := by
    refine rhs_mem (fun j => zu.pd j) (fun a b => ?_) fun j a b => ((zf' a).pd b).pd j
    exact fam_sub (S := znAlg A (Matrix.diagonal s) hB r 18) (((zf' a).pd b).mono (by norm_num)) (memM_one a b)
  have hb : Zn A (Matrix.diagonal s) r 18 fun t => box (Matrix.diagonal s) (u t) :=
    box_u_mem hf hH hD (S := znAlg A (Matrix.diagonal s) hB r 18) (fun p hp => zn_of_kn (kn_of_ord hp (by omega))) hr
  refine ku.succ ?_
  obtain ⟨e, he⟩ : ∃ e, 18 + (r + 1) = e + 2 * (r + 1) := ⟨18 - (r + 1), by omega⟩
  rw [he]
  refine dg_of_box hs (r + 1) (fun k hk hk3 => d2 k (by omega) (by omega) (by omega)) ?_
  simpa only [Function.iterate_succ_apply] using hb.iterate.dg (by omega : e < 18 - r)

include d2 in
/-- All coefficients of `u` of degree at most 23 lie in `A`. -/
theorem kn_volume (hu : ∀ t, u t ∈ ordI (Fin 4) ℝ 2) : Kn A 24 u := by
  have kX : ∀ a, Kn A 3 fun t => f t a := fun a => by
    have h1 : Kn A 3 fun _ : T => (X a : MvPolynomial (Fin 4) ℝ) := fun k _ => by
      classical
      have : (fun _ : T => (X a : MvPolynomial (Fin 4) ℝ).coeff k) = algebraMap ℝ (T → ℝ) ((X a : MvPolynomial (Fin 4) ℝ).coeff k) := rfl
      rw [this]; exact A.algebraMap_mem _
    refine (congrArg (Kn A 3) (funext fun t => ?_)).mp ((kn_of_ord (hf · a) le_rfl).add h1)
    ring
  have low : ∀ d, d ≤ 17 → Kn A (d + 2) u ∧ ∀ a, Kn A (d + 3) fun t => f t a := by
    intro d
    induction d with
    | zero => exact fun _ => ⟨kn_of_ord hu le_rfl, kX⟩
    | succ d ih =>
      intro hd
      obtain ⟨g1, g2⟩ := ih (by omega)
      exact step_low hf hH hD hs d1 (d := d + 2) (by omega) (by omega) g1 g2
  obtain ⟨g1, g2⟩ := low 17 le_rfl
  have high : ∀ n, n ≤ 5 → Kn A (18 + n + 1) u := by
    intro n
    induction n with
    | zero => exact fun _ => g1
    | succ n ih => exact fun hn => step_high hf hH hD hs d2 (by omega) hn (ih (by omega)) g2
  exact high 5 le_rfl

end main

end EinsteinCore.Wave
