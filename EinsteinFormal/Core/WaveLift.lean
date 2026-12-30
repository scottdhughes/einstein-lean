import Mathlib

/-!
# Divergence and wave operator on homogeneous polynomial fields

`G` is a symmetric matrix over a field of characteristic zero, `B` its inverse, `D` the number of variables, `□ = Σ Bⁱʲ ∂ᵢ∂ⱼ`
(`box B`), `div W = Σ ∂ᵢWⁱ` (`dv W`), `q = Σ Gᵢⱼ xᵢxⱼ` (`qf G`). No signature is assumed. For `D ≥ 3` the file gives, in closed form,

* a right inverse of `□` on homogeneous polynomials of degree `r` (`lift`, `box_lift`);
* for `f` homogeneous with `□f = 0` a field `corr` with `div = f` and `□ = 0` (`dv_corr`, `box_corr`);
* the projection `proj` of the homogeneous fields of degree `e` onto those with `div = 0` and `□ = 0` (`dv_proj`, `box_proj`,
  `proj_eq_self`);
* the solvability of the pair `div U = w`, `□U = T`: it holds if and only if `□w = div T` (`exists_dv_box_iff`).
-/

namespace EinsteinCore.Wave

open MvPolynomial Finset

section ops

variable {ι R : Type*} [Fintype ι] [CommRing R]

/-- `□ = Σ Bⁱʲ ∂ᵢ∂ⱼ` on polynomials. -/
noncomputable def box (B : Matrix ι ι R) : MvPolynomial ι R →ₗ[R] MvPolynomial ι R :=
  ∑ i, ∑ j, B i j • ((pderiv i).toLinearMap ∘ₗ (pderiv j).toLinearMap)

theorem box_apply (B : Matrix ι ι R) (p : MvPolynomial ι R) : box B p = ∑ i, ∑ j, C (B i j) * pderiv i (pderiv j p) := by
  simp [box, LinearMap.sum_apply, smul_eq_C_mul]

/-- The divergence `Σ ∂ᵢWⁱ` of a polynomial field. -/
noncomputable def dv : (ι → MvPolynomial ι R) →ₗ[R] MvPolynomial ι R := ∑ i, (pderiv i).toLinearMap ∘ₗ LinearMap.proj i

theorem dv_apply (W : ι → MvPolynomial ι R) : dv W = ∑ i, pderiv i (W i) := by simp [dv, LinearMap.sum_apply]

/-- The quadratic form `Σ Gᵢⱼ xᵢxⱼ`. -/
noncomputable def qf (G : Matrix ι ι R) : MvPolynomial ι R := ∑ i, ∑ j, C (G i j) * (X i * X j)

/-- The gradient with its index raised, `(B∇f)ⁱ = Σⱼ Bⁱʲ ∂ⱼf`. -/
noncomputable def gr (B : Matrix ι ι R) (f : MvPolynomial ι R) (i : ι) : MvPolynomial ι R := ∑ j, C (B i j) * pderiv j f

theorem box_C_mul (B : Matrix ι ι R) (c : R) (p : MvPolynomial ι R) : box B (C c * p) = C c * box B p := by
  rw [← smul_eq_C_mul, map_smul, smul_eq_C_mul]

theorem box_eq_sum_gr (B : Matrix ι ι R) (p : MvPolynomial ι R) : box B p = ∑ i, pderiv i (gr B p i) := by
  simp only [box_apply, gr, map_sum, pderiv_C_mul]

theorem pderiv_box (B : Matrix ι ι R) (a : ι) (p : MvPolynomial ι R) : pderiv a (box B p) = box B (pderiv a p) := by
  simp only [box_apply, map_sum, pderiv_C_mul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [pderiv_comm a i, pderiv_comm a j]

theorem box_gr (B : Matrix ι ι R) (f : MvPolynomial ι R) (i : ι) : box B (gr B f i) = gr B (box B f) i := by
  simp only [gr, map_sum, pderiv_box, box_C_mul]

theorem box_dv (B : Matrix ι ι R) (W : ι → MvPolynomial ι R) : box B (dv W) = dv fun i => box B (W i) := by
  simp only [dv_apply, map_sum, pderiv_box]

theorem box_mul {B : Matrix ι ι R} (hB : B.IsSymm) (p r : MvPolynomial ι R) :
    box B (p * r) = p * box B r + r * box B p + 2 * ∑ i, pderiv i p * gr B r i := by
  have e : ∑ i, ∑ j, C (B i j) * (pderiv i r * pderiv j p) = ∑ i, pderiv i p * gr B r i := by
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [gr, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [hB.apply]; ring
  have e' : ∑ i, ∑ j, C (B i j) * (pderiv i p * pderiv j r) = ∑ i, pderiv i p * gr B r i := by
    refine sum_congr rfl fun i _ => ?_
    rw [gr, mul_sum]
    exact sum_congr rfl fun j _ => by ring
  have h : box B (p * r) = p * box B r + r * box B p + (∑ i, ∑ j, C (B i j) * (pderiv i p * pderiv j r)
      + ∑ i, ∑ j, C (B i j) * (pderiv i r * pderiv j p)) := by
    simp only [box_apply, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [pderiv_mul, map_add, pderiv_mul, pderiv_mul]; ring
  rw [h, e, e', two_mul]

theorem box_X [DecidableEq ι] (B : Matrix ι ι R) (a : ι) : box B (X a) = 0 := by
  simp only [box_apply, pderiv_X, Pi.single_apply]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  split_ifs <;> simp

theorem _root_.MvPolynomial.IsHomogeneous.box {p : MvPolynomial ι R} {n : ℕ} (h : p.IsHomogeneous n) (B : Matrix ι ι R) :
    (box B p).IsHomogeneous (n - 2) := by
  rw [box_apply]
  refine IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun j _ => ?_
  have := (h.pderiv (i := j)).pderiv (i := i)
  rw [Nat.sub_sub] at this
  exact this.C_mul _

theorem box_eq_zero_of_lt {p : MvPolynomial ι R} {n : ℕ} (h : p.IsHomogeneous n) (hn : n < 2) (B : Matrix ι ι R) : box B p = 0 := by
  rw [box_apply]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  have h1 : (pderiv j p).IsHomogeneous 0 := by have := h.pderiv (i := j); rwa [show n - 1 = 0 by omega] at this
  rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h1
  rw [h1, pderiv_C, mul_zero]

theorem dv_isHomogeneous {W : ι → MvPolynomial ι R} {n : ℕ} (h : ∀ i, (W i).IsHomogeneous n) : (dv W).IsHomogeneous (n - 1) := by
  rw [dv_apply]; exact IsHomogeneous.sum _ _ _ fun i _ => (h i).pderiv

theorem gr_isHomogeneous {f : MvPolynomial ι R} {n : ℕ} (h : f.IsHomogeneous n) (B : Matrix ι ι R) (i : ι) :
    (gr B f i).IsHomogeneous (n - 1) := IsHomogeneous.sum _ _ _ fun _ _ => h.pderiv.C_mul _

theorem qf_isHomogeneous (G : Matrix ι ι R) : (qf G).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ fun i _ => IsHomogeneous.sum _ _ _ fun j _ => ((isHomogeneous_X R i).mul (isHomogeneous_X R j)).C_mul _

theorem box_iterate_isHomogeneous {p : MvPolynomial ι R} {n : ℕ} (h : p.IsHomogeneous n) (B : Matrix ι ι R) (j : ℕ) :
    ((box B)^[j] p).IsHomogeneous (n - 2 * j) := by
  induction j with
  | zero => simpa using h
  | succ j ih => rw [Function.iterate_succ_apply', show n - 2 * (j + 1) = n - 2 * j - 2 by omega]; exact ih.box B

theorem box_iterate_eq_zero {p : MvPolynomial ι R} {n : ℕ} (h : p.IsHomogeneous n) (B : Matrix ι ι R) {j : ℕ} (hj : n < 2 * j) :
    (box B)^[j] p = 0 := by
  obtain ⟨j, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  rw [Function.iterate_succ_apply']
  exact box_eq_zero_of_lt (box_iterate_isHomogeneous h B j) (by omega) B

variable [DecidableEq ι] {G B : Matrix ι ι R}

theorem pderiv_qf (hG : G.IsSymm) (a : ι) : pderiv a (qf G) = 2 * ∑ j, C (G a j) * X j := by
  have e : ∀ i j, pderiv a (C (G i j) * (X i * X j)) = (if i = a then C (G i j) * X j else 0) + if j = a then C (G i j) * X i else 0 := by
    intro i j
    rw [pderiv_C_mul, pderiv_mul, pderiv_X, pderiv_X, Pi.single_apply, Pi.single_apply]
    split_ifs <;> ring
  simp only [qf, map_sum, e, sum_add_distrib, two_mul]
  congr 1
  · rw [sum_comm]; exact sum_congr rfl fun j _ => by simp
  · exact sum_congr rfl fun i _ => by simp [hG.apply]

theorem gr_qf (hG : G.IsSymm) (hBG : B * G = 1) (i : ι) : gr B (qf G) i = 2 * X i := by
  have e : ∀ k, ∑ j, C (B i j) * C (G j k) = if i = k then (1 : MvPolynomial ι R) else 0 := by
    intro k
    have h := congrArg (C : R → MvPolynomial ι R) (congrFun (congrFun hBG i) k)
    rw [Matrix.mul_apply, map_sum, Matrix.one_apply] at h
    simp only [map_mul] at h
    rw [h]; split_ifs <;> simp
  calc gr B (qf G) i = ∑ j, ∑ k, 2 * (C (B i j) * C (G j k) * X k) := by
        refine sum_congr rfl fun j _ => ?_
        rw [pderiv_qf hG, mul_sum, mul_sum]; exact sum_congr rfl fun k _ => by ring
    _ = ∑ k, 2 * ((∑ j, C (B i j) * C (G j k)) * X k) := by
        rw [sum_comm]; exact sum_congr rfl fun k _ => by rw [sum_mul, mul_sum]
    _ = 2 * X i := by simp [e]

theorem box_qf (hG : G.IsSymm) (hBG : B * G = 1) : box B (qf G) = 2 * (Fintype.card ι : MvPolynomial ι R) := by
  have e : ∀ i, pderiv i (gr B (qf G) i) = 2 := by
    intro i
    rw [gr_qf hG hBG, show (2 : MvPolynomial ι R) = C 2 from (map_ofNat C 2).symm, pderiv_C_mul, pderiv_X_self, mul_one]
  rw [box_eq_sum_gr]; simp [e, mul_comm]

/-- `Σᵢ ∂ᵢf (B∇q)ⁱ = 2 (x·∇f) = 2n f` for `f` homogeneous of degree `n`. -/
theorem sum_pderiv_gr_qf (hG : G.IsSymm) (hBG : B * G = 1) {f : MvPolynomial ι R} {n : ℕ} (h : f.IsHomogeneous n) :
    ∑ i, pderiv i f * gr B (qf G) i = 2 * (n : MvPolynomial ι R) * f := by
  have := h.sum_X_mul_pderiv
  rw [nsmul_eq_mul] at this
  rw [mul_assoc, ← this, mul_sum]
  exact sum_congr rfl fun i _ => by rw [gr_qf hG hBG]; ring

theorem box_mul_qf (hG : G.IsSymm) (hB : B.IsSymm) (hBG : B * G = 1) {f : MvPolynomial ι R} {n : ℕ} (h : f.IsHomogeneous n) :
    box B (f * qf G) = qf G * box B f + (2 * (Fintype.card ι : MvPolynomial ι R) + 4 * n) * f := by
  rw [box_mul hB, box_qf hG hBG, sum_pderiv_gr_qf hG hBG h]; ring

/-- `□(q^(m+1) f) = q^(m+1) □f + 2(m+1)(2m + 2n + D) q^m f` for `f` homogeneous of degree `n`. -/
theorem box_qf_pow_mul (hG : G.IsSymm) (hB : B.IsSymm) (hBG : B * G = 1) {f : MvPolynomial ι R} {n : ℕ} (h : f.IsHomogeneous n) (m : ℕ) :
    box B (qf G ^ (m + 1) * f) = qf G ^ (m + 1) * box B f
      + 2 * ((m : MvPolynomial ι R) + 1) * (2 * m + 2 * n + (Fintype.card ι : MvPolynomial ι R)) * (qf G ^ m * f) := by
  induction m with
  | zero => rw [zero_add, pow_one, mul_comm (qf G) f, box_mul_qf hG hB hBG h]; push_cast; ring
  | succ m ih =>
    have hh : (qf G ^ (m + 1) * f).IsHomogeneous (2 * (m + 1) + n) := ((qf_isHomogeneous G).pow _).mul h
    rw [show qf G ^ (m + 1 + 1) * f = qf G ^ (m + 1) * f * qf G by ring, box_mul_qf hG hB hBG hh, ih]; push_cast; ring

end ops

section field

variable {ι K : Type*} [Fintype ι] [Field K] {G B : Matrix ι ι K}

/-- The coefficients of `lift`: `a₀ = 1/c₀`, `aⱼ₊₁ = −aⱼ/cⱼ₊₁` with `cⱼ = 2(j+1)(D + 2r − 2j)`. -/
def liftCoeff (D r : ℕ) : ℕ → K
  | 0 => 1 / (2 * (D + 2 * r))
  | j + 1 => -liftCoeff D r j / (2 * (j + 2) * (D + 2 * r - 2 * (j + 1)))

/-- `Σⱼ aⱼ q^(j+1) □ʲH`, a right inverse of `□` on homogeneous polynomials of degree `r`. -/
noncomputable def lift (G B : Matrix ι ι K) (r : ℕ) (H : MvPolynomial ι K) : MvPolynomial ι K :=
  ∑ j ∈ range (r + 1), C (liftCoeff (Fintype.card ι) r j) * (qf G ^ (j + 1) * (box B)^[j] H)

theorem lift_isHomogeneous {H : MvPolynomial ι K} {r : ℕ} (h : H.IsHomogeneous r) : (lift G B r H).IsHomogeneous (r + 2) := by
  refine IsHomogeneous.sum _ _ _ fun j _ => ?_
  by_cases hj : r < 2 * j
  · rw [box_iterate_eq_zero h B hj, mul_zero, mul_zero]; exact isHomogeneous_zero _ _ _
  · have := (((qf_isHomogeneous G).pow (j + 1)).mul (box_iterate_isHomogeneous h B j)).C_mul (liftCoeff (Fintype.card ι) r j)
    rwa [show 2 * (j + 1) + (r - 2 * j) = r + 2 by omega] at this

/-- For `f` homogeneous of degree `n` with `□f = 0`: a field with divergence `f` and `□ = 0`, `(a x f − q B∇f)/Δ` with `a = D + 2n − 2`
and `Δ = a (D + n) − 2n`. For `D = 4`, `Δ = 2(n + 2)²`. -/
noncomputable def corr (G B : Matrix ι ι K) (n : ℕ) (f : MvPolynomial ι K) (i : ι) : MvPolynomial ι K :=
  let a : K := Fintype.card ι + 2 * n - 2
  C (1 / (a * (Fintype.card ι + n) - 2 * n)) * (C a * (X i * f) - qf G * gr B f i)

theorem corr_isHomogeneous {f : MvPolynomial ι K} {n : ℕ} (h : f.IsHomogeneous n) (i : ι) :
    (corr G B n f i).IsHomogeneous (n + 1) := by
  have h1 : (X i * f).IsHomogeneous (n + 1) := by have := (isHomogeneous_X K i).mul h; rwa [add_comm] at this
  have h2 : (qf G * gr B f i).IsHomogeneous (n + 1) := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h
      rw [gr, sum_eq_zero fun j _ => by rw [h, pderiv_C, mul_zero], mul_zero]; exact isHomogeneous_zero _ _ _
    · have := (qf_isHomogeneous G).mul (gr_isHomogeneous h B i); rwa [show 2 + (n - 1) = n + 1 by omega] at this
  exact ((h1.C_mul _).sub h2).C_mul _

variable [CharZero K]

theorem delta_ne_zero {D : ℕ} (hD : 3 ≤ D) (n : ℕ) : ((D : K) + 2 * n - 2) * (D + n) - 2 * n ≠ 0 := by
  obtain ⟨d, rfl⟩ : ∃ d, D = d + 3 := ⟨D - 3, by omega⟩
  have : (((d + 1 + 2 * n) * (d + 3 + n) - 2 * n : ℕ) : K) ≠ 0 := by
    refine Nat.cast_ne_zero.2 (Nat.sub_ne_zero_of_lt ?_)
    nlinarith [Nat.zero_le (d * n), Nat.zero_le (n * n), Nat.zero_le d, Nat.zero_le (d * d)]
  rw [Nat.cast_sub (by nlinarith [Nat.zero_le (d * n), Nat.zero_le (n * n), Nat.zero_le d, Nat.zero_le (d * d)])] at this
  push_cast at this ⊢
  intro h; apply this; rw [← h]; ring

variable [DecidableEq ι]

theorem box_lift (hG : G.IsSymm) (hB : B.IsSymm) (hBG : B * G = 1) (hD : 0 < Fintype.card ι) {H : MvPolynomial ι K} {r : ℕ}
    (h : H.IsHomogeneous r) : box B (lift G B r H) = H := by
  set D := Fintype.card ι with hDdef
  have key : ∀ N, N ≤ r + 1 → box B (∑ j ∈ range N, C (liftCoeff D r j) * (qf G ^ (j + 1) * (box B)^[j] H))
      = if N = 0 then 0 else H + C (liftCoeff D r (N - 1)) * (qf G ^ N * (box B)^[N] H) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      intro hN
      rw [sum_range_succ, map_add, ih (by omega), box_C_mul, ite_eq_right (Nat.succ_ne_zero N), Nat.add_sub_cancel]
      by_cases hN2 : r < 2 * N
      · rw [box_iterate_eq_zero h B hN2, box_iterate_eq_zero h B (show r < 2 * (N + 1) by omega)]
        have : N ≠ 0 := by omega
        simp [this]
      · have hh := box_iterate_isHomogeneous h B N
        rw [box_qf_pow_mul hG hB hBG hh, ← Function.iterate_succ_apply' (box B) N H]
        have hc : (2 * ((N : MvPolynomial ι K) + 1) * (2 * (N : MvPolynomial ι K) + 2 * ((r - 2 * N : ℕ) : MvPolynomial ι K) + (D : MvPolynomial ι K)))
            = C (2 * ((N : K) + 1) * (D + 2 * r - 2 * N)) := by
          rw [Nat.cast_sub (by omega)]; push_cast
          simp only [map_mul, map_add, map_sub, map_ofNat, map_natCast, map_one]; ring
        have hne : ((D : K) + 2 * r - 2 * N) ≠ 0 := by
          have : ((D + 2 * r - 2 * N : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
          rwa [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat] at this
        have hN1 : ((N : K) + 1) ≠ 0 := Nat.cast_add_one_ne_zero N
        rw [hc]
        rcases Nat.eq_zero_or_pos N with rfl | hpos
        · have h1 : (liftCoeff D r 0 : K) * (2 * (((0 : ℕ) : K) + 1) * (D + 2 * r - 2 * ((0 : ℕ) : K))) = 1 := by
            simp only [liftCoeff, Nat.cast_zero, mul_zero, sub_zero, zero_add, mul_one] at hne ⊢
            field_simp
          simp only [ite_true, zero_add, pow_zero, one_mul, Function.iterate_zero, id_eq, pow_one, Function.iterate_one]
          rw [mul_add, ← mul_assoc (C (liftCoeff D r 0)) (C _) H, ← C_mul, h1, C_1]; ring
        · obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
          have h1 : (liftCoeff D r (M + 1) : K) * (2 * (((M + 1 : ℕ) : K) + 1) * (D + 2 * r - 2 * ((M + 1 : ℕ) : K))) = -liftCoeff D r M := by
            have h2 : ((M : K) + 2) ≠ 0 := by have := hN1; push_cast at this; rwa [add_assoc, one_add_one_eq_two] at this
            push_cast at hne ⊢
            rw [liftCoeff, show (M : K) + 1 + 1 = M + 2 by ring]
            field_simp
          simp only [Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
          rw [mul_add, ← mul_assoc (C (liftCoeff D r (M + 1))) (C _), ← C_mul, h1, C_neg]; ring
  have := key (r + 1) le_rfl
  rw [ite_eq_right (Nat.succ_ne_zero r), box_iterate_eq_zero h B (show r < 2 * (r + 1) by omega), mul_zero, mul_zero, add_zero] at this
  exact this

theorem dv_corr (hG : G.IsSymm) (hBG : B * G = 1) (hB : B.IsSymm) (hD : 3 ≤ Fintype.card ι) {f : MvPolynomial ι K} {n : ℕ}
    (h : f.IsHomogeneous n) (hf : box B f = 0) : dv (corr G B n f) = f := by
  have hE := h.sum_X_mul_pderiv
  rw [nsmul_eq_mul] at hE
  have h1 : ∑ i, pderiv i (X i * f) = ((Fintype.card ι : MvPolynomial ι K) + (n : MvPolynomial ι K)) * f := by
    simp only [pderiv_mul, pderiv_X_self, one_mul, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, hE]; ring
  have h2 : ∑ i, pderiv i (qf G * gr B f i) = 2 * (n : MvPolynomial ι K) * f := by
    simp only [pderiv_mul, sum_add_distrib, ← mul_sum, ← box_eq_sum_gr, hf, mul_zero, add_zero]
    have := box_mul hB (qf G) f
    have h3 := box_mul hB f (qf G)
    rw [mul_comm f, this, hf] at h3
    rw [← sum_pderiv_gr_qf hG hBG h]
    have h4 : (2 : MvPolynomial ι K) * ∑ i, pderiv i (qf G) * gr B f i = 2 * ∑ i, pderiv i f * gr B (qf G) i := by linear_combination h3
    exact mul_left_cancel₀ two_ne_zero h4
  have h0 := delta_ne_zero (K := K) hD n
  set a : K := (Fintype.card ι : K) + 2 * n - 2 with ha
  have h5 : dv (corr G B n f) = C (1 / (a * (Fintype.card ι + n) - 2 * n)) *
      (C a * (∑ i, pderiv i (X i * f)) - ∑ i, pderiv i (qf G * gr B f i)) := by
    simp only [dv_apply, corr, pderiv_C_mul, map_sub, ← mul_sum, sum_sub_distrib, ← ha]
  have h6 : C a * (((Fintype.card ι : MvPolynomial ι K) + (n : MvPolynomial ι K)) * f) - 2 * (n : MvPolynomial ι K) * f
      = C (a * (Fintype.card ι + n) - 2 * n) * f := by
    simp only [map_sub, map_mul, map_add, map_natCast, map_ofNat]; ring
  rw [h5, h1, h2, h6, ← mul_assoc, ← C_mul, one_div_mul_cancel h0, C_1, one_mul]

theorem box_corr (hG : G.IsSymm) (hBG : B * G = 1) (hB : B.IsSymm) {f : MvPolynomial ι K} {n : ℕ}
    (h : f.IsHomogeneous n) (hf : box B f = 0) (i : ι) : box B (corr G B n f i) = 0 := by
  have h1 : box B (X i * f) = 2 * gr B f i := by
    rw [box_mul hB, hf, box_X, mul_zero, mul_zero, zero_add, zero_add]
    congr 1
    rw [Finset.sum_eq_single i (fun j _ hj => by rw [pderiv_X_of_ne hj.symm, zero_mul]) (by simp), pderiv_X_self, one_mul]
  have h2 : box B (qf G * gr B f i) = 2 * C ((Fintype.card ι : K) + 2 * n - 2) * gr B f i := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h
      rw [show gr B f i = 0 from sum_eq_zero fun j _ => by rw [h, pderiv_C, mul_zero]]; simp
    · have hg0 : box B (gr B f i) = 0 := by rw [box_gr, hf]; simp [gr]
      rw [mul_comm (qf G), box_mul_qf hG hB hBG (gr_isHomogeneous h B i), hg0, mul_zero, zero_add, Nat.cast_sub hn]
      simp only [map_sub, map_mul, map_add, map_natCast, map_ofNat, Nat.cast_one]; ring
  simp only [corr]
  rw [box_C_mul, map_sub, box_C_mul, h1, h2]; ring

/-- The projection of the homogeneous fields of degree `e` onto those with `div = 0` and `□ = 0`: first `W′ = W − lift(□W)`, then
`W′ − corr(div W′)`. -/
noncomputable def proj (G B : Matrix ι ι K) (e : ℕ) (W : ι → MvPolynomial ι K) (i : ι) : MvPolynomial ι K :=
  W i - lift G B (e - 2) (box B (W i)) - corr G B (e - 1) (dv fun j => W j - lift G B (e - 2) (box B (W j))) i

section proj

variable {W : ι → MvPolynomial ι K} {e : ℕ}

omit [CharZero K] [DecidableEq ι] in
theorem sub_lift_isHomogeneous (hW : ∀ i, (W i).IsHomogeneous e) (i : ι) :
    (W i - lift G B (e - 2) (box B (W i))).IsHomogeneous e := by
  refine (hW i).sub ?_
  by_cases he : e < 2
  · rw [box_eq_zero_of_lt (hW i) he, lift, sum_eq_zero fun j _ => by rw [iterate_map_zero, mul_zero, mul_zero]]
    exact isHomogeneous_zero _ _ _
  · have := lift_isHomogeneous (G := G) (B := B) ((hW i).box B)
    rwa [show e - 2 + 2 = e by omega] at this

theorem box_sub_lift (hG : G.IsSymm) (hB : B.IsSymm) (hBG : B * G = 1) (hD : 0 < Fintype.card ι) (hW : ∀ i, (W i).IsHomogeneous e)
    (i : ι) : box B (W i - lift G B (e - 2) (box B (W i))) = 0 := by
  rw [map_sub, box_lift hG hB hBG hD ((hW i).box B), sub_self]

omit [DecidableEq ι] in
theorem proj_isHomogeneous (hW : ∀ i, (W i).IsHomogeneous e) (i : ι) : (proj G B e W i).IsHomogeneous e := by
  refine (sub_lift_isHomogeneous hW i).sub ?_
  have h := corr_isHomogeneous (G := G) (B := B) (dv_isHomogeneous (sub_lift_isHomogeneous (G := G) (B := B) hW)) i
  rcases Nat.eq_zero_or_pos e with rfl | he
  · have h0 : dv (fun j => W j - lift G B (0 - 2) (box B (W j))) = 0 := by
      rw [dv_apply]
      refine sum_eq_zero fun j _ => ?_
      have h1 := sub_lift_isHomogeneous (G := G) (B := B) hW j
      rw [← totalDegree_zero_iff_isHomogeneous, totalDegree_eq_zero_iff_eq_C] at h1
      rw [h1, pderiv_C]
    rw [h0]; simp [corr, gr, isHomogeneous_zero]
  · rwa [show e - 1 + 1 = e by omega] at h

/-- The projection has divergence zero. -/
theorem dv_proj (hG : G.IsSymm) (hB : B.IsSymm) (hBG : B * G = 1) (hD : 3 ≤ Fintype.card ι) (hW : ∀ i, (W i).IsHomogeneous e) :
    dv (proj G B e W) = 0 := by
  have h := dv_corr hG hBG hB hD (dv_isHomogeneous (sub_lift_isHomogeneous (G := G) (B := B) hW))
    (by rw [box_dv]; simp only [box_sub_lift hG hB hBG (by omega) hW]; simp [dv_apply])
  have e1 : proj G B e W = (fun j => W j - lift G B (e - 2) (box B (W j)))
      - corr G B (e - 1) (dv fun j => W j - lift G B (e - 2) (box B (W j))) := rfl
  rw [e1, map_sub, h, sub_self]

/-- The projection has `□ = 0`. -/
theorem box_proj (hG : G.IsSymm) (hB : B.IsSymm) (hBG : B * G = 1) (hD : 3 ≤ Fintype.card ι) (hW : ∀ i, (W i).IsHomogeneous e) (i : ι) :
    box B (proj G B e W i) = 0 := by
  rw [proj, map_sub, box_sub_lift hG hB hBG (by omega) hW, box_corr hG hBG hB
    (dv_isHomogeneous (sub_lift_isHomogeneous (G := G) (B := B) hW))
    (by rw [box_dv]; simp only [box_sub_lift hG hB hBG (by omega) hW]; simp [dv_apply]), sub_self]

end proj

omit [CharZero K] [DecidableEq ι] in
/-- The projection leaves a field with `div = 0` and `□ = 0` unchanged. -/
theorem proj_eq_self {W : ι → MvPolynomial ι K} (e : ℕ) (h1 : dv W = 0) (h2 : ∀ i, box B (W i) = 0) : proj G B e W = W := by
  have h3 : lift G B (e - 2) (0 : MvPolynomial ι K) = 0 := sum_eq_zero fun j _ => by rw [iterate_map_zero, mul_zero, mul_zero]
  funext i
  simp only [proj, h2, h3, sub_zero]
  rw [show dv (fun j => W j) = 0 from h1]; simp [corr, gr]

omit [CharZero K] [DecidableEq ι] in
theorem isLinearMap_proj (e : ℕ) : IsLinearMap K (proj G B e) := by
  have hl : ∀ r, IsLinearMap K (lift G B r) := fun r => by
    refine ⟨fun p s => ?_, fun c p => ?_⟩
    · simp only [lift, iterate_map_add, mul_add, sum_add_distrib]
    · simp only [lift, smul_eq_C_mul, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      have : ∀ j, (box B)^[j] (C c * p) = C c * (box B)^[j] p := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih => rw [Function.iterate_succ_apply', ih, box_C_mul, Function.iterate_succ_apply']
      rw [this]; ring
  have hc : ∀ n i, IsLinearMap K fun f => corr G B n f i := fun n i => by
    refine ⟨fun p s => ?_, fun c p => ?_⟩
    · simp only [corr, gr, map_add, mul_add, sum_add_distrib]; ring
    · simp only [corr, gr, smul_eq_C_mul, pderiv_C_mul, mul_sum, mul_sub]
      congr 1
      · ring
      · exact sum_congr rfl fun j _ => by ring
  have hd : ∀ W W' : ι → MvPolynomial ι K, (fun j => (W + W') j - lift G B (e - 2) (box B ((W + W') j)))
      = (fun j => W j - lift G B (e - 2) (box B (W j))) + fun j => W' j - lift G B (e - 2) (box B (W' j)) := fun W W' => by
    funext j; simp only [Pi.add_apply, map_add, (hl _).map_add]; ring
  have hs : ∀ (c : K) (W : ι → MvPolynomial ι K), (fun j => (c • W) j - lift G B (e - 2) (box B ((c • W) j)))
      = c • fun j => W j - lift G B (e - 2) (box B (W j)) := fun c W => by
    funext j; simp only [Pi.smul_apply, map_smul, (hl _).map_smul, smul_sub]
  refine ⟨fun W W' => ?_, fun c W => ?_⟩
  · funext i
    simp only [proj, Pi.add_apply]
    have h1 := congrFun (hd W W') i
    simp only [Pi.add_apply] at h1 
    have h2 := hd W W'
    simp only [Pi.add_apply] at h2
    rw [h1, h2, map_add, (hc _ i).map_add]; ring
  · funext i
    simp only [proj, Pi.smul_apply]
    have h1 := congrFun (hs c W) i
    simp only [Pi.smul_apply] at h1
    have h2 := hs c W
    simp only [Pi.smul_apply] at h2
    rw [h1, h2, map_smul, (hc _ i).map_smul]; exact (smul_sub _ _ _).symm

/-- For `w` homogeneous of degree `n + 1` and `T` homogeneous of degree `n`: a homogeneous field `U` of degree `n + 2` with `div U = w` and
`□U = T` exists if and only if `□w = div T`. -/
theorem exists_dv_box_iff (hG : G.IsSymm) (hB : B.IsSymm) (hBG : B * G = 1) (hD : 3 ≤ Fintype.card ι) {w : MvPolynomial ι K}
    {T : ι → MvPolynomial ι K} {n : ℕ} (hw : w.IsHomogeneous (n + 1)) (hT : ∀ i, (T i).IsHomogeneous n) :
    (∃ U : ι → MvPolynomial ι K, (∀ i, (U i).IsHomogeneous (n + 2)) ∧ dv U = w ∧ ∀ i, box B (U i) = T i) ↔ box B w = dv T := by
  constructor
  · rintro ⟨U, -, rfl, h⟩
    rw [box_dv]; simp only [h]
  · intro h
    have hL : ∀ i, (lift G B n (T i)).IsHomogeneous (n + 2) := fun i => lift_isHomogeneous (hT i)
    have hbL : ∀ i, box B (lift G B n (T i)) = T i := fun i => box_lift hG hB hBG (by omega) (hT i)
    have hf : (w - dv fun i => lift G B n (T i)).IsHomogeneous (n + 1) := hw.sub (dv_isHomogeneous hL)
    have hbf : box B (w - dv fun i => lift G B n (T i)) = 0 := by rw [map_sub, box_dv, h]; simp only [hbL]; exact sub_self _
    refine ⟨(fun i => lift G B n (T i)) + corr G B (n + 1) (w - dv fun i => lift G B n (T i)), fun i => ?_, ?_, fun i => ?_⟩
    · exact (hL i).add (corr_isHomogeneous hf i)
    · rw [map_add, dv_corr hG hBG hB hD hf hbf]; ring
    · rw [Pi.add_apply, map_add, hbL, box_corr hG hBG hB hf hbf, add_zero]

end field

end EinsteinCore.Wave
