import EinsteinFormal.Core.ChartAlgebra

/-!
# Scaling the variables, and base change of the operators

`sc c` is `p(x) ↦ p(c x)`; `tail a p t` is the part of `p(t x)` of degree at least `a`, divided by `t^a`, over any real algebra. The operators
of `EinsteinFormal.Core.ChartAlgebra` commute with a change of the coefficient ring.
-/

namespace EinsteinCore.Wave

open MvPolynomial Finset

/-! ## Scaling the variables -/

section scale

variable {ι : Type*}

/-- `p(x) ↦ p(c x)`. -/
noncomputable def sc (c : ℝ) : MvPolynomial ι ℝ →ₐ[ℝ] MvPolynomial ι ℝ := aeval fun i => C c * X i

theorem sc_C (c a : ℝ) : sc (ι := ι) c (C a) = C a := by simp [sc]

theorem sc_X (c : ℝ) (i : ι) : sc c (X i) = C c * X i := by simp [sc]

theorem coeff_sc (c : ℝ) (p : MvPolynomial ι ℝ) (m : ι →₀ ℕ) : (sc c p).coeff m = c ^ m.degree * p.coeff m := by
  classical
  induction p using MvPolynomial.induction_on generalizing m with
  | C a => rw [sc_C, coeff_C]; split_ifs with h
           · rw [h]; simp
           · rw [mul_zero]
  | add p r hp hr => rw [map_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, add_apply, add_apply, hp, hr]; ring
  | mul_X p i hp =>
    rw [map_mul, sc_X, show sc c p * (C c * X i) = C c * (sc c p * X i) by ring, coeff_C_mul, coeff_mul_X', coeff_mul_X']
    split_ifs with h
    · rw [hp]
      have h1 : (m - Finsupp.single i 1).degree + 1 = m.degree := by
        have h2 : m - Finsupp.single i 1 + Finsupp.single i 1 = m :=
          tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 h)))
        have h3 := congrArg Finsupp.degree h2
        rwa [map_add Finsupp.degree, Finsupp.degree_single] at h3
      rw [← h1, pow_succ]; ring
    · ring

theorem sc_inv_sc {c : ℝ} (hc : c ≠ 0) (p : MvPolynomial ι ℝ) : sc c⁻¹ (sc c p) = p := by
  ext m; rw [coeff_sc, coeff_sc, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hc, one_pow, one_mul]

theorem pderiv_sc (c : ℝ) (i : ι) (p : MvPolynomial ι ℝ) : pderiv i (sc c p) = C c * sc c (pderiv i p) := by
  ext m
  rw [coeff_pderiv, coeff_sc, coeff_C_mul, coeff_sc, coeff_pderiv, map_add Finsupp.degree, Finsupp.degree_single, pow_succ]; ring

theorem sc_mem_ordI (c : ℝ) {a : ℕ} {p : MvPolynomial ι ℝ} (h : p ∈ ordI ι ℝ a) : sc c p ∈ ordI ι ℝ a := fun m hm => by
  rw [coeff_sc, h m hm, mul_zero]

variable {R S : Type*} [CommRing R] [Algebra ℝ R] [CommRing S] [Algebra ℝ S]

/-- `Σ_{d ≥ a} t^(d−a) p_d`, the part of `p(t x)` of degree at least `a`, divided by `t^a`. -/
noncomputable def tail (a : ℕ) (p : MvPolynomial ι ℝ) (t : R) : MvPolynomial ι R :=
  ∑ d ∈ range (p.totalDegree + 1), if a ≤ d then C (t ^ (d - a)) * MvPolynomial.map (algebraMap ℝ R) (homogeneousComponent d p) else 0

theorem coeff_tail (a : ℕ) (p : MvPolynomial ι ℝ) (t : R) (m : ι →₀ ℕ) :
    (tail a p t).coeff m = if a ≤ m.degree then t ^ (m.degree - a) * algebraMap ℝ R (p.coeff m) else 0 := by
  have e : ∀ d, (if a ≤ d then C (t ^ (d - a)) * MvPolynomial.map (algebraMap ℝ R) (homogeneousComponent d p) else 0 : MvPolynomial ι R).coeff m
      = if m.degree = d then (if a ≤ m.degree then t ^ (m.degree - a) * algebraMap ℝ R (p.coeff m) else 0) else 0 := by
    intro d
    split_ifs with h1 h2 h3 h4 h5 <;> first
      | rfl
      | (rw [coeff_C_mul, coeff_map, coeff_homogeneousComponent]; simp_all)
      | (exfalso; omega)
  rw [tail, coeff_sum, sum_congr rfl fun d _ => e d, sum_ite_eq]
  split_ifs with h1 h2 h2
  · rfl
  · rfl
  · rw [coeff_eq_zero_of_totalDegree_lt, map_zero, mul_zero]
    rw [mem_range] at h1; have : p.totalDegree < m.degree := by omega
    rwa [Finsupp.degree_apply] at this
  · rfl

theorem tail_mem (a : ℕ) (p : MvPolynomial ι ℝ) (t : R) : tail a p t ∈ ordI ι R a := fun m hm => by
  rw [coeff_tail, ite_eq_right (by omega)]

theorem map_tail (f : R →ₐ[ℝ] S) (a : ℕ) (p : MvPolynomial ι ℝ) (t : R) : MvPolynomial.map (f : R →+* S) (tail a p t) = tail a p (f t) := by
  ext m
  rw [coeff_map, coeff_tail, coeff_tail]
  split_ifs
  · simp
  · simp

end scale

/-! ## Base change of the operators -/

section baseChange

variable {ι R S : Type*} [Fintype ι] [CommRing R] [CommRing S] (f : R →+* S)

theorem map_dv (W : ι → MvPolynomial ι R) : MvPolynomial.map f (dv W) = dv fun i => MvPolynomial.map f (W i) := by
  simp only [dv_apply, map_sum, pderiv_map]

theorem map_box (B : Matrix ι ι R) (p : MvPolynomial ι R) : MvPolynomial.map f (box B p) = box (B.map f) (MvPolynomial.map f p) := by
  simp only [box_apply, map_sum, map_mul, map_C, pderiv_map, Matrix.map_apply]

theorem map_trForm (V W : ι → MvPolynomial ι R) :
    MvPolynomial.map f (trForm V W) = trForm (fun i => MvPolynomial.map f (V i)) fun i => MvPolynomial.map f (W i) := by
  simp only [trForm, map_sum, map_mul, pderiv_map]

theorem map_det_DM (F : Fin 4 → MvPolynomial (Fin 4) R) :
    MvPolynomial.map f (DM F).det = (DM fun i => MvPolynomial.map f (F i)).det := by
  rw [RingHom.map_det]; congr 1; ext1 i j
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, DM_apply, pderiv_map]

theorem map_harmOp (F : Fin 4 → MvPolynomial (Fin 4) R) (b : Fin 4 → Fin 4 → MvPolynomial (Fin 4) R) (H : Fin 4 → MvPolynomial (Fin 4) R)
    (i : Fin 4) : MvPolynomial.map f (harmOp F b H i)
      = harmOp (fun i => MvPolynomial.map f (F i)) (fun j l => MvPolynomial.map f (b j l)) (fun l => MvPolynomial.map f (H l)) i := by
  simp only [harmOp, map_sub, map_sum, map_mul, pderiv_map]

variable {J : Type*} [Fintype J]

theorem trForm_add_left (V V' W : ι → MvPolynomial ι R) : trForm (fun i => V i + V' i) W = trForm V W + trForm V' W := by
  simp only [trForm, map_add, add_mul, sum_add_distrib]

theorem trForm_sum_left (a : J → R) (V : J → ι → MvPolynomial ι R) (W : ι → MvPolynomial ι R) :
    trForm (fun i => ∑ j, C (a j) * V j i) W = ∑ j, C (a j) * trForm (V j) W := by
  have e : ∀ x y, pderiv y (∑ j, C (a j) * V j x) * pderiv x (W y) = ∑ j, C (a j) * (pderiv y (V j x) * pderiv x (W y)) := fun x y => by
    rw [map_sum, sum_mul]; exact sum_congr rfl fun j _ => by rw [pderiv_C_mul, mul_assoc]
  calc _ = ∑ x, ∑ y, ∑ j, C (a j) * (pderiv y (V j x) * pderiv x (W y)) := sum_congr rfl fun x _ => sum_congr rfl fun y _ => e x y
    _ = ∑ x, ∑ j, ∑ y, C (a j) * (pderiv y (V j x) * pderiv x (W y)) := sum_congr rfl fun x _ => sum_comm
    _ = _ := by rw [sum_comm]; simp only [trForm, mul_sum]

theorem trForm_family (a : J → R) (V0 : ι → MvPolynomial ι R) (V : J → ι → MvPolynomial ι R) :
    trForm (fun i => V0 i + ∑ j, C (a j) * V j i) (fun i => V0 i + ∑ j, C (a j) * V j i)
      = trForm V0 V0 + 2 * ∑ j, C (a j) * trForm V0 (V j) + ∑ i, ∑ j, C (a i) * C (a j) * trForm (V i) (V j) := by
  have h1 : ∀ W, trForm W (fun i => V0 i + ∑ j, C (a j) * V j i) = trForm W V0 + ∑ j, C (a j) * trForm W (V j) := fun W => by
    rw [trForm_comm, trForm_add_left, trForm_sum_left, trForm_comm]
    congr 1; exact sum_congr rfl fun j _ => by rw [trForm_comm]
  rw [trForm_add_left, trForm_sum_left, h1]
  have h2 : ∑ i, C (a i) * trForm (V i) (fun i => V0 i + ∑ j, C (a j) * V j i)
      = ∑ j, C (a j) * trForm V0 (V j) + ∑ i, ∑ j, C (a i) * C (a j) * trForm (V i) (V j) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [h1, mul_add, mul_sum, trForm_comm (V i) V0]
    congr 1; exact sum_congr rfl fun j _ => by rw [mul_assoc]
  rw [h2, two_mul]; abel

end baseChange

/-! ## The theorem -/

/-- The exponents of degree `a, …, b`. -/
noncomputable def mon (a b : ℕ) : Finset (Fin 4 →₀ ℕ) := (Icc a b).biUnion fun d => finsuppAntidiag univ d

theorem mem_mon {a b : ℕ} {m : Fin 4 →₀ ℕ} : m ∈ mon a b ↔ a ≤ m.degree ∧ m.degree ≤ b := by
  simp only [mon, mem_biUnion, mem_finsuppAntidiag, mem_Icc, subset_univ, and_true, ← Finsupp.degree_eq_sum]
  constructor
  · rintro ⟨d, hd, rfl⟩; exact hd
  · intro h; exact ⟨_, h, rfl⟩

theorem chartF_sub_mem {V U A3 A4 : Fin 4 → MvPolynomial (Fin 4) ℝ} {k : ℝ} (hV : ∀ i, V i ∈ ordI (Fin 4) ℝ 3)
    (hU : ∀ i, U i ∈ ordI (Fin 4) ℝ 5) (h3 : ∀ i, A3 i ∈ ordI (Fin 4) ℝ 3) (h4 : ∀ i, A4 i ∈ ordI (Fin 4) ℝ 3) (i : Fin 4) :
    chartF k V U A3 A4 i - X i ∈ ordI (Fin 4) ℝ 3 := by
  rw [show chartF k V U A3 A4 i - X i = C k * V i + C k ^ 2 * (A3 i + U i) + C k ^ 3 * A4 i by rw [chartF]; ring]
  exact Ideal.add_mem _ (Ideal.add_mem _ (Ideal.mul_mem_left _ _ (hV i))
    (Ideal.mul_mem_left _ _ (Ideal.add_mem _ (h3 i) (ordI_mono (by omega) (hU i))))) (Ideal.mul_mem_left _ _ (h4 i))

theorem trForm_mem {R : Type*} [CommRing R] {V W : Fin 4 → MvPolynomial (Fin 4) R} (hV : ∀ i, V i ∈ ordI (Fin 4) R 3)
    (hW : ∀ i, W i ∈ ordI (Fin 4) R 3) : trForm V W ∈ ordI (Fin 4) R 4 :=
  Ideal.sum_mem _ fun i _ => Ideal.sum_mem _ fun j _ =>
    mul_mem_ordI (by omega) (pderiv_mem_ordI le_rfl (hV i) j) (pderiv_mem_ordI le_rfl (hW j) i)

theorem dv_mem {R : Type*} [CommRing R] {a : ℕ} {W : Fin 4 → MvPolynomial (Fin 4) R} (hW : ∀ i, W i ∈ ordI (Fin 4) R (a + 1)) :
    dv W ∈ ordI (Fin 4) R a := by
  rw [dv_apply]; exact Ideal.sum_mem _ fun i _ => pderiv_mem_ordI le_rfl (hW i) i

theorem box_mem {R : Type*} [CommRing R] {a : ℕ} (B : Matrix (Fin 4) (Fin 4) R) {p : MvPolynomial (Fin 4) R}
    (hp : p ∈ ordI (Fin 4) R (a + 2)) : box B p ∈ ordI (Fin 4) R a := by
  rw [box_apply]
  exact Ideal.sum_mem _ fun i _ => Ideal.sum_mem _ fun j _ =>
    Ideal.mul_mem_left _ _ (pderiv_mem_ordI le_rfl (pderiv_mem_ordI (b := a + 1) le_rfl hp j) i)

theorem sc_sigma {σ : MvPolynomial (Fin 4) ℝ} (hσ : σ - 1 ∈ ordI (Fin 4) ℝ 2) (k : ℝ) :
    1 + C k ^ 2 * homogeneousComponent 2 σ + C k ^ 3 * homogeneousComponent 3 σ + C k ^ 4 * tail 4 σ k = sc k σ := by
  ext m
  have h := hσ m
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, add_apply, sub_apply, ← C_pow, coeff_C_mul, coeff_homogeneousComponent,
    coeff_tail, coeff_sc, coeff_one, Algebra.algebraMap_self, RingHom.id_apply] at h ⊢
  rcases Nat.lt_or_ge m.degree 4 with h4 | h4
  · rcases Nat.lt_or_ge m.degree 2 with h2 | h2
    · have h5 := h h2
      rcases Nat.eq_zero_or_pos m.degree with h0 | h0
      · have hm : m = 0 := (Finsupp.degree_eq_zero_iff m).1 h0
        simp only [hm, ite_true] at h5 ⊢
        norm_num; linarith
      · have hm : ¬ m = 0 := fun h => by rw [h] at h0; simp at h0
        have h1 : m.degree = 1 := by omega
        simp only [h1, hm, ite_false, sub_zero] at h5 ⊢
        rw [h5]; norm_num
    · have hm : ¬ m = 0 := fun h => by rw [h] at h2; simp at h2
      interval_cases h6 : m.degree <;> simp [hm]
  · have hm : ¬ m = 0 := fun h => by rw [h] at h4; simp at h4
    obtain ⟨e, he⟩ : ∃ e, m.degree = e + 4 := ⟨m.degree - 4, by omega⟩
    rw [he]; simp [hm, pow_add]; ring

theorem sc_b {b : MvPolynomial (Fin 4) ℝ} {β : ℝ} (hb : b - C β ∈ ordI (Fin 4) ℝ 2) (k : ℝ) : C β + C k ^ 2 * tail 2 b k = sc k b := by
  ext m
  have h := hb m
  simp only [AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_sub, add_apply, sub_apply, ← C_pow, coeff_C_mul,
    coeff_tail, coeff_sc, coeff_C, Algebra.algebraMap_self, RingHom.id_apply] at h ⊢
  rcases Nat.lt_or_ge m.degree 2 with h2 | h2
  · have h5 := h h2
    rw [ite_eq_right (show ¬ 2 ≤ m.degree by omega)]
    rcases Nat.eq_zero_or_pos m.degree with h0 | h0
    · rw [h0]; linarith
    · have hm : ¬ m = 0 := fun h => by rw [h] at h0; simp at h0
      rw [ite_eq_right hm] at h5 ⊢
      rw [show b.coeff m = 0 by linarith]; simp
  · have hm : ¬ m = 0 := fun h => by rw [h] at h2; simp at h2
    obtain ⟨e, he⟩ : ∃ e, m.degree = e + 2 := ⟨m.degree - 2, by omega⟩
    rw [he]; simp [hm, pow_add]; ring

theorem sc_H {H : MvPolynomial (Fin 4) ℝ} (hH : H ∈ ordI (Fin 4) ℝ 1) (k : ℝ) :
    C k ^ 2 * homogeneousComponent 1 H + C k ^ 3 * homogeneousComponent 2 H + C k ^ 4 * tail 3 H k = C k * sc k H := by
  ext m
  have h := hH m
  simp only [AddMonoidAlgebra.coeff_add, add_apply, ← C_pow, coeff_C_mul, coeff_homogeneousComponent,
    coeff_tail, coeff_sc, Algebra.algebraMap_self, RingHom.id_apply] at h ⊢
  rcases Nat.lt_or_ge m.degree 3 with h3 | h3
  · interval_cases h6 : m.degree
    · rw [h (by omega)]; simp
    · simp; ring
    · simp; ring
  · obtain ⟨e, he⟩ : ∃ e, m.degree = e + 3 := ⟨m.degree - 3, by omega⟩
    rw [he]; simp [pow_add]; ring

/-- Undoing the scale: `F(x) = k Φ(x/k)` solves the two equations for `(σ, b, H)` up to the factors `1`, `1/k` if `Φ` solves them for
`(σ(kx), b(kx), k H(kx))`. -/
theorem det_unscale {k : ℝ} (hk : k ≠ 0) (Φ : Fin 4 → MvPolynomial (Fin 4) ℝ) :
    (DM fun i => C k * sc k⁻¹ (Φ i)).det = sc k⁻¹ (DM Φ).det := by
  have hc : (C k * C k⁻¹ : MvPolynomial (Fin 4) ℝ) = 1 := by rw [← C_mul, mul_inv_cancel₀ hk, C_1]
  rw [AlgHom.map_det]
  congr 1; ext1 i j
  rw [DM_apply, pderiv_C_mul, pderiv_sc, ← mul_assoc, hc, one_mul]; rfl

theorem harmOp_unscale {k : ℝ} (hk : k ≠ 0) (Φ : Fin 4 → MvPolynomial (Fin 4) ℝ) (b : Fin 4 → Fin 4 → MvPolynomial (Fin 4) ℝ)
    (H : Fin 4 → MvPolynomial (Fin 4) ℝ) (i : Fin 4) : harmOp (fun i => C k * sc k⁻¹ (Φ i)) b H i
      = C k⁻¹ * sc k⁻¹ (harmOp Φ (fun j l => sc k (b j l)) (fun l => C k * sc k (H l)) i) := by
  have hc : (C k * C k⁻¹ : MvPolynomial (Fin 4) ℝ) = 1 := by rw [← C_mul, mul_inv_cancel₀ hk, C_1]
  have h1 : ∀ l, pderiv l (C k * sc k⁻¹ (Φ i)) = sc k⁻¹ (pderiv l (Φ i)) := fun l => by
    rw [pderiv_C_mul, pderiv_sc, ← mul_assoc, hc, one_mul]
  have h2 : ∑ j, ∑ l, b j l * pderiv j (pderiv l (C k * sc k⁻¹ (Φ i)))
      = C k⁻¹ * sc k⁻¹ (∑ j, ∑ l, sc k (b j l) * pderiv j (pderiv l (Φ i))) := by
    rw [map_sum, mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_sum, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [h1, pderiv_sc, map_mul, sc_inv_sc hk]; ring
  have h3 : ∑ l, H l * pderiv l (C k * sc k⁻¹ (Φ i)) = C k⁻¹ * sc k⁻¹ (∑ l, C k * sc k (H l) * pderiv l (Φ i)) := by
    rw [map_sum, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [h1, map_mul, map_mul, sc_inv_sc hk, sc_C]
    linear_combination (-(H l * sc k⁻¹ (pderiv l (Φ i)))) * hc
  rw [harmOp, h2, h3, harmOp, map_sub, mul_sub]

end EinsteinCore.Wave
