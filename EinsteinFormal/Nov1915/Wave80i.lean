import EinsteinFormal.Core.QuadraticFixedPoint
import EinsteinFormal.Core.ChartAlgebra

/-!
# Lemmas for leg 80i: residual fields

Multiplying B by c ≠ 0 keeps a field residual, multiplies `pairing` by c, and so keeps the vanishing of `pairing B V V` in the degrees 2, …, n
and `PairingOnto` (`Residual.smul`, `pairing_smul`, `pairingOnto_smul`). For symmetric B, a residual V₀ and an approximate right inverse S with
values in the residual fields, under all the hypotheses of `exists_exact`, including `hπ`, give a residual V whose `pairing B V V` vanishes in
the degrees 2, …, n and which satisfies `PairingOnto`. For B = diag(−1, −1, −1, 1) the sum `V4` of four plane waves is residual and has these
two properties for n = 2 (`V4_residual`, `V4_pairing`, `V4_onto`).
-/

namespace EinsteinCore.Wave

open MvPolynomial Finset

section Scale

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem box_smul (c : ℝ) (B : Matrix ι ι ℝ) (p : MvPolynomial ι ℝ) : box (c • B) p = C c * box B p := by
  simp only [box_apply, Matrix.smul_apply, smul_eq_mul, map_mul, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

omit [DecidableEq ι] in
theorem pairing_smul (c : ℝ) (B : Matrix ι ι ℝ) (V W : ι → MvPolynomial ι ℝ) : pairing (c • B) V W = C c * pairing B V W := by
  simp only [pairing, Matrix.smul_apply, smul_eq_mul, map_mul, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring

omit [DecidableEq ι] in
theorem Residual.smul {B : Matrix ι ι ℝ} {V : ι → MvPolynomial ι ℝ} (h : Residual B V) (c : ℝ) : Residual (c • B) V :=
  ⟨h.1, h.2.1, fun i => by rw [box_smul, h.2.2 i, mul_zero]⟩

omit [DecidableEq ι] in
theorem pairingOnto_smul {B : Matrix ι ι ℝ} {V : ι → MvPolynomial ι ℝ} {n : ℕ} (h : PairingOnto B n V) {c : ℝ} (hc : c ≠ 0) :
    PairingOnto (c • B) n V := fun p => by
  obtain ⟨W, hW, h1⟩ := h (C c⁻¹ * p)
  refine ⟨W, hW.smul c, fun m m1 m2 => ?_⟩
  rw [pairing_smul, coeff_C_mul, h1 m m1 m2, coeff_C_mul, ← mul_assoc, mul_inv_cancel₀ hc, one_mul]

omit [DecidableEq ι] in
theorem residual_add {B : Matrix ι ι ℝ} {V W : ι → MvPolynomial ι ℝ} (hV : Residual B V) (hW : Residual B W) : Residual B (V + W) :=
  ⟨fun i => Ideal.add_mem _ (hV.1 i) (hW.1 i), by rw [map_add, hV.2.1, hW.2.1, add_zero],
    fun i => by rw [Pi.add_apply, map_add, hV.2.2, hW.2.2, add_zero]⟩

omit [DecidableEq ι] in
theorem residual_const {B : Matrix ι ι ℝ} {V : ι → MvPolynomial ι ℝ} (hV : Residual B V) (c : ℝ) : Residual B (c • V) :=
  ⟨fun i => by rw [Pi.smul_apply, smul_eq_C_mul]; exact Ideal.mul_mem_left _ _ (hV.1 i), by rw [map_smul, hV.2.1, smul_zero],
    fun i => by rw [Pi.smul_apply, map_smul, hV.2.2, smul_zero]⟩

omit [DecidableEq ι] in
theorem residual_sum {B : Matrix ι ι ℝ} {κ : Type*} (s : Finset κ) {V : κ → ι → MvPolynomial ι ℝ} (hV : ∀ k ∈ s, Residual B (V k)) :
    Residual B (∑ k ∈ s, V k) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun i => by simp, by simp, fun i => by simp⟩
  | insert k s hk ih =>
    rw [sum_insert hk]
    exact residual_add (hV k (mem_insert_self k s)) (ih fun j hj => hV j (mem_insert_of_mem hj))

omit [DecidableEq ι] in
/-- The pairing as a bilinear map. -/
noncomputable def pairL (B : Matrix ι ι ℝ) : (ι → MvPolynomial ι ℝ) →ₗ[ℝ] (ι → MvPolynomial ι ℝ) →ₗ[ℝ] MvPolynomial ι ℝ :=
  LinearMap.mk₂ ℝ (pairing B)
    (fun V V' W => by simp only [pairing, Pi.add_apply, map_add, add_mul, sum_add_distrib, mul_add])
    (fun c V W => by
      simp only [pairing, Pi.smul_apply, smul_eq_C_mul, pderiv_C_mul, mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring)
    (fun V W W' => by simp only [pairing, Pi.add_apply, map_add, sum_add_distrib, mul_add])
    (fun c V W => by
      simp only [pairing, Pi.smul_apply, smul_eq_C_mul, pderiv_C_mul, mul_sum]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring)

omit [DecidableEq ι] in
theorem pairL_apply (B : Matrix ι ι ℝ) (V W : ι → MvPolynomial ι ℝ) : pairL B V W = pairing B V W := rfl

omit [DecidableEq ι] in
theorem pairing_comm {B : Matrix ι ι ℝ} (hB : B.IsSymm) (V W : ι → MvPolynomial ι ℝ) : pairing B V W = pairing B W V := by
  unfold pairing
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sum_comm, hB.apply]
  exact congrArg _ (sum_congr rfl fun k _ => sum_congr rfl fun l _ => mul_comm _ _)

omit [DecidableEq ι] in
/-- From an approximate field and an approximate right inverse to a field with the two properties. -/
theorem exists_exact {B : Matrix ι ι ℝ} (hB : B.IsSymm) {n : ℕ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    (π : MvPolynomial ι ℝ →ₗ[ℝ] Y) (hπ : ∀ p, π p = 0 → ∀ m : ι →₀ ℕ, 2 ≤ m.degree → m.degree ≤ n → p.coeff m = 0)
    (V₀ : ι → MvPolynomial ι ℝ) (S : Y →ₗ[ℝ] (ι → MvPolynomial ι ℝ)) {r ε K R : ℝ} (hV : Residual B V₀) (hS : ∀ y, Residual B (S y))
    (ε0 : 0 ≤ ε) (K0 : 0 ≤ K) (R0 : 0 ≤ R) (hr : ‖π (pairing B V₀ V₀)‖ ≤ r)
    (hε : ∀ y, ‖y - (2 : ℝ) • π (pairing B V₀ (S y))‖ ≤ ε * ‖y‖) (hK : ∀ y z, ‖π (pairing B (S y) (S z))‖ ≤ K * ‖y‖ * ‖z‖)
    (h1 : r + ε * R + K * R ^ 2 ≤ R) (h2 : ε + 2 * K * R < 1) :
    ∃ V, Residual B V ∧ (∀ m : ι →₀ ℕ, 2 ≤ m.degree → m.degree ≤ n → (pairing B V V).coeff m = 0) ∧ PairingOnto B n V := by
  obtain ⟨y, -, hy, hz⟩ := exists_zero_of_approx_right_inverse ((pairL B).compr₂ π)
    (fun v w => by simp only [LinearMap.compr₂_apply, pairL_apply, pairing_comm hB v w]) S V₀ hr hε hK ε0 K0 R0 h1 h2
  refine ⟨V₀ + S y, residual_add hV (hS y), hπ _ hy, fun p => ?_⟩
  obtain ⟨w, hw⟩ := hz (π p)
  refine ⟨S w, hS w, fun m m1 m2 => ?_⟩
  have h3 := hπ (pairing B (V₀ + S y) (S w) - p) (by rw [map_sub, sub_eq_zero]; exact hw) m m1 m2
  rw [AddMonoidAlgebra.coeff_sub, sub_apply] at h3; linarith

end Scale

/-! ## Plane waves -/

/-- The linear form Σ pᵢxᵢ. -/
noncomputable def lf (p : Fin 4 → ℝ) : MvPolynomial (Fin 4) ℝ := ∑ i, C (p i) * X i

theorem pderiv_lf (p : Fin 4 → ℝ) (i : Fin 4) : pderiv i (lf p) = C (p i) := by
  simp only [lf, map_sum, pderiv_C_mul, pderiv_X, Pi.single_apply, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]

/-- The field (1/6)(p·x)³ v. -/
noncomputable def wave (p v : Fin 4 → ℝ) (k : Fin 4) : MvPolynomial (Fin 4) ℝ := C (v k / 6) * lf p ^ 3

theorem pderiv_wave (p v : Fin 4 → ℝ) (i k : Fin 4) : pderiv i (wave p v k) = C (v k * p i / 2) * lf p ^ 2 := by
  rw [wave, pderiv_C_mul, pderiv_pow, pderiv_lf]
  have : (C (v k * p i / 2) : MvPolynomial (Fin 4) ℝ) = C (v k / 6) * 3 * C (p i) := by
    rw [show (3 : MvPolynomial (Fin 4) ℝ) = C 3 from (map_ofNat C 3).symm, ← map_mul, ← map_mul]; congr 1; ring
  rw [this]; push_cast; ring

theorem pderiv2_wave (p v : Fin 4 → ℝ) (i l k : Fin 4) : pderiv i (pderiv l (wave p v k)) = C (v k * p l * p i) * lf p := by
  rw [pderiv_wave, pderiv_C_mul, pderiv_pow, pderiv_lf]
  have : (C (v k * p l * p i) : MvPolynomial (Fin 4) ℝ) = C (v k * p l / 2) * 2 * C (p i) := by
    rw [show (2 : MvPolynomial (Fin 4) ℝ) = C 2 from (map_ofNat C 2).symm, ← map_mul, ← map_mul]; congr 1; ring
  rw [this]; push_cast; ring

/-- Σ Bⁱʲ pᵢ qⱼ. -/
def bl (B : Matrix (Fin 4) (Fin 4) ℝ) (p q : Fin 4 → ℝ) : ℝ := ∑ i, ∑ j, B i j * p i * q j

theorem lf_mem (p : Fin 4 → ℝ) : lf p ∈ ordI (Fin 4) ℝ 1 :=
  Ideal.sum_mem _ fun i _ => Ideal.mul_mem_left _ _ (homogeneous_mem_ordI le_rfl (isHomogeneous_X ℝ i))

theorem wave_residual {B : Matrix (Fin 4) (Fin 4) ℝ} {p v : Fin 4 → ℝ} (h1 : ∑ i, p i * v i = 0) (h2 : bl B p p = 0) :
    Residual B (wave p v) := by
  refine ⟨fun i => ?_, ?_, fun k => ?_⟩
  · refine Ideal.mul_mem_left _ _ ?_
    rw [pow_succ, pow_two]
    exact mul_mem_ordI (a := 2) (b := 1) (by norm_num) (mul_mem_ordI (a := 1) (b := 1) (by norm_num) (lf_mem p) (lf_mem p)) (lf_mem p)
  · rw [dv_apply]
    simp only [pderiv_wave]
    rw [← sum_mul, ← map_sum, show ∑ i, v i * p i / 2 = (∑ i, p i * v i) / 2 by rw [sum_div]; exact sum_congr rfl fun i _ => by ring, h1]
    simp
  · rw [box_apply]
    simp only [pderiv2_wave]
    have e : ∑ i, ∑ j, C (B i j) * (C (v k * p j * p i) * lf p) = C (v k * bl B p p) * lf p := by
      simp only [bl, mul_sum, map_sum, sum_mul]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [map_mul]; ring
    rw [e, h2]; simp

theorem pairing_wave (B : Matrix (Fin 4) (Fin 4) ℝ) (p v q w : Fin 4 → ℝ) :
    pairing B (wave p v) (wave q w) = C ((∑ i, p i * w i) * (∑ i, q i * v i) * bl B p q) * (lf p * lf q) := by
  have e : ∀ i j, ∑ k, ∑ l, pderiv i (pderiv l (wave p v k)) * pderiv j (pderiv k (wave q w l))
      = C (p i * q j * ((∑ i, p i * w i) * ∑ i, q i * v i)) * (lf p * lf q) := fun i j => by
    simp only [pderiv2_wave]
    rw [show p i * q j * ((∑ i, p i * w i) * ∑ i, q i * v i) = ∑ k, ∑ l, v k * p l * p i * (w l * q k * q j) by
      rw [mul_comm (∑ i, p i * w i), sum_mul_sum, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [mul_sum]; exact sum_congr rfl fun l _ => by ring]
    simp only [map_sum, sum_mul]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by simp only [map_mul]; ring
  simp only [pairing, e]
  generalize (∑ i, p i * w i) * (∑ i, q i * v i) = D
  simp only [bl, mul_sum, map_sum, sum_mul]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by simp only [map_mul]; ring

/-! ## Four plane waves for n = 2 -/

/-- diag(−1, −1, −1, 1) and integer data: the waves (1/6)(p·x)³ v of V, those (1/6)(q·x)³ w of the W, and 8 times the inverse of the
10 × 10 array of their pairings in the monomials `mo`. -/
def eZ : Fin 4 → ℤ := ![-1, -1, -1, 1]
/-- The p of the four waves. -/
def pZ : Fin 4 → Fin 4 → ℤ := ![![0, 1, 0, 1], ![0, 0, 1, 1], ![0, 0, -1, 1], ![1, 0, 0, 1]]
/-- The v of the four waves. -/
def vZ : Fin 4 → Fin 4 → ℤ := ![![-1, 1, 0, -1], ![-1, -1, -1, 1], ![1, 0, 0, 0], ![-1, -1, 1, 1]]
/-- The q of the ten waves. -/
def qZ : Fin 10 → Fin 4 → ℤ :=
  ![![0, 0, -1, 1], ![0, 0, 1, 1], ![1, 0, 0, 1], ![-1, 0, 0, 1], ![0, -1, 0, 1], ![0, -1, 0, 1], ![0, 0, 1, 1], ![0, -1, 0, 1], ![0, 0, -1, 1],
    ![-1, 0, 0, 1]]
/-- The w of the ten waves. -/
def wZ : Fin 10 → Fin 4 → ℤ :=
  ![![0, 1, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 1, 0], ![0, 0, 1, 0], ![1, 0, 0, 0], ![0, 0, 1, -1], ![1, -1, 1, -1], ![0, 1, -1, -1],
    ![1, 0, -1, 1]]
/-- The monomials x_a x_b, a ≤ b. -/
def mo : Fin 10 → Fin 4 × Fin 4 := ![(0, 0), (0, 1), (0, 2), (0, 3), (1, 1), (1, 2), (1, 3), (2, 2), (2, 3), (3, 3)]
/-- 8 times the inverse array. -/
def nZ : Fin 10 → Fin 10 → ℤ :=
  ![![0, -2, -2, 0, 1, 0, 0, 0, 0, -1], ![4, 2, -6, 2, -1, -4, -4, 0, 0, 0], ![0, 2, 2, 2, -3, 0, -4, 0, 0, 0], ![0, -2, -2, -2, 1, 0, 0, 0, 0, 0],
    ![0, 0, -2, 2, -1, 0, -2, -1, 0, 0],
    ![4, 0, -2, 2, -3, 0, -2, 0, 0, 0], ![-4, -4, 2, -2, 1, 0, 2, 0, 0, 0], ![0, 0, -2, 2, -1, 0, -2, 0, 1, 0], ![0, -4, 2, -2, 3, 0, 2, 0, 0, 0],
    ![0, 0, -2, 2, -1, 0, -2, 0, 0, 0]]

/-- ∂ₐ∂_b of the pairing of V with the k-th W. -/
def kZ (k : Fin 10) (a b : Fin 4) : ℤ := ∑ i, (∑ j, pZ i j * wZ k j) * (∑ j, qZ k j * vZ i j) * (∑ j, eZ j * pZ i j * qZ k j) *
  (pZ i a * qZ k b + pZ i b * qZ k a)

theorem nZ_kZ : ∀ m a b, ∑ k, nZ m k * kZ k a b
    = 8 * (if (mo m).1 = a ∧ (mo m).2 = b then (if a = b then 2 else 1) else if (mo m).1 = b ∧ (mo m).2 = a then 1 else 0) := by
  decide +kernel

theorem waves_ok : (∀ i, ∑ j, pZ i j * vZ i j = 0 ∧ ∑ j, eZ j * pZ i j * pZ i j = 0) ∧
    (∀ k, ∑ j, qZ k j * wZ k j = 0 ∧ ∑ j, eZ j * qZ k j * qZ k j = 0) ∧
    ∀ i i', (∑ j, pZ i j * vZ i' j) * (∑ j, pZ i' j * vZ i j) * (∑ j, eZ j * pZ i j * pZ i' j) = 0 := by decide +kernel

/-- The real vectors of the integer data. -/
def rl {κ : Type*} (d : κ → Fin 4 → ℤ) (k : κ) (i : Fin 4) : ℝ := d k i

theorem rl_dot {κ κ' : Type*} (d : κ → Fin 4 → ℤ) (d' : κ' → Fin 4 → ℤ) (k : κ) (k' : κ') :
    ∑ i, rl d k i * rl d' k' i = ((∑ i, d k i * d' k' i : ℤ) : ℝ) := by simp only [rl]; push_cast; rfl

theorem rl_bl {κ κ' : Type*} (d : κ → Fin 4 → ℤ) (d' : κ' → Fin 4 → ℤ) (k : κ) (k' : κ') :
    bl (Matrix.diagonal ![-1, -1, -1, 1]) (rl d k) (rl d' k') = ((∑ i, eZ i * d k i * d' k' i : ℤ) : ℝ) := by
  simp only [bl, Matrix.diagonal_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, rl]
  simp [Fin.sum_univ_succ, eZ]

/-- The field V: the sum of four plane waves. -/
noncomputable def V4 : Fin 4 → MvPolynomial (Fin 4) ℝ := ∑ i, wave (rl pZ i) (rl vZ i)

theorem V4_residual : Residual (Matrix.diagonal ![-1, -1, -1, 1]) V4 := residual_sum _ fun i _ =>
  wave_residual (by rw [rl_dot, (waves_ok.1 i).1, Int.cast_zero]) (by rw [rl_bl, (waves_ok.1 i).2, Int.cast_zero])

theorem V4_pairing : pairing (Matrix.diagonal ![-1, -1, -1, 1]) V4 V4 = 0 := by
  rw [← pairL_apply, V4]
  simp only [map_sum, LinearMap.sum_apply, pairL_apply, pairing_wave]
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  rw [rl_dot, rl_dot, rl_bl]
  have h := waves_ok.2.2 j i
  rw [← Int.cast_mul, ← Int.cast_mul, h]; simp

/-- The coefficient of x_a x_b from the second derivative. -/
theorem coeff_two (f : MvPolynomial (Fin 4) ℝ) (a b : Fin 4) :
    f.coeff (Finsupp.single b 1 + Finsupp.single a 1) * (if a = b then 2 else 1) = (pderiv b (pderiv a f)).coeff 0 := by
  rw [coeff_pderiv, coeff_pderiv, zero_add]
  by_cases h : a = b
  · subst h
    rw [ite_eq_left rfl]
    simp only [Finsupp.single_eq_same, FunLike.coe_zero, Pi.zero_apply]
    norm_num
  · simp [h]

theorem pderiv2_lf (p q : Fin 4 → ℝ) (a b : Fin 4) : pderiv b (pderiv a (lf p * lf q)) = C (p a * q b + p b * q a) := by
  simp only [pderiv_mul, map_add, pderiv_lf, pderiv_C, zero_mul, mul_zero, add_zero, zero_add, map_mul]

theorem degree_two {m : Fin 4 →₀ ℕ} (h : m.degree = 2) : ∃ a b : Fin 4, m = Finsupp.single b 1 + Finsupp.single a 1 := by
  have e : ∀ m : Fin 4 →₀ ℕ, m.degree ≠ 0 → ∃ a, m = (m - Finsupp.single a 1) + Finsupp.single a 1 := fun m hm => by
    have : ∃ a, m a ≠ 0 := by
      by_contra h
      push Not at h
      exact hm (by rw [show m = 0 from Finsupp.ext h, map_zero])
    obtain ⟨a, ha⟩ := this
    exact ⟨a, (tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 ha))).symm⟩
  obtain ⟨a, ha⟩ := e m (by omega)
  have d1 := congrArg Finsupp.degree ha
  rw [map_add Finsupp.degree, Finsupp.degree_single] at d1
  obtain ⟨b, hb⟩ := e (m - Finsupp.single a 1) (by omega)
  have d2 := congrArg Finsupp.degree hb
  rw [map_add Finsupp.degree, Finsupp.degree_single] at d2
  have h0 : m - Finsupp.single a 1 - Finsupp.single b 1 = 0 := (Finsupp.degree_eq_zero_iff _).1 (by omega)
  rw [h0, zero_add] at hb
  exact ⟨a, b, by rw [← hb]; exact ha⟩

theorem mo_index : ∀ a b : Fin 4, ∃ m₀ : Fin 10, (mo m₀ = (a, b) ∨ mo m₀ = (b, a)) ∧ ∀ m,
    (if (mo m).1 = a ∧ (mo m).2 = b then (if a = b then 2 else 1) else if (mo m).1 = b ∧ (mo m).2 = a then 1 else 0 : ℤ)
      = if m = m₀ then (if a = b then 2 else 1) else 0 := by decide +kernel

theorem pd2_V4 (k : Fin 10) (a b : Fin 4) :
    (pderiv b (pderiv a (pairing (Matrix.diagonal ![-1, -1, -1, 1]) V4 (wave (rl qZ k) (rl wZ k))))).coeff 0 = (kZ k a b : ℝ) := by
  have e : pairing (Matrix.diagonal ![-1, -1, -1, 1]) V4 (wave (rl qZ k) (rl wZ k))
      = ∑ i, C (((∑ j, pZ i j * wZ k j : ℤ) : ℝ) * ((∑ j, qZ k j * vZ i j : ℤ) : ℝ) * ((∑ j, eZ j * pZ i j * qZ k j : ℤ) : ℝ))
        * (lf (rl pZ i) * lf (rl qZ k)) := by
    rw [← pairL_apply, V4, map_sum, LinearMap.sum_apply]
    exact sum_congr rfl fun i _ => by rw [pairL_apply, pairing_wave, rl_dot, rl_dot, rl_bl]
  rw [e, map_sum, map_sum, coeff_sum, kZ, Int.cast_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [pderiv_C_mul, pderiv_C_mul, pderiv2_lf, ← map_mul, coeff_zero_C, Int.cast_mul, Int.cast_mul, Int.cast_mul]
  simp only [rl, Int.cast_add, Int.cast_mul]

/-- Every quadratic form is the pairing of V with a residual field. -/
theorem V4_onto : PairingOnto (Matrix.diagonal ![-1, -1, -1, 1]) 2 V4 := fun p => by
  set c : Fin 10 → ℝ := fun m => p.coeff (Finsupp.single (mo m).2 1 + Finsupp.single (mo m).1 1)
  refine ⟨∑ k, (∑ m, c m * nZ m k / 8) • wave (rl qZ k) (rl wZ k), residual_sum _ fun k _ => residual_const
    (wave_residual (by rw [rl_dot, (waves_ok.2.1 k).1, Int.cast_zero]) (by rw [rl_bl, (waves_ok.2.1 k).2, Int.cast_zero])) _, ?_⟩
  intro m m1 m2
  obtain ⟨a, b, rfl⟩ := degree_two (le_antisymm m2 m1)
  have hab : (if a = b then (2 : ℝ) else 1) ≠ 0 := by split_ifs <;> norm_num
  refine mul_right_cancel₀ hab ?_
  rw [coeff_two]
  have e1 : (pderiv b (pderiv a (pairing (Matrix.diagonal ![-1, -1, -1, 1]) V4
      (∑ k, (∑ m, c m * nZ m k / 8) • wave (rl qZ k) (rl wZ k))))).coeff 0 = ∑ k, (∑ m, c m * nZ m k / 8) * (kZ k a b : ℝ) := by
    rw [← pairL_apply, map_sum, map_sum, map_sum, coeff_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [map_smul, smul_eq_C_mul, pderiv_C_mul, pderiv_C_mul, coeff_C_mul, pairL_apply, pd2_V4]
  have e2 : ∑ k, (∑ m, c m * nZ m k / 8) * (kZ k a b : ℝ) = ∑ m, c m / 8 * ((∑ k, nZ m k * kZ k a b : ℤ) : ℝ) := by
    push_cast
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun m _ => sum_congr rfl fun k _ => by ring
  obtain ⟨m₀, h0, h1⟩ := mo_index a b
  have e3 : ∀ m, c m / 8 * ((∑ k, nZ m k * kZ k a b : ℤ) : ℝ) = if m = m₀ then c m₀ * (if a = b then 2 else 1) else 0 := fun m => by
    rw [nZ_kZ, h1]
    split_ifs with h2 h3 <;> first | (subst h2; push_cast; ring) | simp
  have e4 : c m₀ = p.coeff (Finsupp.single b 1 + Finsupp.single a 1) := by
    rcases h0 with h | h
    · simp only [c, h]
    · simp only [c, h]; rw [add_comm]
  rw [e1, e2, sum_congr rfl fun m _ => e3 m, sum_ite_eq' univ m₀, ite_eq_left (mem_univ _), e4]

end EinsteinCore.Wave
