import EinsteinFormal.Core.ChartFamily

/-!
# The polynomial change of coordinates

`exists_chart_polynomial`: with a field `V` as in `EinsteinFormal.Core.ChartAlgebra`, polynomials `σ = 1 + O(2)`, `bʲᵏ = Bʲᵏ + O(2)`, `Hˡ = O(1)`
with `div H₁ = □σ₂` and `div H₂ = □σ₃` have a polynomial map `F = id + O(3)` with `det(∂F) − σ = 0` in the degrees `≤ n + 2` and
`Σ bʲᵏ ∂ⱼ∂ₖFⁱ − Σ Hˡ ∂ₗFⁱ = 0` in the degrees `≤ n + 1`.
-/

namespace EinsteinCore.Wave

open MvPolynomial Finset

/-- The equations: the volume equation at the exponents of degree `4, …, n + 2`, the four others at those of degree `3, …, n + 1`. -/
abbrev Eqs (n : ℕ) : Type := ↥(mon 4 (n + 2)) ⊕ Fin 4 × ↥(mon 3 (n + 1))

/-- The unit right-hand sides. -/
noncomputable def rhsV (n : ℕ) : Eqs n → MvPolynomial (Fin 4) ℝ := Sum.elim (fun m => monomial m.1 1) fun _ => 0

/-- The unit right-hand sides, second part. -/
noncomputable def rhsH (n : ℕ) : Eqs n → Fin 4 → MvPolynomial (Fin 4) ℝ := Sum.elim (fun _ => 0) fun z => Pi.single z.1 (monomial z.2.1 1)

theorem sum_rhsV {n : ℕ} (c : Eqs n → ℝ) {m : Fin 4 →₀ ℕ} (hm : m ∈ mon 4 (n + 2)) :
    ∑ j, c j * (rhsV n j).coeff m = c (Sum.inl ⟨m, hm⟩) := by
  classical
  rw [Fintype.sum_eq_single (Sum.inl ⟨m, hm⟩)]
  · simp [rhsV, coeff_monomial]
  · rintro (⟨m', hm'⟩ | z) hne
    · have : m' ≠ m := fun h => hne (by subst h; rfl)
      simp [rhsV, coeff_monomial, this.symm]
    · simp [rhsV]

theorem sum_rhsH {n : ℕ} (c : Eqs n → ℝ) (i : Fin 4) {m : Fin 4 →₀ ℕ} (hm : m ∈ mon 3 (n + 1)) :
    ∑ j, c j * (rhsH n j i).coeff m = c (Sum.inr (i, ⟨m, hm⟩)) := by
  classical
  rw [Fintype.sum_eq_single (Sum.inr (i, ⟨m, hm⟩))]
  · simp [rhsH, coeff_monomial]
  · rintro (m' | ⟨i', ⟨m', hm'⟩⟩) hne
    · simp [rhsH]
    · by_cases hi : i' = i
      · subst hi
        have : m' ≠ m := fun h => hne (by subst h; rfl)
        simp [rhsH, coeff_monomial, this.symm]
      · simp [rhsH, Ne.symm hi]

/-- The first-order part of the volume equation along the family. -/
theorem volume_first {n : ℕ} {V U0 : Fin 4 → MvPolynomial (Fin 4) ℝ} {w u : Eqs n → Fin 4 → MvPolynomial (Fin 4) ℝ} (c : Eqs n → ℝ)
    {m : Fin 4 →₀ ℕ} (h4 : 4 ≤ m.degree) (hm : m.degree ≤ n + 2)
    (d0 : (dv U0).coeff m = (C (1 / 2) * trForm V V).coeff m)
    (d1 : ∀ j, (dv (u j) - trForm V (w j)).coeff m = (rhsV n j).coeff m) :
    (dv (fam U0 u c) - C (1 / 2) * trForm (fam V w c) (fam V w c)).coeff m
      = c (Sum.inl ⟨m, mem_mon.2 ⟨h4, hm⟩⟩) + ∑ i, ∑ j, -(1 / 2) * (trForm (w i) (w j)).coeff m * (c i * c j) := by
  have e1 : dv (fam U0 u c) - C (1 / 2) * trForm (fam V w c) (fam V w c) = (dv U0 - C (1 / 2) * trForm V V)
      + ∑ j, C (c j) * (dv (u j) - trForm V (w j)) + ∑ i, ∑ j, C (-(1 / 2) * (c i * c j)) * trForm (w i) (w j) := by
    have e0 : trForm (fam V w c) (fam V w c) = _ := trForm_family c V w
    rw [dv_fam, e0]
    have e2 : (C (1 / 2) * 2 : MvPolynomial (Fin 4) ℝ) = 1 := by rw [← map_ofNat C 2, ← C_mul]; norm_num
    have e3 : ∑ i, ∑ j, C (-(1 / 2) * (c i * c j)) * trForm (w i) (w j)
        = -(C (1 / 2) * ∑ i, ∑ j, C (c i) * C (c j) * trForm (w i) (w j)) := by
      rw [mul_sum, ← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [mul_sum, ← sum_neg_distrib]
      exact sum_congr rfl fun j _ => by simp only [map_mul, map_neg]; ring
    rw [e3, sum_congr rfl fun j _ => mul_sub (C (c j)) (dv (u j)) (trForm V (w j)), sum_sub_distrib]
    linear_combination (-(∑ j, C (c j) * trForm V (w j))) * e2
  rw [e1, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add, add_apply, add_apply, AddMonoidAlgebra.coeff_sub, sub_apply, d0, sub_self, zero_add,
    coeff_sum, coeff_sum]
  congr 1
  · rw [← sum_rhsV c (mem_mon.2 ⟨h4, hm⟩)]
    exact sum_congr rfl fun j _ => by rw [coeff_C_mul, d1]
  · refine sum_congr rfl fun i _ => ?_
    rw [coeff_sum]
    exact sum_congr rfl fun j _ => by rw [coeff_C_mul]; ring

theorem harmonic_first {n : ℕ} {B : Matrix (Fin 4) (Fin 4) ℝ} {U0 : Fin 4 → MvPolynomial (Fin 4) ℝ}
    {u : Eqs n → Fin 4 → MvPolynomial (Fin 4) ℝ} (c : Eqs n → ℝ) (i : Fin 4) {m : Fin 4 →₀ ℕ} (h3 : 3 ≤ m.degree) (hm : m.degree ≤ n + 1)
    (b0 : (box B (U0 i)).coeff m = 0) (b1 : ∀ j, (box B (u j i)).coeff m = (rhsH n j i).coeff m) :
    (box B (fam U0 u c i)).coeff m = c (Sum.inr (i, ⟨m, mem_mon.2 ⟨h3, hm⟩⟩)) := by
  rw [box_fam, AddMonoidAlgebra.coeff_add, add_apply, b0, zero_add, coeff_sum, ← sum_rhsH c i (mem_mon.2 ⟨h3, hm⟩)]
  exact sum_congr rfl fun j _ => by rw [coeff_C_mul, b1]

/-- **The polynomial change of coordinates.** `B` symmetric and invertible, `V` a residual field with `⟨V, V⟩ = 0` in the degrees `2, …, n`
and `W ↦ ⟨V, W⟩` onto in these degrees; `σ = 1 + O(2)`, `b = B + O(2)`, `H = O(1)` with `div H₁ = □σ₂` and `div H₂ = □σ₃`. Then some
`F = id + O(3)` has `det(∂F) = σ` up to degree `n + 2` and `Σ bʲᵏ ∂ⱼ∂ₖFⁱ = Σ Hˡ ∂ₗFⁱ` up to degree `n + 1`. -/
theorem exists_chart_polynomial {G B : Matrix (Fin 4) (Fin 4) ℝ} (hG : G.IsSymm) (hB : B.IsSymm) (hBG : B * G = 1) {n : ℕ}
    {V : Fin 4 → MvPolynomial (Fin 4) ℝ} (hV : Residual B V)
    (ha : ∀ m : Fin 4 →₀ ℕ, 2 ≤ m.degree → m.degree ≤ n → (pairing B V V).coeff m = 0) (hb : PairingOnto B n V)
    {σ : MvPolynomial (Fin 4) ℝ} {b : Fin 4 → Fin 4 → MvPolynomial (Fin 4) ℝ} {H : Fin 4 → MvPolynomial (Fin 4) ℝ}
    (hσ : σ - 1 ∈ ordI (Fin 4) ℝ 2) (hbB : ∀ j l, b j l - C (B j l) ∈ ordI (Fin 4) ℝ 2) (hH : ∀ l, H l ∈ ordI (Fin 4) ℝ 1)
    (c1 : (dv fun l => homogeneousComponent 1 (H l)) = box B (homogeneousComponent 2 σ))
    (c2 : (dv fun l => homogeneousComponent 2 (H l)) = box B (homogeneousComponent 3 σ)) :
    ∃ F : Fin 4 → MvPolynomial (Fin 4) ℝ, (∀ i, F i - X i ∈ ordI (Fin 4) ℝ 3) ∧
      (∀ m : Fin 4 →₀ ℕ, m.degree ≤ n + 2 → ((DM F).det - σ).coeff m = 0) ∧
      ∀ i, ∀ m : Fin 4 →₀ ℕ, m.degree ≤ n + 1 → (harmOp F b H i).coeff m = 0 := by
  have hD : 3 ≤ Fintype.card (Fin 4) := by simp
  obtain ⟨A3, hA3, dA3, bA3⟩ := (exists_dv_box_iff hG hB hBG hD (n := 1) (homogeneousComponent_isHomogeneous 2 σ)
    (fun i => homogeneousComponent_isHomogeneous 1 (H i))).2 c1.symm
  obtain ⟨A4, hA4, dA4, bA4⟩ := (exists_dv_box_iff hG hB hBG hD (n := 2) (homogeneousComponent_isHomogeneous 3 σ)
    (fun i => homogeneousComponent_isHomogeneous 2 (H i))).2 c2.symm
  have mA3 : ∀ i, A3 i ∈ ordI (Fin 4) ℝ 3 := fun i => homogeneous_mem_ordI le_rfl (hA3 i)
  have mA4 : ∀ i, A4 i ∈ ordI (Fin 4) ℝ 3 := fun i => homogeneous_mem_ordI (by omega) (hA4 i)
  obtain ⟨U0, mU0, dU0, bU0⟩ := exists_field hG hB hBG hD (n + 2) (C (1 / 2) * trForm V V) 0 (by
    intro d hd hN
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
    have z : (dv fun i => homogeneousComponent (e + 2 - 1) ((0 : Fin 4 → MvPolynomial (Fin 4) ℝ) i)) = 0 := by
      rw [show (fun i => homogeneousComponent (e + 2 - 1) ((0 : Fin 4 → MvPolynomial (Fin 4) ℝ) i)) = 0 from
        funext fun i => map_zero _, map_zero]
    rw [z, ← hc_box, box_C_mul, box_trForm hB hV.2.2 hV.2.2, ← map_zero (homogeneousComponent e)]
    refine hc_congr fun m hm => ?_
    rw [← map_ofNat C 2, coeff_C_mul, coeff_C_mul, ha m (by omega) (by omega), mul_zero, mul_zero]; rfl)
  choose w u hw mu hu1 hu2 using fun j => exists_direction hG hB hBG hD hV hb (rhsV n j) (rhsH n j)
  obtain ⟨rv, mrv, hrv⟩ := volume_family (Y := u) hV.1 (fun j => (hw j).1) mU0 mu mA3 mA4 hV.2.1 (fun j => (hw j).2.1) hσ dA3 dA4
  choose rh mrh hrh using harmonic_family (B := B) (Y := u) hV.1 (fun j => (hw j).1) mU0 mu mA3 mA4 hV.2.2 (fun j => (hw j).2.2) hbB hH bA3 bA4
  obtain ⟨k, hk, c, hc⟩ := small_solution
    (fun z i j => Sum.elim (fun m : ↥(mon 4 (n + 2)) => -(1 / 2) * (trForm (w i) (w j)).coeff m.1) (fun _ => 0) z)
    (Sum.elim (fun m : ↥(mon 4 (n + 2)) => rv.coeff m.1) fun z : Fin 4 × ↥(mon 3 (n + 1)) => (rh z.1).coeff z.2.1)
  have hk0 : k ≠ 0 := hk.ne'
  have fr : ∀ r : MvPolynomial (Option (Eqs n)) ℝ, eval (fun o => o.elim k c) r = ev k c r := fun r => by rw [ev, aeval_eq_eval]
  have mVr := fam_mem (W := w) hV.1 (fun j => (hw j).1) c
  have mUr := fam_mem (W := u) mU0 mu c
  have cv : ∀ m : Fin 4 →₀ ℕ, m.degree ≤ n + 2 → ((DM (chartF k (fam V w c) (fam U0 u c) A3 A4)).det - sc k σ).coeff m = 0 := by
    intro m hm
    rw [hrv k c]
    rcases Nat.lt_or_ge m.degree 4 with h4 | h4
    · exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.sub_mem _ (dv_mem mUr) (Ideal.mul_mem_left _ _ (trForm_mem mVr mVr))))
        (Ideal.mul_mem_left _ _ (map_mem_ordI _ mrv)) m h4
    · have h1 := hc (Sum.inl ⟨m, mem_mon.2 ⟨h4, hm⟩⟩)
      simp only [Sum.elim_inl] at h1
      rw [fr] at h1
      rw [AddMonoidAlgebra.coeff_add, add_apply, ← C_pow, ← C_pow, coeff_C_mul, coeff_C_mul,
        volume_first c h4 hm (dU0 m h4 hm) fun j => hu1 j m h4 hm, coeff_map, RingHom.coe_coe]
      linear_combination k ^ 2 * h1
  have ch : ∀ i, ∀ m : Fin 4 →₀ ℕ, m.degree ≤ n + 1 →
      (harmOp (chartF k (fam V w c) (fam U0 u c) A3 A4) (fun j l => sc k (b j l)) (fun l => C k * sc k (H l)) i).coeff m = 0 := by
    intro i m hm
    rw [hrh i k c]
    rcases Nat.lt_or_ge m.degree 3 with h3 | h3
    · exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (box_mem B (mUr i))) (Ideal.mul_mem_left _ _ (map_mem_ordI _ (mrh i))) m h3
    · have h1 := hc (Sum.inr (i, ⟨m, mem_mon.2 ⟨h3, hm⟩⟩))
      simp only [Sum.elim_inr, zero_mul, sum_const_zero, add_zero] at h1
      rw [fr] at h1
      rw [AddMonoidAlgebra.coeff_add, add_apply, ← C_pow, ← C_pow, coeff_C_mul, coeff_C_mul,
        harmonic_first c i h3 hm (bU0 i m h3 (by omega)) fun j => hu2 j i m h3 hm, coeff_map, RingHom.coe_coe]
      linear_combination k ^ 2 * h1
  refine ⟨fun i => C k * sc k⁻¹ (chartF k (fam V w c) (fam U0 u c) A3 A4 i), fun i => ?_, fun m hm => ?_, fun i m hm => ?_⟩
  · have e : ∀ p : MvPolynomial (Fin 4) ℝ, C k * sc k⁻¹ p - X i = C k * sc k⁻¹ (p - X i) := fun p => by
      rw [map_sub, sc_X, mul_sub, ← mul_assoc (C k), ← C_mul, mul_inv_cancel₀ hk0, C_1, one_mul]
    rw [e]
    exact Ideal.mul_mem_left _ _ (sc_mem_ordI _ (chartF_sub_mem mVr mUr mA3 mA4 i))
  · rw [det_unscale hk0, ← sc_inv_sc hk0 σ, ← map_sub, coeff_sc, cv m hm, mul_zero]
  · rw [harmOp_unscale hk0, coeff_C_mul, coeff_sc, ch i m hm, mul_zero, mul_zero]

end EinsteinCore.Wave
