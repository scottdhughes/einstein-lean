import Mathlib

/-!
# The algebra of the scalar linear in the second derivatives (1916 *Hamilton*), leg 51f

`m i j k l` are the coefficients of a linear form in the second derivatives `∂²g_ij/∂x_k∂x_l` at a point where the first
derivatives vanish and the `g_μν` are diag(−1, −1, −1, 1). `coeff_eq`: if the form does not change under the substitutions with
terms of the third degree (`gauge_zero`) and under the linear ones that keep the `g_μν` (`lin_eq`), it is a multiple of one form.
-/

set_option autoImplicit false

namespace Einstein1916.Hamilton

open Matrix Finset

/-- An array of second derivatives, symmetric in the first and in the last two indices. -/
def Sy (H : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : Prop :=
  (∀ i j k l, H i j k l = H j i k l) ∧ ∀ i j k l, H i j k l = H i j l k

/-- The signs −1, −1, −1, 1. -/
def sg : Fin 4 → ℝ := ![-1, -1, -1, 1]

/-- The linear form with the coefficients `m`. -/
def lf (m H : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ := ∑ i, ∑ j, ∑ k, ∑ l, m i j k l * H i j k l

/-- The array of a linear substitution. -/
def linH (L : Matrix (Fin 4) (Fin 4) ℝ) (H : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
  fun i j k l => ∑ a, ∑ b, ∑ c, ∑ d, L a i * L b j * L c k * L d l * H a b c d

/-- The symmetric part of the coefficients. -/
noncomputable def syp (w : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
  fun i j k l => (w i j k l + w j i k l + w i j l k + w j i l k) / 4

theorem syp_sy (w : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : Sy (syp w) :=
  ⟨fun i j k l => by simp only [syp]; ring, fun i j k l => by simp only [syp]; ring⟩

theorem lf_syp (w : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) {H : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (hH : Sy H) :
    lf (syp w) H = lf w H := by
  have h1 : ∑ i, ∑ j, ∑ k, ∑ l, w j i k l * H i j k l = lf w H := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [hH.1 j i]
  have h2 : ∑ i, ∑ j, ∑ k, ∑ l, w i j l k * H i j k l = lf w H :=
    sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [hH.2 i j l k]
  have h3 : ∑ i, ∑ j, ∑ k, ∑ l, w j i l k * H i j k l = lf w H := by
    rw [← h2, sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [hH.1 j i]
  have h : lf (syp w) H = (lf w H + ∑ i, ∑ j, ∑ k, ∑ l, w j i k l * H i j k l + ∑ i, ∑ j, ∑ k, ∑ l, w i j l k * H i j k l
      + ∑ i, ∑ j, ∑ k, ∑ l, w j i l k * H i j k l) / 4 := by
    simp only [lf, syp, ← sum_add_distrib, sum_div]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  rw [h, h1, h2, h3]; ring

theorem sq4_zero {q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (h : lf q q = 0) (i j k l : Fin 4) : q i j k l = 0 := by
  have n : ∀ i j k l, 0 ≤ q i j k l * q i j k l := fun _ _ _ _ => mul_self_nonneg _
  have a := (sum_eq_zero_iff_of_nonneg fun i _ => sum_nonneg fun j _ => sum_nonneg fun k _ => sum_nonneg fun l _ => n i j k l).1 h i
    (mem_univ _)
  have b := (sum_eq_zero_iff_of_nonneg fun j _ => sum_nonneg fun k _ => sum_nonneg fun l _ => n i j k l).1 a j (mem_univ _)
  have c := (sum_eq_zero_iff_of_nonneg fun k _ => sum_nonneg fun l _ => n i j k l).1 b k (mem_univ _)
  exact mul_self_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun l _ => n i j k l).1 c l (mem_univ _))

/-- The substitutions of the third degree: the coefficients have no part symmetric in three indices. -/
theorem gauge_zero {m : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (hm : Sy m)
    (h : ∀ e : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ, (∀ i j k l, e i j k l = e i k j l) → (∀ i j k l, e i j k l = e i j l k) →
      lf m (fun i j k l => e i j k l + e j i k l) = 0) (i j k l : Fin 4) :
    m i j k l + m i k j l + m i l j k = 0 := by
  set q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun i j k l => m i j k l + m i k j l + m i l j k with hq
  have q1 : ∀ i j k l, q i j k l = q i k j l := fun i j k l => by simp only [hq]; rw [hm.2 i l j k]; ring
  have q2 : ∀ i j k l, q i j k l = q i j l k := fun i j k l => by simp only [hq]; rw [hm.2 i j k l]; ring
  have e0 := h q q1 q2
  have e1 : lf m (fun i j k l => q i j k l + q j i k l) = 2 * lf m q := by
    have : ∑ i, ∑ j, ∑ k, ∑ l, m i j k l * q j i k l = lf m q := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [hm.1 j i]
    rw [two_mul]; nth_rw 2 [← this]
    simp only [lf, mul_add, sum_add_distrib]
  have e2 : lf q q = 3 * lf m q := by
    have a : ∑ i, ∑ j, ∑ k, ∑ l, m i k j l * q i j k l = lf m q := sum_congr rfl fun i _ => by
      rw [sum_comm]
      exact sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [q1 i k j l]
    have b : ∑ i, ∑ j, ∑ k, ∑ l, m i l j k * q i j k l = lf m q := by
      rw [← a]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
        rw [sum_comm]
        exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [q2 i j l k]
    have c : lf q q = lf m q + ∑ i, ∑ j, ∑ k, ∑ l, m i k j l * q i j k l + ∑ i, ∑ j, ∑ k, ∑ l, m i l j k * q i j k l := by
      simp only [lf, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by
        simp only [hq]; ring
    rw [c, a, b]; ring
  exact sq4_zero (q := q) (by rw [e2]; linarith) i j k l

/-- The contragredient array. -/
def linm (L : Matrix (Fin 4) (Fin 4) ℝ) (m : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
  fun a b c d => ∑ i, ∑ j, ∑ k, ∑ l, L a i * L b j * L c k * L d l * m i j k l

theorem lf_linH (L : Matrix (Fin 4) (Fin 4) ℝ) (m H : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    lf m (linH L H) = lf (linm L m) H := by
  have e : ∀ f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
      ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ p : Fin 4 × Fin 4 × Fin 4 × Fin 4, f p.1 p.2.1 p.2.2.1 p.2.2.2 := fun f => by
    simp only [Fintype.sum_prod_type]
  simp only [lf, linH, linm, e, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by ring

/-- The linear substitutions that keep the g_μν: the coefficients are unchanged. -/
theorem lin_eq {m : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (hm : Sy m) (L : Matrix (Fin 4) (Fin 4) ℝ)
    (h : ∀ H, Sy H → lf m (linH L H) = lf m H) (a b c d : Fin 4) : linm L m a b c d = m a b c d := by
  have hs : Sy (linm L m) := by
    refine ⟨fun a b c d => ?_, fun a b c d => ?_⟩
    · simp only [linm]; rw [sum_comm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by
        rw [hm.1 j i]; ring
    · simp only [linm]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
        rw [sum_comm]
        exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [hm.2 i j l k]; ring
  have hq : Sy fun a b c d => linm L m a b c d - m a b c d :=
    ⟨fun a b c d => by simp only [hs.1 a b c d, hm.1 a b c d], fun a b c d => by simp only [hs.2 a b c d, hm.2 a b c d]⟩
  have e := h _ hq
  rw [lf_linH] at e
  have z : lf (fun a b c d => linm L m a b c d - m a b c d) (fun a b c d => linm L m a b c d - m a b c d) = 0 := by
    have : lf (fun a b c d => linm L m a b c d - m a b c d) (fun a b c d => linm L m a b c d - m a b c d)
        = lf (linm L m) (fun a b c d => linm L m a b c d - m a b c d) - lf m (fun a b c d => linm L m a b c d - m a b c d) := by
      simp only [lf, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
    rw [this, e, sub_self]
  exact sub_eq_zero.1 (sq4_zero z a b c d)

/-- A reflection. -/
def Lr (d : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ := diagonal fun i => if i = d then -1 else 1
/-- x₁ and x₂ exchanged; x₂ and x₃ exchanged. -/
def Ls1 : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]
def Ls2 : Matrix (Fin 4) (Fin 4) ℝ := !![1, 0, 0, 0; 0, 0, 1, 0; 0, 1, 0, 0; 0, 0, 0, 1]
/-- A Lorentz transformation along x₁ (v = 4/5). -/
noncomputable def Lb : Matrix (Fin 4) (Fin 4) ℝ := !![5 / 3, 0, 0, 4 / 3; 0, 1, 0, 0; 0, 0, 1, 0; 4 / 3, 0, 0, 5 / 3]

/-- The linear substitutions that keep diag(−1, −1, −1, 1). -/
def Lo (L : Matrix (Fin 4) (Fin 4) ℝ) : Prop := L.transpose * diagonal sg * L = diagonal sg

theorem Lr_lo (d : Fin 4) : Lo (Lr d) := by
  simp only [Lo, Lr, diagonal_transpose, diagonal_mul_diagonal]
  congr 1; funext i; split_ifs <;> ring
theorem Ls1_lo : Lo Ls1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Ls1, sg, Matrix.mul_apply, Fin.sum_univ_four, diagonal_apply]
theorem Ls2_lo : Lo Ls2 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Ls2, sg, Matrix.mul_apply, Fin.sum_univ_four, diagonal_apply]
theorem Lb_lo : Lo Lb := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Lb, sg, Matrix.mul_apply, Fin.sum_univ_four, diagonal_apply] <;> norm_num

/-- The form of the curvature scalar: Σ g^{ii} g^{kk} (∂²g_ii/∂x_k² − ∂²g_ik/∂x_i∂x_k). -/
def Tf (H : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ := ∑ i, ∑ k, sg i * sg k * (H i i k k - H i k i k)

theorem coeff_eq {m : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (hm : Sy m)
    (hg : ∀ i j k l, m i j k l + m i k j l + m i l j k = 0) (hl : ∀ L, Lo L → ∀ a b c d, linm L m a b c d = m a b c d)
    {H : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (hH : Sy H) : lf m H = m 0 0 1 1 * Tf H := by
  have hr : ∀ d a b c e, (if a = d then (-1 : ℝ) else 1) * (if b = d then -1 else 1) * (if c = d then -1 else 1)
      * (if e = d then -1 else 1) * m a b c e = m a b c e := fun d a b c e => by
    have := hl _ (Lr_lo d) a b c e
    simpa [linm, Lr, diagonal_apply] using this
  have s1 : ∀ a b, m a a b b + 2 * m a b a b = 0 := fun a b => by
    linarith [hg a a b b]
  have s2 : ∀ a b, m a a b b = m b b a a := fun a b => by
    have e := s1 a b; have e' := s1 b a
    rw [hm.1 b a b a, hm.2 a b b a] at e'; linarith
  have d0 : ∀ a, m a a a a = 0 := fun a => by linarith [s1 a a]
  have p1 : m 0 0 2 2 = m 1 1 2 2 := by
    have := hl _ Ls1_lo 1 1 2 2; simpa [linm, Ls1, Fin.sum_univ_four] using this
  have p2 : m 0 0 1 1 = m 0 0 2 2 := by
    have := hl _ Ls2_lo 0 0 2 2; simpa [linm, Ls2, Fin.sum_univ_four] using this
  have p3 : m 0 0 3 3 = m 1 1 3 3 := by
    have := hl _ Ls1_lo 1 1 3 3; simpa [linm, Ls1, Fin.sum_univ_four] using this
  have p4 : m 1 1 3 3 = m 2 2 3 3 := by
    have := hl _ Ls2_lo 2 2 3 3; simpa [linm, Ls2, Fin.sum_univ_four] using this
  have odd : ∀ d a b c e, (if a = d then (-1 : ℝ) else 1) * (if b = d then -1 else 1) * (if c = d then -1 else 1)
      * (if e = d then -1 else 1) = -1 → m a b c e = 0 := fun d a b c e h => by
    have := hr d a b c e; rw [h] at this; linarith
  have p5 : m 0 0 1 1 = -m 3 3 1 1 := by
    have h := hl _ Lb_lo 0 3 1 1
    have z1 : m 0 3 1 1 = 0 := odd 0 _ _ _ _ (by simp)
    have z2 : m 3 0 1 1 = 0 := odd 0 _ _ _ _ (by simp)
    simp [linm, Lb, Fin.sum_univ_four, z1, z2] at h
    linarith
  have hs : ∀ i, sg i * sg i = 1 := fun i => by fin_cases i <;> simp [sg]
  have pv : ∀ a b, a ≠ b → m a a b b = m 0 0 1 1 * (sg a * sg b) := by
    have t := s2 0 1; have t2 := s2 0 2; have t3 := s2 0 3; have t4 := s2 1 2; have t5 := s2 1 3; have t6 := s2 2 3
    clear hr hl hg hm s1 s2 d0 odd hs hH
    intro a b hab
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | (simp [sg]; done) | (simp [sg]; linarith)
  have key : ∀ i j k l, m i j k l = m 0 0 1 1 * ((if i = j then sg i else 0) * (if k = l then sg k else 0)
      - ((if i = k then sg i else 0) * (if j = l then sg j else 0) + (if i = l then sg i else 0) * (if j = k then sg j else 0)) / 2) := by
    intro i j k l
    by_cases h1 : i = j
    · subst h1
      by_cases h2 : k = l
      · subst h2
        by_cases h3 : i = k
        · subst h3; rw [d0]; simp
        · rw [pv i k h3]; simp [h3]
      · have : m i i k l = 0 := by
          by_cases h3 : i = k
          · subst h3; exact odd l _ _ _ _ (by simp [h2])
          · exact odd k _ _ _ _ (by simp [h3, Ne.symm h2])
        rw [this]
        by_cases h3 : i = k
        · subst h3; simp [h2]
        · simp [h3, h2]
    · by_cases h2 : i = k
      · subst h2
        by_cases h3 : j = l
        · subst h3
          have e := s1 i j; rw [pv i j h1] at e
          simp [h1]; linarith
        · rw [odd j _ _ _ _ (by simp [h1, Ne.symm h3])]
          simp [h1, h3, Ne.symm h1]
      · by_cases h3 : i = l
        · subst h3
          by_cases h4 : j = k
          · subst h4
            have e := s1 i j; rw [pv i j h1] at e
            rw [hm.2 i j j i]; simp [h1]; linarith
          · rw [odd j _ _ _ _ (by simp [h1, Ne.symm h4])]
            simp [h1, h2, h4]
        · rw [odd i _ _ _ _ (by simp [Ne.symm h1, Ne.symm h2, Ne.symm h3])]
          simp [h1, h2, h3]
  have q1 : ∑ i, ∑ j, ∑ k, ∑ l, (if i = j then sg i else 0) * (if k = l then sg k else 0) * H i j k l
      = ∑ i, ∑ k, sg i * sg k * H i i k k := sum_congr rfl fun i _ => by
    simp only [ite_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq, sum_ite_irrel, sum_const_zero, mem_univ, ite_true]
  have q2 : ∑ i, ∑ j, ∑ k, ∑ l, (if i = k then sg i else 0) * (if j = l then sg j else 0) * H i j k l
      = ∑ i, ∑ k, sg i * sg k * H i k i k := sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    simp only [ite_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
  have q3 : ∑ i, ∑ j, ∑ k, ∑ l, (if i = l then sg i else 0) * (if j = k then sg j else 0) * H i j k l
      = ∑ i, ∑ k, sg i * sg k * H i k i k := by
    rw [← q2]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
      rw [sum_comm]
      exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by rw [hH.2 i j l k]
  have q : lf m H = m 0 0 1 1 * (∑ i, ∑ j, ∑ k, ∑ l, (if i = j then sg i else 0) * (if k = l then sg k else 0) * H i j k l
      - (∑ i, ∑ j, ∑ k, ∑ l, (if i = k then sg i else 0) * (if j = l then sg j else 0) * H i j k l
        + ∑ i, ∑ j, ∑ k, ∑ l, (if i = l then sg i else 0) * (if j = k then sg j else 0) * H i j k l) / 2) := by
    simp only [lf, ← sum_add_distrib, sum_div, ← sum_sub_distrib, mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => by
      rw [key i j k l]; ring
  rw [q, q1, q2, q3]
  simp only [Tf, mul_sub, sum_sub_distrib]; ring

end Einstein1916.Hamilton
