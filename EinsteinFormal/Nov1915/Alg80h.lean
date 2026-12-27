import EinsteinFormal.Nov1915.Alg80f

/-!
# Algebra for leg 80h: the coefficients of a substitution of the fourth degree

`solve_quartic`: coefficients C_{a,bcdf}, symmetric in b, c, d, f, with given contractions Σ_l ε_l C_{l,lbcd} = A_{bcd} and
Σ_j ε_j C_{a,jjcd} = B_{a,cd}, exist just when Σ_i ε_i A_{iic} = Σ_a ε_a B_{a,ac} (A symmetric, B symmetric in its last two
indices). Here ε_a = ±1 is the diagonal of the g_μν at the point. In forms: q_a = (ε_a/24) Σ C_{a,bcdf} x_b x_c x_d x_f has
Σ_a ∂q_a/∂x_a = ⅙ Σ A_{bcd} x_b x_c x_d and Σ_i ε_i ∂²q_a/∂x_i² = ½ ε_a Σ B_{a,cd} x_c x_d. The C is found in two steps:
`lift_box` has the second contraction alone, `lift_div` the first for an array without trace, the second contraction being 0.
-/

set_option autoImplicit false

namespace Einstein1915.Nov25

open Finset

/-- C_{a,bcdf} is symmetric in b, c, d, f. -/
def Sy4 (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : Prop :=
  (∀ a b c d f, C a b c d f = C a c b d f) ∧ (∀ a b c d f, C a b c d f = C a b d c f) ∧ ∀ a b c d f, C a b c d f = C a b c f d

/-- The array ε_a δ_ab is symmetric. -/
theorem et_comm (e : Fin 4 → ℝ) (a b : Fin 4) : et e a b = et e b a := by
  unfold et; by_cases h : a = b
  · subst h; rfl
  · simp [h, Ne.symm h]

/-- Coefficients P_{a,bcdf}, symmetric in b, c, d, f, with Σ_j ε_j P_{a,jjcd} = B_{a,cd}. -/
theorem lift_box (e : Fin 4 → ℝ) (he : ∀ i, e i = 1 ∨ e i = -1) (B : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hB : ∀ a c d, B a c d = B a d c) :
    ∃ P : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ, Sy4 P ∧ ∀ a c d, ∑ j, e j * P a j j c d = B a c d := by
  obtain ⟨β, hβ⟩ : ∃ β : Fin 4 → ℝ, ∀ a, β a = ∑ j, e j * B a j j := ⟨_, fun _ => rfl⟩
  have es := et_comm e
  have p4 := et_trace e he
  refine ⟨fun a b c d f => 1 / 8 * (et e b c * B a d f + et e b d * B a c f + et e b f * B a c d + et e c d * B a b f
      + et e c f * B a b d + et e d f * B a b c)
      - 1 / 48 * (et e b c * et e d f + et e b d * et e c f + et e b f * et e c d) * β a, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro a b c d f; simp only; rw [es c b, hB a c b]; ring
  · intro a b c d f; simp only; rw [es d c, hB a d c]; ring
  · intro a b c d f; simp only; rw [es f d, hB a f d]; ring
  · intro a c d
    have : ∑ j, e j * (1 / 8 * (et e j j * B a c d + et e j c * B a j d + et e j d * B a j c + et e j c * B a j d
          + et e j d * B a j c + et e c d * B a j j)
          - 1 / 48 * (et e j j * et e c d + et e j c * et e j d + et e j d * et e j c) * β a)
        = 1 / 8 * ((∑ j, e j * et e j j) * B a c d + 2 * ∑ j, e j * et e j c * B a j d + 2 * ∑ j, e j * et e j d * B a j c
          + et e c d * ∑ j, e j * B a j j)
          - 1 / 48 * ((∑ j, e j * et e j j) * et e c d + 2 * ∑ j, e j * et e j c * et e j d) * β a := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    refine this.trans ?_
    rw [et_pick e he, et_pick e he, et_pick e he, p4, ← hβ, hB a d c]; ring

/-- For T_{bcd} symmetric with Σ_i ε_i T_{iid} = 0: coefficients Q_{a,bcdf}, symmetric in b, c, d, f, with
Σ_l ε_l Q_{l,lbcd} = T_{bcd} and Σ_j ε_j Q_{a,jjcd} = 0. -/
theorem lift_div (e : Fin 4 → ℝ) (he : ∀ i, e i = 1 ∨ e i = -1) (T : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (h1 : ∀ b c d, T b c d = T c b d) (h2 : ∀ b c d, T b c d = T b d c) (h0 : ∀ d, ∑ i, e i * T i i d = 0) :
    ∃ Q : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ, Sy4 Q ∧ (∀ b c d, ∑ l, e l * Q l l b c d = T b c d) ∧
      ∀ a c d, ∑ j, e j * Q a j j c d = 0 := by
  have es := et_comm e
  have p4 := et_trace e he
  refine ⟨fun a b c d f => 4 / 25 * (et e a b * T c d f + et e a c * T b d f + et e a d * T b c f + et e a f * T b c d)
      - 1 / 25 * (et e b c * T a d f + et e b d * T a c f + et e b f * T a c d + et e c d * T a b f + et e c f * T a b d
        + et e d f * T a b c), ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro a b c d f; simp only; rw [es c b, h1 c b f, h1 c b d, h2 a c b]; ring
  · intro a b c d f; simp only; rw [es d c, h1 d c f, h2 b d c, h2 a d c]; ring
  · intro a b c d f; simp only; rw [es f d, h2 c f d, h2 b f d, h2 a f d]; ring
  · intro b c d
    have : ∑ l, e l * (4 / 25 * (et e l l * T b c d + et e l b * T l c d + et e l c * T l b d + et e l d * T l b c)
          - 1 / 25 * (et e l b * T l c d + et e l c * T l b d + et e l d * T l b c + et e b c * T l l d + et e b d * T l l c
            + et e c d * T l l b))
        = 4 / 25 * ((∑ l, e l * et e l l) * T b c d + ∑ l, e l * et e l b * T l c d + ∑ l, e l * et e l c * T l b d
          + ∑ l, e l * et e l d * T l b c)
          - 1 / 25 * (∑ l, e l * et e l b * T l c d + ∑ l, e l * et e l c * T l b d + ∑ l, e l * et e l d * T l b c
            + et e b c * ∑ l, e l * T l l d + et e b d * ∑ l, e l * T l l c + et e c d * ∑ l, e l * T l l b) := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun l _ => by ring
    refine this.trans ?_
    rw [et_pick e he, et_pick e he, et_pick e he, p4, h0, h0, h0]
    linear_combination (-3 / 25 : ℝ) * h1 b c d - 3 / 25 * h2 b c d - 3 / 25 * h1 b d c
  · intro a c d
    have : ∑ j, e j * (4 / 25 * (et e a j * T j c d + et e a j * T j c d + et e a c * T j j d + et e a d * T j j c)
          - 1 / 25 * (et e j j * T a c d + et e j c * T a j d + et e j d * T a j c + et e j c * T a j d + et e j d * T a j c
            + et e c d * T a j j))
        = 4 / 25 * (2 * ∑ j, e j * et e j a * T j c d + et e a c * ∑ j, e j * T j j d + et e a d * ∑ j, e j * T j j c)
          - 1 / 25 * ((∑ j, e j * et e j j) * T a c d + 2 * ∑ j, e j * et e j c * T a j d + 2 * ∑ j, e j * et e j d * T a j c
            + et e c d * ∑ j, e j * T j j a) := by
      simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [es a j, h1 a j j, h2 j a j]; ring
    refine this.trans ?_
    rw [et_pick e he, et_pick e he, et_pick e he, p4, h0, h0, h0, h2 a d c]; ring

/-- For A symmetric and B symmetric in its last two indices: coefficients C_{a,bcdf}, symmetric in b, c, d, f, with
Σ_l ε_l C_{l,lbcd} = A_{bcd} and Σ_j ε_j C_{a,jjcd} = B_{a,cd} exist just when Σ_i ε_i A_{iic} = Σ_a ε_a B_{a,ac} for every c. -/
theorem solve_quartic (e : Fin 4 → ℝ) (he : ∀ i, e i = 1 ∨ e i = -1) (A B : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hA1 : ∀ b c d, A b c d = A c b d) (hA2 : ∀ b c d, A b c d = A b d c) (hB : ∀ a c d, B a c d = B a d c) :
    (∃ C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ, Sy4 C ∧ (∀ b c d, ∑ l, e l * C l l b c d = A b c d) ∧
        ∀ a c d, ∑ j, e j * C a j j c d = B a c d)
      ↔ ∀ c, ∑ i, e i * A i i c = ∑ a, e a * B a a c := by
  constructor
  · rintro ⟨C, ⟨s1, s2, -⟩, cA, cB⟩ c
    simp only [← cA, ← cB, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by rw [s2 l i i l c, s1 l i l i c]; ring
  · intro ht
    obtain ⟨P, ⟨p1, p2, p3⟩, hP⟩ := lift_box e he B hB
    obtain ⟨Q, ⟨q1, q2, q3⟩, hQ1, hQ2⟩ := lift_div e he (fun b c d => A b c d - ∑ l, e l * P l l b c d)
      (fun b c d => by simp only [hA1 b c d, p2 _ _ b c d])
      (fun b c d => by simp only [hA2 b c d, p3 _ _ b c d])
      (fun d => by
        simp only [mul_sub, Finset.sum_sub_distrib, ht d, Finset.mul_sum]
        rw [Finset.sum_comm, sub_eq_zero]
        refine Finset.sum_congr rfl fun l _ => ?_
        rw [← hP l l d, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by rw [p1 l l i i d, p2 l i l i d]; ring)
    refine ⟨fun a b c d f => P a b c d f + Q a b c d f, ⟨fun a b c d f => ?_, fun a b c d f => ?_, fun a b c d f => ?_⟩,
      fun b c d => ?_, fun a c d => ?_⟩
    · simp only; rw [p1 a b c d f, q1 a b c d f]
    · simp only; rw [p2 a b c d f, q2 a b c d f]
    · simp only; rw [p3 a b c d f, q3 a b c d f]
    · simp only [mul_add, Finset.sum_add_distrib, hQ1]; ring
    · simp only [mul_add, Finset.sum_add_distrib, hQ2, hP]; ring

end Einstein1915.Nov25
