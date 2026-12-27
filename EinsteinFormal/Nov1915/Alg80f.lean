import Mathlib

/-!
# Algebra for leg 80f: the coefficients of a substitution of the third degree

`solve_cubic`: coefficients C_{a,bcd}, symmetric in b, c, d, with given contractions Σ_a ε_a C_{a,acd} and Σ_j ε_j C_{a,jjd},
whenever the two have the same trace. `cubic_exists`: for second derivatives H_{ab,cd} of the g_μν and an array W with trace
T = Σ ε_i ε_k (H_{ii,kk} − H_{ik,ik}), the C for which the new second derivatives H′ = H + C + Cᵀ have Σ_a ε_a H′_{aa,cd} = 0
and Σ_j ε_j H′_{aj,jd} = −ε_a W_ad. Here ε_a = ±1 is the diagonal of the g_μν at the point.
-/

set_option autoImplicit false

namespace Einstein1915.Nov25

open Finset

/-- ε_a δ_ab. -/
def et (e : Fin 4 → ℝ) (a b : Fin 4) : ℝ := if a = b then e a else 0

theorem et_pick (e : Fin 4 → ℝ) (he : ∀ i, e i = 1 ∨ e i = -1) (f : Fin 4 → ℝ) (d : Fin 4) :
    ∑ a, e a * et e a d * f a = f d := by
  have h : e d * e d = 1 := by rcases he d with h | h <;> rw [h] <;> norm_num
  simp [et, h]

theorem et_trace (e : Fin 4 → ℝ) (he : ∀ i, e i = 1 ∨ e i = -1) : ∑ a, e a * et e a a = 4 := by
  have h : ∀ d, e d * e d = 1 := by intro d; rcases he d with h | h <;> rw [h] <;> norm_num
  simp [et, h]

theorem solve_cubic (e : Fin 4 → ℝ) (he : ∀ i, e i = 1 ∨ e i = -1) (Q V : Fin 4 → Fin 4 → ℝ)
    (hQ : ∀ c d, Q c d = Q d c) (ht : ∑ i, e i * V i i = ∑ i, e i * Q i i) :
    ∃ C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ, ((∀ a b c d, C a b c d = C a c b d) ∧ ∀ a b c d, C a b c d = C a b d c) ∧
      (∀ c d, ∑ a, e a * C a a c d = Q c d) ∧ ∀ a d, ∑ j, e j * C a j j d = V a d := by
  obtain ⟨t, htQ⟩ : ∃ t, t = ∑ i, e i * Q i i := ⟨_, rfl⟩
  have htV : ∑ i, e i * V i i = t := by rw [ht, htQ]
  obtain ⟨Z, hZ⟩ : ∃ Z : Fin 4 → Fin 4 → ℝ, ∀ a b, Z a b = (3 * Q a b - (V a b + V b a) / 2 - et e a b * t / 6) / 16 :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Fin 4 → Fin 4 → ℝ, ∀ a b, M a b = (V a b - 2 * Z a b - et e a b * t / 12) / 6 := ⟨_, fun _ _ => rfl⟩
  have es : ∀ a b, et e a b = et e b a := by
    intro a b; unfold et; by_cases h : a = b
    · subst h; rfl
    · simp [h, Ne.symm h]
  have Zs : ∀ a b, Z a b = Z b a := by intro a b; rw [hZ, hZ, hQ a b, es a b]; ring
  have p4 := et_trace e he
  have tZ : ∑ a, e a * Z a a = t / 12 := by
    have : ∑ a, e a * Z a a = (3 * ∑ a, e a * Q a a - ∑ a, e a * V a a - (∑ a, e a * et e a a) * t / 6) / 16 := by
      simp only [Fin.sum_univ_four, hZ]; ring
    rw [this, ← htQ, htV, p4]; ring
  have tM : ∑ a, e a * M a a = t / 12 := by
    have : ∑ a, e a * M a a = (∑ a, e a * V a a - 2 * ∑ a, e a * Z a a - (∑ a, e a * et e a a) * t / 12) / 6 := by
      simp only [Fin.sum_univ_four, hM]; ring
    rw [this, tZ, htV, p4]; ring
  refine ⟨fun a b c d => M a b * et e c d + M a c * et e b d + M a d * et e b c
      + et e a b * Z c d + et e a c * Z b d + et e a d * Z b c, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro a b c d; simp only; rw [es b c, Zs b c]; ring
  · intro a b c d; simp only; rw [es c d, Zs c d]; ring
  · intro c d
    have : ∑ a, e a * (M a a * et e c d + M a c * et e a d + M a d * et e a c
        + et e a a * Z c d + et e a c * Z a d + et e a d * Z a c) = (∑ a, e a * M a a) * et e c d
        + ∑ a, e a * et e a d * M a c + ∑ a, e a * et e a c * M a d + (∑ a, e a * et e a a) * Z c d
        + ∑ a, e a * et e a c * Z a d + ∑ a, e a * et e a d * Z a c := by
      simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by ring
    refine this.trans ?_
    rw [et_pick e he, et_pick e he, et_pick e he, et_pick e he, tM, p4, hM, hM, Zs d c, es d c, hZ]; ring
  · intro a d
    have : ∑ j, e j * (M a j * et e j d + M a j * et e j d + M a d * et e j j
        + et e a j * Z j d + et e a j * Z j d + et e a d * Z j j) = 2 * ∑ j, e j * et e j d * M a j
        + M a d * ∑ j, e j * et e j j + 2 * ∑ j, e j * et e j a * Z j d + et e a d * ∑ j, e j * Z j j := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [es a j]; ring
    refine this.trans ?_
    rw [et_pick e he, et_pick e he, tZ, p4, hM]; ring

/-- Second derivatives H_{ab,cd} and an array W whose trace is T = Σ ε_i ε_k (H_{ii,kk} − H_{ik,ik}): coefficients C of the third
degree after which H′ = H + C + Cᵀ has Σ_a ε_a H′_{aa,cd} = 0 and Σ_j ε_j H′_{aj,jd} = −ε_a W_ad. -/
theorem cubic_exists (e : Fin 4 → ℝ) (he : ∀ i, e i = 1 ∨ e i = -1) (H : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hH : ∀ a b c d, H a b c d = H a b d c) (W : Fin 4 → Fin 4 → ℝ)
    (hW : ∑ a, W a a = ∑ i, ∑ k, e i * e k * (H i i k k - H i k i k)) :
    ∃ C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ, ((∀ a b c d, C a b c d = C a c b d) ∧ ∀ a b c d, C a b c d = C a b d c) ∧
      (∀ c d, ∑ a, e a * (H a a c d + C a a c d + C a a c d) = 0) ∧
      ∀ a d, ∑ j, e j * (H a j j d + C a j j d + C j a j d) = -(e a * W a d) := by
  have h1 : ∀ d, e d * e d = 1 := by intro d; rcases he d with h | h <;> rw [h] <;> norm_num
  obtain ⟨C, hC, c1, c2⟩ := solve_cubic e he (fun c d => -(∑ a, e a * H a a c d) / 2)
    (fun a d => -(∑ j, e j * H a j j d) - -(∑ j, e j * H j j a d) / 2 - e a * W a d)
    (fun c d => by simp only [hH _ _ c d])
    (by
      have q : ∀ a j, H a j j a = H a j a j := fun a j => hH a j j a
      have s : ∑ i, e i * (-(∑ j, e j * H i j j i) - -(∑ j, e j * H j j i i) / 2 - e i * W i i)
          = ∑ i, e i * (-(∑ j, e j * H i j j i) - -(∑ j, e j * H j j i i) / 2) - ∑ i, W i i := by
        rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ => by linear_combination (-W i i) * h1 i
      rw [s, hW]
      simp only [q, Fin.sum_univ_four]
      ring)
  refine ⟨C, hC, fun c d => ?_, fun a d => ?_⟩
  · have : ∑ a, e a * (H a a c d + C a a c d + C a a c d) = ∑ a, e a * H a a c d + 2 * ∑ a, e a * C a a c d := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun a _ => by ring
    rw [this, c1]; ring
  · have : ∑ j, e j * (H a j j d + C a j j d + C j a j d)
        = ∑ j, e j * H a j j d + ∑ j, e j * C a j j d + ∑ j, e j * C j j a d := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [hC.1 j a j d]; ring
    rw [this, c2, c1]; ring

end Einstein1915.Nov25
