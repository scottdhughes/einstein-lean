import EinsteinFormal.Nov1915.Alg80f

/-!
# Algebra for leg 80g: substitutions of the third and of the second degree at a point

At a point with g_μν = diag ε, ε_a = ±1, vanishing first derivatives and second derivatives H_{ab,cd}, the substitution
x_a = x'_a + ⅙ ε_a Σ C_{a,jkl} x'_j x'_k x'_l followed by x'_a = x''_a + ½ ε_a Σ B_{a,jk} x''_j x''_k, with B symmetric in
its last two indices and C in its last three, gives the new g_μν the first derivatives D = `qD B` and the second derivatives
H′ = `qH ε H B C`. In these the first derivatives of lg √−g are ½ Σ_a ε_a D_{aa,c}, its second derivatives
½ (Σ_a ε_a H′_{aa,cd} − Σ_ab ε_a ε_b D_{ab,c} D_{ab,d}), and Σ_μν g^{μν} Γ^α_μν is −ε_α Σ_j ε_j (D_{αj,j} − ½ D_{jj,α})
(`lgs_eta` and `con_eta` of the proof file). `cubic_for`: with B given, the C for which
Σ_a ε_a H′_{aa,cd} = Σ_ab ε_a ε_b D_{ab,c} D_{ab,d} and
Σ_j ε_j (H′_{aj,jd} − ½ H′_{jj,ad}) − Σ_jk ε_j ε_k D_{jk,d} (D_{aj,k} − ½ D_{jk,a}) = −ε_a W_ad for a given array W, when one
scalar equation holds. The first makes the second derivatives of lg √−g vanish; where Σ_μν g^{μν} Γ^α_μν vanishes at the
point, the second makes its first derivatives the array W. `quadS t` and `quadH t` are two choices of B for which the first
derivatives of lg √−g and the values of Σ_μν g^{μν} Γ^α_μν vanish (`qlin_s`, `qlin_h`) and for which, with H = 0 and W = 0,
the two sides of the scalar equation differ by 12 ε₁ε₂ε₃ t² and by −16 ε₁ε₂ε₃ t² (`qgap_s`, `qgap_h`); `qgap_split` has the
terms in H and W. `quad_cubic_exists`: B and C for every H symmetric in its last two indices and every W.
-/

set_option autoImplicit false

namespace Einstein1915.Nov25

open Finset

/-- The first derivatives of the new g_μν. -/
def qD (B : Fin 4 → Fin 4 → Fin 4 → ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ := fun a b c => B a b c + B b a c

/-- The second derivatives of the new g_μν. -/
def qH (e : Fin 4 → ℝ) (H : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (B : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun a b c d =>
  H a b c d + C a b c d + C b a c d + ∑ i, e i * (B i a c * B i b d + B i a d * B i b c)

/-- With B given: the C of the third degree, when the scalar equation `h` holds. -/
theorem cubic_for (e : Fin 4 → ℝ) (he : ∀ i, e i = 1 ∨ e i = -1) (H : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hH : ∀ a b c d, H a b c d = H a b d c) (B : Fin 4 → Fin 4 → Fin 4 → ℝ) (W : Fin 4 → Fin 4 → ℝ)
    (h : ∑ c, e c * (∑ a, e a * qH e H B 0 a a c c - ∑ a, ∑ b, e a * e b * qD B a b c * qD B a b c) =
      2 * ∑ a, e a * (∑ j, e j * (qH e H B 0 a j j a - qH e H B 0 j j a a / 2)
        - ∑ j, ∑ k, e j * e k * qD B j k a * (qD B a j k - qD B j k a / 2)) + 2 * ∑ a, W a a) :
    ∃ C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ, ((∀ a b c d, C a b c d = C a c b d) ∧ ∀ a b c d, C a b c d = C a b d c) ∧
      (∀ c d, ∑ a, e a * qH e H B C a a c d - ∑ a, ∑ b, e a * e b * qD B a b c * qD B a b d = 0) ∧
      ∀ a d, ∑ j, e j * (qH e H B C a j j d - qH e H B C j j a d / 2)
        - ∑ j, ∑ k, e j * e k * qD B j k d * (qD B a j k - qD B j k a / 2) = -(e a * W a d) := by
  have h1 : ∀ d, e d * e d = 1 := by intro d; rcases he d with h | h <;> rw [h] <;> norm_num
  have split : ∀ C a b c d, qH e H B C a b c d = qH e H B 0 a b c d + C a b c d + C b a c d := by
    intro C a b c d; simp only [qH, Pi.zero_apply]; ring
  have v : ∀ C c d, ∑ a, e a * qH e H B C a a c d = ∑ a, e a * qH e H B 0 a a c d + 2 * ∑ a, e a * C a a c d := by
    intro C c d; rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun a _ => by rw [split]; ring
  have w : ∀ C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ, (∀ a b c d, C a b c d = C a c b d) → ∀ a d,
      ∑ j, e j * (qH e H B C a j j d - qH e H B C j j a d / 2) =
      ∑ j, e j * (qH e H B 0 a j j d - qH e H B 0 j j a d / 2) + ∑ j, e j * C a j j d := by
    intro C hC a d; rw [← sum_add_distrib]
    exact sum_congr rfl fun j _ => by rw [split, split C j j a d, hC j a j d]; ring
  have tw : ∑ i, e i * (e i * W i i) = ∑ a, W a a := sum_congr rfl fun i _ => by linear_combination W i i * h1 i
  obtain ⟨C, hC, c1, c2⟩ := solve_cubic e he
    (fun c d => -(∑ a, e a * qH e H B 0 a a c d - ∑ a, ∑ b, e a * e b * qD B a b c * qD B a b d) / 2)
    (fun a d => -(∑ j, e j * (qH e H B 0 a j j d - qH e H B 0 j j a d / 2)
      - ∑ j, ∑ k, e j * e k * qD B j k d * (qD B a j k - qD B j k a / 2)) - e a * W a d)
    (by
      intro c d
      have s1 : ∀ a, qH e H B 0 a a c d = qH e H B 0 a a d c := by
        intro a; simp only [qH, Pi.zero_apply]; rw [hH a a c d]
        congr 1; exact sum_congr rfl fun i _ => by ring
      have s2 : ∑ a, ∑ b, e a * e b * qD B a b c * qD B a b d = ∑ a, ∑ b, e a * e b * qD B a b d * qD B a b c :=
        sum_congr rfl fun a _ => sum_congr rfl fun b _ => by ring
      simp only [s1, s2])
    (by
      obtain ⟨X, hX⟩ : ∃ X : Fin 4 → ℝ, ∀ a, ∑ j, e j * (qH e H B 0 a j j a - qH e H B 0 j j a a / 2)
          - ∑ j, ∑ k, e j * e k * qD B j k a * (qD B a j k - qD B j k a / 2) = X a := ⟨_, fun _ => rfl⟩
      obtain ⟨Y, hY⟩ : ∃ Y : Fin 4 → ℝ, ∀ c, ∑ a, e a * qH e H B 0 a a c c
          - ∑ a, ∑ b, e a * e b * qD B a b c * qD B a b c = Y c := ⟨_, fun _ => rfl⟩
      simp only [hX, hY] at h ⊢
      have e1 : ∑ i, e i * (-X i - e i * W i i) = -∑ i, e i * X i - ∑ a, W a a := by
        rw [← tw, ← sum_neg_distrib, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
      have e2 : ∑ i, e i * (-Y i / 2) = -(∑ i, e i * Y i) / 2 := by
        rw [← sum_neg_distrib, sum_div]; exact sum_congr rfl fun i _ => by ring
      rw [e1, e2]; linarith)
  refine ⟨C, hC, fun c d => ?_, fun a d => ?_⟩
  · rw [v, c1]; ring
  · rw [w C hC.1, c2]; ring

/-- B_{a,jk} = t for a, j, k the three indices 1, 2, 3 in any order. -/
noncomputable def quadS (t : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ := fun a b c =>
  if a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ≠ b ∧ b ≠ c ∧ a ≠ c then t else 0

/-- B_{2,13} = B_{2,31} = 2t and B_{3,12} = B_{3,21} = −2t. -/
noncomputable def quadH (t : ℝ) : Fin 4 → Fin 4 → Fin 4 → ℝ := fun a b c =>
  if (a = 2 ∧ (b = 1 ∧ c = 3 ∨ b = 3 ∧ c = 1)) then 2 * t else
  if (a = 3 ∧ (b = 1 ∧ c = 2 ∨ b = 2 ∧ c = 1)) then -2 * t else 0

/-- The scalar equation of `cubic_for` for H = 0 and W = 0, left side minus right side. -/
noncomputable def qgap (e : Fin 4 → ℝ) (B : Fin 4 → Fin 4 → Fin 4 → ℝ) : ℝ :=
  ∑ c, e c * (∑ a, e a * qH e 0 B 0 a a c c - ∑ a, ∑ b, e a * e b * qD B a b c * qD B a b c) -
      2 * ∑ a, e a * (∑ j, e j * (qH e 0 B 0 a j j a - qH e 0 B 0 j j a a / 2)
        - ∑ j, ∑ k, e j * e k * qD B j k a * (qD B a j k - qD B j k a / 2))

/-- The scalar equation of `cubic_for` in terms of `qgap`, of T = Σ ε_i ε_k (H_{ii,kk} − H_{ik,ik}) and of the trace of W. -/
theorem qgap_split (e : Fin 4 → ℝ) (H : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (hH : ∀ a b c d, H a b c d = H a b d c)
    (B : Fin 4 → Fin 4 → Fin 4 → ℝ) (W : Fin 4 → Fin 4 → ℝ)
    (h : qgap e B = 2 * ∑ a, W a a - 2 * ∑ i, ∑ k, e i * e k * (H i i k k - H i k i k)) :
    ∑ c, e c * (∑ a, e a * qH e H B 0 a a c c - ∑ a, ∑ b, e a * e b * qD B a b c * qD B a b c) =
      2 * ∑ a, e a * (∑ j, e j * (qH e H B 0 a j j a - qH e H B 0 j j a a / 2)
        - ∑ j, ∑ k, e j * e k * qD B j k a * (qD B a j k - qD B j k a / 2)) + 2 * ∑ a, W a a := by
  have s : ∀ a b c d, qH e H B 0 a b c d = H a b c d + qH e 0 B 0 a b c d := by
    intro a b c d; simp only [qH, Pi.zero_apply]; ring
  have q : ∀ a j, H a j j a = H a j a j := fun a j => hH a j j a
  unfold qgap at h
  simp only [s, q]
  generalize qH e 0 B 0 = N at h ⊢
  obtain ⟨P, hP⟩ : ∃ P : Fin 4 → ℝ, ∀ c, ∑ a, ∑ b, e a * e b * qD B a b c * qD B a b c = P c := ⟨_, fun _ => rfl⟩
  obtain ⟨R, hR⟩ : ∃ R : Fin 4 → ℝ, ∀ a, ∑ j, ∑ k, e j * e k * qD B j k a * (qD B a j k - qD B j k a / 2) = R a :=
    ⟨_, fun _ => rfl⟩
  simp only [hP, hR] at h ⊢
  simp only [Fin.sum_univ_four] at h ⊢
  linarith

set_option maxHeartbeats 4000000 in
theorem qgap_s (e : Fin 4 → ℝ) (he : ∀ i, e i = 1 ∨ e i = -1) (t : ℝ) :
    qgap e (quadS t) = 12 * (e 1 * e 2 * e 3) * t ^ 2 := by
  unfold qgap
  simp [Fin.sum_univ_four, qH, qD, quadS]
  rcases he 1 with h1 | h1 <;> rcases he 2 with h2 | h2 <;> rcases he 3 with h3 | h3 <;> rw [h1, h2, h3] <;> ring

set_option maxHeartbeats 4000000 in
theorem qgap_h (e : Fin 4 → ℝ) (he : ∀ i, e i = 1 ∨ e i = -1) (t : ℝ) :
    qgap e (quadH t) = -16 * (e 1 * e 2 * e 3) * t ^ 2 := by
  unfold qgap
  simp [Fin.sum_univ_four, qH, qD, quadH]
  rcases he 1 with h1 | h1 <;> rcases he 2 with h2 | h2 <;> rcases he 3 with h3 | h3 <;> rw [h1, h2, h3] <;> ring

theorem qlin_s (e : Fin 4 → ℝ) (t : ℝ) : (∀ c, ∑ a, e a * qD (quadS t) a a c = 0) ∧
    ∀ a, ∑ j, e j * (qD (quadS t) a j j - qD (quadS t) j j a / 2) = 0 := by
  constructor <;> intro c <;> fin_cases c <;> simp [qD, quadS]

theorem qlin_h (e : Fin 4 → ℝ) (t : ℝ) : (∀ c, ∑ a, e a * qD (quadH t) a a c = 0) ∧
    ∀ a, ∑ j, e j * (qD (quadH t) a j j - qD (quadH t) j j a / 2) = 0 := by
  constructor <;> intro c <;> fin_cases c <;> simp [Fin.sum_univ_four, qD, quadH]

/-- For every H symmetric in its last two indices and every W: B of the second degree and C of the third, after which
Σ_a ε_a D_{aa,c} = 0, Σ_j ε_j (D_{aj,j} − ½ D_{jj,a}) = 0, Σ_a ε_a H′_{aa,cd} = Σ_ab ε_a ε_b D_{ab,c} D_{ab,d}, and
Σ_j ε_j (H′_{aj,jd} − ½ H′_{jj,ad}) − Σ_jk ε_j ε_k D_{jk,d} (D_{aj,k} − ½ D_{jk,a}) = −ε_a W_ad, with D = `qD B` and
H′ = `qH ε H B C`. -/
theorem quad_cubic_exists (e : Fin 4 → ℝ) (he : ∀ i, e i = 1 ∨ e i = -1) (H : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hH : ∀ a b c d, H a b c d = H a b d c) (W : Fin 4 → Fin 4 → ℝ) :
    ∃ (B : Fin 4 → Fin 4 → Fin 4 → ℝ) (C : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ), (∀ a b c, B a b c = B a c b) ∧
      ((∀ a b c d, C a b c d = C a c b d) ∧ ∀ a b c d, C a b c d = C a b d c) ∧
      (∀ c, ∑ a, e a * qD B a a c = 0) ∧ (∀ a, ∑ j, e j * (qD B a j j - qD B j j a / 2) = 0) ∧
      (∀ c d, ∑ a, e a * qH e H B C a a c d - ∑ a, ∑ b, e a * e b * qD B a b c * qD B a b d = 0) ∧
      ∀ a d, ∑ j, e j * (qH e H B C a j j d - qH e H B C j j a d / 2)
        - ∑ j, ∑ k, e j * e k * qD B j k d * (qD B a j k - qD B j k a / 2) = -(e a * W a d) := by
  have p : (e 1 * e 2 * e 3) * (e 1 * e 2 * e 3) = 1 := by
    rcases he 1 with h1 | h1 <;> rcases he 2 with h2 | h2 <;> rcases he 3 with h3 | h3 <;> rw [h1, h2, h3] <;> norm_num
  have g := qgap_s e he; have g' := qgap_h e he
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = 2 * ∑ a, W a a - 2 * ∑ i, ∑ k, e i * e k * (H i i k k - H i k i k) := ⟨_, rfl⟩
  generalize e 1 * e 2 * e 3 = u at p g g'
  by_cases hs : 0 ≤ u * S
  · have h2 := Real.sq_sqrt (show 0 ≤ u * S / 12 by linarith)
    generalize √(u * S / 12) = t at h2
    obtain ⟨C, hC, c3, c4⟩ := cubic_for e he H hH (quadS t) W (qgap_split e H hH _ W (by
      rw [g, ← hS, h2]; linear_combination S * p))
    exact ⟨quadS t, C, by intro a b c; fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [quadS], hC,
      (qlin_s e t).1, (qlin_s e t).2, c3, c4⟩
  · have h2 := Real.sq_sqrt (show 0 ≤ -(u * S) / 16 by linarith)
    generalize √(-(u * S) / 16) = t at h2
    obtain ⟨C, hC, c3, c4⟩ := cubic_for e he H hH (quadH t) W (qgap_split e H hH _ W (by
      rw [g', ← hS, h2]; linear_combination S * p))
    exact ⟨quadH t, C, by intro a b c; fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [quadH], hC,
      (qlin_h e t).1, (qlin_h e t).2, c3, c4⟩

end Einstein1915.Nov25
