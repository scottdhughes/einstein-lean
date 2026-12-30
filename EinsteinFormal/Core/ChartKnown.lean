import EinsteinFormal.Core.ChartAlgebra

/-!
# Polynomials whose low coefficients lie in a subalgebra

`T` a set of parameters, `A` a subalgebra of the real functions on `T`, `p : T → ℝ[x₁, …, x₄]` a family of polynomials. `Dg A d p`: the coefficients
of `p` of degree `d` are functions in `A`; `Kn A t p`: those of all degrees below `t`; `Zn A B r a p`: `Kn A (a − i) (□ⁱ p)` for `i ≤ r`,
`□ = Σ Bʲᵏ ∂ⱼ∂ₖ`. The families with `Zn A B r a` form an algebra (`Zn.mul`), and `∂ⱼ` leads from `Zn A B r a` to `Zn A B r (a − 1)`.
`dg_of_box`: for `□ = Σ sⱼ ∂ⱼ∂ⱼ` with `s 3 ≠ 0` the coefficients of `p` of degree `d` lie in `A` if those of `□ˢ p` of degree `d − 2 s` do and those of
`p` of degree `d` with `x₄`-exponent less than `2 s`.
-/

namespace EinsteinCore.Wave

open MvPolynomial Finset

variable {T : Type*} (A : Subalgebra ℝ (T → ℝ)) (B : Matrix (Fin 4) (Fin 4) ℝ)

/-- The coefficients of degree `d` are functions in `A`. -/
def Dg (d : ℕ) (p : T → MvPolynomial (Fin 4) ℝ) : Prop := ∀ k : Fin 4 →₀ ℕ, k.degree = d → (fun t => (p t).coeff k) ∈ A

/-- The coefficients of degree less than `a` are functions in `A`. -/
def Kn (a : ℕ) (p : T → MvPolynomial (Fin 4) ℝ) : Prop := ∀ k : Fin 4 →₀ ℕ, k.degree < a → (fun t => (p t).coeff k) ∈ A

/-- `Kn A (a − i) (□ⁱ p)` for `i ≤ r`. -/
def Zn : ℕ → ℕ → (T → MvPolynomial (Fin 4) ℝ) → Prop
  | 0, a, p => Kn A a p
  | r + 1, a, p => Kn A a p ∧ Zn r (a - 1) fun t => box B (p t)

variable {A B} {p r : T → MvPolynomial (Fin 4) ℝ} {a b d : ℕ}

theorem Kn.mono (h : Kn A b p) (hab : a ≤ b) : Kn A a p := fun k hk => h k (hk.trans_le hab)

theorem Kn.succ (h : Kn A d p) (h' : Dg A d p) : Kn A (d + 1) p := fun k hk =>
  (Nat.lt_succ_iff_lt_or_eq.1 hk).elim (h k) (h' k)

theorem Kn.dg (h : Kn A a p) (hd : d < a) : Dg A d p := fun k hk => h k (hk ▸ hd)

theorem kn_zero : Kn A 0 p := fun _ hk => absurd hk (Nat.not_lt_zero _)

theorem kn_of_ord (h : ∀ t, p t ∈ ordI (Fin 4) ℝ b) (hab : a ≤ b) : Kn A a p := fun k hk => by
  have : (fun t => (p t).coeff k) = 0 := funext fun t => h t k (hk.trans_le hab)
  rw [this]; exact A.zero_mem

theorem Kn.add (hp : Kn A a p) (hr : Kn A a r) : Kn A a fun t => p t + r t := fun k hk => by
  have : (fun t => (p t + r t).coeff k) = (fun t => (p t).coeff k) + fun t => (r t).coeff k := funext fun t => by simp
  rw [this]; exact A.add_mem (hp k hk) (hr k hk)

/-- A product, with the orders of the factors taken into account. -/
theorem Kn.mul_ord {α β : ℕ} (hp : Kn A a p) (hr : Kn A b r) (op : ∀ t, p t ∈ ordI (Fin 4) ℝ α) (or : ∀ t, r t ∈ ordI (Fin 4) ℝ β) {c : ℕ}
    (h1 : c ≤ a + β) (h2 : c ≤ b + α) : Kn A c fun t => p t * r t := fun k hk => by
  classical
  have : (fun t => (p t * r t).coeff k) = ∑ x ∈ antidiagonal k, (fun t => (p t).coeff x.1) * fun t => (r t).coeff x.2 := by
    funext t; simp [coeff_mul, Finset.sum_apply]
  rw [this]
  refine A.sum_mem fun x hx => ?_
  have hd : x.1.degree + x.2.degree = k.degree := by rw [← map_add, mem_antidiagonal.1 hx]
  rcases Nat.lt_or_ge x.1.degree α with h | h
  · have : (fun t => (p t).coeff x.1) = 0 := funext fun t => op t _ h
    rw [this, zero_mul]; exact A.zero_mem
  rcases Nat.lt_or_ge x.2.degree β with h' | h'
  · have : (fun t => (r t).coeff x.2) = 0 := funext fun t => or t _ h'
    rw [this, mul_zero]; exact A.zero_mem
  exact A.mul_mem (hp _ (by omega)) (hr _ (by omega))

theorem mem_ordI_zero (x : MvPolynomial (Fin 4) ℝ) : x ∈ ordI (Fin 4) ℝ 0 := fun _ hm => absurd hm (Nat.not_lt_zero _)

theorem Kn.mul (hp : Kn A a p) (hr : Kn A a r) : Kn A a fun t => p t * r t :=
  hp.mul_ord hr (fun _ => mem_ordI_zero _) (fun _ => mem_ordI_zero _) le_rfl le_rfl

theorem kn_C (c : ℝ) : Kn A a fun _ => C c := fun k _ => by
  classical
  have : (fun _ : T => (C c : MvPolynomial (Fin 4) ℝ).coeff k) = algebraMap ℝ (T → ℝ) (if k = 0 then c else 0) := by
    funext t; rw [coeff_C]; rfl
  rw [this]; exact A.algebraMap_mem _

theorem Kn.pd (hp : Kn A a p) (j : Fin 4) : Kn A (a - 1) fun t => pderiv j (p t) := fun k hk => by
  have : (fun t => (pderiv j (p t)).coeff k) = ((k j : ℝ) + 1) • fun t => (p t).coeff (k + Finsupp.single j 1) := by
    funext t; simp [coeff_pderiv, mul_comm]
  rw [this]
  exact A.smul_mem (hp _ (by rw [map_add, Finsupp.degree_single]; omega)) _

/-- `p` from its derivatives. -/
theorem kn_of_pd (h0 : Kn A 1 p) (h : ∀ j, Kn A a fun t => pderiv j (p t)) : Kn A (a + 1) p := fun k hk => by
  rcases Nat.eq_zero_or_pos k.degree with h1 | h1
  · exact h0 k (by omega)
  obtain ⟨j, hj⟩ : ∃ j, k j ≠ 0 := by
    by_contra hc
    push Not at hc
    rw [show k = 0 from Finsupp.ext hc] at h1; simp at h1
  have h2 : k - Finsupp.single j 1 + Finsupp.single j 1 = k := tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hj))
  have h3 := congrArg Finsupp.degree h2
  rw [map_add, Finsupp.degree_single] at h3
  generalize k - Finsupp.single j 1 = l at h2 h3
  have h4 := h j l (by omega)
  have h5 : (fun t => (p t).coeff k) = ((l j : ℝ) + 1)⁻¹ • fun t => (pderiv j (p t)).coeff l := by
    have hne : (l j : ℝ) + 1 ≠ 0 := by positivity
    funext t
    rw [Pi.smul_apply, coeff_pderiv, h2, smul_eq_mul, mul_comm ((p t).coeff k), inv_mul_cancel_left₀ hne]
  rw [h5]; exact A.smul_mem h4 _

theorem kn_box : Kn A a p → Kn A (a - 2) fun t => box B (p t) := fun hp => by
  have h : ∀ i j, Kn A (a - 2) fun t => C (B i j) * pderiv i (pderiv j (p t)) := fun i j => (kn_C _).mul ((hp.pd j).pd i)
  have e : (fun t => box B (p t)) = fun t => ∑ i, ∑ j, C (B i j) * pderiv i (pderiv j (p t)) := funext fun t => box_apply _ _
  rw [e]
  simp only [Fin.sum_univ_four]
  exact ((((((h 0 0).add (h 0 1)).add (h 0 2)).add (h 0 3)).add ((((h 1 0).add (h 1 1)).add (h 1 2)).add (h 1 3))).add
    ((((h 2 0).add (h 2 1)).add (h 2 2)).add (h 2 3))).add ((((h 3 0).add (h 3 1)).add (h 3 2)).add (h 3 3))

/-! ## The filtered algebra -/

theorem zn_zero : ∀ {r : ℕ} {p : T → MvPolynomial (Fin 4) ℝ}, Zn A B r 0 p
  | 0, _ => kn_zero
  | _ + 1, _ => ⟨kn_zero, zn_zero⟩

theorem Zn.kn : ∀ {r : ℕ} {p : T → MvPolynomial (Fin 4) ℝ}, Zn A B r a p → Kn A a p
  | 0, _, h => h
  | _ + 1, _, h => h.1

theorem Zn.mono : ∀ {r a b : ℕ} {p : T → MvPolynomial (Fin 4) ℝ}, Zn A B r b p → a ≤ b → Zn A B r a p
  | 0, _, _, _, h, hab => Kn.mono h hab
  | _ + 1, _, _, _, h, hab => ⟨h.1.mono hab, h.2.mono (by omega)⟩

theorem Zn.pred : ∀ {r a : ℕ} {p : T → MvPolynomial (Fin 4) ℝ}, Zn A B (r + 1) a p → Zn A B r a p
  | 0, _, _, h => h.1
  | _ + 1, _, _, h => ⟨h.1, h.2.pred⟩

/-- Coefficients known to the degree `a + r` suffice. -/
theorem zn_of_kn : ∀ {r a : ℕ} {p : T → MvPolynomial (Fin 4) ℝ}, Kn A (a + r) p → Zn A B r a p
  | 0, _, _, h => h
  | _ + 1, 0, _, _ => zn_zero
  | _ + 1, _ + 1, _, h => ⟨h.mono (by omega), zn_of_kn ((kn_box h).mono (by omega))⟩

theorem Zn.add : ∀ {r a : ℕ} {p q : T → MvPolynomial (Fin 4) ℝ}, Zn A B r a p → Zn A B r a q → Zn A B r a fun t => p t + q t
  | 0, _, _, _, hp, hq => Kn.add hp hq
  | _ + 1, _, _, _, hp, hq => ⟨hp.1.add hq.1, by simpa only [map_add] using hp.2.add hq.2⟩

theorem zn_C (c : ℝ) : ∀ {r a : ℕ}, Zn A B r a fun _ => C c
  | 0, _ => kn_C c
  | _ + 1, _ => ⟨kn_C c, by
      have : (fun _ : T => box B (C c)) = fun _ => C 0 := by funext t; simp [box_apply]
      rw [this]; exact zn_C 0⟩

theorem Zn.pd (j : Fin 4) : ∀ {r a : ℕ} {p : T → MvPolynomial (Fin 4) ℝ}, Zn A B r a p → Zn A B r (a - 1) fun t => pderiv j (p t)
  | 0, _, _, h => Kn.pd h j
  | _ + 1, _, _, h => ⟨h.1.pd j, by simpa only [pderiv_box] using h.2.pd j⟩

theorem Zn.mul (hB : B.IsSymm) : ∀ {r a : ℕ} {p q : T → MvPolynomial (Fin 4) ℝ}, Zn A B r a p → Zn A B r a q → Zn A B r a fun t => p t * q t
  | 0, _, _, _, hp, hq => Kn.mul hp hq
  | r + 1, a, p, q, hp, hq => by
    refine ⟨hp.1.mul hq.1, ?_⟩
    have hp' := hp.pred.mono (Nat.sub_le a 1)
    have hq' := hq.pred.mono (Nat.sub_le a 1)
    have h : ∀ i j, Zn A B r (a - 1) fun t => pderiv i (p t) * (C (B i j) * pderiv j (q t)) := fun i j =>
      (hp.pred.pd i).mul hB ((zn_C _).mul hB (hq.pred.pd j))
    have e : (fun t => box B (p t * q t)) = fun t => p t * box B (q t) + q t * box B (p t)
        + C 2 * ∑ i, ∑ j, pderiv i (p t) * (C (B i j) * pderiv j (q t)) := funext fun t => by
      rw [box_mul hB, map_ofNat]; simp only [gr, mul_sum]
    rw [e]
    refine ((hp'.mul hB hq.2).add (hq'.mul hB hp.2)).add ((zn_C _).mul hB ?_)
    simp only [Fin.sum_univ_four]
    exact ((((((h 0 0).add (h 0 1)).add (h 0 2)).add (h 0 3)).add ((((h 1 0).add (h 1 1)).add (h 1 2)).add (h 1 3))).add
      ((((h 2 0).add (h 2 1)).add (h 2 2)).add (h 2 3))).add ((((h 3 0).add (h 3 1)).add (h 3 2)).add (h 3 3))

variable (A B) in
/-- The families with `Zn A B r a` as a subalgebra. -/
def znAlg (hB : B.IsSymm) (r a : ℕ) : Subalgebra ℝ (T → MvPolynomial (Fin 4) ℝ) where
  carrier := {p | Zn A B r a p}
  mul_mem' hp hq := Zn.mul hB hp hq
  add_mem' hp hq := Zn.add hp hq
  algebraMap_mem' c := zn_C c

theorem mem_znAlg {hB : B.IsSymm} {r a : ℕ} {p : T → MvPolynomial (Fin 4) ℝ} : p ∈ znAlg A B hB r a ↔ Zn A B r a p := Iff.rfl

theorem Zn.iterate : ∀ {r a : ℕ} {p : T → MvPolynomial (Fin 4) ℝ}, Zn A B r a p → Kn A (a - r) fun t => (box B)^[r] (p t)
  | 0, _, _, h => h
  | r + 1, a, _, h => by
    have := h.2.iterate
    rw [show a - (r + 1) = a - 1 - r by omega]
    simpa only [Function.iterate_succ_apply] using this

/-! ## From `□ˢ p` to `p` -/

section cauchy

variable {s : Fin 4 → ℝ}

theorem box_diag (p : MvPolynomial (Fin 4) ℝ) : box (Matrix.diagonal s) p = ∑ j, C (s j) * pderiv j (pderiv j p) := by
  rw [box_apply]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i (fun j _ h => by rw [Matrix.diagonal_apply_ne _ h.symm, C_0, zero_mul]) (by simp), Matrix.diagonal_apply_eq]

theorem coeff_box (p : MvPolynomial (Fin 4) ℝ) (k : Fin 4 →₀ ℕ) : (box (Matrix.diagonal s) p).coeff k
    = ∑ j, s j * ((k j + 1) * (k j + 2)) * p.coeff (k + Finsupp.single j 2) := by
  rw [box_diag, coeff_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [coeff_C_mul, coeff_pderiv, coeff_pderiv, add_assoc, ← Finsupp.single_add]
  simp; ring

/-- The coefficients of `□ p` with small `x₄`-exponent. -/
theorem box_low {c e : ℕ} (h : ∀ k : Fin 4 →₀ ℕ, k.degree = e + 2 → k 3 < c + 2 → (fun t => (p t).coeff k) ∈ A) (k : Fin 4 →₀ ℕ)
    (hk : k.degree = e) (hc : k 3 < c) : (fun t => (box (Matrix.diagonal s) (p t)).coeff k) ∈ A := by
  have : (fun t => (box (Matrix.diagonal s) (p t)).coeff k)
      = ∑ j, (s j * (((k j : ℝ) + 1) * (k j + 2))) • fun t => (p t).coeff (k + Finsupp.single j 2) := by
    funext t; rw [coeff_box]; simp [Finset.sum_apply]
  rw [this]
  refine A.sum_mem fun j _ => A.smul_mem (h _ (by rw [map_add, Finsupp.degree_single, hk]) ?_) _
  rw [add_apply, Finsupp.single_apply]; split_ifs <;> omega

theorem dg_of_box_one (hs : s 3 ≠ 0) {e : ℕ} (h : ∀ k : Fin 4 →₀ ℕ, k.degree = e + 2 → k 3 < 2 → (fun t => (p t).coeff k) ∈ A)
    (hb : Dg A e fun t => box (Matrix.diagonal s) (p t)) : Dg A (e + 2) p := by
  have : ∀ n, ∀ k : Fin 4 →₀ ℕ, k.degree = e + 2 → k 3 = n → (fun t => (p t).coeff k) ∈ A := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro k hk hn
      rcases Nat.lt_or_ge n 2 with h2 | h2
      · exact h k hk (by omega)
      have e1 : k - Finsupp.single 3 2 + Finsupp.single 3 2 = k := tsub_add_cancel_of_le (Finsupp.single_le_iff.2 (by omega))
      set l := k - Finsupp.single 3 2 with hl
      have e2 := congrArg Finsupp.degree e1
      rw [map_add, Finsupp.degree_single] at e2
      have e3 : l 3 + 2 = n := by rw [← hn, ← e1]; simp
      have hc : s 3 * (((l 3 : ℝ) + 1) * (l 3 + 2)) ≠ 0 := mul_ne_zero hs (by positivity)
      have e4 : (fun t => (p t).coeff k) = (s 3 * (((l 3 : ℝ) + 1) * (l 3 + 2)))⁻¹ • ((fun t => (box (Matrix.diagonal s) (p t)).coeff l)
          - ∑ j : Fin 3, (s j.castSucc * (((l j.castSucc : ℝ) + 1) * (l j.castSucc + 2))) •
            fun t => (p t).coeff (l + Finsupp.single j.castSucc 2)) := by
        funext t
        rw [Pi.smul_apply, Pi.sub_apply, coeff_box, Fin.sum_univ_castSucc, show Fin.last 3 = (3 : Fin 4) from rfl, e1]
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
        rw [inv_mul_cancel_left₀ hc]
      rw [e4]
      refine A.smul_mem (A.sub_mem (hb l (by omega)) (A.sum_mem fun j _ => A.smul_mem (ih (l 3) (by omega) _ ?_ ?_) _)) _
      · rw [map_add, Finsupp.degree_single]; omega
      · rw [add_apply, Finsupp.single_eq_of_ne (by fin_cases j <;> decide), add_zero]
  exact fun k hk => this _ k hk rfl

theorem dg_of_box (hs : s 3 ≠ 0) : ∀ (n : ℕ) {e : ℕ} {p : T → MvPolynomial (Fin 4) ℝ},
    (∀ k : Fin 4 →₀ ℕ, k.degree = e + 2 * n → k 3 < 2 * n → (fun t => (p t).coeff k) ∈ A) →
    (Dg A e fun t => (box (Matrix.diagonal s))^[n] (p t)) → Dg A (e + 2 * n) p
  | 0, _, _, _, hb => hb
  | n + 1, e, p, h, hb => by
    refine dg_of_box_one (e := e + 2 * n) hs (fun k hk hk3 => h k (by omega) (by omega)) ?_
    refine dg_of_box hs n (fun k hk hk3 => box_low (c := 2 * n) (e := e + 2 * n) (fun l hl hl3 => h l (by omega) (by omega)) k hk hk3) ?_
    simpa only [Function.iterate_succ_apply] using hb

end cauchy

end EinsteinCore.Wave
