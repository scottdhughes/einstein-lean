import EinsteinFormal.Core.ChartScale

/-!
# The two equations along a family `V + Σ cⱼwⱼ`, `U + Σ cⱼuⱼ`

For the map `Φ = id + k(V + Σ cⱼwⱼ) + k²(A₃ + U + Σ cⱼuⱼ) + k³A₄` and the data `σ(kx)`, `b(kx)`, `k H(kx)` the two equations of
`EinsteinFormal.Core.ChartAlgebra` are `k²·(first order) + k³·(remainder)`, and the coefficients of the remainder are polynomials in `(k, c)`
(`volume_family`, `harmonic_family`).
-/

namespace EinsteinCore.Wave

open MvPolynomial Finset

variable {J : Type*} [Fintype J]

/-- `V₀ + Σ cⱼ Wⱼ`. -/
noncomputable def fam (V0 : Fin 4 → MvPolynomial (Fin 4) ℝ) (W : J → Fin 4 → MvPolynomial (Fin 4) ℝ) (c : J → ℝ) (i : Fin 4) :
    MvPolynomial (Fin 4) ℝ := V0 i + ∑ j, C (c j) * W j i

/-- `V₀ + Σ cⱼ Wⱼ` with the `cⱼ` as variables; the variable `none` is the scale `k`. -/
noncomputable def famT (V0 : Fin 4 → MvPolynomial (Fin 4) ℝ) (W : J → Fin 4 → MvPolynomial (Fin 4) ℝ) (i : Fin 4) :
    MvPolynomial (Fin 4) (MvPolynomial (Option J) ℝ) :=
  MvPolynomial.map (algebraMap ℝ _) (V0 i) + ∑ j, C (X (some j)) * MvPolynomial.map (algebraMap ℝ _) (W j i)

/-- The evaluation at `(k, c)`. -/
noncomputable def ev (k : ℝ) (c : J → ℝ) : MvPolynomial (Option J) ℝ →ₐ[ℝ] ℝ := aeval fun o => o.elim k c

omit [Fintype J] in
theorem ev_none (k : ℝ) (c : J → ℝ) : ev k c (X none) = k := by simp [ev]

omit [Fintype J] in
theorem ev_some (k : ℝ) (c : J → ℝ) (j : J) : ev k c (X (some j)) = c j := by simp [ev]

omit [Fintype J] in
theorem map_ev_map (k : ℝ) (c : J → ℝ) (p : MvPolynomial (Fin 4) ℝ) :
    MvPolynomial.map (ev k c : MvPolynomial (Option J) ℝ →+* ℝ) (MvPolynomial.map (algebraMap ℝ _) p) = p := by
  rw [MvPolynomial.map_map, show (ev k c : MvPolynomial (Option J) ℝ →+* ℝ).comp (algebraMap ℝ _) = RingHom.id ℝ from (ev k c).comp_algebraMap,
    MvPolynomial.map_id]

variable (V0 : Fin 4 → MvPolynomial (Fin 4) ℝ) (W : J → Fin 4 → MvPolynomial (Fin 4) ℝ)

theorem map_ev_famT (k : ℝ) (c : J → ℝ) (i : Fin 4) :
    MvPolynomial.map (ev k c : MvPolynomial (Option J) ℝ →+* ℝ) (famT V0 W i) = fam V0 W c i := by
  rw [famT, fam, map_add, map_sum, map_ev_map]
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [map_mul, map_ev_map, map_C]; congr 2; exact ev_some k c j

variable {V0 W}

theorem fam_mem {a : ℕ} (h0 : ∀ i, V0 i ∈ ordI (Fin 4) ℝ a) (h : ∀ j i, W j i ∈ ordI (Fin 4) ℝ a) (c : J → ℝ) (i : Fin 4) :
    fam V0 W c i ∈ ordI (Fin 4) ℝ a :=
  Ideal.add_mem _ (h0 i) (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (h j i))

theorem famT_mem {a : ℕ} (h0 : ∀ i, V0 i ∈ ordI (Fin 4) ℝ a) (h : ∀ j i, W j i ∈ ordI (Fin 4) ℝ a) (i : Fin 4) :
    famT V0 W i ∈ ordI (Fin 4) (MvPolynomial (Option J) ℝ) a :=
  Ideal.add_mem _ (map_mem_ordI _ (h0 i)) (Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (map_mem_ordI _ (h j i)))

theorem dv_fam (c : J → ℝ) : dv (fam V0 W c) = dv V0 + ∑ j, C (c j) * dv (W j) := by
  have h : fam V0 W c = V0 + ∑ j, c j • W j := by
    funext i; simp only [fam, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_C_mul]
  rw [h, map_add, map_sum]; congr 1
  exact sum_congr rfl fun j _ => by rw [map_smul, smul_eq_C_mul]

theorem dv_famT : dv (famT V0 W) = MvPolynomial.map (algebraMap ℝ (MvPolynomial (Option J) ℝ)) (dv V0)
    + ∑ j, C (X (some j)) * MvPolynomial.map (algebraMap ℝ _) (dv (W j)) := by
  have h : famT V0 W = (fun i => MvPolynomial.map (algebraMap ℝ (MvPolynomial (Option J) ℝ)) (V0 i))
      + ∑ j, (X (some j) : MvPolynomial (Option J) ℝ) • fun i => MvPolynomial.map (algebraMap ℝ (MvPolynomial (Option J) ℝ)) (W j i) := by
    funext i; simp only [famT, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_C_mul]
  rw [h, map_add, map_sum, map_dv]; congr 1
  exact sum_congr rfl fun j _ => by rw [map_smul, smul_eq_C_mul, map_dv]

theorem box_fam (B : Matrix (Fin 4) (Fin 4) ℝ) (c : J → ℝ) (i : Fin 4) :
    box B (fam V0 W c i) = box B (V0 i) + ∑ j, C (c j) * box B (W j i) := by
  rw [fam, map_add, map_sum]; congr 1
  exact sum_congr rfl fun j _ => box_C_mul _ _ _

theorem box_famT (B : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin 4) :
    box (B.map (algebraMap ℝ (MvPolynomial (Option J) ℝ))) (famT V0 W i) = MvPolynomial.map (algebraMap ℝ _) (box B (V0 i))
      + ∑ j, C (X (some j)) * MvPolynomial.map (algebraMap ℝ _) (box B (W j i)) := by
  rw [famT, map_add, map_sum, map_box]; congr 1
  exact sum_congr rfl fun j _ => by rw [box_C_mul, map_box]

theorem map_ev_chartF {U0 : Fin 4 → MvPolynomial (Fin 4) ℝ} {Y : J → Fin 4 → MvPolynomial (Fin 4) ℝ} (A3 A4 : Fin 4 → MvPolynomial (Fin 4) ℝ)
    (k : ℝ) (c : J → ℝ) (i : Fin 4) :
    MvPolynomial.map (ev k c : MvPolynomial (Option J) ℝ →+* ℝ) (chartF (X none) (famT V0 W) (famT U0 Y)
      (fun i => MvPolynomial.map (algebraMap ℝ _) (A3 i)) (fun i => MvPolynomial.map (algebraMap ℝ _) (A4 i)) i)
      = chartF k (fam V0 W c) (fam U0 Y c) A3 A4 i := by
  have hk : MvPolynomial.map (ev k c : MvPolynomial (Option J) ℝ →+* ℝ) (C (X none) : MvPolynomial (Fin 4) (MvPolynomial (Option J) ℝ)) = C k := by
    rw [map_C]; exact congrArg C (ev_none k c)
  simp only [chartF, map_add, map_mul, map_pow, hk, map_ev_map, map_ev_famT, map_X]

variable {U0 A3 A4 : Fin 4 → MvPolynomial (Fin 4) ℝ} {Y : J → Fin 4 → MvPolynomial (Fin 4) ℝ}

theorem volume_family (hV0 : ∀ i, V0 i ∈ ordI (Fin 4) ℝ 3) (hW : ∀ j i, W j i ∈ ordI (Fin 4) ℝ 3) (hU0 : ∀ i, U0 i ∈ ordI (Fin 4) ℝ 5)
    (hY : ∀ j i, Y j i ∈ ordI (Fin 4) ℝ 5) (h3 : ∀ i, A3 i ∈ ordI (Fin 4) ℝ 3) (h4 : ∀ i, A4 i ∈ ordI (Fin 4) ℝ 3)
    (d0 : dv V0 = 0) (dW : ∀ j, dv (W j) = 0) {σ : MvPolynomial (Fin 4) ℝ} (hσ : σ - 1 ∈ ordI (Fin 4) ℝ 2)
    (dA3 : dv A3 = homogeneousComponent 2 σ) (dA4 : dv A4 = homogeneousComponent 3 σ) :
    ∃ r ∈ ordI (Fin 4) (MvPolynomial (Option J) ℝ) 4, ∀ (k : ℝ) (c : J → ℝ),
      (DM (chartF k (fam V0 W c) (fam U0 Y c) A3 A4)).det - sc k σ
        = C k ^ 2 * (dv (fam U0 Y c) - C (1 / 2) * trForm (fam V0 W c) (fam V0 W c))
          + C k ^ 3 * MvPolynomial.map (ev k c : MvPolynomial (Option J) ℝ →+* ℝ) r := by
  obtain ⟨r, mr, hr⟩ := volume_expand (k := (X none : MvPolynomial (Option J) ℝ)) (half := algebraMap ℝ (MvPolynomial (Option J) ℝ) (1 / 2))
    (V := famT V0 W) (U := famT U0 Y) (A3 := fun i => MvPolynomial.map (algebraMap ℝ _) (A3 i))
    (A4 := fun i => MvPolynomial.map (algebraMap ℝ _) (A4 i))
    (by rw [← map_ofNat (algebraMap ℝ (MvPolynomial (Option J) ℝ)) 2, ← map_mul]; norm_num) (famT_mem hV0 hW) (famT_mem hU0 hY)
    (fun i => map_mem_ordI _ (h3 i)) (fun i => map_mem_ordI _ (h4 i))
    (by rw [dv_famT, d0, map_zero, zero_add]; exact sum_eq_zero fun j _ => by rw [dW, map_zero, mul_zero]) (tail_mem 4 σ (X none))
  refine ⟨r, mr, fun k c => ?_⟩
  have h1 := congrArg (MvPolynomial.map (ev k c : MvPolynomial (Option J) ℝ →+* ℝ)) hr
  have hk : MvPolynomial.map (ev k c : MvPolynomial (Option J) ℝ →+* ℝ) (C (X none) : MvPolynomial (Fin 4) (MvPolynomial (Option J) ℝ)) = C k := by
    rw [map_C]; exact congrArg C (ev_none k c)
  have hh : MvPolynomial.map (ev k c : MvPolynomial (Option J) ℝ →+* ℝ)
      (C (algebraMap ℝ (MvPolynomial (Option J) ℝ) (1 / 2)) : MvPolynomial (Fin 4) (MvPolynomial (Option J) ℝ)) = C (1 / 2) := by
    rw [map_C]; exact congrArg C ((ev k c).commutes _)
  have ht : MvPolynomial.map (ev k c : MvPolynomial (Option J) ℝ →+* ℝ) (tail 4 σ (X none)) = tail 4 σ k := by
    rw [map_tail, ev_none]
  rw [map_sub, map_add, map_add, map_add, map_one, map_mul, map_mul, map_mul, map_add, map_mul, map_mul, map_sub, map_mul, map_pow, map_pow, map_pow,
    hk, hh, ht, map_det_DM, map_dv, map_dv, map_dv, map_trForm] at h1
  simp only [map_ev_map, map_ev_famT, map_ev_chartF] at h1
  rw [← sc_sigma hσ k, ← dA3, ← dA4]
  exact h1

theorem harmonic_family {B : Matrix (Fin 4) (Fin 4) ℝ} (hV0 : ∀ i, V0 i ∈ ordI (Fin 4) ℝ 3) (hW : ∀ j i, W j i ∈ ordI (Fin 4) ℝ 3)
    (hU0 : ∀ i, U0 i ∈ ordI (Fin 4) ℝ 5) (hY : ∀ j i, Y j i ∈ ordI (Fin 4) ℝ 5) (h3 : ∀ i, A3 i ∈ ordI (Fin 4) ℝ 3)
    (h4 : ∀ i, A4 i ∈ ordI (Fin 4) ℝ 3) (b0 : ∀ i, box B (V0 i) = 0) (bW : ∀ j i, box B (W j i) = 0)
    {b : Fin 4 → Fin 4 → MvPolynomial (Fin 4) ℝ} {H : Fin 4 → MvPolynomial (Fin 4) ℝ}
    (hbB : ∀ j l, b j l - C (B j l) ∈ ordI (Fin 4) ℝ 2) (hH : ∀ l, H l ∈ ordI (Fin 4) ℝ 1)
    (bA3 : ∀ i, box B (A3 i) = homogeneousComponent 1 (H i)) (bA4 : ∀ i, box B (A4 i) = homogeneousComponent 2 (H i)) (i : Fin 4) :
    ∃ r ∈ ordI (Fin 4) (MvPolynomial (Option J) ℝ) 3, ∀ (k : ℝ) (c : J → ℝ),
      harmOp (chartF k (fam V0 W c) (fam U0 Y c) A3 A4) (fun j l => sc k (b j l)) (fun l => C k * sc k (H l)) i
        = C k ^ 2 * box B (fam U0 Y c i) + C k ^ 3 * MvPolynomial.map (ev k c : MvPolynomial (Option J) ℝ →+* ℝ) r := by
  obtain ⟨r, mr, hr⟩ := harmonic_expand (k := (X none : MvPolynomial (Option J) ℝ)) (B := B.map (algebraMap ℝ (MvPolynomial (Option J) ℝ)))
    (V := famT V0 W) (U := famT U0 Y) (A3 := fun i => MvPolynomial.map (algebraMap ℝ _) (A3 i))
    (A4 := fun i => MvPolynomial.map (algebraMap ℝ _) (A4 i)) (famT_mem hV0 hW) (famT_mem hU0 hY)
    (fun i => map_mem_ordI _ (h3 i)) (fun i => map_mem_ordI _ (h4 i))
    (fun i => by rw [box_famT, b0, map_zero, zero_add]; exact sum_eq_zero fun j _ => by rw [bW, map_zero, mul_zero])
    (b' := fun j l => tail 2 (b j l) (X none)) (fun j l => tail_mem 2 (b j l) (X none))
    (ρ := fun l => tail 3 (H l) (X none)) (fun l => tail_mem 3 (H l) (X none))
    (fun i => by rw [← map_box, bA3]; exact map_mem_ordI _ (homogeneous_mem_ordI le_rfl (homogeneousComponent_isHomogeneous 1 _)))
    (fun i => by rw [← map_box, bA4]; exact map_mem_ordI _ (homogeneous_mem_ordI (by omega) (homogeneousComponent_isHomogeneous 2 _))) i
  refine ⟨r, mr, fun k c => ?_⟩
  have h1 := congrArg (MvPolynomial.map (ev k c : MvPolynomial (Option J) ℝ →+* ℝ)) hr
  have hk : MvPolynomial.map (ev k c : MvPolynomial (Option J) ℝ →+* ℝ) (C (X none) : MvPolynomial (Fin 4) (MvPolynomial (Option J) ℝ)) = C k := by
    rw [map_C]; exact congrArg C (ev_none k c)
  have ht : ∀ a p, MvPolynomial.map (ev k c : MvPolynomial (Option J) ℝ →+* ℝ) (tail (ι := Fin 4) a p (X none)) = tail a p k := fun a p => by
    rw [map_tail, ev_none]
  have e1 : ∀ j l : Fin 4, MvPolynomial.map (ev k c : MvPolynomial (Option J) ℝ →+* ℝ)
      (C (B.map (algebraMap ℝ (MvPolynomial (Option J) ℝ)) j l) + C (X none) ^ 2 * tail 2 (b j l) (X none)) = sc k (b j l) := fun j l => by
    rw [map_add, map_mul, map_pow, hk, ht, ← sc_b (hbB j l) k, map_C, Matrix.map_apply]
    congr 2; exact (ev k c).commutes _
  have e2 : ∀ l : Fin 4, MvPolynomial.map (ev k c : MvPolynomial (Option J) ℝ →+* ℝ)
      (C (X none) ^ 2 * box (B.map (algebraMap ℝ (MvPolynomial (Option J) ℝ))) (MvPolynomial.map (algebraMap ℝ _) (A3 l))
        + C (X none) ^ 3 * box (B.map (algebraMap ℝ (MvPolynomial (Option J) ℝ))) (MvPolynomial.map (algebraMap ℝ _) (A4 l))
        + C (X none) ^ 4 * tail 3 (H l) (X none)) = C k * sc k (H l) := fun l => by
    rw [map_add, map_add, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow, hk, ht, ← map_box, ← map_box, map_ev_map, map_ev_map, bA3, bA4,
      sc_H (hH l) k]
  have e3 : MvPolynomial.map (ev k c : MvPolynomial (Option J) ℝ →+* ℝ) (box (B.map (algebraMap ℝ (MvPolynomial (Option J) ℝ))) (famT U0 Y i))
      = box B (fam U0 Y c i) := by
    rw [box_famT, box_fam, map_add, map_sum, map_ev_map]; congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul, map_ev_map, map_C]; congr 2; exact ev_some k c j
  have e4 : (fun (i : Fin 4) => MvPolynomial.map (ev k c : MvPolynomial (Option J) ℝ →+* ℝ) (chartF (X none) (famT V0 W) (famT U0 Y)
      (fun i => MvPolynomial.map (algebraMap ℝ _) (A3 i)) (fun i => MvPolynomial.map (algebraMap ℝ _) (A4 i)) i))
      = chartF k (fam V0 W c) (fam U0 Y c) A3 A4 := funext fun i => map_ev_chartF A3 A4 k c i
  rw [map_harmOp, funext fun j => funext (e1 j), funext e2, e4, map_add, map_mul, map_mul, map_pow, map_pow, hk, e3] at h1
  exact h1

end EinsteinCore.Wave
