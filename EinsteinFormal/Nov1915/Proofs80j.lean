import EinsteinFormal.Core.ChartEliminate
import EinsteinFormal.Nov1915.Bridge80j
import EinsteinFormal.Nov1915.Exact80j
import EinsteinFormal.Nov1915.Statements80j

/-!
# Proofs: where √−g constant and Σ_μν g^{μν} Γ^α_μν zero to a higher order at a point ends, leg 80j

`chartRare`: the coordinates of `Chart 23` give four polynomials f¹, …, f⁴ (`chart_poly`); every coefficient of u is then a polynomial in 11424
coefficients of the fᵃ and 6070 coefficients of u (`kn_volume`), 17494 numbers in all (`card_dat`), while u has 17515 coefficients
(`card_expo`); so the coefficients c lie in the image of ℝ^17494 under a polynomial map to ℝ^17515, which has measure 0
(`volume_zero_of_adjoin`). `chartExact`: the given coordinates themselves meet the conditions (`Exact80j.lean`).
-/

namespace Einstein1915.Nov25
open Einstein1915.Nov4 Einstein1915.Nov11 Einstein1916.Hamilton Filter Topology Set EinsteinCore.Jet EinsteinCore.Wave MeasureTheory

/-! ## The polynomial u -/

section general
variable {s : Finset (Fin 4 →₀ ℕ)}

/-- Σ_k c_k x^k over a finite set of exponents, as a polynomial. -/
noncomputable def polyOf (c : s → ℝ) : MvPolynomial (Fin 4) ℝ := ∑ k, MvPolynomial.monomial k.1 (c k)

theorem polyOf_eval (c : s → ℝ) (y : Pt) : pev (polyOf c) 0 y = ∑ k, c k * ∏ i, y i ^ k.1 i := by
  rw [pev, polyOf, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _]; simp

theorem polyOf_coeff (c : s → ℝ) (k : s) : (polyOf c).coeff k.1 = c k := by
  classical
  rw [polyOf, MvPolynomial.coeff_sum, Finset.sum_eq_single k]
  · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]
  · intro j _ hj; rw [MvPolynomial.coeff_monomial, ite_eq_right fun h => hj (Subtype.ext h.symm)]
  · simp

theorem polyOf_ord {a : ℕ} (hs : ∀ k ∈ s, a ≤ k.degree) (c : s → ℝ) : polyOf c ∈ ordI (Fin 4) ℝ a := by
  classical
  refine Ideal.sum_mem _ fun k _ => fun m hm => ?_
  rw [MvPolynomial.coeff_monomial, ite_eq_right]
  rintro rfl; exact absurd (hs _ k.2) (by omega)

end general

/-! ## The measure -/

theorem Chart.mono {k m : ℕ} (hm : k ≤ m) {U : Set Pt} {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {x : Pt} (h : Chart m U g x) : Chart k U g x := by
  obtain ⟨V, φ, y₀, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := h
  exact ⟨V, φ, y₀, h1, h2, h3, h4, h5, fun a => (h6 a).of_le (by exact_mod_cast (by omega : k + 1 ≤ m + 1)), h7, h8, h9,
    fun l l1 l2 => h10 l l1 (l2.trans hm), fun α l hl => h11 α l (lt_of_lt_of_le hl hm)⟩

/-- The measure for any finite set of exponents with the degrees 4, …, 23 and more than 17494 elements. -/
theorem rare_aux {s : Finset (Fin 4 →₀ ℕ)} (hs : ∀ k ∈ s, 4 ≤ k.degree ∧ k.degree ≤ 23) (hc : 17494 < s.card) :
    volume {c : s → ℝ | Chart 23 univ (fun y => Real.exp (2 * pev (polyOf c) 0 y) • Matrix.diagonal sg) 0} = 0 := by
  set T : Set (s → ℝ) := {c : s → ℝ | Chart 23 univ (fun y => Real.exp (2 * pev (polyOf c) 0 y) • Matrix.diagonal sg) 0} with hT
  have hu : ∀ t : T, polyOf t.1 ∈ ordI (Fin 4) ℝ 2 := fun t => ordI_mono (by norm_num) (polyOf_ord (fun k hk => (hs k hk).1) t.1)
  choose f hf hH hD using fun t : T => chart_poly (hu t) rfl t.2
  let dat : Dat → T → ℝ := Sum.elim (fun q t => (f t q.1).coeff (ext4 q.2.2.2.1 q.2.2.1)) fun q t => (polyOf t.1).coeff (ext4 q.2.2.1 q.2.1)
  refine volume_zero_of_adjoin (κ := Dat) ?_ T dat fun i => ?_
  · rw [card_dat, Fintype.card_coe]; exact hc
  have h := kn_volume (A := Algebra.adjoin ℝ (range dat)) (s := sg) (f := f) (u := fun t => polyOf t.1) hf hH hD (by simp [sg]) ?_ ?_ hu
  · have h2 := h i.1 (Nat.lt_succ_of_le (hs _ i.2).2)
    simpa only [polyOf_coeff] using h2
  · intro a k h3 h19 hk
    obtain ⟨d, hd⟩ : ∃ d, k.degree = d + 3 := ⟨k.degree - 3, by omega⟩
    have hl := exists_lay k
    rw [hd] at hl
    obtain ⟨q, hq⟩ := hl
    refine Algebra.subset_adjoin ⟨Sum.inl (a, ⟨⟨d, by omega⟩, ⟨k 3, hk⟩, q⟩), funext fun t => ?_⟩
    show (f t a).coeff (ext4 q.1 (k 3)) = _
    rw [hq]
  · intro k h19 h23 hk
    obtain ⟨d, hd⟩ : ∃ d, k.degree = d + 19 := ⟨k.degree - 19, by omega⟩
    have hl := exists_lay k
    rw [hd] at hl
    obtain ⟨q, hq⟩ := hl
    refine Algebra.subset_adjoin ⟨Sum.inr ⟨⟨d, by omega⟩, ⟨k 3, by show k 3 < 2 * (d + 1); omega⟩, q⟩, funext fun t => ?_⟩
    show (polyOf t.1).coeff (ext4 q.1 (k 3)) = _
    rw [hq]

theorem confU_eq (c : expo → ℝ) : confU c = pev (polyOf c) 0 := by
  funext y; rw [polyOf_eval, confU]

theorem confG_eq (c : expo → ℝ) : confG c = fun y => Real.exp (2 * pev (polyOf c) 0 y) • Matrix.diagonal sg := by
  funext y; rw [confG, confU_eq]; rfl

theorem chartRare : ChartRare := by
  intro m hm
  have h := rare_aux (s := expo) (fun k hk => mem_expo.1 hk) (by rw [card_expo]; norm_num)
  simp only [← confG_eq] at h
  exact measure_mono_null (fun c hc => Chart.mono hm hc) h

/-! ## The metrics of the family -/

section family
variable {u : MvPolynomial (Fin 4) ℝ}

theorem conf_jet (hu : u ∈ ordI (Fin 4) ℝ 4) {g : Pt → Matrix (Fin 4) (Fin 4) ℝ}
    (hg : g = fun y => Real.exp (2 * pev u 0 y) • Matrix.diagonal sg) :
    (∀ (n : ℕ) (μ ν : Fin 4), ContDiff ℝ n fun y => g y μ ν) ∧ (∀ y μ ν, g y μ ν = g y ν μ) ∧
    (∀ y, (g y).det < 0) ∧ g 0 = Matrix.diagonal ![-1, -1, -1, 1] ∧ (∀ μ ν a, pd (fun y => g y μ ν) a 0 = 0) ∧
    scal g (ricci g) 0 = 0 ∧ ∀ a, pd (scal g (ricci g)) a 0 = 0 := by
  set v : Pt → ℝ := pev u 0 with hv
  have cv : ∀ {n : WithTop ℕ∞}, ContDiff ℝ n v := pev_contDiff u 0
  have dv' : ∀ w, DifferentiableAt ℝ v w := fun w => (cv (n := 1)).differentiable (by norm_num) w
  have fv : Flat 4 v 0 := (flat_pev_iff (x := 0)).2 hu
  have cg : ∀ (n : ℕ) (μ ν : Fin 4), ContDiff ℝ n fun y => g y μ ν := fun n μ ν => by
    rw [hg]; exact ((contDiff_const.mul cv).exp).mul contDiff_const
  have sg' : ∀ y μ ν, g y μ ν = g y ν μ := fun w a b => by
    rw [hg]; simp only [Matrix.smul_apply]; rw [← Matrix.transpose_apply (Matrix.diagonal sg), Matrix.diagonal_transpose]
  have dg : ∀ y, (g y).det = -Real.exp (2 * v y) ^ 4 := fun y => by rw [hg]; exact conf_det _
  have ng : ∀ y, (g y).det < 0 := fun y => by rw [dg]; exact neg_lt_zero.2 (pow_pos (Real.exp_pos _) 4)
  have hp : ∀ μ ν a, pd (fun y => g y μ ν) a 0 = 0 := fun μ ν a => by
    have h0 : pd v a 0 = 0 := (fv.2 a).1
    rw [hg, conf_pd (dv' 0), h0]; simp
  have fC : ∀ α, Flat 3 (conG g α) 0 := fun α => by
    have h1 := Flat.mul_left (k := 3) (n := 2) (f := fun w => 2 * Real.exp (-(2 * v w)) * sg α) (by norm_num)
      ((contDiff_const.mul (contDiff_const.mul cv).neg.exp).mul contDiff_const).contDiffAt
      (contDiffAt_dd (n := 2) (cv.contDiffAt (x := (0 : Pt))) α) (fv.2 α)
    refine h1.congr (Eventually.of_forall fun w => ?_)
    rw [hg]; exact (conf_conG (dv' w) α).symm
  have fL : Flat 4 (lgs g) 0 := by
    have h1 := Flat.mul_left (k := 4) (n := 3) (f := fun _ => (4 : ℝ)) (by norm_num) contDiffAt_const (cv.contDiffAt (x := (0 : Pt))) fv
    refine h1.congr (Eventually.of_forall fun w => ?_)
    show 4 * v w = lgs g w
    have h2 : Real.exp (2 * v w) ^ 4 = Real.exp (4 * v w) ^ 2 := by
      rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul]; congr 1; push_cast; ring
    rw [lgs, dg, neg_neg, h2, Real.sqrt_sq (Real.exp_pos _).le, Real.log_exp]
  obtain ⟨j1, -, j3⟩ := scal_jet (g := g) (U := univ) (y := 0)
    ⟨isOpen_univ, fun μ ν => (cg 3 μ ν).contDiffOn, fun y _ => sg' y, fun y _ => ng y⟩ (mem_univ _) hp
  refine ⟨cg, sg', ng, ?_, hp, ?_, fun a => ?_⟩
  · have h0 : v 0 = 0 := fv.1
    rw [hg]; show Real.exp (2 * v 0) • _ = _
    rw [h0, mul_zero, Real.exp_zero, one_smul]; rfl
  · rw [j1]
    have h1 : ∀ α, pd (conG g α) α 0 = 0 := fun α => ((fC α).2 α).1
    have h2 : ∀ μ ν, pd2 (lgs g) μ ν 0 = 0 := fun μ ν => ((fL.2 μ).2 ν).1
    simp [h1, h2]
  · rw [j3]
    have h1 : ∀ α, pd2 (conG g α) α a 0 = 0 := fun α => (((fC α).2 α).2 a).1
    have h2 : ∀ μ ν, pd3 (lgs g) μ ν a 0 = 0 := fun μ ν => (((fL.2 μ).2 ν).2 a).1
    simp [h1, h2]

end family

theorem confJet : ConfJet := fun c => conf_jet (polyOf_ord (fun _ hk => (mem_expo.1 hk).1) c) (confG_eq c)

theorem chartIffNot : ChartIffNot := by
  intro m hm h
  have h1 : {c : expo → ℝ | Chart m univ (confG c) 0} = univ := eq_univ_of_forall fun c => by
    obtain ⟨c1, c2, c3, c4, -, c6, c7⟩ := confJet c
    exact (h univ (confG c) isOpen_univ (fun μ ν => (c1 m μ ν).contDiffOn) (fun y _ => c2 y) (fun y _ => c3 y) 0 (mem_univ _)
      ⟨1, by simp, by rw [c4]; simp⟩).2 ⟨c6, c7⟩
  have h2 := chartRare m hm
  rw [h1] at h2
  exact isOpen_univ.measure_ne_zero volume univ_nonempty h2

theorem fieldNone : FieldNone := by
  intro n B V hn hB hV ha
  by_contra hc
  push Not at hc
  exact chartIffNot (n + 2) (by omega) (chartStage n B V (by omega) hB hV ha fun p => hc p)

theorem chartExact : ChartExact := by
  refine ⟨chart_flat, chart_self ?_ (fun μ ν c => ?_) wave_det wave_conG, ?_⟩
  · ext i j; rw [waveG_apply]; simp
  · rw [wave_pd]; simp
  · have h2 : ∀ a b c d, pd2 (fun w => waveG w a b) c d 0
        = 2 * ((if d = 0 then 1 else 0) * (if c = 0 then 1 else 0) - (if d = 1 then 1 else 0) * (if c = 1 then 1 else 0)) * (lw a * lw b) := fun a b c d => by
      have p : ∀ i : Fin 4, HasFDerivAt (fun w : Pt => w i) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) 0 := fun i => hasFDerivAt_apply i 0
      rw [pd2, show pd (fun w => waveG w a b) c = _ from funext fun y => wave_pd a b c y]
      have h := ((((p 0).mul_const (if c = 0 then (1 : ℝ) else 0)).fun_sub
        ((p 1).mul_const (if c = 1 then (1 : ℝ) else 0))).const_mul 2).mul_const (lw a * lw b)
      rw [pd, h.fderiv]
      fin_cases c <;> fin_cases d <;> simp [mul_comm]
    have h1 : ∀ a b c, br waveG a b c 0 = 0 := fun a b c => by simp [br, wave_pd]
    simp only [riem, h2, h1]
    simp

end Einstein1915.Nov25
