import EinsteinFormal.Core.FlatCong
import EinsteinFormal.Core.ChartWave
import EinsteinFormal.Nov1915.Conf80j

/-!
# Leg 80j: from coordinates of `Chart 23` to equations between polynomials

`chart_poly`: if g_μν = e^{2u} diag(−1, −1, −1, 1) with a polynomial u without terms of degree less than 2, and the coordinates of `Chart 23` exist
around the origin, then there are polynomials f¹, …, f⁴ with fᵃ = xₐ + (terms of degree at least 3) that satisfy the equations of
`EinsteinFormal.Core.ChartEliminate` for this u.
-/

namespace Einstein1915.Nov25
open Einstein1915.Nov4 Einstein1915.Nov11 Einstein1916.Hamilton Filter Topology Set EinsteinCore.Jet EinsteinCore.Wave
open MvPolynomial (pderiv C)

section normalize

variable {T : Fin 4 → MvPolynomial (Fin 4) ℝ} (N : Matrix (Fin 4) (Fin 4) ℝ)

/-- N (T − T(0)). -/
noncomputable def nz (N : Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → MvPolynomial (Fin 4) ℝ) (a : Fin 4) : MvPolynomial (Fin 4) ℝ :=
  ∑ b, C (N a b) * (T b - C ((T b).coeff 0))

theorem pderiv_nz (a j : Fin 4) : pderiv j (nz N T a) = ∑ b, C (N a b) * pderiv j (T b) := by
  rw [nz, map_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [MvPolynomial.pderiv_C_mul, map_sub, MvPolynomial.pderiv_C, sub_zero]

theorem dm_nz : DM (nz N T) = N.map C * DM T := by
  ext a j
  rw [DM_apply, pderiv_nz, Matrix.mul_apply]; rfl

theorem det_dm_nz : (DM (nz N T)).det = C N.det * (DM T).det := by
  rw [dm_nz, Matrix.det_mul]
  congr 1
  exact (RingHom.map_det (C : ℝ →+* MvPolynomial (Fin 4) ℝ) N).symm

/-- The wave equation for N (T − T(0)). -/
theorem wave_nz {s : Fin 4 → ℝ} {u : MvPolynomial (Fin 4) ℝ} {n : ℕ}
    (h : ∀ b, ∑ j, C (s j) * pderiv j (pderiv j (T b)) + 2 * ∑ j, C (s j) * (pderiv j u * pderiv j (T b)) ∈ ordI (Fin 4) ℝ n) (a : Fin 4) :
    ∑ j, C (s j) * pderiv j (pderiv j (nz N T a)) + 2 * ∑ j, C (s j) * (pderiv j u * pderiv j (nz N T a)) ∈ ordI (Fin 4) ℝ n := by
  have e : ∑ j, C (s j) * pderiv j (pderiv j (nz N T a)) + 2 * ∑ j, C (s j) * (pderiv j u * pderiv j (nz N T a))
      = ∑ b, C (N a b) * (∑ j, C (s j) * pderiv j (pderiv j (T b)) + 2 * ∑ j, C (s j) * (pderiv j u * pderiv j (T b))) := by
    simp only [pderiv_nz, map_sum, MvPolynomial.pderiv_C_mul]
    simp only [Fin.sum_univ_four]; ring
  rw [e]
  exact Ideal.sum_mem _ fun b _ => Ideal.mul_mem_left _ _ (h b)

/-- The equation for the determinant for N (T − T(0)). -/
theorem det_nz {u : MvPolynomial (Fin 4) ℝ} {n : ℕ} {j : Fin 4}
    (h : (DM T).det * (4 * (DM T).det * pderiv j u - pderiv j (DM T).det) ∈ ordI (Fin 4) ℝ n) :
    (DM (nz N T)).det * (4 * (DM (nz N T)).det * pderiv j u - pderiv j (DM (nz N T)).det) ∈ ordI (Fin 4) ℝ n := by
  have e : (DM (nz N T)).det * (4 * (DM (nz N T)).det * pderiv j u - pderiv j (DM (nz N T)).det)
      = C N.det ^ 2 * ((DM T).det * (4 * (DM T).det * pderiv j u - pderiv j (DM T).det)) := by
    rw [det_dm_nz, MvPolynomial.pderiv_C_mul]; ring
  rw [e]; exact Ideal.mul_mem_left _ _ h

end normalize

theorem pev_add' (p q : MvPolynomial (Fin 4) ℝ) (x y : Pt) : pev (p + q) x y = pev p x y + pev q x y := by simp [pev]
theorem pev_mul' (p q : MvPolynomial (Fin 4) ℝ) (x y : Pt) : pev (p * q) x y = pev p x y * pev q x y := by simp [pev]
theorem pev_sub' (p q : MvPolynomial (Fin 4) ℝ) (x y : Pt) : pev (p - q) x y = pev p x y - pev q x y := by simp [pev]
theorem pev_C' (c : ℝ) (x y : Pt) : pev (C c : MvPolynomial (Fin 4) ℝ) x y = c := by simp [pev]
theorem pev_two (x y : Pt) : pev (2 : MvPolynomial (Fin 4) ℝ) x y = 2 := by simp [pev]
theorem pev_four (x y : Pt) : pev (4 : MvPolynomial (Fin 4) ℝ) x y = 4 := by simp [pev]
theorem pev_sum' {κ : Type*} (s : Finset κ) (p : κ → MvPolynomial (Fin 4) ℝ) (x y : Pt) : pev (∑ j ∈ s, p j) x y = ∑ j ∈ s, pev (p j) x y := by
  simp [pev]

theorem pev_det (M : Matrix (Fin 4) (Fin 4) (MvPolynomial (Fin 4) ℝ)) (x y : Pt) : pev M.det x y = (Matrix.of fun i j => pev (M i j) x y).det :=
  RingHom.map_det (MvPolynomial.eval fun i => y i - x i) M

/-- What the coordinates of `Chart 23` say about the new coordinates Φ as functions of the old ones. -/
theorem chart_fun {u : MvPolynomial (Fin 4) ℝ} (hu : u ∈ ordI (Fin 4) ℝ 2) {g : Pt → Matrix (Fin 4) (Fin 4) ℝ}
    (hg : g = fun y => Real.exp (2 * pev u 0 y) • Matrix.diagonal sg) (h : Chart 23 univ g 0) :
    ∃ (Φ : Pt → Pt) (N : Matrix (Fin 4) (Fin 4) ℝ), (∀ a, ContDiffAt ℝ (24 : ℕ) (fun z => Φ z a) 0) ∧ N * jac Φ 0 = 1 ∧
      (∀ a μ ν, pd2 (fun z => Φ z a) μ ν 0 = 0) ∧
      (∀ α, Flat 23 (fun w => ∑ j, sg j * pd2 (fun z => Φ z α) j j w + 2 * ∑ j, sg j * (pd (pev u 0) j w * pd (fun z => Φ z α) j w)) 0) ∧
      Flat 24 (fun w => (jac Φ w).det * (jac Φ w).det - Real.exp (8 * pev u 0 w)) 0 := by
  obtain ⟨V, φ, y₀, hV, hy, h0, -, -, hφ, hJ, g0, g1, gd, gc⟩ := h
  obtain ⟨W, Φ, hW, h0W, hΦ0, hΦV, hφΦ, hΦ, hJJ⟩ := exists_inverse_at (N := 24) (by norm_num) hV hy hφ (hJ y₀ hy)
  rw [h0] at h0W hΦ0
  have hW0 : W ∈ 𝓝 (0 : Pt) := hW.mem_nhds h0W
  set v : Pt → ℝ := pev u 0 with hv
  have cv : ∀ {n : WithTop ℕ∞}, ContDiff ℝ n v := pev_contDiff u 0
  have dv' : ∀ w, DifferentiableAt ℝ v w := fun w => (cv (n := 1)).differentiable (by norm_num) w
  have cg : ∀ {n : WithTop ℕ∞} a b, ContDiff ℝ n fun w => g w a b := fun a b => by
    rw [hg]; exact ((contDiff_const.mul cv).exp).mul contDiff_const
  have cΦ : ∀ w ∈ W, ∀ a, ContDiffAt ℝ 24 (fun z => Φ z a) w := fun w hw a => (hΦ a).contDiffAt (hW.mem_nhds hw)
  have cφ : ∀ z ∈ V, ∀ a, ContDiffAt ℝ 24 (fun z => φ z a) z := fun z hz a => (hφ a).contDiffAt (hV.mem_nhds hz)
  have dΦ : ∀ w ∈ W, DifferentiableAt ℝ Φ w := fun w hw => differentiableAt_pi.2 fun a => (cΦ w hw a).differentiableAt (by norm_num)
  have dφ : ∀ z ∈ V, DifferentiableAt ℝ φ z := fun z hz => differentiableAt_pi.2 fun a => (cφ z hz a).differentiableAt (by norm_num)
  set g₂ := gpull g φ with hg₂
  have c2 : ∀ z ∈ V, ∀ a b, ContDiffAt ℝ 23 (fun w => g₂ w a b) z := fun z hz a b =>
    gpull_Cn (n := 23) (k := 24) (by norm_num) (cφ z hz) (fun a b => (cg a b).contDiffAt) a b
  have back : ∀ w ∈ W, g w = gpull g₂ Φ w := fun w hw => by
    rw [(gpull_comp (g := g) (ψ := φ) (φ := Φ) (dφ _ (hΦV w hw)) (dΦ w hw)).2,
      gpull_congr (ψ := fun z => z) (eventually_of_mem (hW.mem_nhds hw) hφΦ), gpull, jac_id]
    simp
  have backe : ∀ w ∈ W, g =ᶠ[𝓝 w] gpull g₂ Φ := fun w hw => eventually_of_mem (hW.mem_nhds hw) back
  have hJΦ : ∀ w ∈ W, (jac Φ w).det ≠ 0 := fun w hw => by
    have := congrArg Matrix.det (hJJ w hw)
    rw [Matrix.det_mul, Matrix.det_one] at this
    exact right_ne_zero_of_mul_eq_one this
  have hsg : ∀ w a b, g w a b = g w b a := fun w a b => by
    rw [hg]; simp only [Matrix.smul_apply]; rw [← Matrix.transpose_apply (Matrix.diagonal sg), Matrix.diagonal_transpose]
  have hs2 : ∀ z a b, g₂ z a b = g₂ z b a := fun z a b => by
    have h1 : (g (φ z)).transpose = g (φ z) := by ext a b; exact hsg _ b a
    have h2 : (g₂ z).transpose = g₂ z := by
      rw [hg₂, gpull, Matrix.transpose_mul, Matrix.transpose_mul, h1, Matrix.transpose_transpose, Matrix.mul_assoc]
    exact (congrFun (congrFun h2 b) a)
  have hdg : ∀ w, (g w).det = -Real.exp (2 * v w) ^ 4 := fun w => by rw [hg]; exact conf_det _
  have hd2 : ∀ z ∈ V, (g₂ z).det ≠ 0 := fun z hz => by
    rw [(eqDet1 g φ z).1, hdg]
    exact mul_ne_zero (pow_ne_zero 2 (hJ z hz)) (neg_ne_zero.2 (pow_ne_zero 4 (Real.exp_pos _).ne'))
  -- the wave equation, for functions
  have wv : ∀ α, ∀ w ∈ W, ∑ j, sg j * pd2 (fun z => Φ z α) j j w + 2 * ∑ j, sg j * (pd v j w * pd (fun z => Φ z α) j w)
      = Real.exp (2 * v w) * conG g₂ α (Φ w) := fun α w hw => by
    have h1 := conG_push (backe w hw) (hs2 _) (fun a b => (c2 _ (hΦV w hw) a b).differentiableAt (by norm_num)) (hd2 _ (hΦV w hw))
      (fun a => (cΦ w hw a).of_le (by norm_num)) (hJΦ w hw) α
    have h2 : ∀ σ, conG g σ w = 2 * Real.exp (-(2 * v w)) * sg σ * pd v σ w := fun σ => by rw [hg]; exact conf_conG (dv' w) σ
    have h3 : (g w)⁻¹ = Real.exp (-(2 * v w)) • Matrix.diagonal sg := by rw [hg]; exact conf_inv _
    have hE : Real.exp (2 * v w) * Real.exp (-(2 * v w)) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have h4 : ∑ μ, ∑ ν, (Real.exp (-(2 * v w)) • Matrix.diagonal sg) μ ν * pd2 (fun z => Φ z α) μ ν w
        = Real.exp (-(2 * v w)) * ∑ j, sg j * pd2 (fun z => Φ z α) j j w := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_eq_single μ (fun ν _ hν => by rw [Matrix.smul_apply, Matrix.diagonal_apply_ne _ hν.symm]; simp) (by simp),
        Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, mul_assoc]
    rw [h1, h3, h4]
    simp only [h2]
    have h5 : ∀ σ, jac Φ w α σ = pd (fun z => Φ z α) σ w := fun σ => rfl
    simp only [h5, Fin.sum_univ_four]
    generalize Real.exp (2 * v w) = E at *
    generalize Real.exp (-(2 * v w)) = E' at *
    linear_combination (-(sg 0 * pd2 (fun z => Φ z α) 0 0 w + sg 1 * pd2 (fun z => Φ z α) 1 1 w + sg 2 * pd2 (fun z => Φ z α) 2 2 w
      + sg 3 * pd2 (fun z => Φ z α) 3 3 w + 2 * (sg 0 * (pd v 0 w * pd (fun z => Φ z α) 0 w) + sg 1 * (pd v 1 w * pd (fun z => Φ z α) 1 w)
      + sg 2 * (pd v 2 w * pd (fun z => Φ z α) 2 w) + sg 3 * (pd v 3 w * pd (fun z => Φ z α) 3 w)))) * hE
  have g1' : ∀ a b c, pd (fun w => g w a b) c 0 = 0 := fun a b c => by
    have h1 : pd v c 0 = 0 := by
      show dd (pev u 0) c 0 = 0
      rw [dd_pev, pev_self]; exact pderiv_mem_ordI (b := 1) (by norm_num) hu c 0 (by simp)
    rw [hg]; rw [conf_pd (dv' 0), h1]; simp
  have s2 : ∀ α μ ν, pd2 (fun z => Φ z α) μ ν 0 = 0 := fun α μ ν => by
    have k : ∑ σ, jac Φ 0 α σ * chr (gpull g₂ Φ) μ ν σ 0
        = (∑ a, ∑ b, jac Φ 0 a μ * jac Φ 0 b ν * chr g₂ a b α (Φ 0)) + pd2 (fun z => Φ z α) μ ν 0 :=
      EinsteinFormal.Core.pullbackMetric_christoffel2 Φ g₂ 0 (hs2 _) (fun a b => (c2 _ (hΦV 0 h0W) a b).differentiableAt (by norm_num))
        (isUnit_iff_ne_zero.2 (hd2 _ (hΦV 0 h0W))) (fun a => (cΦ 0 h0W a).of_le (by norm_num)) (isUnit_iff_ne_zero.2 (hJΦ 0 h0W)) α μ ν
    have z1 : ∀ σ, chr (gpull g₂ Φ) μ ν σ 0 = 0 := fun σ => chr_zero (fun a b c => by
      rw [← pd_eq_of_eventuallyEq ((backe 0 h0W).mono fun z hz => congrFun (congrFun hz a) b) c]; exact g1' a b c) μ ν σ
    have z2 : ∀ a b, chr g₂ a b α (Φ 0) = 0 := fun a b => by rw [hΦ0]; exact chr_zero g1 a b α
    simp only [z1, z2, mul_zero, Finset.sum_const_zero, zero_add] at k
    exact k.symm
  have cΦ' : ∀ a, ContDiffAt ℝ (24 : ℕ) (fun z => Φ z a) 0 := fun a => cΦ 0 h0W a
  have cJ : ContDiffAt ℝ (23 : ℕ) (fun w => (jac Φ w).det) 0 :=
    (Cong.det (n := 23) (k := 0) (P := fun w => jac Φ w) (Q := fun w => jac Φ w) (by norm_num)
      fun i j => Cong.rfl' (contDiffAt_dd (n := 23) (cΦ' i) j)).1
  have cd2 : ContDiffAt ℝ (23 : ℕ) (fun z => (g₂ z).det) y₀ :=
    (Cong.det (n := 23) (k := 0) (P := g₂) (Q := g₂) (by norm_num) fun i j => Cong.rfl' (c2 y₀ hy i j)).1
  refine ⟨Φ, jac φ y₀, cΦ', by have := hJJ 0 h0W; rwa [hΦ0] at this, s2, fun α => ?_, ?_⟩
  · have f1 : Flat 23 (conG g₂ α) (Φ 0) := by rw [hΦ0]; exact flat_iff_pdl.2 fun l hl => gc α l hl
    have f2 : ContDiffAt ℝ (22 : ℕ) (conG g₂ α) (Φ 0) := by
      rw [hΦ0]; exact conG_Cn (n := (22 : ℕ)) (k := 23) (by norm_num) (c2 y₀ hy) (hd2 y₀ hy) α
    have c22 : ∀ a, ContDiffAt ℝ (22 : ℕ) (fun z => Φ z a) 0 := fun a => (cΦ' a).of_le (by norm_num)
    have f3 := Flat.comp (k := 23) (n := 22) (by norm_num) c22 f2 f1
    have f4 := Flat.mul_left (k := 23) (n := 22) (f := fun w => Real.exp (2 * v w)) (by norm_num) ((contDiff_const.mul cv).exp).contDiffAt
      (f2.comp (0 : Pt) (contDiffAt_pi.2 c22)) f3
    exact f4.congr (eventually_of_mem hW0 fun w hw => (wv α w hw).symm)
  · have hc : (g₂ y₀).det = -1 := by rw [g0, Matrix.det_diagonal, Fin.prod_univ_four]; simp
    have f1 : Flat 24 (fun z => (g₂ z).det - -1) (Φ 0) := by rw [hΦ0]; exact (flat_sub_iff (k := 23) hc).2 gd
    have f2 : ContDiffAt ℝ (23 : ℕ) (fun z => (g₂ z).det - -1) (Φ 0) := by rw [hΦ0]; exact cd2.sub contDiffAt_const
    have c23 : ∀ a, ContDiffAt ℝ (23 : ℕ) (fun z => Φ z a) 0 := fun a => (cΦ' a).of_le (by norm_num)
    have f3 := Flat.comp (k := 24) (n := 23) (by norm_num) c23 f2 f1
    have f4 := Flat.mul_left (k := 24) (n := 23) (by norm_num) (cJ.mul cJ) (f2.comp (0 : Pt) (contDiffAt_pi.2 c23)) f3
    refine f4.congr (eventually_of_mem hW0 fun w hw => ?_)
    have h1 := congrArg Matrix.det (back w hw)
    rw [(eqDet1 g₂ Φ w).1, hdg] at h1
    have h2 : Real.exp (8 * v w) = Real.exp (2 * v w) ^ 4 := by rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
    simp only [Function.comp]
    rw [h2]
    linear_combination -h1

/-- The polynomials of `Chart 23`. -/
theorem chart_poly {u : MvPolynomial (Fin 4) ℝ} (hu : u ∈ ordI (Fin 4) ℝ 2) {g : Pt → Matrix (Fin 4) (Fin 4) ℝ}
    (hg : g = fun y => Real.exp (2 * pev u 0 y) • Matrix.diagonal sg) (h : Chart 23 univ g 0) :
    ∃ f : Fin 4 → MvPolynomial (Fin 4) ℝ, (∀ a, f a - MvPolynomial.X a ∈ ordI (Fin 4) ℝ 3) ∧
      (∀ a, ∑ j, C (sg j) * pderiv j (pderiv j (f a)) + 2 * ∑ j, C (sg j) * (pderiv j u * pderiv j (f a)) ∈ ordI (Fin 4) ℝ 23) ∧
      ∀ j, (DM f).det * (4 * (DM f).det * pderiv j u - pderiv j (DM f).det) ∈ ordI (Fin 4) ℝ 23 := by
  obtain ⟨Φ, N, cΦ, hN, s2, fw, fd⟩ := chart_fun hu hg h
  choose T hT using fun a => exists_taylorCong (cΦ a)
  have h1 : ∀ a j, Cong 23 24 (pd (fun z => Φ z a) j) (pev (pderiv j (T a)) 0) 0 := fun a j => by
    have := (hT a).dd j; rwa [dd_pev] at this
  have h2 : ∀ a i j, Cong 22 23 (pd2 (fun z => Φ z a) i j) (pev (pderiv j (pderiv i (T a))) 0) 0 := fun a i j => by
    have := (h1 a i).dd j; rwa [dd_pev] at this
  have hvj : ∀ n k j, Cong n k (pd (pev u 0) j) (pev (pderiv j u) 0) 0 := fun n k j => by
    show Cong n k (dd (pev u 0) j) _ 0
    rw [dd_pev]; exact Cong.rfl' (pev_contDiff _ 0).contDiffAt
  have k0 : 23 ≤ 22 + 1 := le_rfl
  have hw : ∀ a, ∑ j, C (sg j) * pderiv j (pderiv j (T a)) + 2 * ∑ j, C (sg j) * (pderiv j u * pderiv j (T a)) ∈ ordI (Fin 4) ℝ 23 :=
    fun a => by
      have c := (Cong.sum k0 Finset.univ fun j _ => (h2 a j j).smul k0 (sg j)).add k0
        ((Cong.sum k0 Finset.univ fun j _ => ((hvj 22 23 j).mul k0 ((h1 a j).mono (by norm_num) (by norm_num))).smul k0 (sg j)).smul k0 2)
      refine (flat_pev_iff (x := 0)).1 ((c.flat k0 (fw a)).congr (Eventually.of_forall fun z => ?_))
      simp only [pev_add', pev_mul', pev_sum', pev_C', pev_two]
  have hJ : Cong 23 24 (fun w => (jac Φ w).det) (pev (DM T).det 0) 0 := by
    have c := Cong.det (n := 23) (k := 24) (x := (0 : Pt)) (P := fun w => jac Φ w) (Q := fun w => Matrix.of fun i j => pev (DM T i j) 0 w) le_rfl
      fun i j => h1 i j
    exact ⟨c.1, (pev_contDiff _ 0).contDiffAt, c.2.2.congr (Eventually.of_forall fun z => by beta_reduce; rw [pev_det])⟩
  have hdJ : ∀ j, Cong 22 23 (pd (fun w => (jac Φ w).det) j) (pev (pderiv j (DM T).det) 0) 0 := fun j => by
    have := hJ.dd j; rwa [dd_pev] at this
  have hdet : ∀ j, (DM T).det * (4 * (DM T).det * pderiv j u - pderiv j (DM T).det) ∈ ordI (Fin 4) ℝ 23 := fun j => by
    have hJ' := hJ.mono (n' := 22) (k' := 23) (by norm_num) (by norm_num)
    have c := hJ'.mul k0 (((hJ'.smul k0 4).mul k0 (hvj 22 23 j)).sub k0 (hdJ j))
    have cE : ∀ {n : WithTop ℕ∞}, ContDiff ℝ n fun w => Real.exp (8 * pev u 0 w) := (contDiff_const.mul (pev_contDiff u 0)).exp
    have cδ : ContDiffAt ℝ (23 : ℕ) (fun w => (jac Φ w).det * (jac Φ w).det - Real.exp (8 * pev u 0 w)) 0 := (hJ.1.mul hJ.1).sub cE.contDiffAt
    have f1 := (fd.2 j).mul_left (k := 23) (n := 22) (f := fun _ => (-(1 / 2) : ℝ)) k0 contDiffAt_const (contDiffAt_dd cδ j)
    have f2 := Flat.mul_left (k := 23) (n := 22) (f := fun w => 4 * pd (pev u 0) j w) k0 (contDiffAt_const.mul (hvj 22 23 j).1)
      (cδ.of_le (by norm_num)) (fd.mono (by norm_num))
    have f3 := f1.add k0 (contDiffAt_const.mul (contDiffAt_dd cδ j))
      ((contDiffAt_const.mul (hvj 22 23 j).1).mul (cδ.of_le (by norm_num))) f2
    refine (flat_pev_iff (x := 0)).1 ((c.flat k0 (f3.congr ?_)).congr (Eventually.of_forall fun z => ?_))
    · filter_upwards [ev_diff (n := 22) hJ.1] with w hw
      have d1 : HasFDerivAt (fun w => (jac Φ w).det * (jac Φ w).det - Real.exp (8 * pev u 0 w)) _ w :=
        (hw.hasFDerivAt.fun_mul hw.hasFDerivAt).fun_sub
          ((((pev_contDiff u 0 (n := 1)).differentiable (by norm_num) w).hasFDerivAt.const_mul 8).exp)
      have d2 : dd (fun w => (jac Φ w).det * (jac Φ w).det - Real.exp (8 * pev u 0 w)) j w
          = ((jac Φ w).det * pd (fun w => (jac Φ w).det) j w + (jac Φ w).det * pd (fun w => (jac Φ w).det) j w)
            - Real.exp (8 * pev u 0 w) * (8 * pd (pev u 0) j w) := by rw [dd, d1.fderiv]; rfl
      rw [d2]; ring
    · simp only [pev_mul', pev_sub', pev_four]
  refine ⟨nz N T, fun a => ?_, wave_nz N hw, fun j => det_nz N (hdet j)⟩
  have e1 : ∀ b j, pev (pderiv j (T b)) 0 0 = jac Φ 0 b j := fun b j => (sub_eq_zero.1 (h1 b j).2.2.1).symm
  have e2 : ∀ b i j, pev (pderiv j (pderiv i (T b))) 0 0 = 0 := fun b i j => by rw [← sub_eq_zero.1 (h2 b i j).2.2.1, s2]
  refine (flat_pev_iff (x := 0)).1 ⟨?_, fun j => ?_⟩
  · simp [pev, nz, ← MvPolynomial.constantCoeff_eq]
  · rw [dd_pev]
    refine ⟨?_, fun k => ?_⟩
    · rw [map_sub, pderiv_nz, MvPolynomial.pderiv_X, pev_sub', pev_sum']
      simp only [pev_mul', pev_C', e1]
      have := congrFun (congrFun hN a) j
      rw [Matrix.mul_apply, Matrix.one_apply] at this
      rw [this]; by_cases haj : a = j
      · subst haj; simp [pev]
      · simp [pev, haj]
    · rw [dd_pev]
      refine ⟨?_, fun _ => trivial⟩
      rw [map_sub, pderiv_nz, MvPolynomial.pderiv_X, map_sub, map_sum, pev_sub', pev_sum']
      simp only [MvPolynomial.pderiv_C_mul, pev_mul', e2, mul_zero, Finset.sum_const_zero, zero_sub, neg_eq_zero]
      by_cases haj : a = j
      · subst haj; simp [pev]
      · simp [pev, haj]

end Einstein1915.Nov25
