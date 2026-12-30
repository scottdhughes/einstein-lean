import EinsteinFormal.Nov1915.Taylor80i

/-!
# Leg 80i: from the polynomial substitution to the coordinates

`exists_chart`: a metric of class C^{n+2} (n ≥ 2) whose first derivatives vanish at x and for which G and its first derivatives vanish
there, and a field V with the two properties of `exists_chart_polynomial` for B = (g(x))⁻¹: new coordinates in which g'_μν(0) = g_μν(x),
the first derivatives of the g'_μν vanish at 0, det g' is constant there to the order n + 2, and Σ_μν g'^{μν} Γ'^α_μν vanishes to the
order n + 1.
-/

namespace Einstein1915.Nov25
open Einstein1915.Nov4 Einstein1915.Nov11 Einstein1916.Hamilton Filter Topology Set EinsteinCore.Jet EinsteinCore.Wave
open MvPolynomial (pderiv X C homogeneousComponent)

/-- The substitution x' = F(x − p) with polynomials F. -/
noncomputable def pmap (F : Fin 4 → MvPolynomial (Fin 4) ℝ) (p : Pt) (y : Pt) : Pt := fun i => pev (F i) p y

theorem pmap_contDiff (F : Fin 4 → MvPolynomial (Fin 4) ℝ) (p : Pt) {k : WithTop ℕ∞} : ContDiff ℝ k (pmap F p) :=
  contDiff_pi.2 fun i => pev_contDiff (F i) p

theorem jac_pmap (F : Fin 4 → MvPolynomial (Fin 4) ℝ) (p y : Pt) (i j : Fin 4) : jac (pmap F p) y i j = pev (pderiv j (F i)) p y := by
  rw [← dd_pev]; rfl

theorem det_jac_pmap (F : Fin 4 → MvPolynomial (Fin 4) ℝ) (p y : Pt) : (jac (pmap F p) y).det = pev (DM F).det p y := by
  rw [pev, RingHom.map_det]
  congr 1
  ext i j
  rw [jac_pmap, RingHom.mapMatrix_apply, Matrix.map_apply, DM_apply]; rfl

theorem exp_lgs {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {x y : Pt} (hx : (g x).det < 0) (hy : (g y).det < 0) :
    (g y).det = (g x).det * Real.exp (lgs g y - lgs g x) ^ 2 := by
  have e : ∀ z, (g z).det < 0 → Real.exp (lgs g z) ^ 2 = -(g z).det := fun z hz => by
    have hp : 0 < -(g z).det := neg_pos.2 hz
    rw [lgs, Real.exp_log (Real.sqrt_pos.2 hp), Real.sq_sqrt hp.le]
  rw [Real.exp_sub, div_pow, e y hy, e x hx, neg_div_neg_eq, mul_div_cancel₀ _ hx.ne]

section Main

variable {n : ℕ} (hn : 2 ≤ n) {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hg : Fld ((n + 2 : ℕ) : WithTop ℕ∞) g U)
  {x : Pt} (hx : x ∈ U) (h0 : ∀ a b c, pd (fun w => g w a b) c x = 0)
  (hG : scal g (ricci g) x = 0) (hG1 : ∀ c, pd (scal g (ricci g)) c x = 0)
include hn hg hx h0 hG hG1

theorem exists_chart {V : Fin 4 → MvPolynomial (Fin 4) ℝ} (hV : Residual (g x)⁻¹ V)
    (ha : ∀ m : Fin 4 →₀ ℕ, 2 ≤ m.degree → m.degree ≤ n → (pairing (g x)⁻¹ V V).coeff m = 0) (hb : PairingOnto (g x)⁻¹ n V) :
    ∃ (W : Set Pt) (φ : Pt → Pt), IsOpen W ∧ (0 : Pt) ∈ W ∧ φ 0 = x ∧ MapsTo φ W U ∧ InjOn φ W ∧
      (∀ a, ContDiffOn ℝ (n + 3 : ℕ) (fun z => φ z a) W) ∧ (∀ z ∈ W, (jac φ z).det ≠ 0) ∧ gpull g φ 0 = g x ∧
      (∀ μ ν c, pd (fun z => gpull g φ z μ ν) c 0 = 0) ∧ Flat (n + 3) (fun z => (gpull g φ z).det - (g x).det) 0 ∧
      ∀ α, Flat (n + 2) (conG (gpull g φ) α) 0 := by
  have hg3 := fld3_of hn hg
  obtain ⟨hU, hC2, hs, hd⟩ := fld_two hg3
  have Cg : ∀ y ∈ U, ∀ a b, ContDiffAt ℝ (n + 2 : ℕ) (fun z => g z a b) y := fun y hy a b => (hg.2.1 a b).contDiffAt (hU.mem_nhds hy)
  have hdx : (g x).det ≠ 0 := (hd x hx).ne
  have hsym : (g x).IsSymm := Matrix.IsSymm.ext fun a b => hs x hx b a
  obtain ⟨σ, b, H, jσ, jb, jH, hσ, hbB, hH, c1, c2⟩ := exists_jets hn hg hx h0 hG hG1
  obtain ⟨F, F1, F2, F3⟩ := exists_chart_polynomial hsym hsym.inv (Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hdx)) hV ha hb hσ
    hbB hH c1 c2
  set Φ := pmap F x with hΦdef
  have cΦ : ∀ {k : WithTop ℕ∞}, ContDiff ℝ k Φ := pmap_contDiff F x
  have cp : ∀ (p : MvPolynomial (Fin 4) ℝ) (y : Pt) (k : ℕ), ContDiffAt ℝ k (pev p x) y := fun p y k => (pev_contDiff p x).contDiffAt
  -- the substitution at x
  have hΦ0 : Φ x = 0 := by
    funext i
    have h1 := F1 i 0 (by simp)
    show pev (F i) x x = 0
    rw [pev_self]
    rw [AddMonoidAlgebra.coeff_sub, sub_apply, MvPolynomial.coeff_zero_X, sub_zero] at h1; exact h1
  have hr : ∀ i, Flat 3 (pev (F i - X i) x) x := fun i => flat_pev_iff.2 (F1 i)
  have hJ1 : jac Φ x = 1 := by
    ext i j
    have h1 := ((hr i).2 j).1
    rw [dd_pev, map_sub, pev_sub] at h1
    rw [jac_pmap, sub_eq_zero.1 h1, MvPolynomial.pderiv_X, Matrix.one_apply, Pi.single_apply]
    split_ifs <;> simp [pev]
  have hJ : (jac Φ x).det ≠ 0 := by rw [hJ1, Matrix.det_one]; exact one_ne_zero
  obtain ⟨W, φ, hW, hxW, hφx, hm, hΦφ, cφ, hJJ, hφΦ⟩ := exists_inverse (N := n + 3) (by omega) cΦ hJ (hU.mem_nhds hx)
  rw [hΦ0] at hxW hφx
  have cφ0 : ∀ z ∈ W, ∀ a, ContDiffAt ℝ (n + 3 : ℕ) (fun z => φ z a) z := fun z hz a => (cφ a).contDiffAt (hW.mem_nhds hz)
  have cφ' : ∀ z ∈ W, ContDiffAt ℝ (n + 3 : ℕ) φ z := fun z hz => contDiffAt_pi.2 (cφ0 z hz)
  have hJφ : ∀ z ∈ W, (jac φ z).det ≠ 0 := fun z hz => by
    have h1 := congrArg Matrix.det (hJJ z hz)
    rw [Matrix.det_mul, Matrix.det_one] at h1
    exact right_ne_zero_of_mul_eq_one h1
  have hJΦ : ∀ z ∈ W, (jac Φ (φ z)).det ≠ 0 := fun z hz => by
    have h1 := congrArg Matrix.det (hJJ z hz)
    rw [Matrix.det_mul, Matrix.det_one] at h1
    exact left_ne_zero_of_mul_eq_one h1
  have hj0 : jac φ 0 = 1 := by have := hJJ 0 hxW; rwa [hφx, hJ1, one_mul] at this
  have hW0 := hW.mem_nhds hxW
  -- the second derivatives of φ at 0
  have hφ2 : ∀ μ a c, pd2 (fun z => φ z μ) a c 0 = 0 := fun μ a c => by
    have h1 : Flat 3 (fun z => pev (F μ - X μ) x (φ z)) 0 :=
      Flat.comp (n := 2) (by norm_num) (fun a => (cφ0 0 hxW a).of_le (by exact_mod_cast (by omega : 2 ≤ n + 3)))
        (cp _ _ 2) (by rw [hφx]; exact hr μ)
    have h2 : (fun z => pev (F μ - X μ) x (φ z)) =ᶠ[𝓝 0] fun z => pev (X μ + C (x μ)) 0 z - φ z μ := by
      filter_upwards [hW0] with z hz
      have h3 : pev (F μ) x (φ z) = z μ := congrFun (hΦφ z hz) μ
      rw [pev_sub, h3]; simp [pev]; ring
    have h4 := ((Flat.congr h2 h1).2 a).2 c
    have c4 : ContDiffAt ℝ (1 + 1 : ℕ) (fun z => φ z μ) 0 := (cφ0 0 hxW μ).of_le (by exact_mod_cast (by omega : 1 + 1 ≤ n + 3))
    have c5 : ∀ p : MvPolynomial (Fin 4) ℝ, Differentiable ℝ (pev p 0) := fun p => (pev_contDiff p 0 (n := 1)).differentiable (by norm_num)
    have h5 : dd (fun z => pev (X μ + C (x μ)) 0 z - φ z μ) a =ᶠ[𝓝 0] fun z => pev (pderiv a (X μ + C (x μ))) 0 z - dd (fun z => φ z μ) a z := by
      filter_upwards [ev_diff (n := 1) c4] with z hz
      rw [dd_sub_at (c5 _ z) hz, dd_pev]
    have h6 := (dd_congr h5 c).self_of_nhds
    rw [dd_sub_at (c5 _ 0) ((contDiffAt_dd (n := 1) c4 a).differentiableAt (by simp)), dd_pev] at h6
    have h7 : pderiv c (pderiv a (X μ + C (x μ) : MvPolynomial (Fin 4) ℝ)) = 0 := by
      rw [map_add, MvPolynomial.pderiv_C, add_zero, MvPolynomial.pderiv_X, Pi.single_apply]; split_ifs <;> simp
    rw [h4.1, h7] at h6
    have h8 : pd2 (fun z => φ z μ) a c 0 = dd (dd (fun z => φ z μ) a) c 0 := rfl
    rw [h8]; simp [pev] at h6; linarith
  have hφd : ∀ z ∈ W, DifferentiableAt ℝ φ z := fun z hz => (cφ' z hz).differentiableAt (by simp)
  -- g' and its regularity
  have Cg' : ∀ z ∈ W, ∀ a b, ContDiffAt ℝ (n + 2 : ℕ) (fun w => gpull g φ w a b) z := fun z hz =>
    gpull_Cn (n := (n + 2 : ℕ)) (k := (n + 3 : ℕ)) (by exact_mod_cast le_rfl) (cφ0 z hz) (Cg _ (hm z hz))
  have hs' : ∀ z ∈ W, ∀ a b, gpull g φ z a b = gpull g φ z b a := fun z hz =>
    EinsteinFormal.Core.pullbackMetric_symm φ g z (hs _ (hm z hz))
  have hd' : ∀ z ∈ W, (gpull g φ z).det ≠ 0 := fun z hz => by
    rw [(eqDet1 g φ z).1]; exact mul_ne_zero (pow_ne_zero 2 (hJφ z hz)) (hd _ (hm z hz)).ne
  have cφc : ∀ a, ContDiffAt ℝ (n + 2 : ℕ) (fun z => φ z a) 0 := fun a => (cφ0 0 hxW a).of_le (by exact_mod_cast Nat.le_succ _)
  have cφc1 : ∀ a, ContDiffAt ℝ (n + 1 : ℕ) (fun z => φ z a) 0 := fun a =>
    (cφ0 0 hxW a).of_le (by exact_mod_cast (by omega : n + 1 ≤ n + 3))
  have cl : ContDiffAt ℝ (n + 2 : ℕ) (lgs g) x := lgs_C2 (Cg x hx) (hd x hx)
  refine ⟨W, φ, hW, hxW, hφx, hm, fun z hz w hw h => by rw [← hΦφ z hz, ← hΦφ w hw, h], cφ, hJφ, ?_, ?_, ?_, fun α => ?_⟩
  · rw [gpull, hj0, hφx]; simp
  · refine gpull_pd_zero (fun a => (cφ0 0 hxW a).of_le (by exact_mod_cast (by omega : 2 ≤ n + 3))) ?_ ?_ hφ2
    · rw [hφx]; exact fun a b => (Cg x hx a b).differentiableAt (by simp)
    · rw [hφx]; exact h0
  · -- the determinant
    set D : Pt → ℝ := pev (DM F).det x with hDdef
    have hDx : D x = 1 := by rw [hDdef, ← det_jac_pmap, hJ1, Matrix.det_one]
    have cD : ∀ k : ℕ, ContDiffAt ℝ k D x := cp _ x
    have ce : ContDiffAt ℝ (n + 2 : ℕ) (fun y => Real.exp (lgs g y - lgs g x)) x := (cl.sub contDiffAt_const).exp
    have hF2 : Flat (n + 3) (pev ((DM F).det - σ) x) x := flat_pev_iff.2 fun m hm => F2 m (by omega)
    have h1 : Flat (n + 3) (fun y => Real.exp (lgs g y - lgs g x) - D y) x := by
      refine Flat.congr (Eventually.of_forall fun y => ?_) (jσ.sub (n := n + 2) le_rfl (ce.sub (cp σ x _)) (cp _ x _) hF2)
      rw [pev_sub]; ring
    have ck : ContDiffAt ℝ (n + 2 : ℕ) (fun y => (g x).det * (Real.exp (lgs g y - lgs g x) + D y) * (D y ^ 2)⁻¹) x :=
      (contDiffAt_const.mul (ce.add (cD _))).mul (((cD _).pow 2).inv (by rw [hDx]; norm_num))
    have h2 := Flat.mul_left (n := n + 2) le_rfl ck (ce.sub (cD _)) h1
    have h3 := Flat.comp (x := (0 : Pt)) (φ := φ) (n := n + 2) le_rfl cφc (by rw [hφx]; exact ck.mul (ce.sub (cD _))) (by rw [hφx]; exact h2)
    refine Flat.congr ?_ h3
    filter_upwards [hW0] with z hz
    have h4 : D (φ z) ≠ 0 := by rw [hDdef, ← det_jac_pmap]; exact hJΦ z hz
    have h5 : (jac Φ (φ z)).det = D (φ z) := det_jac_pmap F x (φ z)
    rw [det_push (hJJ z hz), h5, exp_lgs (hd x hx) (hd _ (hm z hz))]
    field_simp
    ring
  · -- the sums Σ g^{μν} Γ^α_μν
    have cH : ∀ l, ContDiffAt ℝ (n + 1 : ℕ) (conG g l) x := fun l =>
      conG_Cn (n := (n + 1 : ℕ)) (k := (n + 2 : ℕ)) (by exact_mod_cast le_rfl) (Cg x hx) hdx l
    have ci : ∀ j l, ContDiffAt ℝ (n + 1 : ℕ) (fun y => (g y)⁻¹ j l) x := fun j l =>
      (contDiffAt_inv (Cg x hx) hdx j l).of_le (by exact_mod_cast Nat.le_succ _)
    have hF3 : Flat (n + 2) (pev (harmOp F b H α) x) x := flat_pev_iff.2 fun m hm => F3 α m (by omega)
    have cA : ∀ l, ContDiffAt ℝ (n + 1 : ℕ) (fun y => pev (pderiv l (F α)) x y * (conG g l y + pev (H l) x y)) x := fun l =>
      (cp _ x _).mul ((cH l).add (cp _ x _))
    have cB : ∀ j l, ContDiffAt ℝ (n + 1 : ℕ) (fun y => pev (pderiv j (pderiv l (F α))) x y * ((g y)⁻¹ j l - pev (b j l) x y)) x :=
      fun j l => (cp _ x _).mul ((ci j l).sub (cp _ x _))
    have h1 := Flat.sum (n := n + 1) le_rfl Finset.univ (fun l _ => cA l) fun l _ =>
      Flat.mul_left le_rfl (cp _ x _) ((cH l).add (cp _ x _)) (jH l)
    have h2 := Flat.sum (n := n + 1) (k := n + 2) le_rfl Finset.univ (fun j _ => ContDiffAt.sum fun l (_ : l ∈ Finset.univ) => cB j l) fun j _ =>
      Flat.sum (n := n + 1) le_rfl Finset.univ (fun l _ => cB j l) fun l _ =>
        Flat.mul_left le_rfl (cp _ x _) ((ci j l).sub (cp _ x _)) ((jb j l).mono (Nat.le_succ _))
    have cS1 := ContDiffAt.sum fun l (_ : l ∈ (Finset.univ : Finset (Fin 4))) => cA l
    have cS2 := ContDiffAt.sum fun j (_ : j ∈ (Finset.univ : Finset (Fin 4))) => ContDiffAt.sum fun l (_ : l ∈ (Finset.univ : Finset (Fin 4))) => cB j l
    have h3 := (h1.add (n := n + 1) le_rfl cS1 cS2 h2).add (n := n + 1) le_rfl (cS1.add cS2) (cp _ x _) hF3
    have h4 := Flat.comp (x := (0 : Pt)) (φ := φ) (n := n + 1) le_rfl cφc1 
      (by rw [hφx]; exact (cS1.add cS2).add (cp (harmOp F b H α) x _)) (by rw [hφx]; exact h3)
    refine Flat.congr ?_ h4
    filter_upwards [hW0] with z hz
    have e1 : g =ᶠ[𝓝 (φ z)] gpull (gpull g φ) Φ := by
      refine gpull_back (cΦ.differentiable one_ne_zero) ?_ (hφΦ z hz)
      have : Tendsto Φ (𝓝 (φ z)) (𝓝 z) := by
        have := (cΦ (k := 0)).continuous.tendsto (φ z); rwa [hΦφ z hz] at this
      exact this.eventually (eventually_of_mem (hW.mem_nhds hz) hφd)
    have e2 := conG_push e1 (by rw [hΦφ z hz]; exact hs' z hz)
      (by rw [hΦφ z hz]; exact fun a b => (Cg' z hz a b).differentiableAt (by simp)) (by rw [hΦφ z hz]; exact hd' z hz)
      (fun a => (pev_contDiff (F a) x).contDiffAt) (hJΦ z hz) α
    rw [hΦφ z hz] at e2
    have e3 : ∀ μ ν, pd2 (fun w => Φ w α) μ ν (φ z) = pev (pderiv μ (pderiv ν (F α))) x (φ z) := fun μ ν => by
      show dd (dd (pev (F α) x) μ) ν (φ z) = _
      rw [dd_pev, dd_pev, MvPolynomial.pderiv_comm]
    have e4 : pev (harmOp F b H α) x (φ z) = ∑ j, ∑ l, pev (b j l) x (φ z) * pev (pderiv j (pderiv l (F α))) x (φ z)
        - ∑ l, pev (H l) x (φ z) * pev (pderiv l (F α)) x (φ z) := by
      simp only [pev, harmOp, map_sub, map_sum, map_mul]
    have e5 : ∑ σ, jac Φ (φ z) α σ * conG g σ (φ z) = ∑ l, pev (pderiv l (F α)) x (φ z) * conG g l (φ z) :=
      Finset.sum_congr rfl fun l _ => by rw [hΦdef, jac_pmap]
    have e6 : ∑ l, pev (pderiv l (F α)) x (φ z) * (conG g l (φ z) + pev (H l) x (φ z))
        = ∑ l, pev (pderiv l (F α)) x (φ z) * conG g l (φ z) + ∑ l, pev (H l) x (φ z) * pev (pderiv l (F α)) x (φ z) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun l _ => by ring
    have e7 : ∑ j, ∑ l, pev (pderiv j (pderiv l (F α))) x (φ z) * ((g (φ z))⁻¹ j l - pev (b j l) x (φ z))
        = ∑ j, ∑ l, (g (φ z))⁻¹ j l * pev (pderiv j (pderiv l (F α))) x (φ z)
          - ∑ j, ∑ l, pev (b j l) x (φ z) * pev (pderiv j (pderiv l (F α))) x (φ z) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun l _ => by ring
    rw [e2, e4, e5, e6, e7]
    simp only [e3]
    ring

end Main

end Einstein1915.Nov25
