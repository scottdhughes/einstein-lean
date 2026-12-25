import EinsteinFormal.Nov1915.Proofs80d
import EinsteinFormal.Nov1915.Statements80e

/-!
# Proofs: √−g = 1 near a point with vanishing Γ at the point, leg 80e

Proves `CoordGamma` of `EinsteinFormal.Nov1915.Statements80e`. First the substitution x_a = p_a + z_a − ½ Σ {im, a}_p z_i z_m
(`nrm`), after which the first derivatives of the g_μν vanish at the point (`nrm_flat`); then the substitution of leg 80d that
gives √−g = 1 on a box (`exists_coords_at`), whose second derivatives vanish at the point because those of √−g do.
-/

namespace Einstein1915.Nov25
open Einstein1915.Nov4 Einstein1915.Nov11 Filter Topology Set
open scoped ContDiff

theorem fderiv_zero_of_pd {f : Pt → ℝ} {w : Pt} (hf : ∀ a, pd f a w = 0) : fderiv ℝ f w = 0 := by
  ext v
  have hv : v = ∑ j : Fin 4, v j • (Pi.single j 1 : Pt) := by ext k; simp [Finset.sum_apply, Pi.single_apply]
  rw [hv, map_sum]
  simp only [map_smul]
  exact Finset.sum_eq_zero fun j _ => by
    have := hf j; rw [pd] at this; rw [this, smul_zero]

theorem gpull_apply (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (φ : Pt → Pt) (z : Pt) (i m : Fin 4) :
    gpull g φ z i m = ∑ b, (∑ a, jac φ z a i * g (φ z) a b) * jac φ z b m := by
  simp only [gpull, Matrix.mul_apply, Matrix.transpose_apply]

theorem gpull_Cn {n k : WithTop ℕ∞} (hk : n + 1 ≤ k) {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {φ : Pt → Pt} {y : Pt}
    (hφ : ∀ a, ContDiffAt ℝ k (fun z => φ z a) y) (hg : ∀ a b, ContDiffAt ℝ n (fun w => g w a b) (φ y)) (i m : Fin 4) :
    ContDiffAt ℝ n (fun z => gpull g φ z i m) y := by
  have hφ' : ContDiffAt ℝ n φ y := contDiffAt_pi.2 fun a => (hφ a).of_le (le_self_add.trans hk)
  have hj : ∀ a μ, ContDiffAt ℝ n (fun z => jac φ z a μ) y := fun a μ =>
    ((hφ a).fderiv_right hk).clm_apply contDiffAt_const
  simp only [gpull_apply]
  exact ContDiffAt.sum fun b _ => (ContDiffAt.sum fun a _ => (hj a i).mul ((hg a b).comp y hφ')).mul (hj b m)

/-- First derivatives of g' at a point where those of g and the second derivatives of φ vanish. -/
theorem gpull_pd_zero {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {φ : Pt → Pt} {y : Pt}
    (hφ : ∀ a, ContDiffAt ℝ 2 (fun z => φ z a) y) (hg : ∀ a b, DifferentiableAt ℝ (fun w => g w a b) (φ y))
    (hg0 : ∀ a b c, pd (fun w => g w a b) c (φ y) = 0) (hφ0 : ∀ μ a b, pd2 (fun z => φ z μ) a b y = 0) (i m c : Fin 4) :
    pd (fun z => gpull g φ z i m) c y = 0 := by
  have hφd : DifferentiableAt ℝ φ y := differentiableAt_pi.2 fun a => (hφ a).differentiableAt (by norm_num)
  have hj : ∀ a μ, HasFDerivAt (fun z => jac φ z a μ) (0 : Pt →L[ℝ] ℝ) y := fun a μ => by
    have h := (differentiableAt_pd (hφ a) μ).hasFDerivAt
    rwa [fderiv_zero_of_pd fun b => hφ0 a μ b] at h
  have hG : ∀ a b, HasFDerivAt (fun z => g (φ z) a b) (0 : Pt →L[ℝ] ℝ) y := fun a b => by
    have h := (hg a b).hasFDerivAt.comp y hφd.hasFDerivAt
    rw [fderiv_zero_of_pd (hg0 a b), ContinuousLinearMap.zero_comp] at h
    exact h
  have h := HasFDerivAt.fun_sum fun b (_ : b ∈ Finset.univ) =>
    (HasFDerivAt.fun_sum fun a (_ : a ∈ Finset.univ) => (hj a i).fun_mul (hG a b)).fun_mul (hj b m)
  simp only [gpull_apply, pd, h.fderiv]
  simp

/-- Where the first derivatives of the g_μν vanish, so do the Γ and the t of (20a), and (6) loses its products. -/
theorem flat_jet {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt} (hg : ∀ a b, DifferentiableAt ℝ (fun w => g w a b) y)
    (hd : (g y).det ≠ 0) (h0 : ∀ a b c, pd (fun w => g w a b) c y = 0) :
    (∀ μ ν σ, Γ g μ ν σ y = 0) ∧ (∀ (κ : ℝ) l σ, t20a g κ l σ y = 0) ∧
      ∀ i m, L16a g i m y = ∑ α, pd (Γ g i m α) α y := by
  have hΓ : ∀ μ ν σ, Γ g μ ν σ y = 0 := fun μ ν σ => by simp [Γ, chr, br, h0]
  have hgd : ∀ c μ ν, gd g c y μ ν = 0 := fun c μ ν => by
    have hi := Nov4.differentiableAt_inv hg hd
    have hmul : ∀ a b, pd (fun z => ∑ k, (g z)⁻¹ a k * g z k b) c y = 0 := fun a b => by
      have hc : ContinuousAt (fun z => (g z).det) y := (Nov4.differentiableAt_det hg).continuousAt
      rw [pd_eq_of_eventuallyEq (h := fun _ => (1 : Matrix (Fin 4) (Fin 4) ℝ) a b) (by
        filter_upwards [hc.eventually_ne hd] with z hz
        rw [← Matrix.mul_apply, Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 hz)]), pd_const]
    have hz : (Matrix.of fun a k => pd (fun z => (g z)⁻¹ a k) c y) * g y = 0 := by
      ext a b
      have := hmul a b
      rw [pd_sum (fun k => (hi a k).fun_mul (hg k b))] at this
      simp only [pd_mul (hi _ _) (hg _ _), h0, mul_zero] at this
      simpa [Matrix.mul_apply, mul_comm] using this
    have hz' : (Matrix.of fun a k => pd (fun z => (g z)⁻¹ a k) c y) = 0 := by
      have := congrArg (· * (g y)⁻¹) hz
      simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hd)] using this
    exact congrFun (congrFun hz' μ) ν
  refine ⟨hΓ, fun κ l σ => ?_, fun i m => by simp [L16a, hΓ]⟩
  have hgd' : (fun c => gd g c y) = fun _ _ _ => 0 := by funext c μ ν; exact hgd c μ ν
  have hL : Lag g y = 0 := by rw [Lag, hgd']; simp [LagJ, ΓJ, brJ, dlow]
  simp [t20a, hL, hgd]

/-- The substitution x_a = p_a + z_a − ½ Σ {im, a}_p z_i z_m. -/
noncomputable def nrm (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p z : Pt) : Pt := fun a =>
  p a + z a - 1 / 2 * ∑ i, ∑ m, chr g i m a p * (z i * z m)

theorem nrm_contDiff (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p : Pt) {n : WithTop ℕ∞} (a : Fin 4) :
    ContDiff ℝ n fun z => nrm g p z a := by
  unfold nrm
  exact (contDiff_const.add (coord_contDiff a)).sub (contDiff_const.mul (ContDiff.sum fun i _ => ContDiff.sum fun m _ =>
    contDiff_const.mul ((coord_contDiff i).mul (coord_contDiff m))))

theorem nrm_zero (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p : Pt) : nrm g p 0 = p := by funext a; simp [nrm]

theorem nrm_pd {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {p : Pt} (hs : ∀ i m a, chr g i m a p = chr g m i a p) (a c : Fin 4)
    (z : Pt) : pd (fun z => nrm g p z a) c z = (if a = c then 1 else 0) - ∑ m, chr g c m a p * z m := by
  have hd : ∀ (i : Fin 4) (x : Pt), DifferentiableAt ℝ (fun x : Pt => x i) x := fun i x => by fun_prop
  have hc : ∀ i c z, pd (fun x : Pt => x i) c z = if i = c then 1 else 0 := fun i c z => by simpa using pd_coord 0 i c z
  have h2 : ∀ i m, pd (fun x : Pt => chr g i m a p * (x i * x m)) c z =
      chr g i m a p * (z i * (if m = c then 1 else 0) + z m * if i = c then 1 else 0) := fun i m => by
    rw [pd_const_mul ((hd i z).fun_mul (hd m z)), pd_mul (hd i z) (hd m z), hc, hc]
  unfold nrm
  rw [pd_sub (by fun_prop) (by fun_prop), pd_add (by fun_prop) (by fun_prop), pd_const, zero_add, hc,
    pd_const_mul (by fun_prop), pd_sum (fun i => by fun_prop)]
  congr 1
  have : ∀ i, pd (fun x : Pt => ∑ m, chr g i m a p * (x i * x m)) c z =
      ∑ m, chr g i m a p * (z i * (if m = c then 1 else 0) + z m * if i = c then 1 else 0) := fun i => by
    rw [pd_sum (fun m => by fun_prop)]; exact Finset.sum_congr rfl fun m _ => h2 i m
  simp only [this, mul_add, Finset.sum_add_distrib, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, Finset.sum_ite_irrel, Finset.sum_const_zero]
  have e : ∑ i, chr g i c a p * z i = ∑ m, chr g c m a p * z m := Finset.sum_congr rfl fun i _ => by rw [hs i c a]
  rw [e]; ring

/-- In the coordinates z the first derivatives of the g'_μν vanish at z = 0. -/
theorem nrm_flat {U : Set Pt} {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} (hU : IsOpen U)
    (hg : ∀ a b, ContDiffOn ℝ 2 (fun y => g y a b) U) (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ)
    (hd : ∀ y ∈ U, (g y).det ≠ 0) {p : Pt} (hp : p ∈ U) :
    jac (nrm g p) 0 = 1 ∧ ∀ i m c, pd (fun z => gpull g (nrm g p) z i m) c 0 = 0 := by
  have hsy : ∀ i m a, chr g i m a p = chr g m i a p := fun i m a => chr_symm hU hs hp i m a
  have hjf : ∀ a c, (fun z => jac (nrm g p) z a c) = fun z => (if a = c then 1 else 0) - ∑ m, chr g c m a p * z m :=
    fun a c => by funext z; exact nrm_pd hsy a c z
  have hj0 : ∀ a c, jac (nrm g p) 0 a c = if a = c then 1 else 0 := fun a c => by
    rw [congrFun (hjf a c) 0]; simp
  have hc : ∀ i c z, pd (fun x : Pt => x i) c z = if i = c then 1 else 0 := fun i c z => by simpa using pd_coord 0 i c z
  have hjd : ∀ a i, DifferentiableAt ℝ (fun z => jac (nrm g p) z a i) 0 := fun a i => by rw [hjf]; fun_prop
  have hjp : ∀ a i c, pd (fun z => jac (nrm g p) z a i) c 0 = -chr g i c a p := fun a i c => by
    rw [hjf, pd_sub (by fun_prop) (by fun_prop), pd_const, zero_sub, pd_sum (fun m => by fun_prop)]
    have : ∀ m, pd (fun x : Pt => chr g i m a p * x m) c 0 = chr g i m a p * if m = c then 1 else 0 := fun m => by
      rw [pd_const_mul (by fun_prop), hc]
    simp [this]
  have hN : ContDiff ℝ 2 (nrm g p) := contDiff_pi.2 fun a => nrm_contDiff g p a
  have hgx : ∀ a b, DifferentiableAt ℝ (fun w => g w a b) (nrm g p 0) := fun a b => by
    rw [nrm_zero]; exact ((hg a b).contDiffAt (hU.mem_nhds hp)).differentiableAt (by norm_num)
  have hGd : ∀ a b, DifferentiableAt ℝ (fun z => g (nrm g p z) a b) 0 := fun a b =>
    (hgx a b).comp (0 : Pt) (hN.contDiffAt.differentiableAt (by norm_num))
  have hGp : ∀ a b c, pd (fun z => g (nrm g p z) a b) c 0 = pd (fun w => g w a b) c p := fun a b c => by
    have hNd : DifferentiableAt ℝ (nrm g p) 0 := hN.contDiffAt.differentiableAt (by norm_num)
    have h := ((hgx a b).hasFDerivAt.comp (0 : Pt) hNd.hasFDerivAt).fderiv
    have e : fderiv ℝ (nrm g p) 0 (Pi.single c 1) = Pi.single c 1 := by
      funext μ; rw [← jac_apply_eq hNd, hj0]; simp [Pi.single_apply]
    change fderiv ℝ ((fun w => g w a b) ∘ nrm g p) 0 (Pi.single c 1) = _
    rw [h, ContinuousLinearMap.comp_apply, e, nrm_zero]; rfl
  refine ⟨by ext a c; rw [hj0, Matrix.one_apply], fun i m c => ?_⟩
  have hin : ∀ b, DifferentiableAt ℝ (fun z => ∑ a, jac (nrm g p) z a i * g (nrm g p z) a b) 0 := fun b =>
    DifferentiableAt.fun_sum fun a _ => (hjd a i).fun_mul (hGd a b)
  simp only [gpull_apply]
  rw [pd_sum fun b => (hin b).fun_mul (hjd b m)]
  have hinp : ∀ b, pd (fun z => ∑ a, jac (nrm g p) z a i * g (nrm g p z) a b) c 0 =
      pd (fun w => g w i b) c p - br g i c b p := fun b => by
    rw [pd_sum fun a => (hjd a i).fun_mul (hGd a b)]
    simp only [pd_mul (hjd _ _) (hGd _ _), hjp, hGp, hj0, nrm_zero, Finset.sum_add_distrib]
    have hl := lower_chr (hd p hp) i c b
    have e : ∑ a, -chr g i c a p * g p a b = -br g i c b p := by
      rw [← hl, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ => by rw [hs p hp a b]; ring
    have := e
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have e2 : ∑ a, g p a b * -chr g i c a p = -br g i c b p := by
      rw [← e]; exact Finset.sum_congr rfl fun a _ => mul_comm _ _
    linarith
  simp only [pd_mul (hin _) (hjd _ _), hinp, hjp, hj0, nrm_zero, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.sum_add_distrib]
  have hl := lower_chr (hd p hp) m c i
  have e : ∑ b, g p i b * -chr g m c b p = -br g m c i p := by
    rw [← hl, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hsp : ∀ a b k, pd (fun w => g w a b) k p = pd (fun w => g w b a) k p := fun a b k => pd_symm hU hs hp a b k
  have e' : br g i c m p + br g m c i p = pd (fun w => g w i m) c p := by
    simp only [br]; rw [hsp c m i, hsp c i m, hsp m i c]; ring
  linarith

/-- The transformation law for two substitutions one after the other. -/
theorem gpull_comp {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {ψ φ : Pt → Pt} {y : Pt} (hψ : DifferentiableAt ℝ ψ (φ y))
    (hφ : DifferentiableAt ℝ φ y) :
    jac (fun z => ψ (φ z)) y = jac ψ (φ y) * jac φ y ∧ gpull (gpull g ψ) φ y = gpull g (fun z => ψ (φ z)) y := by
  have hj : jac (fun z => ψ (φ z)) y = jac ψ (φ y) * jac φ y := by
    have h := fderiv_comp y hψ hφ
    have hc : DifferentiableAt ℝ (fun z => ψ (φ z)) y := hψ.comp y hφ
    rw [jac_eq_toMatrix hc, jac_eq_toMatrix hψ, jac_eq_toMatrix hφ, ← LinearMap.toMatrix'_comp,
      ← ContinuousLinearMap.toLinearMap_comp]
    exact congrArg (fun L : Pt →L[ℝ] Pt => LinearMap.toMatrix' (L : Pt →ₗ[ℝ] Pt)) h
  refine ⟨hj, ?_⟩
  simp only [gpull, hj, Matrix.transpose_mul, Matrix.mul_assoc]

theorem det_exp_lgs {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {φ : Pt → Pt} {y : Pt} (hd : (g (φ y)).det < 0)
    (hj : (jac φ y).det = (Real.exp (lgs g (φ y)))⁻¹) : (gpull g φ y).det = -1 := by
  have hpos : 0 < -(g (φ y)).det := neg_pos.2 hd
  have h3 : Real.exp (lgs g (φ y)) = Real.sqrt (-(g (φ y)).det) := Real.exp_log (Real.sqrt_pos.2 hpos)
  rw [(eqDet1 g φ y).1, hj, h3, inv_pow, Real.sq_sqrt hpos.le, inv_neg, neg_mul, inv_mul_cancel₀ hd.ne]

theorem coordGamma : CoordGamma := by
  intro U g hU hg hs hd x hx
  have hg2 : ∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U := fun μ ν => (hg μ ν).of_le (by norm_num)
  have hne : ∀ y ∈ U, (g y).det ≠ 0 := fun y hy => (hd y hy).ne
  obtain ⟨hj1, hflat⟩ := nrm_flat hU hg2 hs hne hx
  set ψ : Pt → Pt := nrm g x with hψdef
  have hψ0 : ψ 0 = x := nrm_zero g x
  have hψc : ∀ {n : WithTop ℕ∞} (a : Fin 4), ContDiff ℝ n fun z => ψ z a := fun a => nrm_contDiff g x a
  have hψC : ∀ {n : WithTop ℕ∞}, ContDiff ℝ n ψ := contDiff_pi.2 fun a => hψc a
  have hψd : ∀ z, DifferentiableAt ℝ ψ z := fun z => (hψC (n := 1)).contDiffAt.differentiableAt (by norm_num)
  -- ψ is one-to-one near 0
  have hstr : HasStrictFDerivAt ψ ((ContinuousLinearEquiv.refl ℝ Pt : Pt ≃L[ℝ] Pt) : Pt →L[ℝ] Pt) 0 := by
    have h1 : HasStrictFDerivAt ψ (fderiv ℝ ψ 0) 0 :=
      ContDiffAt.hasStrictFDerivAt (hψC (n := 1)).contDiffAt (hψd 0).hasFDerivAt one_ne_zero
    have h2 : fderiv ℝ ψ 0 = ((ContinuousLinearEquiv.refl ℝ Pt : Pt ≃L[ℝ] Pt) : Pt →L[ℝ] Pt) := by
      have h3 : LinearMap.toMatrix' (fderiv ℝ ψ 0 : Pt →ₗ[ℝ] Pt) = 1 := by rw [← jac_eq_toMatrix (hψd 0), hj1]
      have h4 : (fderiv ℝ ψ 0 : Pt →ₗ[ℝ] Pt) = LinearMap.id :=
        LinearMap.toMatrix'.injective (by rw [h3, LinearMap.toMatrix'_id])
      exact ContinuousLinearMap.ext fun v => LinearMap.congr_fun h4 v
    rwa [h2] at h1
  set e := hstr.toOpenPartialHomeomorph ψ with he
  have hinj : InjOn ψ e.source := e.injOn
  have hjc : Continuous fun z => (jac ψ z).det := by
    have : ∀ i j, Continuous fun z => jac ψ z i j := fun i j =>
      ((hψc (n := 1) i).continuous_fderiv (by norm_num)).clm_apply continuous_const
    exact Continuous.matrix_det (continuous_matrix this)
  set W : Set Pt := e.source ∩ (ψ ⁻¹' U ∩ {z | (jac ψ z).det ≠ 0}) with hW
  have hWo : IsOpen W := e.open_source.inter ((hU.preimage (hψC (n := 1)).continuous).inter (isOpen_ne.preimage hjc))
  have h0W : (0 : Pt) ∈ W := ⟨hstr.mem_toOpenPartialHomeomorph_source, by change ψ 0 ∈ U; rwa [hψ0], by
    change (jac ψ 0).det ≠ 0; rw [hj1, Matrix.det_one]; exact one_ne_zero⟩
  obtain ⟨I, hI, hC, h0I, hIW⟩ := exists_box hWo h0W
  have hB : IsOpen (univ.pi I) := isOpen_set_pi finite_univ fun i _ => hI i
  -- the field g₁ in the coordinates z, and its density
  set g₁ : Pt → Matrix (Fin 4) (Fin 4) ℝ := gpull g ψ with hg₁
  have h1C : ∀ z ∈ univ.pi I, ∀ a b, ContDiffAt ℝ 3 (fun w => g₁ w a b) z := fun z hz a b =>
    gpull_Cn (k := 4) (by norm_num) (fun a => (hψc a).contDiffAt)
      (fun a b => (hg a b).contDiffAt (hU.mem_nhds (hIW hz).2.1)) a b
  have h1d : ∀ z ∈ univ.pi I, (g₁ z).det < 0 := fun z hz => by
    rw [hg₁, (eqDet1 g ψ z).1]
    exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (hIW hz).2.2) (hd _ (hIW hz).2.1)
  have hρ : ContDiffOn ℝ (3 : ℕ∞) (fun z => Real.exp (lgs g₁ z)) (univ.pi I) := fun z hz =>
    (lgs_C2 (n := (3 : ℕ∞)) (h1C z hz) (h1d z hz)).exp.contDiffWithinAt
  have h1D : ∀ a b, DifferentiableAt ℝ (fun w => g₁ w a b) 0 := fun a b =>
    (h1C 0 h0I a b).differentiableAt (by norm_num)
  have hdet0 : ∀ b, pd (fun z => Real.exp (lgs g₁ z)) b 0 = 0 := by
    have hz : ∀ a b, HasFDerivAt (fun w => g₁ w a b) (0 : Pt →L[ℝ] ℝ) 0 := fun a b => by
      have h := (h1D a b).hasFDerivAt
      rwa [fderiv_zero_of_pd fun c => hflat a b c] at h
    have hD : HasFDerivAt (fun w => (g₁ w).det) (0 : Pt →L[ℝ] ℝ) 0 := by
      have h := (Nov4.differentiableAt_det h1D).hasFDerivAt
      have h2 : fderiv ℝ (fun w => (g₁ w).det) 0 = 0 := fderiv_zero_of_pd fun c => by
        rw [pd_det h1D c]; simp [hflat]
      rwa [h2] at h
    have hneg : 0 < -(g₁ 0).det := neg_pos.2 (h1d 0 h0I)
    intro b
    have h := ((hD.fun_neg.sqrt hneg.ne').log (Real.sqrt_pos.2 hneg).ne').exp
    change fderiv ℝ (fun z => Real.exp (Real.log (Real.sqrt (-(g₁ z).det)))) 0 (Pi.single b 1) = 0
    rw [h.fderiv]; simp
  obtain ⟨V, φ, hV, hbij, hφ, hj, hsec⟩ := exists_coords_at hI hC (by norm_num) hρ (fun z _ => Real.exp_pos _) h0I
  obtain ⟨y₀, hy₀, hφy, hφ2⟩ := hsec (by norm_num) hdet0
  have hφA : ∀ y ∈ V, ∀ a, ContDiffAt ℝ 3 (fun z => φ z a) y := fun y hy a => (hφ a).contDiffAt (hV.mem_nhds hy)
  have hφC : ∀ y ∈ V, ContDiffAt ℝ 3 φ y := fun y hy => contDiffAt_pi.2 (hφA y hy)
  have hφd : ∀ y ∈ V, DifferentiableAt ℝ φ y := fun y hy => (hφC y hy).differentiableAt (by norm_num)
  have hcomp : ∀ y ∈ V, gpull g₁ φ y = gpull g (fun z => ψ (φ z)) y := fun y hy =>
    (gpull_comp (g := g) (hψd (φ y)) (hφd y hy)).2
  have hjcomp : ∀ y ∈ V, (jac (fun z => ψ (φ z)) y).det ≠ 0 := fun y hy => by
    rw [(gpull_comp (g := g) (hψd (φ y)) (hφd y hy)).1, Matrix.det_mul, hj y hy]
    exact mul_ne_zero (hIW (hbij.mapsTo hy)).2.2 (inv_pos.2 (Real.exp_pos _)).ne'
  have hm : MapsTo (fun z => ψ (φ z)) V U := fun y hy => (hIW (hbij.mapsTo hy)).2.1
  have hcC : ∀ a, ContDiffOn ℝ 3 (fun z => ψ (φ z) a) V := fun a y hy =>
    ((hψc a).contDiffAt.comp y (hφC y hy)).contDiffWithinAt
  have hgC : ∀ y ∈ V, ∀ μ ν, ContDiffAt ℝ 2 (fun y => gpull g (fun z => ψ (φ z)) y μ ν) y := fun y hy μ ν =>
    gpull_C2 (φ := fun z => ψ (φ z)) (fun a => (hcC a).contDiffAt (hV.mem_nhds hy))
      (fun a b => (hg2 a b).contDiffAt (hU.mem_nhds (hm hy))) μ ν
  have hd1 : ∀ y ∈ V, (gpull g (fun z => ψ (φ z)) y).det = -1 := fun y hy => by
    rw [← hcomp y hy]; exact det_exp_lgs (h1d _ (hbij.mapsTo hy)) (hj y hy)
  have hfl : ∀ μ ν c, pd (fun y => gpull g (fun z => ψ (φ z)) y μ ν) c y₀ = 0 := fun μ ν c => by
    rw [pd_eq_of_eventuallyEq (h := fun y => gpull g₁ φ y μ ν) (by
      filter_upwards [hV.mem_nhds hy₀] with y hy using by rw [hcomp y hy])]
    exact gpull_pd_zero (fun a => (hφA y₀ hy₀ a).of_le (by norm_num)) (by rw [hφy]; exact h1D)
      (by rw [hφy]; exact hflat) hφ2 μ ν c
  obtain ⟨f1, f2, f3⟩ := flat_jet (fun a b => (hgC y₀ hy₀ a b).differentiableAt (by norm_num))
    (by rw [hd1 y₀ hy₀]; norm_num) hfl
  have hx0 : ψ (φ y₀) = x := by rw [hφy, hψ0]
  clear_value g₁ ψ
  refine ⟨V, fun z => ψ (φ z), y₀, hV, hy₀, hx0, hm, ?_, hcC, hjcomp, fun μ ν y hy => (hgC y hy μ ν).contDiffWithinAt,
    hd1, hfl, f1, f2, fun κ T T' hT => ?_⟩
  · intro a ha b hb hab
    exact hbij.injOn ha hb (hinj (hIW (hbij.mapsTo ha)).1 (hIW (hbij.mapsTo hb)).1 hab)
  have hc := (cov845 U V g (fun z => ψ (φ z)) hU hV hm hcC hjcomp hg2 hs hne κ T T' y₀ hy₀ (by
    simp only [hx0]; exact hT)).2.2
  simp only [hx0] at hc
  rw [hc]
  have h6 := eq2a_6 V (gpull g fun z => ψ (φ z)) hV (fun μ ν y hy => (hgC y hy μ ν).contDiffWithinAt)
    (fun y hy => gpull_symm (φ := fun z => ψ (φ z)) (hs _ (hm hy))) hd1 κ T' y₀ hy₀
  rw [h6]; simp only [f3]

end Einstein1915.Nov25
