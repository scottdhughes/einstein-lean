import EinsteinFormal.Hamilton1916.Alg51f
import EinsteinFormal.Hamilton1916.Statements51f
import EinsteinFormal.Hamilton1916.Proofs51e
import EinsteinFormal.Nov1915.Proofs80c
import EinsteinFormal.Nov1915.Proofs80e

/-!
# Fields and substitutions for the invariants linear in the second derivatives, leg 51f

`key_at`: the value of `Glin a r` where the first derivatives vanish and the `g_μν` are diag(−1, −1, −1, 1). `exists_normal`: every
point has such coordinates. `gq`: test fields with given second derivatives at the origin. `lor_near`: they have the signature
near the origin.
-/

set_option autoImplicit false

namespace Einstein1916.Hamilton

open Matrix Finset Filter Topology
open Einstein1915.Nov4 Einstein1915.Nov11
open Einstein1915.Nov25 (gpull_apply gpull_pd_zero gpull_comp nrm nrm_contDiff nrm_zero nrm_flat gpull_symm)
open Einstein1916.Grundlage (gup flatMetric gup_apply B44 B44_eq_ricci)
open Einstein1918.Energiesatz (gupd)

variable {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt}

theorem flat0 : flatMetric 0 = diagonal sg := rfl

theorem sg_sq (i : Fin 4) : sg i * sg i = 1 := by fin_cases i <;> simp [sg]

theorem eta_sq : diagonal sg * diagonal sg = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  rw [diagonal_mul_diagonal, ← diagonal_one]; congr 1; funext i; exact sg_sq i

theorem gup_inv' (G : Matrix (Fin 4) (Fin 4) ℝ) (h : ∀ i j, G i j = G j i) : gup G = G⁻¹ := by
  ext i j; rw [gup_apply, Einstein1916.Grundlage.inv_symm G h]

/-- The second derivatives of the g_μν. -/
noncomputable def H2 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
  fun i j k l => pd2 (fun z => g z i j) k l y

theorem H2_sy (hg : Fld 2 g U) {x : Pt} (hx : x ∈ U) : Sy (H2 g x) :=
  ⟨fun i j k l => pd2_symm hg.1 hg.2.2.1 hx i j k l, fun i j k l => pd2_comm ((hg.2.1 i j).contDiffAt (hg.1.mem_nhds hx)) k l⟩

theorem jets_flat (hg : Fld 2 g U) {x : Pt} (hx : x ∈ U) (h0 : ∀ i j c, pd (fun z => g z i j) c x = 0) :
    gupd g x = 0 ∧ ∀ σ τ μ ν, jetUU (fun z => gup (g z)) x σ τ μ ν =
      -∑ ρ, ∑ κ, (g x)⁻¹ ν ρ * H2 g x ρ κ σ τ * (g x)⁻¹ κ μ := by
  have hd : ∀ y ∈ U, (g y).det ≠ 0 := fun y hy => (hg.2.2.2 y hy).ne
  have hD : jD g x = 0 := by funext c i j; exact h0 i j c
  have e : ∀ μ ν, (fun z => gup (g z) μ ν) = fun z => (g z)⁻¹ ν μ := fun μ ν => funext fun z => gup_apply _ _ _
  constructor
  · funext c μ ν
    simp only [gupd, e]
    rw [pd_inv_j hg.1 hg.2.1 hd hx, hD]; simp [jdH]
  · intro σ τ μ ν
    simp only [jetUU, e]
    rw [pd2_inv_j hg.1 hg.2.1 hd hx, hD]
    simp [jddH, jdH, jE, H2]

theorem sum4_rot (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    ∑ σ, ∑ τ, ∑ μ, ∑ ν, f σ τ μ ν = ∑ ν, ∑ μ, ∑ σ, ∑ τ, f σ τ μ ν := by
  have h1 : ∀ σ, ∑ τ, ∑ μ, ∑ ν, f σ τ μ ν = ∑ μ, ∑ ν, ∑ τ, f σ τ μ ν := fun σ => by
    rw [sum_comm]; exact sum_congr rfl fun μ _ => sum_comm
  rw [sum_congr rfl fun σ _ => h1 σ, sum_comm, sum_congr rfl fun μ _ => sum_comm, sum_comm]

/-- The coefficients at diag(−1, −1, −1, 1), for the second derivatives of the g_μν. -/
noncomputable def cw (a : Matrix (Fin 4) (Fin 4) ℝ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
  syp fun i j k l => -(sg i * sg j * a (diagonal sg) k l j i)

theorem gup_eta : gup (diagonal sg) = diagonal sg := by
  rw [gup_inv' _ fun i j => by by_cases h : i = j <;> simp [h, Ne.symm]]
  · exact inv_eq_right_inv eta_sq

theorem inv_eta : (diagonal sg)⁻¹ = diagonal sg := inv_eq_right_inv eta_sq

theorem key_at (a : Matrix (Fin 4) (Fin 4) ℝ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (r : Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → ℝ) → ℝ) (hg : Fld 2 g U) {x : Pt} (hx : x ∈ U)
    (h0 : ∀ i j c, pd (fun z => g z i j) c x = 0) (he : g x = diagonal sg) :
    Glin a r g x = lf (cw a) (H2 g x) + r (diagonal sg) 0 := by
  obtain ⟨h1, h2⟩ := jets_flat hg hx h0
  rw [Glin, h1, he, gup_eta, cw, lf_syp _ (H2_sy hg hx)]
  refine congrArg (· + r (diagonal sg) 0) ?_
  have e : ∀ σ τ μ ν, jetUU (fun z => gup (g z)) x σ τ μ ν = -(sg ν * sg μ * H2 g x ν μ σ τ) := fun σ τ μ ν => by
    rw [h2, he, inv_eta]
    simp only [diagonal_apply, ite_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq, sum_ite_eq', mem_univ, ite_true]
    ring
  rw [sum4_rot, lf]
  exact sum_congr rfl fun ν _ => sum_congr rfl fun μ _ => sum_congr rfl fun σ _ => sum_congr rfl fun τ _ => by
    rw [e]; ring

/-- The scalar where the first derivatives vanish and the g_μν are ±diag(−1, −1, −1, 1). -/
theorem gsc_at (hg : Fld 2 g U) {x : Pt} (hx : x ∈ U) (h0 : ∀ i j c, pd (fun z => g z i j) c x = 0) {s : ℝ} (hs : s * s = 1)
    (he : g x = s • diagonal sg) : Gsc g x = Tf (H2 g x) := by
  have hd : ∀ y ∈ U, (g y).det ≠ 0 := fun y hy => (hg.2.2.2 y hy).ne
  have hi : (g x)⁻¹ = s • diagonal sg := by
    rw [he]; apply inv_eq_right_inv
    rw [smul_mul_smul_comm, eta_sq, hs, one_smul]
  have hbr : ∀ i j k, br g i j k x = 0 := fun i j k => by simp [br, h0]
  have hu : gup (g x) = s • diagonal sg := by rw [gup_inv' _ (hg.2.2.1 x hx), hi]
  have hc := (H2_sy hg hx).2
  simp only [Gsc, B44_eq_ricci hg.1 hg.2.1 hg.2.2.1 hd hx, hu, ricci, riem, hi, hbr, Matrix.smul_apply, diagonal_apply, smul_eq_mul,
    mul_ite, mul_zero, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, sub_zero, sum_const_zero, add_zero]
  have e : ∀ i k, s * sg i * (s * sg k * (1 / 2 * (pd2 (fun y => g y i i) k k x + pd2 (fun y => g y k k) i i x
      - pd2 (fun y => g y i k) k i x - pd2 (fun y => g y i k) k i x)))
      = 1 / 2 * (sg i * sg k * H2 g x i i k k) + 1 / 2 * (sg k * sg i * H2 g x k k i i) - sg i * sg k * H2 g x i k i k := fun i k => by
    have := hc i k k i
    simp only [H2] at this ⊢
    rw [this]; linear_combination (sg i * sg k * (1 / 2 * (pd2 (fun y => g y i i) k k x + pd2 (fun y => g y k k) i i x)
      - pd2 (fun y => g y i k) i k x)) * hs
  simp only [mul_sum]
  rw [sum_congr rfl fun i _ => sum_congr rfl fun k _ => e i k]
  simp only [Tf, mul_sub, sum_sub_distrib, sum_add_distrib]
  rw [sum_comm (f := fun i k => 1 / 2 * (sg k * sg i * H2 g x k k i i))]
  simp only [← mul_sum]; ring

/-! ## Substitutions -/

theorem gpull_fld {V : Set Pt} {φ : Pt → Pt} (hg : Fld 2 g U) (hV : IsOpen V) (hm : ∀ y ∈ V, φ y ∈ U)
    (hφ : ∀ i, ContDiffOn ℝ 3 (fun z => φ z i) V) (hJ : ∀ y ∈ V, (jac φ y).det ≠ 0) : Fld 2 (gpull g φ) V := by
  refine ⟨hV, fun μ ν y hy => ?_, fun y hy μ ν => gpull_symm (hg.2.2.1 _ (hm y hy)) μ ν, fun y hy => ?_⟩
  · exact (Einstein1915.Nov4.gpull_C2 (fun a => (hφ a).contDiffAt (hV.mem_nhds hy))
      (fun a b => (hg.2.1 a b).contDiffAt (hg.1.mem_nhds (hm y hy))) μ ν).contDiffWithinAt
  · rw [(eqDet1 g φ y).1]; exact mul_neg_of_pos_of_neg (by have := hJ y hy; positivity) (hg.2.2.2 _ (hm y hy))

theorem lor_gpull {φ : Pt → Pt} {y : Pt} (hJ : (jac φ y).det ≠ 0) (h : Lor (g (φ y))) : Lor (gpull g φ y) := by
  obtain ⟨A, hA, h⟩ := h
  exact ⟨A * jac φ y, by rw [det_mul]; exact mul_ne_zero hA hJ, by simp only [gpull, h, transpose_mul, Matrix.mul_assoc]⟩

theorem mulVec_contDiff (B : Matrix (Fin 4) (Fin 4) ℝ) {n : WithTop ℕ∞} (i : Fin 4) :
    ContDiff ℝ n fun z : Pt => B.mulVec z i := by
  simp only [mulVec, dotProduct]; fun_prop

theorem pd2_mulVec (B : Matrix (Fin 4) (Fin 4) ℝ) (i a b : Fin 4) (y : Pt) : pd2 (fun z : Pt => B.mulVec z i) a b y = 0 := by
  have : pd (fun z : Pt => B.mulVec z i) a = fun _ => B i a := by
    funext z; have := congrFun (congrFun (Einstein1915.Nov18.jac_mulVec B z) i) a; simpa [jac] using this
  rw [pd2, this, pd_const]

/-- Coordinates at a point with g_μν = diag(−1, −1, −1, 1) and vanishing first derivatives. -/
theorem exists_normal (hg : Fld 2 g U) {x : Pt} (hx : x ∈ U) (hL : Lor (g x)) : ∃ (V : Set Pt) (φ : Pt → Pt), IsOpen V ∧ (0 : Pt) ∈ V ∧
    (∀ y ∈ V, φ y ∈ U) ∧ (∀ i, ContDiffOn ℝ 3 (fun z => φ z i) V) ∧ (∀ y ∈ V, (jac φ y).det ≠ 0) ∧ φ 0 = x ∧
    gpull g φ 0 = diagonal sg ∧ ∀ i j c, pd (fun z => gpull g φ z i j) c 0 = 0 := by
  obtain ⟨A, hA, hAg⟩ := hL
  set B := A⁻¹ with hB
  have hAB : A * B = 1 := mul_nonsing_inv A (isUnit_iff_ne_zero.2 hA)
  have hd : ∀ y ∈ U, (g y).det ≠ 0 := fun y hy => (hg.2.2.2 y hy).ne
  obtain ⟨n1, n2⟩ := nrm_flat hg.1 hg.2.1 hg.2.2.1 hd hx
  have hNc : ContDiff ℝ 3 (nrm g x) := contDiff_pi.2 fun a => nrm_contDiff g x a
  have hBc : ContDiff ℝ 3 fun z : Pt => B.mulVec z := contDiff_pi.2 fun a => mulVec_contDiff B a
  have hφ : ContDiff ℝ 3 fun z => nrm g x (B.mulVec z) := hNc.comp hBc
  have hB0 : B.mulVec (0 : Pt) = 0 := mulVec_zero B
  have hc := fun y => gpull_comp (g := g) (ψ := nrm g x) (φ := fun z => B.mulVec z) (y := y)
    (hNc.differentiable (by norm_num) _) (hBc.differentiable (by norm_num) _)
  have hj0 : jac (fun z => nrm g x (B.mulVec z)) 0 = B := by
    rw [(hc 0).1, hB0, n1, one_mul, Einstein1915.Nov18.jac_mulVec]
  have h0 : nrm g x (B.mulVec 0) = x := by rw [hB0, nrm_zero]
  have hdet : Continuous fun z => (jac (fun z => nrm g x (B.mulVec z)) z).det := by
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    exact ((contDiff_pi.1 hφ i).continuous_fderiv (by norm_num)).clm_apply continuous_const
  refine ⟨(fun z => nrm g x (B.mulVec z)) ⁻¹' U ∩ {z | (jac (fun z => nrm g x (B.mulVec z)) z).det ≠ 0}, fun z => nrm g x (B.mulVec z),
    (hg.1.preimage hφ.continuous).inter (isOpen_ne_fun hdet continuous_const), ⟨by show nrm g x (B.mulVec 0) ∈ U; rw [h0]; exact hx, ?_⟩, fun y hy => hy.1,
    fun i => (contDiff_pi.1 hφ i).contDiffOn, fun y hy => hy.2, h0, ?_, ?_⟩
  · show (jac (fun z => nrm g x (B.mulVec z)) 0).det ≠ 0
    rw [hj0]; intro h
    have := congrArg det hAB; rw [det_mul, h, mul_zero, det_one] at this; exact zero_ne_one this
  · rw [gpull, hj0, h0, hAg, flat0]
    calc _ = (A * B).transpose * diagonal sg * (A * B) := by simp only [transpose_mul, Matrix.mul_assoc]
      _ = _ := by rw [hAB]; simp
  · intro i j c
    have e : (fun z => gpull g (fun z => nrm g x (B.mulVec z)) z i j) = fun z => gpull (gpull g (nrm g x)) (fun z => B.mulVec z) z i j := by
      funext z; rw [(hc z).2]
    rw [e]
    refine gpull_pd_zero (fun a => (mulVec_contDiff B a).contDiffAt) (fun a b => ?_) (fun a b c => ?_) (fun μ a b => pd2_mulVec B μ a b 0) i j c
    · rw [hB0]
      refine (Einstein1915.Nov4.gpull_C2 (fun a => (nrm_contDiff g x a).contDiffAt) (fun a b => ?_) a b).differentiableAt (by norm_num)
      rw [nrm_zero]; exact (hg.2.1 a b).contDiffAt (hg.1.mem_nhds hx)
    · rw [hB0]; exact n2 a b c

/-! ## Test fields -/

/-- `diag(−1, −1, −1, 1) + ½ Σ H_{ij,kl} z_k z_l`. -/
noncomputable def gq (H : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (z : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j => diagonal sg i j + 1 / 2 * ∑ k, ∑ l, H i j k l * (z k * z l)

theorem gq_zero (H : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) : gq H 0 = diagonal sg := by ext i j; simp [gq]

theorem gq_contDiff (H : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) {n : WithTop ℕ∞} (i j : Fin 4) : ContDiff ℝ n fun z => gq H z i j := by
  simp only [gq, of_apply]; fun_prop

theorem pd_quad (Q : Fin 4 → Fin 4 → ℝ) (hQ : ∀ k l, Q k l = Q l k) (r : ℝ) (c : Fin 4) (z : Pt) :
    pd (fun z : Pt => r + 1 / 2 * ∑ k, ∑ l, Q k l * (z k * z l)) c z = ∑ l, Q c l * z l := by
  have hd : ∀ (i : Fin 4) (x : Pt), DifferentiableAt ℝ (fun x : Pt => x i) x := fun i x => by fun_prop
  have h2 : ∀ i m, pd (fun x : Pt => Q i m * (x i * x m)) c z =
      Q i m * (z i * (if m = c then 1 else 0) + z m * if i = c then 1 else 0) := fun i m => by
    rw [pd_const_mul ((hd i z).fun_mul (hd m z)), pd_mul (hd i z) (hd m z), Einstein1915.Nov18.pd_coord, Einstein1915.Nov18.pd_coord]
  rw [pd_add (by fun_prop) (by fun_prop), pd_const, zero_add, pd_const_mul (by fun_prop), pd_sum2 fun i j => by fun_prop]
  simp only [h2, mul_add, sum_add_distrib, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true, sum_ite_irrel, sum_const_zero]
  rw [sum_congr rfl fun i _ => by rw [hQ i c]]; ring

theorem pd2_quad (Q : Fin 4 → Fin 4 → ℝ) (hQ : ∀ k l, Q k l = Q l k) (r : ℝ) (c d : Fin 4) (z : Pt) :
    pd2 (fun z : Pt => r + 1 / 2 * ∑ k, ∑ l, Q k l * (z k * z l)) c d z = Q c d := by
  have : pd (fun z : Pt => r + 1 / 2 * ∑ k, ∑ l, Q k l * (z k * z l)) c = fun z => ∑ l, Q c l * z l := funext fun z => pd_quad Q hQ r c z
  rw [pd2, this, pd_sum fun i => by fun_prop]
  have : ∀ l, pd (fun x : Pt => Q c l * x l) d z = Q c l * if l = d then 1 else 0 := fun l => by
    rw [pd_const_mul (by fun_prop), Einstein1915.Nov18.pd_coord]
  simp [this]

theorem gq_jet {H : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (hH : Sy H) :
    (∀ i j c, pd (fun z => gq H z i j) c 0 = 0) ∧ H2 (gq H) 0 = H := by
  constructor
  · intro i j c; simp only [gq, of_apply]; rw [pd_quad _ (hH.2 i j)]; simp
  · funext i j k l; simp only [H2, gq, of_apply]; rw [pd2_quad _ (hH.2 i j)]

/-- A symmetric matrix near diag(−1, −1, −1, 1) has the form `Aᵀ diag(−1, −1, −1, 1) A`. -/
theorem lor_near : ∀ᶠ G : Fin 4 → Fin 4 → ℝ in 𝓝 (fun i j => diagonal sg i j), (∀ i j, G i j = G j i) → Lor (Matrix.of G) := by
  let f : (Fin 4 → Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ := fun A i j => ∑ k, sg k * (A k i * A k j) + (sg i * A i j - sg j * A j i)
  let o : Fin 4 → Fin 4 → ℝ := fun i j => if i = j then 1 else 0
  have hf : ContDiff ℝ 1 f := by
    refine contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_
    simp only [f]; fun_prop
  have hs := hf.contDiffAt.hasStrictFDerivAt (hf.differentiable one_ne_zero o).hasFDerivAt one_ne_zero
  have hD : ∀ X i j, fderiv ℝ f o X i j = 2 * (sg i * X i j) := fun X i j => by
    have hk : ∀ k l, HasFDerivAt (fun A : Fin 4 → Fin 4 → ℝ => A k l)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) l).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Fin 4 → ℝ) k)) o := fun k l =>
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) l).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => Fin 4 → ℝ) k)).hasFDerivAt
    have h1 : HasFDerivAt (fun A => f A i j) _ o :=
      (HasFDerivAt.fun_sum fun k (_ : k ∈ univ) => ((hk k i).fun_mul (hk k j)).const_mul (sg k)).fun_add
        (((hk i j).const_mul (sg i)).fun_sub ((hk j i).const_mul (sg j)))
    have h2 : fderiv ℝ (fun A => f A i j) o X = fderiv ℝ f o X i j := by
      have a := hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 hs.hasFDerivAt i) j
      rw [a.fderiv]; rfl
    rw [← h2, h1.fderiv]
    simp [o, sum_add_distrib]
    ring
  have hsurj : (fderiv ℝ f o).range = ⊤ := by
    refine LinearMap.range_eq_top.2 fun Y => ⟨fun i j => sg i * Y i j / 2, ?_⟩
    funext i j
    show fderiv ℝ f o _ i j = _
    rw [hD]; have := sg_sq i; linear_combination Y i j * this
  have hfo : f o = fun i j => diagonal sg i j := by
    funext i j; by_cases h : i = j
    · subst h; simp [f, o]
    · simp [f, o, h, Ne.symm h]
  have hmap := hs.map_nhds_eq_of_surj hsurj
  rw [← hfo, ← hmap]
  have hdet : ∀ᶠ A in 𝓝 o, (Matrix.of A).det ≠ 0 := by
    have hc : Continuous fun A : Fin 4 → Fin 4 → ℝ => (Matrix.of A).det := Continuous.matrix_det continuous_id
    refine hc.continuousAt.eventually_ne ?_
    have : Matrix.of o = 1 := by ext i j; simp [o, Matrix.one_apply]
    rw [this, det_one]; exact one_ne_zero
  refine eventually_map.2 (hdet.mono fun A hA hsy => ⟨Matrix.of A, hA, ?_⟩)
  ext i j
  have h := hsy i j
  have e : ((Matrix.of A).transpose * flatMetric 0 * Matrix.of A) i j = ∑ k, sg k * (A k i * A k j) := by
    rw [flat0, Matrix.mul_apply]
    exact sum_congr rfl fun k _ => by rw [mul_diagonal, transpose_apply]; simp only [of_apply]; ring
  have e2 : ∑ k, sg k * (A k j * A k i) = ∑ k, sg k * (A k i * A k j) := sum_congr rfl fun k _ => by ring
  rw [e]; simp only [of_apply, f] at h ⊢; rw [e2] at h; linarith

/-- The test field is a field with the signature near the origin. -/
theorem gq_fld {H : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (hH : Sy H) :
    ∃ U, (0 : Pt) ∈ U ∧ Fld 2 (gq H) U ∧ ∀ z ∈ U, Lor (gq H z) := by
  have hs : ∀ z i j, gq H z i j = gq H z j i := fun z i j => by
    simp only [gq, of_apply]; congr 1
    · by_cases h : i = j
      · rw [h]
      · simp [h, Ne.symm h]
    · simp only [hH.1 i j]
  have hc : Continuous fun z i j => gq H z i j := continuous_pi fun i => continuous_pi fun j => (gq_contDiff (n := 0) H i j).continuous
  have h1 : ∀ᶠ z in 𝓝 (0 : Pt), Lor (gq H z) := by
    have h := hc.tendsto 0; simp only [gq_zero] at h
    exact (h.eventually lor_near).mono fun z hz => hz (hs z)
  obtain ⟨U, hU, hUo, h0⟩ := eventually_nhds_iff.1 h1
  refine ⟨U, h0, ⟨hUo, fun i j => (gq_contDiff H i j).contDiffOn, fun z _ => hs z, fun z hz => ?_⟩, hU⟩
  obtain ⟨A, hA, h⟩ := hU z hz
  have : (diagonal sg).det = -1 := by simp [det_diagonal, Fin.prod_univ_four, sg]
  rw [h, flat0, det_mul, det_mul, det_transpose, this]
  have := mul_self_pos.2 hA; linarith

end Einstein1916.Hamilton
