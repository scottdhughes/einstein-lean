import EinsteinFormal.Hamilton1916.Scal51f

/-!
# Proofs: the scalar of the Riemann tensor as the only invariant (1916 *Hamilton*), leg 51f

Proves `EqScalarUnique` of `EinsteinFormal.Hamilton1916.Statements51f`. In coordinates with g_μν = diag(−1, −1, −1, 1) and vanishing first
derivatives at the point, `Glin a r` is a linear form in the second derivatives plus a constant (`key_at`). Substitutions with
terms of the third degree and linear ones that keep diag(−1, −1, −1, 1) fix the form up to a factor (`coeff_eq`).
-/

set_option autoImplicit false

namespace Einstein1916.Hamilton

open Matrix Finset Filter Topology
open Einstein1915.Nov4 Einstein1915.Nov11
open Einstein1915.Nov25 (gpull_apply scal scal_gpull)
open Einstein1916.Grundlage (gup flatMetric gup_apply B44 B44_eq_ricci)
open Einstein1918.Energiesatz (gupd)

variable {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt}

/-! ## The scalar -/

theorem gsc_eq (hg : Fld 2 g U) {x : Pt} (hx : x ∈ U) : Gsc g x = scal g (fun i m => ricci g i m) x := by
  have hd : ∀ y ∈ U, (g y).det ≠ 0 := fun y hy => (hg.2.2.2 y hy).ne
  simp only [Gsc, scal, B44_eq_ricci hg.1 hg.2.1 hg.2.2.1 hd hx, gup_inv' _ (hg.2.2.1 x hx)]

theorem gsc_gpull {V : Set Pt} {φ : Pt → Pt} (hg : Fld 2 g U) (hV : IsOpen V) (hm : ∀ y ∈ V, φ y ∈ U)
    (hφ : ∀ i, ContDiffOn ℝ 3 (fun z => φ z i) V) (hJ : ∀ y ∈ V, (jac φ y).det ≠ 0) {y : Pt} (hy : y ∈ V) :
    Gsc (gpull g φ) y = Gsc g (φ y) := by
  rw [gsc_eq (gpull_fld hg hV hm hφ hJ) hy, gsc_eq hg (hm y hy)]
  exact scal_gpull (hJ y hy) fun i m => ricci_tlaw hg.1 hV hm hφ hJ hg.2.1 hg.2.2.1 (fun z hz => (hg.2.2.2 z hz).ne) hy i m

/-! ## (i) -/

section One

variable {a : Matrix (Fin 4) (Fin 4) ℝ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
  {r : Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → ℝ) → ℝ}

theorem linH_sy (L : Matrix (Fin 4) (Fin 4) ℝ) {H : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (hH : Sy H) : Sy (linH L H) := by
  refine ⟨fun i j k l => ?_, fun i j k l => ?_⟩
  · simp only [linH]; rw [sum_comm]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => sum_congr rfl fun c _ => sum_congr rfl fun d _ => by
      rw [hH.1 b a]; ring
  · simp only [linH]
    exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by
      rw [sum_comm]
      exact sum_congr rfl fun c _ => sum_congr rfl fun d _ => by rw [hH.2 a b d c]; ring

theorem gq_lin {L : Matrix (Fin 4) (Fin 4) ℝ} (hL : Lo L) (H : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) :
    gpull (gq H) (fun z => L.mulVec z) = gq (linH L H) := by
  funext z
  have hq : ∀ w, gq H w = diagonal sg + Matrix.of fun a b => 1 / 2 * ∑ c, ∑ d, H a b c d * (w c * w d) := fun w => by
    ext i j; simp [gq]
  rw [gpull, Einstein1915.Nov18.jac_mulVec, hq, Matrix.mul_add, Matrix.add_mul, hL]
  ext i j
  simp only [Matrix.add_apply, gq, of_apply]
  congr 1
  have e : ∀ f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ,
      ∑ i, ∑ j, ∑ k, ∑ l, f i j k l = ∑ p : Fin 4 × Fin 4 × Fin 4 × Fin 4, f p.1 p.2.1 p.2.2.1 p.2.2.2 := fun f => by
    simp only [Fintype.sum_prod_type]
  have l1 : (L.transpose * (Matrix.of fun a b => 1 / 2 * ∑ c, ∑ d, H a b c d * (L.mulVec z c * L.mulVec z d)) * L) i j
      = ∑ a, ∑ b, ∑ c, ∑ d, ∑ k, ∑ l, 1 / 2 * (L a i * L b j * L c k * L d l * H a b c d * (z k * z l)) := by
    simp only [Matrix.mul_apply, transpose_apply, of_apply, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    simp only [mulVec, dotProduct, mul_sum, sum_mul]
    refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun k _ => sum_congr rfl fun l _ => by ring
  rw [l1, e]
  simp only [linH, e, mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [sum_comm]

theorem lo_det {L : Matrix (Fin 4) (Fin 4) ℝ} (hL : Lo L) : L.det ≠ 0 := by
  intro h
  have h1 := congrArg det hL
  have : (diagonal sg).det = -1 := by simp [det_diagonal, Fin.prod_univ_four, sg]
  rw [det_mul, det_mul, h, this] at h1; norm_num at h1

/-- Linear substitutions that keep diag(−1, −1, −1, 1). -/
theorem inv_lin (hI : InvOn Lor a r) {L : Matrix (Fin 4) (Fin 4) ℝ} (hL : Lo L) {H : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (hH : Sy H) : lf (cw a) (linH L H) = lf (cw a) H := by
  obtain ⟨U, h0, hf, hU⟩ := gq_fld hH
  have hc : ContDiff ℝ 3 fun z : Pt => L.mulVec z := contDiff_pi.2 fun i => mulVec_contDiff L i
  have hV : IsOpen ((fun z : Pt => L.mulVec z) ⁻¹' U) := hf.1.preimage hc.continuous
  have h0' : (0 : Pt) ∈ (fun z : Pt => L.mulVec z) ⁻¹' U := by show L.mulVec 0 ∈ U; rwa [mulVec_zero]
  have hJ : ∀ y ∈ (fun z : Pt => L.mulVec z) ⁻¹' U, (jac (fun z : Pt => L.mulVec z) y).det ≠ 0 := fun y _ => by
    rw [Einstein1915.Nov18.jac_mulVec]; exact lo_det hL
  have hφ : ∀ i, ContDiffOn ℝ 3 (fun z : Pt => L.mulVec z i) ((fun z : Pt => L.mulVec z) ⁻¹' U) := fun i => (mulVec_contDiff L i).contDiffOn
  have h := hI U _ (gq H) _ hf hU hV (fun y hy => hy) hφ hJ 0 h0'
  have hf' := gpull_fld hf hV (fun y hy => hy) hφ hJ
  rw [gq_lin hL] at h hf'
  have j1 := gq_jet hH
  have j2 := gq_jet (linH_sy L hH)
  rw [mulVec_zero, key_at a r hf h0 j1.1 (gq_zero H), key_at a r hf' h0' j2.1 (gq_zero _), j1.2, j2.2] at h
  linarith

/-- The quadratic forms of the substitution of the third degree. -/
noncomputable def Pq (e : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (a c : Fin 4) (z : Pt) : ℝ :=
  0 + 1 / 2 * ∑ k, ∑ l, e a c k l * (z k * z l)

/-- `x_a = z_a + (1/6) ε_a Σ e_{a,jkl} z_j z_k z_l`. -/
noncomputable def cub (e : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (z : Pt) : Pt := fun a => z a + sg a / 3 * ∑ j, z j * Pq e a j z

theorem Pq_cd (e : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) {n : WithTop ℕ∞} (a c : Fin 4) : ContDiff ℝ n (Pq e a c) := by
  unfold Pq; fun_prop

theorem Pq_d (e : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (a c : Fin 4) (z : Pt) : DifferentiableAt ℝ (Pq e a c) z :=
  (Pq_cd (n := 1) e a c).differentiable one_ne_zero z

theorem cub_cd (e : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) {n : WithTop ℕ∞} (a : Fin 4) : ContDiff ℝ n fun z => cub e z a := by
  have h : ∀ j, ContDiff ℝ n fun z : Pt => z j * Pq e a j z := fun j => ContDiff.mul (by fun_prop) (Pq_cd e a j)
  have h' : ContDiff ℝ n fun z : Pt => ∑ j, z j * Pq e a j z := ContDiff.sum fun j _ => h j
  unfold cub
  exact ContDiff.add (by fun_prop) (contDiff_const.mul h')

variable {e : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (e1 : ∀ i j k l, e i j k l = e i k j l) (e2 : ∀ i j k l, e i j k l = e i j l k)
include e1 e2

omit e1 in
theorem pd_Pq (a c d : Fin 4) (z : Pt) : pd (Pq e a c) d z = ∑ l, e a c d l * z l := pd_quad _ (e2 a c) 0 d z

theorem jac_cub (z : Pt) (a c : Fin 4) : jac (cub e) z a c = (if a = c then 1 else 0) + sg a * Pq e a c z := by
  have hd : ∀ i : Fin 4, DifferentiableAt ℝ (fun x : Pt => x i) z := fun i => by fun_prop
  have hs : ∀ j, DifferentiableAt ℝ (fun x : Pt => x j * Pq e a j x) z := fun j => (hd j).fun_mul (Pq_d e a j z)
  show pd (fun z => cub e z a) c z = _
  unfold cub
  rw [pd_add (hd a) ((DifferentiableAt.fun_sum fun j _ => hs j).const_mul _), Einstein1915.Nov18.pd_coord,
    pd_const_mul (DifferentiableAt.fun_sum fun j _ => hs j), pd_sum hs]
  simp only [pd_mul (hd _) (Pq_d e a _ z), pd_Pq e2, Einstein1915.Nov18.pd_coord, sum_add_distrib, mul_ite, mul_one, mul_zero,
    sum_ite_eq', mem_univ, ite_true]
  have : ∑ j, z j * ∑ l, e a j c l * z l = 2 * Pq e a c z := by
    simp only [Pq, mul_sum, zero_add]
    exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => by rw [e1 a c j l]; ring
  rw [this]; ring

theorem gpull_cub (z : Pt) (i m : Fin 4) : gpull flatMetric (cub e) z i m =
    (diagonal sg i m + 1 / 2 * ∑ k, ∑ l, (e i m k l + e m i k l) * (z k * z l)) + ∑ a, sg a * (Pq e a i z * Pq e a m z) := by
  have h : gpull flatMetric (cub e) z i m = ∑ a, sg a * (jac (cub e) z a i * jac (cub e) z a m) := by
    rw [gpull_apply]
    refine sum_congr rfl fun b _ => ?_
    have : ∑ a, jac (cub e) z a i * flatMetric (cub e z) a b = jac (cub e) z b i * sg b := by
      show ∑ a, jac (cub e) z a i * diagonal sg a b = _
      simp [diagonal_apply]
    rw [this]; ring
  have t : ∀ a, sg a * (jac (cub e) z a i * jac (cub e) z a m) = (if a = i then (if a = m then sg a else 0) else 0)
      + (if a = i then Pq e a m z else 0) + (if a = m then Pq e a i z else 0) + sg a * (Pq e a i z * Pq e a m z) := fun a => by
    rw [jac_cub e1 e2, jac_cub e1 e2]
    have q := sg_sq a
    have w1 : (if a = i then (if a = m then sg a else 0) else 0) = (if a = i then 1 else 0) * (if a = m then 1 else 0) * sg a := by
      split_ifs <;> simp
    have w2 : (if a = i then Pq e a m z else 0) = (if a = i then 1 else 0) * Pq e a m z := by split_ifs <;> simp
    have w3 : (if a = m then Pq e a i z else 0) = (if a = m then 1 else 0) * Pq e a i z := by split_ifs <;> simp
    rw [w1, w2, w3]
    linear_combination ((if a = i then 1 else 0) * Pq e a m z + (if a = m then 1 else 0) * Pq e a i z
      + sg a * Pq e a i z * Pq e a m z) * q
  rw [h, sum_congr rfl fun a _ => t a]
  simp only [sum_add_distrib, sum_ite_eq', mem_univ, ite_true]
  have : 1 / 2 * ∑ k, ∑ l, (e i m k l + e m i k l) * (z k * z l) = Pq e i m z + Pq e m i z := by
    simp only [Pq, add_mul, sum_add_distrib]; ring
  rw [this, diagonal_apply]; ring

theorem cub_jet : (∀ i m c, pd (fun z => gpull flatMetric (cub e) z i m) c 0 = 0) ∧
    H2 (gpull flatMetric (cub e)) 0 = fun i j k l => e i j k l + e j i k l := by
  have P0 : ∀ a c, Pq e a c 0 = 0 := fun a c => by simp [Pq]
  have hR : ∀ i m a, DifferentiableAt ℝ (fun z => sg a * (Pq e a i z * Pq e a m z)) = fun _ => True := fun i m a => by
    funext z; exact eq_true (((Pq_d e a i z).fun_mul (Pq_d e a m z)).const_mul _)
  have hp : ∀ i m c, pd (fun z => gpull flatMetric (cub e) z i m) c = fun z => (∑ l, (e i m c l + e m i c l) * z l)
      + ∑ a, sg a * (Pq e a i z * ∑ l, e a m c l * z l + Pq e a m z * ∑ l, e a i c l * z l) := fun i m c => by
    funext z
    simp only [gpull_cub e1 e2]
    rw [pd_add (by fun_prop) (DifferentiableAt.fun_sum fun a _ => by rw [hR]; trivial),
      pd_quad _ (fun k l => by rw [e2 i m, e2 m i]), pd_sum fun a => by rw [hR]; trivial]
    congr 1
    exact sum_congr rfl fun a _ => by
      rw [pd_const_mul ((Pq_d e a i z).fun_mul (Pq_d e a m z)), pd_mul (Pq_d e a i z) (Pq_d e a m z), pd_Pq e2, pd_Pq e2]
  refine ⟨fun i m c => by rw [hp]; simp, ?_⟩
  funext i j k l
  have hl : ∀ (q : Fin 4 → ℝ) (z : Pt), DifferentiableAt ℝ (fun z : Pt => ∑ l, q l * z l) z := fun q z => by fun_prop
  have hlp : ∀ (q : Fin 4 → ℝ), pd (fun z : Pt => ∑ l, q l * z l) l 0 = q l := fun q => by
    rw [pd_sum fun i => by fun_prop]
    have : ∀ i, pd (fun x : Pt => q i * x i) l 0 = q i * if i = l then 1 else 0 := fun i => by
      rw [pd_const_mul (by fun_prop), Einstein1915.Nov18.pd_coord]
    simp [this]
  have hT : ∀ a, DifferentiableAt ℝ (fun z : Pt => sg a * (Pq e a i z * ∑ l, e a j k l * z l + Pq e a j z * ∑ l, e a i k l * z l)) 0 :=
    fun a => (((Pq_d e a i 0).fun_mul (hl _ 0)).fun_add ((Pq_d e a j 0).fun_mul (hl _ 0))).const_mul _
  show pd (pd (fun z => gpull flatMetric (cub e) z i j) k) l 0 = _
  rw [hp, pd_add (hl _ 0) (DifferentiableAt.fun_sum fun a _ => hT a), hlp, pd_sum hT]
  have : ∀ a, pd (fun z : Pt => sg a * (Pq e a i z * ∑ l, e a j k l * z l + Pq e a j z * ∑ l, e a i k l * z l)) l 0 = 0 := fun a => by
    rw [pd_const_mul (((Pq_d e a i 0).fun_mul (hl _ 0)).fun_add ((Pq_d e a j 0).fun_mul (hl _ 0))),
      pd_add ((Pq_d e a i 0).fun_mul (hl _ 0)) ((Pq_d e a j 0).fun_mul (hl _ 0)), pd_mul (Pq_d e a i 0) (hl _ 0),
      pd_mul (Pq_d e a j 0) (hl _ 0), pd_Pq e2, pd_Pq e2, P0, P0]
    simp
  simp [this]

omit e1 e2 in
theorem flat_fld : Fld 2 flatMetric Set.univ := by
  refine ⟨isOpen_univ, fun i j => contDiffOn_const, fun z _ i j => ?_, fun z _ => ?_⟩
  · show diagonal sg i j = diagonal sg j i
    by_cases h : i = j
    · rw [h]
    · simp [h, Ne.symm h]
  · show (diagonal sg).det < 0
    simp [det_diagonal, Fin.prod_univ_four, sg]

omit e1 e2 in
theorem flat_lor (z : Pt) : Lor (flatMetric z) := ⟨1, by simp, by simp; rfl⟩

omit e1 e2 in
theorem flat_jet0 : (∀ (i j c : Fin 4) (z : Pt), pd (fun z => flatMetric z i j) c z = 0) ∧ ∀ z, H2 flatMetric z = 0 := by
  have h : ∀ i j c, pd (fun z => flatMetric z i j) c = fun _ => 0 := fun i j c => by funext z; exact pd_const _ c
  exact ⟨fun i j c z => by rw [h], fun z => by funext i j k l; simp only [H2, pd2, h, pd_const]; rfl⟩

theorem inv_cub (hI : InvOn Lor a r) : lf (cw a) (fun i j k l => e i j k l + e j i k l) = 0 := by
  have hdet : Continuous fun z => (jac (cub e) z).det := by
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    exact ((cub_cd (n := 1) e i).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have P0 : ∀ a c, Pq e a c 0 = 0 := fun a c => by simp [Pq]
  have hj : jac (cub e) 0 = 1 := by ext a c; rw [jac_cub e1 e2, P0, Matrix.one_apply]; ring
  have hV : IsOpen {z | (jac (cub e) z).det ≠ 0} := isOpen_ne_fun hdet continuous_const
  have h0 : (0 : Pt) ∈ {z | (jac (cub e) z).det ≠ 0} := by show (jac (cub e) 0).det ≠ 0; rw [hj, det_one]; exact one_ne_zero
  have hφ : ∀ i, ContDiffOn ℝ 3 (fun z => cub e z i) {z | (jac (cub e) z).det ≠ 0} := fun i => (cub_cd e i).contDiffOn
  have h := hI Set.univ _ flatMetric (cub e) flat_fld (fun z _ => flat_lor z) hV (fun _ _ => Set.mem_univ _) hφ (fun y hy => hy) 0 h0
  have hf := gpull_fld flat_fld hV (fun _ _ => Set.mem_univ _) hφ (fun y hy => hy)
  have hz : gpull flatMetric (cub e) 0 = diagonal sg := by rw [gpull, hj]; simp; rfl
  have j := cub_jet e1 e2
  rw [key_at a r hf h0 j.1 hz, key_at a r flat_fld (Set.mem_univ _) (fun i j c => flat_jet0.1 i j c _) rfl, j.2, flat_jet0.2] at h
  have : lf (cw a) 0 = 0 := by simp [lf]
  linarith

end One

theorem unique_one (a r) (hI : InvOn Lor a r) : ∃ c d : ℝ, ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt), Fld 2 g U →
    (∀ z ∈ U, Lor (g z)) → ∀ x ∈ U, Glin a r g x = c * Gsc g x + d := by
  have hm : Sy (cw a) := syp_sy _
  have hG := gauge_zero hm fun e e1 e2 => inv_cub e1 e2 hI
  have hL : ∀ L, Lo L → ∀ i j k l, linm L (cw a) i j k l = cw a i j k l := fun L hL => lin_eq hm L fun H hH => inv_lin hI hL hH
  refine ⟨cw a 0 0 1 1, r (diagonal sg) 0, fun g U hg hU x hx => ?_⟩
  obtain ⟨V, φ, hV, h0, hφm, hφ, hJ, hφ0, hz, hp⟩ := exists_normal hg hx (hU x hx)
  have hf := gpull_fld hg hV hφm hφ hJ
  have h1 := hI U V g φ hg hU hV hφm hφ hJ 0 h0
  have h2 := gsc_gpull hg hV hφm hφ hJ h0
  rw [hφ0] at h1 h2
  rw [← h1, ← h2, key_at a r hf h0 hp hz, gsc_at hf h0 hp (s := 1) (by norm_num) (by rw [hz, one_smul]),
    coeff_eq hm hG hL (H2_sy hf h0)]

/-! ## (ii)–(iv) -/

theorem inv_of_gsc {a r} {c d : ℝ} (h : ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt), Fld 2 g U →
    ∀ x ∈ U, Glin a r g x = c * Gsc g x + d) : InvOn (fun _ => True) a r := by
  intro U V g φ hg _ hV hm hφ hJ y hy
  rw [h _ V (gpull_fld hg hV hm hφ hJ) y hy, h g U hg _ (hm y hy), gsc_gpull hg hV hm hφ hJ hy]

/-- Second derivatives with scalar 1. -/
def H1 : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ := fun i j k l => if i = 0 ∧ j = 0 ∧ k = 1 ∧ l = 1 then 1 else 0

theorem H1_sy : Sy H1 :=
  ⟨fun i j k l => by simp only [H1]; congr 1; exact propext ⟨fun h => ⟨h.2.1, h.1, h.2.2⟩, fun h => ⟨h.2.1, h.1, h.2.2⟩⟩,
    fun i j k l => by
      simp only [H1]; congr 1
      exact propext ⟨fun h => ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2.2, h.2.2.1⟩⟩⟩

theorem Tf_H1 : Tf H1 = 1 := by simp [Tf, H1, sg, Fin.sum_univ_four]

theorem gsc_flat : Gsc flatMetric 0 = 0 := by
  rw [gsc_at flat_fld (Set.mem_univ _) (fun i j c => flat_jet0.1 i j c _) (s := 1) (by norm_num) (by rw [one_smul]; rfl), flat_jet0.2]
  simp [Tf]

theorem gsc_test : ∃ U, (0 : Pt) ∈ U ∧ Fld 2 (gq H1) U ∧ (∀ z ∈ U, Lor (gq H1 z)) ∧ Gsc (gq H1) 0 = 1 := by
  obtain ⟨U, h0, hf, hU⟩ := gq_fld H1_sy
  refine ⟨U, h0, hf, hU, ?_⟩
  rw [gsc_at hf h0 (gq_jet H1_sy).1 (s := 1) (by norm_num) (by rw [one_smul, gq_zero]), (gq_jet H1_sy).2, Tf_H1]

/-- The field −g, of the other signature. -/
theorem gsc_neg : ∃ U, (0 : Pt) ∈ U ∧ Fld 2 (fun z => -gq H1 z) U ∧ Gsc (fun z => -gq H1 z) 0 = -1 := by
  obtain ⟨U, h0, hf, hU⟩ := gq_fld H1_sy
  have hf' : Fld 2 (fun z => -gq H1 z) U := ⟨hf.1, fun i j => (hf.2.1 i j).neg, fun z hz i j => congrArg Neg.neg (hf.2.2.1 z hz i j),
    fun z hz => by rw [det_neg]; have := hf.2.2.2 z hz; norm_num; exact this⟩
  have hp : ∀ i j c, pd (fun z => (-gq H1 z) i j) c = fun z => -pd (fun z => gq H1 z i j) c z := fun i j c => by
    funext z; exact pd_neg _ c
  refine ⟨U, h0, hf', ?_⟩
  rw [gsc_at hf' h0 (fun i j c => by
    rw [hp]; exact neg_eq_zero.2 ((gq_jet H1_sy).1 i j c)) (s := -1) (by norm_num) (by rw [neg_one_smul, gq_zero])]
  have : H2 (fun z => -gq H1 z) 0 = fun i j k l => -H1 i j k l := by
    funext i j k l
    rw [← congrFun (congrFun (congrFun (congrFun (gq_jet H1_sy).2 i) j) k) l]
    simp only [H2, pd2, hp]; exact pd_neg _ l
  rw [this, ← Tf_H1]
  simp only [Tf, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun k _ => by ring

theorem gup_gup {G : Matrix (Fin 4) (Fin 4) ℝ} (hs : ∀ i j, G i j = G j i) (hd : G.det ≠ 0) : gup (gup G) = G := by
  have hi := gup_inv' G hs
  rw [gup_inv' (gup G) fun i j => by rw [hi]; exact Einstein1916.Grundlage.inv_symm G hs i j, hi]
  exact nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.2 hd)

theorem lor_symm {G : Matrix (Fin 4) (Fin 4) ℝ} (h : Lor G) (i j : Fin 4) : G i j = G j i := by
  obtain ⟨A, -, h⟩ := h
  have : G.transpose = G := by rw [h, flat0]; simp only [transpose_mul, transpose_transpose, diagonal_transpose, Matrix.mul_assoc]
  exact congrFun (congrFun this j) i

theorem lor_gup {G : Matrix (Fin 4) (Fin 4) ℝ} (h : Lor G) : Lor (gup G) := by
  rw [gup_inv' G (lor_symm h)]
  obtain ⟨A, hA, h⟩ := h
  refine ⟨A⁻¹.transpose, by rw [det_transpose, det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hA, ?_⟩
  rw [h, flat0, Matrix.mul_inv_rev, Matrix.mul_inv_rev, inv_eta, transpose_transpose, transpose_nonsing_inv, Matrix.mul_assoc]

theorem lor_gup_iff {G : Matrix (Fin 4) (Fin 4) ℝ} (hs : ∀ i j, G i j = G j i) (hd : G.det ≠ 0) : Lor (gup G) ↔ Lor G :=
  ⟨fun h => by rw [← gup_gup hs hd]; exact lor_gup h, lor_gup⟩

/-- diag(1, 1, 1, −1) has not the signature of diag(−1, −1, −1, 1). -/
theorem not_lor_neg : ¬ Lor (-diagonal sg) := by
  rintro ⟨A, -, h⟩
  have q : ∀ v : Fin 4 → ℝ, ∑ i, sg i * (v i * v i) = -∑ k, sg k * (A.mulVec v k * A.mulVec v k) := fun v => by
    have h1 : v ⬝ᵥ (-diagonal sg).mulVec v = A.mulVec v ⬝ᵥ (diagonal sg).mulVec (A.mulVec v) := by
      rw [h, flat0, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, vecMul_transpose]
    rw [neg_mulVec, dotProduct_neg] at h1
    simp only [dotProduct, mulVec_diagonal] at h1
    rw [show ∑ i, sg i * (v i * v i) = ∑ i, v i * (sg i * v i) from sum_congr rfl fun i _ => by ring,
      show ∑ i, sg i * (A.mulVec v i * A.mulVec v i) = ∑ i, A.mulVec v i * (sg i * A.mulVec v i) from sum_congr rfl fun i _ => by ring,
      ← h1, neg_neg]
  have key : ∀ v : Fin 4 → ℝ, v 3 = 0 → A.mulVec v 3 = 0 → v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 0 := fun v h3 hA3 => by
    have := q v
    simp only [Fin.sum_univ_four, h3, hA3] at this
    simp [sg] at this
    nlinarith [sq_nonneg (A.mulVec v 0), sq_nonneg (A.mulVec v 1), sq_nonneg (A.mulVec v 2), sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  have k1 := key ![A 3 1, -A 3 0, 0, 0] (by simp) (by simp [mulVec, dotProduct, Fin.sum_univ_four]; ring)
  simp at k1
  have h0 : A 3 0 = 0 := by nlinarith [sq_nonneg (A 3 0), sq_nonneg (A 3 1)]
  have k2 := key ![1, 0, 0, 0] (by simp) (by simp [mulVec, dotProduct, Fin.sum_univ_four, h0])
  simp at k2

theorem unique_three (c d c' d' : ℝ) (h : ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt), Fld 2 g U → (∀ z ∈ U, Lor (g z)) →
    ∀ x ∈ U, c * Gsc g x + d = c' * Gsc g x + d') : c = c' ∧ d = d' := by
  have h1 := h flatMetric Set.univ flat_fld (fun z _ => flat_lor z) 0 (Set.mem_univ _)
  obtain ⟨U, h0, hf, hU, h2⟩ := gsc_test
  have h3 := h _ U hf hU 0 h0
  rw [gsc_flat] at h1; rw [h2] at h3
  constructor <;> linarith

open Classical in
theorem unique_four : ∃ a r, InvOn (fun _ => True) a r ∧ ¬ ∃ c d : ℝ, ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt), Fld 2 g U →
    ∀ x ∈ U, Glin a r g x = c * Gsc g x + d := by
  have hv : ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt), Fld 2 g U → ∀ x ∈ U,
      Glin (fun G => if Lor G then a0 G else 0) (fun G D => if Lor G then r0 G D else 0) g x = if Lor (g x) then Gsc g x else 0 := by
    intro g U hg x hx
    have hiff := lor_gup_iff (hg.2.2.1 x hx) (hg.2.2.2 x hx).ne
    by_cases h : Lor (g x)
    · rw [ite_eq_left h, ← gsc_glin1 hg hx]; simp only [Glin, ite_eq_left (hiff.2 h)]
    · rw [ite_eq_right h]; simp [Glin, ite_eq_right fun h' => h (hiff.1 h')]
  refine ⟨fun G => if Lor G then a0 G else 0, fun G D => if Lor G then r0 G D else 0, ?_, ?_⟩
  · intro U V g φ hg _ hV hm hφ hJ y hy
    have hf := gpull_fld hg hV hm hφ hJ
    rw [hv _ V hf y hy, hv g U hg _ (hm y hy), gsc_gpull hg hV hm hφ hJ hy]
    have : Lor (gpull g φ y) ↔ Lor (g (φ y)) := by
      refine ⟨fun h => ?_, lor_gpull (hJ y hy)⟩
      obtain ⟨A, hA, h⟩ := h
      have hu : IsUnit (jac φ y).det := isUnit_iff_ne_zero.2 (hJ y hy)
      have hut : IsUnit (jac φ y).transpose.det := by rwa [det_transpose]
      refine ⟨A * (jac φ y)⁻¹, by
        rw [det_mul, det_nonsing_inv, Ring.inverse_eq_inv']; exact mul_ne_zero hA (inv_ne_zero (hJ y hy)), ?_⟩
      calc g (φ y) = (jac φ y).transpose⁻¹ * gpull g φ y * (jac φ y)⁻¹ := by
            rw [gpull, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hu, mul_one,
              nonsing_inv_mul_cancel_left _ _ hut]
        _ = _ := by rw [h, transpose_mul, transpose_nonsing_inv]; simp only [Matrix.mul_assoc]
    simp only [this]
  · rintro ⟨c, d, h⟩
    have h1 := h flatMetric Set.univ flat_fld 0 (Set.mem_univ _)
    obtain ⟨U, h0, hf, hU, h2⟩ := gsc_test
    have h3 := h _ U hf 0 h0
    obtain ⟨U', h0', hf', h2'⟩ := gsc_neg
    have h4 := h _ U' hf' 0 h0'
    rw [hv _ _ flat_fld 0 (Set.mem_univ _), gsc_flat] at h1
    rw [hv _ _ hf 0 h0, h2, ite_eq_left (hU 0 h0)] at h3
    rw [hv _ _ hf' 0 h0', h2', ite_eq_right (by simp only [gq_zero]; exact not_lor_neg)] at h4
    simp only [ite_self] at h1
    linarith

theorem eqScalarUnique : EqScalarUnique :=
  ⟨fun a r hI => by
      obtain ⟨c, d, h⟩ := unique_one a r hI
      refine ⟨c, d, h, fun h0 => ?_⟩
      have := h flatMetric Set.univ flat_fld (fun z _ => flat_lor z) 0 (Set.mem_univ _)
      rw [h0, gsc_flat] at this; linarith, fun c d => ⟨_, _, inv_of_gsc fun _ _ hg _ hx => gsc_glin c d hg hx, fun _ _ hg _ hx => gsc_glin c d hg hx⟩,
    unique_three, unique_four⟩

end Einstein1916.Hamilton
