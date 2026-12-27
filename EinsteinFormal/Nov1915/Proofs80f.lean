import EinsteinFormal.Hamilton1916.Proofs51f
import EinsteinFormal.Nov1915.Statements80f
import EinsteinFormal.Nov1915.Alg80f

/-!
# Proofs: the scalar G in coordinates with √−g constant to the second order at a point, leg 80f

Proves `CoordScalar` of `EinsteinFormal.Nov1915.Statements80f`. (i): where lg √−g is stationary to the second order,
Σ_μν g^{μν} Γ^α_μν and Σ_β ∂g^{αβ}/∂x_β have the same first derivatives (`con_pd`, from the contraction used for (21) in leg 3),
and where the first derivatives of the g_μν vanish as well, G_im is Σ_α ∂Γ^α_im/∂x_α (`scal_flat`). (ii): coordinates with
g_μν = diag(−1, −1, −1, 1) and vanishing first derivatives at the point (leg 51f's `exists_normal`), then a substitution of the
third degree whose coefficients come from `cubic_exists`; `gpull_cub_jet` gives the second derivatives of the new g_μν.
`coordScalar_only`: what (i) excludes. `coordScalar_test`: one field with the signature of (ii) and G = 1 at a point, with
coordinates as in (ii) for one array of trace 1 that is not symmetric, and, in all coordinates of the kind in (i), neither
Σ_β ∂g^{αβ}/∂x_β nor Σ_μν g^{μν} Γ^α_μν has all first derivatives 0 at the point.
-/

set_option autoImplicit false

namespace Einstein1915.Nov25

open Einstein1915.Nov4 Einstein1915.Nov11 Filter Topology Matrix Finset
open scoped ContDiff
open Einstein1916.Hamilton (Fld Lor sg sg_sq H2 H2_sy Tf Gsc gsc_at gsc_eq gsc_gpull exists_normal gpull_fld inv_eta
  cub Pq cub_cd jac_cub cub_jet)

/-- The first derivatives of the determinant vanish with those of the entries. -/
theorem pd_det_zero {M : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt} (hM : ∀ i j, DifferentiableAt ℝ (fun w => M w i j) y)
    (h0 : ∀ i j c, pd (fun w => M w i j) c y = 0) (c : Fin 4) : pd (fun w => (M w).det) c y = 0 := by
  have h := hasFDerivAt_det hM
  have z : ∀ i j, fderiv ℝ (fun w => M w i j) y = 0 := fun i j => fderiv_zero_of_pd fun a => h0 i j a
  simp only [pd, h.fderiv, z]
  simp

/-- The first two derivatives of det g vanish at x with those of lg √−g. -/
theorem det_jet_of_lgs {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {x : Pt} (hg : ∀ a b, ContDiffAt ℝ 2 (fun y => g y a b) x)
    (hd : (g x).det < 0) (h1 : ∀ a, pd (lgs g) a x = 0) (h2 : ∀ a b, pd2 (lgs g) a b x = 0) :
    (∀ a, pd (fun y => (g y).det) a x = 0) ∧ ∀ a b, pd2 (fun y => (g y).det) a b x = 0 := by
  have hdet : ContDiffAt ℝ 2 (fun y => (g y).det) x := contDiffAt_det hg
  have e : (fun y => (g y).det) =ᶠ[𝓝 x] fun z => -Real.exp (2 * lgs g z) := by
    filter_upwards [hdet.continuousAt.eventually_lt continuousAt_const hd] with z hz
    have hpos : 0 < -(g z).det := neg_pos.2 hz
    rw [lgs, Real.log_sqrt hpos.le, show 2 * (Real.log (-(g z).det) / 2) = Real.log (-(g z).det) by ring, Real.exp_log hpos]
    ring
  have j := neg_exp_jet (lgs_C2 hg hd) h1 h2
  refine ⟨fun a => by rw [pd_eq_of_eventuallyEq e a]; exact j.1 a, fun a b => ?_⟩
  have e' : pd (fun y => (g y).det) a =ᶠ[𝓝 x] pd (fun z => -Real.exp (2 * lgs g z)) a := by
    filter_upwards [e.eventually_nhds] with z hz using pd_eq_of_eventuallyEq hz a
  rw [pd2, pd_eq_of_eventuallyEq e' b]; exact j.2 a b

section Field

variable {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hU : IsOpen U) (hC2 : ∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U)
  (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) (hd : ∀ y ∈ U, (g y).det < 0) {y : Pt} (hy : y ∈ U)
include hU hC2 hs hd hy

/-- Σ_μν g^{μν} Γ^α_μν = Σ_β ∂g^{αβ}/∂x_β + Σ_β g^{αβ} ∂lg√−g/∂x_β. -/
theorem con_eq (α : Fin 4) : ∑ μ, ∑ ν, (g y)⁻¹ μ ν * Γ g μ ν α y
    = ∑ β, gd g β y α β + ∑ β, (g y)⁻¹ α β * pd (lgs g) β y := by
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => (hd z hz).ne
  have hG : ∀ i j, DifferentiableAt ℝ (fun z => g z i j) y := fun i j => (C2at hU hC2 hy i j).differentiableAt two_ne_zero
  have h6 := fun β => (eq6 U g hU (C1_of_C2 hU hC2) hs hd y hy β).2.2
  have e : lgs g = fun z => Real.log (Real.sqrt (-(g z).det)) := rfl
  simp only [e, Γ, chr, br, gd, pd_inv (M := g) hU hy hG hdet, ← h6]
  exact alg_contract (fun a b => (g y)⁻¹ a b) (fun a b c => pd (fun z => g z a b) c y)
    (inv_symm (hs y hy)) (fun a b c => pd_symm hU hs hy a b c) α

/-- Where lg √−g is stationary to the second order, the first derivatives of Σ_μν g^{μν} Γ^α_μν are those of Σ_β ∂g^{αβ}/∂x_β. -/
theorem con_pd (h1 : ∀ a, pd (lgs g) a y = 0) (h2 : ∀ a b, pd2 (lgs g) a b y = 0) (α c : Fin 4) :
    pd (fun z => ∑ μ, ∑ ν, (g z)⁻¹ μ ν * Γ g μ ν α z) c y = ∑ β, pd2 (fun z => (g z)⁻¹ α β) β c y := by
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => (hd z hz).ne
  have hl : ∀ β, DifferentiableAt ℝ (pd (lgs g) β) y := fun β =>
    differentiableAt_pd (lgs_C2 (fun a b => C2at hU hC2 hy a b) (hd y hy)) β
  rw [pd_eq_of_eventuallyEq (by filter_upwards [hU.mem_nhds hy] with z hz using con_eq hU hC2 hs hd hz α) c,
    pd_add (DifferentiableAt.fun_sum fun β _ => gd_d hU hC2 hdet hy β α β)
      (DifferentiableAt.fun_sum fun β _ => (inv_d hU hC2 hdet hy α β).fun_mul (hl β)),
    pd_sum (fun β => gd_d hU hC2 hdet hy β α β), pd_sum (fun β => (inv_d hU hC2 hdet hy α β).fun_mul (hl β))]
  have z : ∀ β, pd (fun z => (g z)⁻¹ α β * pd (lgs g) β z) c y = 0 := fun β => by
    rw [pd_mul (inv_d hU hC2 hdet hy α β) (hl β)]
    have := h2 β c
    rw [pd2] at this
    rw [this, h1]; ring
  simp only [z, sum_const_zero, add_zero]
  rfl

/-- (i) at the point itself: where the first derivatives of the g_μν and the second derivatives of det g vanish. -/
theorem scal_flat (h0 : ∀ a b c, pd (fun w => g w a b) c y = 0) (h2 : ∀ a b, pd2 (fun w => (g w).det) a b y = 0) :
    scal g (ricci g) y = ∑ α, ∑ β, pd2 (fun z => (g z)⁻¹ α β) β α y ∧
    scal g (ricci g) y = ∑ α, pd (fun z => ∑ μ, ∑ ν, (g z)⁻¹ μ ν * Γ g μ ν α z) α y := by
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => (hd z hz).ne
  have hC := fun a b => C2at hU hC2 hy a b
  have hG : ∀ a b, DifferentiableAt ℝ (fun z => g z a b) y := fun a b => (hC a b).differentiableAt two_ne_zero
  have l := lgs_jet_of_det hC (hd y hy) (pd_det_zero hG h0) h2
  have fj := flat_jet hG (hdet y hy) h0
  have A : scal g (ricci g) y = ∑ α, pd (fun z => ∑ μ, ∑ ν, (g z)⁻¹ μ ν * Γ g μ ν α z) α y := by
    have e : ∀ α, pd (fun z => ∑ μ, ∑ ν, (g z)⁻¹ μ ν * Γ g μ ν α z) α y = ∑ μ, ∑ ν, (g y)⁻¹ μ ν * pd (Γ g μ ν α) α y :=
      fun α => by
        rw [pd_sum2 fun μ ν => (inv_d hU hC2 hdet hy μ ν).fun_mul (Γ_d hU hC2 hdet hy μ ν α)]
        refine sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => ?_
        rw [pd_mul (inv_d hU hC2 hdet hy μ ν) (Γ_d hU hC2 hdet hy μ ν α), fj.1]; ring
    have r : ∀ ρ σ, ricci g ρ σ y = ∑ α, pd (Γ g ρ σ α) α y := fun ρ σ => by
      rw [(jet_core hU hC2 hs hd hy l.1 l.2 ρ σ).2, fj.2.2]
    have sw : ∀ F : Fin 4 → Fin 4 → Fin 4 → ℝ, ∑ ρ, ∑ σ, ∑ α, F ρ σ α = ∑ α, ∑ ρ, ∑ σ, F ρ σ α := fun F => by
      simp only [Fin.sum_univ_four]; ring
    simp only [scal, e, r, mul_sum]
    exact sw fun ρ σ α => (g y)⁻¹ ρ σ * pd (Γ g ρ σ α) α y
  refine ⟨?_, A⟩
  rw [A]
  exact sum_congr rfl fun α _ => con_pd hU hC2 hs hd hy l.1 l.2 α α

/-- At a point with g_μν = diag(−1, −1, −1, 1) and vanishing first derivatives: the second derivatives of the g^{μν} and of
lg √−g. -/
theorem flat_inv_lgs (hη : g y = diagonal sg) (h0 : ∀ a b c, pd (fun w => g w a b) c y = 0) :
    (∀ α β c d, pd2 (fun z => (g z)⁻¹ α β) c d y = -(sg α * sg β * H2 g y α β c d)) ∧
    (∀ a, pd (lgs g) a y = 0) ∧ ∀ i m, pd2 (lgs g) i m y = 1 / 2 * ∑ l, sg l * H2 g y l l i m := by
  have hdet : ∀ z ∈ U, (g z).det ≠ 0 := fun z hz => (hd z hz).ne
  have hC := fun a b => C2at hU hC2 hy a b
  have hi : (g y)⁻¹ = diagonal sg := by rw [hη, inv_eta]
  have hbr : ∀ i j k, br g i j k y = 0 := fun i j k => by simp [br, h0]
  have hc : ∀ z ∈ U, ∀ i, ∑ l, chr g i l l z = pd (lgs g) i z := fun z hz i => contr_eq hU (C1_of_C2 hU hC2) hs hd hz i
  refine ⟨fun α β c d => ?_, fun a => ?_, fun i m => ?_⟩
  · have h := (Einstein1916.Hamilton.jets_flat ⟨hU, hC2, hs, hd⟩ hy h0).2 c d β α
    have e : (fun z => Einstein1916.Grundlage.gup (g z) β α) = fun z => (g z)⁻¹ α β :=
      funext fun z => Einstein1916.Grundlage.gup_apply _ _ _
    simp only [Einstein1916.Hamilton.jetUU, e, hi, diagonal_apply] at h
    rw [h]
    simp only [ite_mul, zero_mul, mul_ite, mul_zero, sum_ite_eq, sum_ite_eq', mem_univ, ite_true]
    ring
  · rw [← hc y hy a]; simp [chr, hbr]
  · have hch : ∀ l, DifferentiableAt ℝ (fun z => chr g i l l z) y := fun l =>
      DifferentiableAt.fun_sum fun α _ => (inv_d hU hC2 hdet hy l α).fun_mul (differentiableAt_br hC i l α)
    have e : pd (lgs g) i =ᶠ[𝓝 y] fun z => ∑ l, chr g i l l z := by
      filter_upwards [hU.mem_nhds hy] with z hz using (hc z hz i).symm
    rw [pd2, pd_eq_of_eventuallyEq e m, pd_sum hch, mul_sum]
    refine sum_congr rfl fun l _ => ?_
    show pd (fun z => ∑ α, (g z)⁻¹ l α * br g i l α z) m y = _
    rw [pd_sum fun α => (inv_d hU hC2 hdet hy l α).fun_mul (differentiableAt_br hC i l α)]
    simp only [pd_mul (inv_d hU hC2 hdet hy l _) (differentiableAt_br hC i l _), hbr, zero_mul, add_zero, hi, diagonal_apply,
      ite_mul, sum_ite_eq, mem_univ, ite_true, pd_br hC, H2]
    ring

/-- (ii) for a field that already has g_μν = diag(−1, −1, −1, 1) and vanishing first derivatives at the point, when its second
derivatives H satisfy Σ_a ε_a H_{aa,cd} = 0 and Σ_j ε_j H_{aj,jd} = −ε_a W_ad. -/
theorem flat_coords (hη : g y = diagonal sg) (h0 : ∀ a b c, pd (fun w => g w a b) c y = 0) (W : Fin 4 → Fin 4 → ℝ)
    (v : ∀ c d, ∑ a, sg a * H2 g y a a c d = 0) (w : ∀ a d, ∑ j, sg j * H2 g y a j j d = -(sg a * W a d)) :
    (∀ a, pd (fun z => (g z).det) a y = 0) ∧ (∀ a b, pd2 (fun z => (g z).det) a b y = 0) ∧ (∀ μ ν σ, Γ g μ ν σ y = 0) ∧
    (∀ α c, ∑ β, pd2 (fun z => (g z)⁻¹ α β) β c y = W α c) ∧
    ∀ α c, pd (fun z => ∑ μ, ∑ ν, (g z)⁻¹ μ ν * Γ g μ ν α z) c y = W α c := by
  have hC := fun a b => C2at hU hC2 hy a b
  have hG : ∀ a b, DifferentiableAt ℝ (fun z => g z a b) y := fun a b => (hC a b).differentiableAt two_ne_zero
  obtain ⟨f1, f2, f3⟩ := flat_inv_lgs hU hC2 hs hd hy hη h0
  have l2 : ∀ i m, pd2 (lgs g) i m y = 0 := fun i m => by rw [f3, v]; ring
  have dj := det_jet_of_lgs hC (hd y hy) f2 l2
  have B : ∀ α c, ∑ β, pd2 (fun z => (g z)⁻¹ α β) β c y = W α c := fun α c => by
    have : ∑ β, pd2 (fun z => (g z)⁻¹ α β) β c y = -(sg α * ∑ β, sg β * H2 g y α β β c) := by
      rw [mul_sum, ← sum_neg_distrib]; exact sum_congr rfl fun β _ => by rw [f1]; ring
    rw [this, w]
    linear_combination W α c * sg_sq α
  exact ⟨dj.1, dj.2, (flat_jet hG (hd y hy).ne h0).1, B, fun α c => by rw [con_pd hU hC2 hs hd hy f2 l2, B]⟩

end Field

/-! ## Rules at a point -/

theorem pd2_add2 {f h : Pt → ℝ} {y : Pt} (hf : ContDiffAt ℝ 2 f y) (hh : ContDiffAt ℝ 2 h y) (c d : Fin 4) :
    pd2 (fun z => f z + h z) c d y = pd2 f c d y + pd2 h c d y := by
  have hev : pd (fun z => f z + h z) c =ᶠ[𝓝 y] fun z => pd f c z + pd h c z := by
    filter_upwards [hf.eventually (by simp), hh.eventually (by simp)] with z hfz hhz
    exact pd_add (hfz.differentiableAt (by norm_num)) (hhz.differentiableAt (by norm_num)) c
  rw [pd2, pd_eq_of_eventuallyEq hev d, pd_add (differentiableAt_pd hf c) (differentiableAt_pd hh c)]
  rfl

theorem pd2_sum4 {F : Fin 4 → Pt → ℝ} {y : Pt} (hF : ∀ i, ContDiffAt ℝ 2 (F i) y) (c d : Fin 4) :
    pd2 (fun z => ∑ i, F i z) c d y = ∑ i, pd2 (F i) c d y := by
  have hev : pd (fun z => ∑ i, F i z) c =ᶠ[𝓝 y] fun z => ∑ i, pd (F i) c z := by
    filter_upwards [eventually_all.2 fun i => (hF i).eventually (by simp)] with z hz
    exact pd_sum (fun i => (hz i).differentiableAt (by norm_num)) c
  rw [pd2, pd_eq_of_eventuallyEq hev d, pd_sum fun i => differentiableAt_pd (hF i) c]
  rfl

/-- The product rule to the second order where the second factor and its first derivatives vanish. -/
theorem pd2_mul_flat {f u : Pt → ℝ} {y : Pt} (hf : ContDiffAt ℝ 2 f y) (hu : ContDiffAt ℝ 2 u y) (u0 : u y = 0)
    (u1 : ∀ c, pd u c y = 0) :
    (∀ c, pd (fun z => f z * u z) c y = 0) ∧ ∀ c d, pd2 (fun z => f z * u z) c d y = f y * pd2 u c d y := by
  have hfd := hf.differentiableAt (by norm_num)
  have hud := hu.differentiableAt (by norm_num)
  have hev : ∀ c, pd (fun z => f z * u z) c =ᶠ[𝓝 y] fun z => f z * pd u c z + u z * pd f c z := fun c => by
    filter_upwards [hf.eventually (by simp), hu.eventually (by simp)] with z hfz huz
    exact pd_mul (hfz.differentiableAt (by norm_num)) (huz.differentiableAt (by norm_num)) c
  refine ⟨fun c => by rw [pd_mul hfd hud, u0, u1]; ring, fun c d => ?_⟩
  rw [pd2, pd_eq_of_eventuallyEq (hev c) d,
    pd_add (hfd.fun_mul (differentiableAt_pd hu c)) (hud.fun_mul (differentiableAt_pd hf c)),
    pd_mul hfd (differentiableAt_pd hu c), pd_mul hud (differentiableAt_pd hf c), u0, u1, u1]
  simp only [pd2]; ring

theorem fderiv_id_of_jac {φ : Pt → Pt} {y : Pt} (h : DifferentiableAt ℝ φ y) (hj : jac φ y = 1) :
    fderiv ℝ φ y = ContinuousLinearMap.id ℝ Pt := by
  ext v i
  have hv : v = ∑ j : Fin 4, v j • (Pi.single j 1 : Pt) := by ext k; simp [Finset.sum_apply, Pi.single_apply]
  have e : ∀ j, fderiv ℝ φ y (Pi.single j 1) i = if i = j then 1 else 0 := fun j => by
    rw [← jac_apply_eq h, hj, Matrix.one_apply]
  conv_lhs => rw [hv]
  simp [map_sum, e]

/-- The chain rule to the second order where the first derivatives of the outer function vanish and the inner map has the
unit matrix of first derivatives. -/
theorem jet_comp_id {h : Pt → ℝ} {φ : Pt → Pt} {y : Pt} (hh : ContDiffAt ℝ 2 h (φ y)) (hφ : ContDiffAt ℝ 2 φ y)
    (h1 : ∀ a, pd h a (φ y) = 0) (hJ : jac φ y = 1) :
    (∀ a, pd (fun z => h (φ z)) a y = 0) ∧ ∀ a b, pd2 (fun z => h (φ z)) a b y = pd2 h a b (φ y) := by
  have hD : ContDiffAt ℝ 1 (fderiv ℝ h) (φ y) := hh.fderiv_right (by norm_num)
  have hD0 : fderiv ℝ h (φ y) = 0 := fderiv_zero_of_pd h1
  have hφd := hφ.differentiableAt (by norm_num)
  have hI := fderiv_id_of_jac hφd hJ
  have hev : ∀ᶠ z in 𝓝 y, fderiv ℝ (fun w => h (φ w)) z = (fderiv ℝ h (φ z)).comp (fderiv ℝ φ z) := by
    filter_upwards [hφ.eventually (by simp), hφ.continuousAt.eventually (hh.eventually (by simp))] with z hz1 hz2
    exact fderiv_comp z (hz2.differentiableAt (by norm_num)) (hz1.differentiableAt (by norm_num))
  refine ⟨fun a => by rw [pd, hev.self_of_nhds, hD0]; simp, fun a b => ?_⟩
  have hDφ : DifferentiableAt ℝ (fderiv ℝ φ) y := (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hDh : HasFDerivAt (fun z => fderiv ℝ h (φ z)) ((fderiv ℝ (fderiv ℝ h) (φ y)).comp (fderiv ℝ φ y)) y :=
    (hD.differentiableAt (by norm_num)).hasFDerivAt.comp y hφd.hasFDerivAt
  have hc := (hDh.clm_comp hDφ.hasFDerivAt).clm_apply (hasFDerivAt_const (Pi.single a (1 : ℝ) : Pt) y)
  have e : pd (fun z => h (φ z)) a =ᶠ[𝓝 y] fun z => (fderiv ℝ h (φ z)).comp (fderiv ℝ φ z) (Pi.single a 1) := by
    filter_upwards [hev] with z hz using by rw [pd, hz]
  have e2 : HasFDerivAt (pd h a) _ (φ y) :=
    (hD.differentiableAt (by norm_num)).hasFDerivAt.clm_apply (hasFDerivAt_const (Pi.single a (1 : ℝ) : Pt) (φ y))
  have r : pd2 h a b (φ y) = fderiv ℝ (fderiv ℝ h) (φ y) (Pi.single b 1) (Pi.single a 1) := by
    rw [pd2, pd, e2.fderiv]; simp
  rw [r, pd2, pd_eq_of_eventuallyEq e b, pd, hc.fderiv, hD0, hI]
  simp

theorem pd2_congr {f h : Pt → ℝ} {y : Pt} (e : f =ᶠ[𝓝 y] h) (a b : Fin 4) : pd2 f a b y = pd2 h a b y := by
  have e' : pd f a =ᶠ[𝓝 y] pd h a := by filter_upwards [e.eventually_nhds] with z hz using pd_eq_of_eventuallyEq hz a
  rw [pd2, pd2, pd_eq_of_eventuallyEq e' b]

/-! ## The substitution of the third degree -/

theorem split_gpull (J G E : Matrix (Fin 4) (Fin 4) ℝ) (i m : Fin 4) :
    ∑ b, (∑ a, J a i * G a b) * J b m = ∑ b, (∑ a, J a i * E a b) * J b m + ∑ a, ∑ b, J a i * J b m * (G a b - E a b) := by
  simp only [Fin.sum_univ_four]; ring

section Cubic

variable {e : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ} (e1 : ∀ i j k l, e i j k l = e i k j l) (e2 : ∀ i j k l, e i j k l = e i j l k)
include e1 e2

theorem jac_cub_zero : jac (cub e) 0 = 1 := by
  ext a c; rw [jac_cub e1 e2, Matrix.one_apply]; simp [Pq]

/-- The g_μν after x = x' + (1/6) ε C x'x'x', for g_μν = diag(−1, −1, −1, 1) with vanishing first derivatives at 0: the values
and first derivatives stay, the second derivatives become H_{ij,kl} + C_{i,jkl} + C_{j,ikl}. -/
theorem gpull_cub_jet {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hg : Fld 2 g U) (h0U : (0 : Pt) ∈ U)
    (hη : g 0 = diagonal sg) (h0 : ∀ i j c, pd (fun z => g z i j) c 0 = 0) :
    gpull g (cub e) 0 = diagonal sg ∧ (∀ i m c, pd (fun z => gpull g (cub e) z i m) c 0 = 0) ∧
    ∀ i j k l, H2 (gpull g (cub e)) 0 i j k l = H2 g 0 i j k l + e i j k l + e j i k l := by
  have hj := jac_cub_zero e1 e2
  have c0 : cub e 0 = 0 := by funext a; simp [cub]
  have hcub : ContDiff ℝ 2 (cub e) := contDiff_pi.2 fun a => cub_cd e a
  have fj := cub_jet e1 e2
  -- the difference g − η along the map
  have hκ : ∀ a b, ContDiffAt ℝ 2 (fun w => g w a b - diagonal sg a b) (cub e 0) := fun a b => by
    rw [c0]; exact ((hg.2.1 a b).contDiffAt (hg.1.mem_nhds h0U)).sub contDiffAt_const
  have κ1 : ∀ a b c, pd (fun w => g w a b - diagonal sg a b) c (cub e 0) = 0 := fun a b c => by
    rw [c0, pd_sub (((hg.2.1 a b).contDiffAt (hg.1.mem_nhds h0U)).differentiableAt two_ne_zero)
      (differentiableAt_const _), h0, pd_const, sub_zero]
  have κ2 : ∀ a b c d, pd2 (fun w => g w a b - diagonal sg a b) c d (cub e 0) = H2 g 0 a b c d := fun a b c d => by
    rw [c0]
    have e' : pd (fun w => g w a b - diagonal sg a b) c =ᶠ[𝓝 0] pd (fun w => g w a b) c := by
      filter_upwards [((hg.2.1 a b).contDiffAt (hg.1.mem_nhds h0U)).eventually (by simp)] with w hw
      rw [pd_sub (hw.differentiableAt (by norm_num)) (differentiableAt_const _), pd_const, sub_zero]
    rw [pd2, pd_eq_of_eventuallyEq e' d]; rfl
  have uj := fun a b => jet_comp_id (hκ a b) hcub.contDiffAt (κ1 a b) hj
  have hu : ∀ a b, ContDiffAt ℝ 2 (fun z => g (cub e z) a b - diagonal sg a b) 0 := fun a b =>
    (hκ a b).comp (0 : Pt) hcub.contDiffAt
  have u0 : ∀ a b, g (cub e 0) a b - diagonal sg a b = 0 := fun a b => by rw [c0, hη, sub_self]
  -- the coefficient J_ai J_bm
  have hJ : ∀ a i, ContDiff ℝ 2 fun z => jac (cub e) z a i := fun a i => by
    have : (fun z => jac (cub e) z a i) = fun z => (if a = i then 1 else 0) + sg a * Pq e a i z :=
      funext fun z => jac_cub e1 e2 z a i
    rw [this]; exact contDiff_const.add (contDiff_const.mul (Einstein1916.Hamilton.Pq_cd e a i))
  have hf : ∀ a b i m, ContDiffAt ℝ 2 (fun z => jac (cub e) z a i * jac (cub e) z b m) 0 := fun a b i m =>
    ((hJ a i).mul (hJ b m)).contDiffAt
  have pj := fun a b i m => pd2_mul_flat (hf a b i m) (hu a b) (u0 a b) (uj a b).1
  have hterm : ∀ a b i m, ContDiffAt ℝ 2
      (fun z => jac (cub e) z a i * jac (cub e) z b m * (g (cub e z) a b - diagonal sg a b)) 0 := fun a b i m =>
    (hf a b i m).mul (hu a b)
  have hsum : ∀ i m, ContDiffAt ℝ 2
      (fun z => ∑ a, ∑ b, jac (cub e) z a i * jac (cub e) z b m * (g (cub e z) a b - diagonal sg a b)) 0 := fun i m =>
    ContDiffAt.sum fun a _ => ContDiffAt.sum fun b _ => hterm a b i m
  have hflat : ∀ i m, ContDiffAt ℝ 2 (fun z => gpull Einstein1916.Grundlage.flatMetric (cub e) z i m) 0 := fun i m =>
    (((gpull_fld Einstein1916.Hamilton.flat_fld (isOpen_ne_fun (Continuous.matrix_det (continuous_matrix fun i j =>
        ((cub_cd (n := 1) e i).continuous_fderiv one_ne_zero).clm_apply continuous_const)) continuous_const)
      (fun _ _ => Set.mem_univ _)
      (fun a => (cub_cd e a).contDiffOn) (fun y hy => hy) (V := {z | (jac (cub e) z).det ≠ 0})).2.1 i m).contDiffAt
      ((isOpen_ne_fun (Continuous.matrix_det (continuous_matrix fun i j =>
        ((cub_cd (n := 1) e i).continuous_fderiv one_ne_zero).clm_apply continuous_const)) continuous_const).mem_nhds
        (by show (jac (cub e) 0).det ≠ 0; rw [hj, det_one]; exact one_ne_zero)))
  have dec : ∀ i m, (fun z => gpull g (cub e) z i m) = fun z => gpull Einstein1916.Grundlage.flatMetric (cub e) z i m
      + ∑ a, ∑ b, jac (cub e) z a i * jac (cub e) z b m * (g (cub e z) a b - diagonal sg a b) := fun i m => by
    funext z
    rw [gpull_apply, gpull_apply]
    exact split_gpull (jac (cub e) z) (g (cub e z)) (diagonal sg) i m
  refine ⟨?_, fun i m c => ?_, fun i j k l => ?_⟩
  · rw [gpull, hj, c0, hη]; simp
  · rw [dec, pd_add ((hflat i m).differentiableAt two_ne_zero) ((hsum i m).differentiableAt two_ne_zero), fj.1,
      pd_sum fun a => (ContDiffAt.sum fun b _ => hterm a b i m).differentiableAt two_ne_zero]
    simp only [pd_sum fun b => (hterm _ b i m).differentiableAt two_ne_zero, (pj _ _ i m).1, sum_const_zero, add_zero]
  · show pd2 (fun z => gpull g (cub e) z i j) k l 0 = _
    rw [dec, pd2_add2 (hflat i j) (hsum i j), pd2_sum4 fun a => ContDiffAt.sum fun b _ => hterm a b i j]
    simp only [pd2_sum4 fun b => hterm _ b i j, (pj _ _ i j).2, (uj _ _).2, κ2, hj, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ite_true]
    have := congrFun (congrFun (congrFun (congrFun fj.2 i) j) k) l
    simp only [H2] at this
    rw [this]; ring

end Cubic

/-- A map of class C¹ with det ∂x/∂x' ≠ 0 at a point is one-to-one near it. -/
theorem injOn_near {φ : Pt → Pt} {y : Pt} (hφ : ContDiffAt ℝ 1 φ y) (hJ : (jac φ y).det ≠ 0) :
    ∃ W : Set Pt, IsOpen W ∧ y ∈ W ∧ Set.InjOn φ W := by
  have hd := hφ.differentiableAt one_ne_zero
  have h1 : HasStrictFDerivAt φ (fderiv ℝ φ y) y := ContDiffAt.hasStrictFDerivAt hφ hd.hasFDerivAt one_ne_zero
  have hdet : (fderiv ℝ φ y).det ≠ 0 := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', ← jac_eq_toMatrix hd]; exact hJ
  have h2 : HasStrictFDerivAt φ (((fderiv ℝ φ y).toContinuousLinearEquivOfDetNeZero hdet : Pt ≃L[ℝ] Pt) : Pt →L[ℝ] Pt) y := by
    rwa [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
  exact ⟨(h2.toOpenPartialHomeomorph φ).source, (h2.toOpenPartialHomeomorph φ).open_source,
    h2.mem_toOpenPartialHomeomorph_source, (h2.toOpenPartialHomeomorph φ).injOn⟩

/-- (ii), for every array W of trace G. -/
theorem coords_of_scal {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hg : Fld 2 g U) {x : Pt} (hx : x ∈ U)
    (hL : Lor (g x)) (W : Fin 4 → Fin 4 → ℝ) (hW : ∑ α, W α α = scal g (ricci g) x) :
    ∃ (V : Set Pt) (φ : Pt → Pt) (y₀ : Pt), IsOpen V ∧ y₀ ∈ V ∧ φ y₀ = x ∧ Set.MapsTo φ V U ∧ Set.InjOn φ V ∧
      (∀ a, ContDiffOn ℝ 3 (fun z => φ z a) V) ∧ (∀ y ∈ V, (jac φ y).det ≠ 0) ∧
      gpull g φ y₀ = diagonal sg ∧
      (∀ μ ν c, pd (fun y => gpull g φ y μ ν) c y₀ = 0) ∧
      (∀ a, pd (fun y => (gpull g φ y).det) a y₀ = 0) ∧
      (∀ a b, pd2 (fun y => (gpull g φ y).det) a b y₀ = 0) ∧
      (∀ μ ν σ, Γ (gpull g φ) μ ν σ y₀ = 0) ∧
      (∀ α c, ∑ β, pd2 (fun y => (gpull g φ y)⁻¹ α β) β c y₀ = W α c) ∧
      (∀ α c, pd (fun y => ∑ μ, ∑ ν, (gpull g φ y)⁻¹ μ ν * Γ (gpull g φ) μ ν α y) c y₀ = W α c) := by
  obtain ⟨V₀, ψ, hV₀, h0V₀, hm, hψ, hJψ, hψ0, hη, hp⟩ := exists_normal hg hx hL
  have hg₁ : Fld 2 (gpull g ψ) V₀ := gpull_fld hg hV₀ hm hψ hJψ
  -- the scalar in the second derivatives
  have hT : ∑ i, ∑ k, sg i * sg k * (H2 (gpull g ψ) 0 i i k k - H2 (gpull g ψ) 0 i k i k) = scal g (ricci g) x := by
    show Tf (H2 (gpull g ψ) 0) = _
    rw [← gsc_at hg₁ h0V₀ hp (s := 1) (by norm_num) (by rw [one_smul]; exact hη), gsc_gpull hg hV₀ hm hψ hJψ h0V₀,
      gsc_eq hg (hm 0 h0V₀), hψ0]
  obtain ⟨C, ⟨C1, C2⟩, cv, cw⟩ := cubic_exists sg (fun i => by fin_cases i <;> simp [sg]) (H2 (gpull g ψ) 0)
    (H2_sy hg₁ h0V₀).2 W (hW.trans hT.symm)
  have hj := jac_cub_zero C1 C2
  have c0 : cub C 0 = 0 := by funext a; simp [cub]
  have hcubc : Continuous (cub C) := continuous_pi fun a => (cub_cd (n := 1) C a).continuous
  have hdetc : Continuous fun z => (jac (cub C) z).det :=
    Continuous.matrix_det (continuous_matrix fun i j =>
      ((cub_cd (n := 1) C i).continuous_fderiv one_ne_zero).clm_apply continuous_const)
  set V : Set Pt := {z | cub C z ∈ V₀ ∧ (jac (cub C) z).det ≠ 0} with hVdef
  have hV : IsOpen V := (hV₀.preimage hcubc).inter (isOpen_ne_fun hdetc continuous_const)
  have h0V : (0 : Pt) ∈ V := ⟨by rw [c0]; exact h0V₀, by rw [hj, det_one]; exact one_ne_zero⟩
  have hψd : ∀ z ∈ V₀, DifferentiableAt ℝ ψ z := fun z hz =>
    differentiableAt_pi.2 fun a => ((hψ a).contDiffAt (hV₀.mem_nhds hz)).differentiableAt (by norm_num)
  have hcd : ∀ z, DifferentiableAt ℝ (cub C) z := fun z =>
    differentiableAt_pi.2 fun a => (cub_cd (n := 1) C a).differentiable one_ne_zero z
  have hcomp := fun z (hz : z ∈ V) => gpull_comp (g := g) (hψd _ hz.1) (hcd z)
  have hφ : ∀ a, ContDiffOn ℝ 3 (fun z => ψ (cub C z) a) V := fun a =>
    (hψ a).comp (contDiff_pi.2 fun b => cub_cd C b).contDiffOn fun z hz => hz.1
  have hJ : ∀ z ∈ V, (jac (fun z => ψ (cub C z)) z).det ≠ 0 := fun z hz => by
    rw [(hcomp z hz).1, det_mul]; exact mul_ne_zero (hJψ _ hz.1) hz.2
  have hmap : ∀ z ∈ V, ψ (cub C z) ∈ U := fun z hz => hm _ hz.1
  have hg₂ : Fld 2 (gpull g fun z => ψ (cub C z)) V := gpull_fld hg hV hmap hφ hJ
  -- the new g_μν near 0 are those of the substitution of the third degree
  have ev : ∀ i m, (fun z => gpull g (fun z => ψ (cub C z)) z i m) =ᶠ[𝓝 0] fun z => gpull (gpull g ψ) (cub C) z i m :=
    fun i m => by filter_upwards [hV.mem_nhds h0V] with z hz using by rw [(hcomp z hz).2]
  obtain ⟨b0, b1, b2⟩ := gpull_cub_jet C1 C2 hg₁ h0V₀ hη hp
  have n0 : gpull g (fun z => ψ (cub C z)) 0 = diagonal sg := by rw [← (hcomp 0 h0V).2]; exact b0
  have n1 : ∀ i m c, pd (fun z => gpull g (fun z => ψ (cub C z)) z i m) c 0 = 0 := fun i m c => by
    rw [pd_eq_of_eventuallyEq (ev i m) c]; exact b1 i m c
  have n2 : ∀ i j k l, H2 (gpull g fun z => ψ (cub C z)) 0 i j k l
      = H2 (gpull g ψ) 0 i j k l + C i j k l + C j i k l := fun i j k l => by
    rw [← b2]; exact pd2_congr (ev i j) k l
  obtain ⟨f1, f2, f3, f4, f5⟩ := flat_coords hg₂.1 hg₂.2.1 hg₂.2.2.1 hg₂.2.2.2 h0V n0 n1 W
    (fun c d => by simp only [n2]; exact cv c d) (fun a d => by simp only [n2]; exact cw a d)
  obtain ⟨W, hW, h0W, hinj⟩ := injOn_near (φ := fun z => ψ (cub C z))
    ((contDiffAt_pi.2 fun a => ((hφ a).contDiffAt (hV.mem_nhds h0V)).of_le (by norm_num))) (hJ 0 h0V)
  exact ⟨V ∩ W, fun z => ψ (cub C z), 0, hV.inter hW, ⟨h0V, h0W⟩, by show ψ (cub C 0) = x; rw [c0, hψ0],
    fun z hz => hmap z hz.1, hinj.mono Set.inter_subset_right, fun a => (hφ a).mono Set.inter_subset_left,
    fun z hz => hJ z hz.1, n0, n1, f1, f2, f3, f4, f5⟩

theorem coordScalar : CoordScalar := by
  intro U g hU hC2 hs hd x hx
  refine ⟨fun V φ y₀ hV hy₀ hφx hm hφ hJ h0 h2 => ?_, fun hL W hW => ?_⟩
  · have hg' := gpull_fld ⟨hU, hC2, hs, hd⟩ hV hm hφ hJ
    have key := scal_flat hg'.1 hg'.2.1 hg'.2.2.1 hg'.2.2.2 hy₀ h0 h2
    have tr : scal (gpull g φ) (ricci (gpull g φ)) y₀ = scal g (ricci g) x := by
      have a := gsc_eq hg' hy₀
      have b := gsc_gpull ⟨hU, hC2, hs, hd⟩ hV hm hφ hJ hy₀
      have c := gsc_eq ⟨hU, hC2, hs, hd⟩ (hm hy₀)
      rw [hφx] at b c
      exact a.symm.trans (b.trans c)
    rw [← tr]; exact key
  · exact coords_of_scal ⟨hU, hC2, hs, hd⟩ hx hL W hW

/-- Coordinates as in (i) in which Σ_β ∂g'^{αβ}/∂x'_β, or Σ_μν g'^{μν} Γ'^α_μν, is stationary at the point: G = 0 there. -/
theorem coordScalar_only {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hg : Fld 2 g U) {x : Pt} (hx : x ∈ U)
    {V : Set Pt} {φ : Pt → Pt} {y₀ : Pt} (hV : IsOpen V) (hy : y₀ ∈ V) (hφx : φ y₀ = x) (hm : Set.MapsTo φ V U)
    (hφ : ∀ a, ContDiffOn ℝ 3 (fun z => φ z a) V) (hJ : ∀ y ∈ V, (jac φ y).det ≠ 0)
    (h0 : ∀ μ ν c, pd (fun y => gpull g φ y μ ν) c y₀ = 0) (h2 : ∀ a b, pd2 (fun y => (gpull g φ y).det) a b y₀ = 0) :
    ((∀ α c, ∑ β, pd2 (fun y => (gpull g φ y)⁻¹ α β) β c y₀ = 0) → scal g (ricci g) x = 0) ∧
    ((∀ α c, pd (fun y => ∑ μ, ∑ ν, (gpull g φ y)⁻¹ μ ν * Γ (gpull g φ) μ ν α y) c y₀ = 0) → scal g (ricci g) x = 0) := by
  obtain ⟨k1, k2⟩ := (coordScalar U g hg.1 hg.2.1 hg.2.2.1 hg.2.2.2 x hx).1 V φ y₀ hV hy hφx hm hφ hJ h0 h2
  exact ⟨fun h => by rw [k1]; simp only [h, sum_const_zero], fun h => by rw [k2]; simp only [h, sum_const_zero]⟩

/-- One field with the signature of (ii) and G = 1 at the point 0 (leg 51f's `gsc_test`): a chart as in (ii) for the array
W with W₀₀ = 1, W₀₁ = 2 and all other entries 0; and in every chart as in (i), not all first derivatives of
Σ_β ∂g'^{αβ}/∂x'_β vanish at y₀, and not all those of Σ_μν g'^{μν} Γ'^α_μν. -/
theorem coordScalar_test : ∃ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), Fld 2 g U ∧ (0 : Pt) ∈ U ∧ Lor (g 0) ∧
    scal g (ricci g) 0 = 1 ∧
    (∃ (V : Set Pt) (φ : Pt → Pt) (y₀ : Pt), IsOpen V ∧ y₀ ∈ V ∧ φ y₀ = 0 ∧ Set.MapsTo φ V U ∧ Set.InjOn φ V ∧
      (∀ a, ContDiffOn ℝ 3 (fun z => φ z a) V) ∧ (∀ y ∈ V, (jac φ y).det ≠ 0) ∧ gpull g φ y₀ = diagonal sg ∧
      (∀ μ ν c, pd (fun y => gpull g φ y μ ν) c y₀ = 0) ∧ (∀ a b, pd2 (fun y => (gpull g φ y).det) a b y₀ = 0) ∧
      (∀ α c, ∑ β, pd2 (fun y => (gpull g φ y)⁻¹ α β) β c y₀ = if α = 0 then (if c = 0 then 1 else if c = 1 then 2 else 0) else 0) ∧
      ∀ α c, pd (fun y => ∑ μ, ∑ ν, (gpull g φ y)⁻¹ μ ν * Γ (gpull g φ) μ ν α y) c y₀
        = if α = 0 then (if c = 0 then 1 else if c = 1 then 2 else 0) else 0) ∧
    ∀ (V : Set Pt) (φ : Pt → Pt) (y₀ : Pt), IsOpen V → y₀ ∈ V → φ y₀ = 0 → Set.MapsTo φ V U →
      (∀ a, ContDiffOn ℝ 3 (fun z => φ z a) V) → (∀ y ∈ V, (jac φ y).det ≠ 0) →
      (∀ μ ν c, pd (fun y => gpull g φ y μ ν) c y₀ = 0) → (∀ a b, pd2 (fun y => (gpull g φ y).det) a b y₀ = 0) →
      (¬ ∀ α c, ∑ β, pd2 (fun y => (gpull g φ y)⁻¹ α β) β c y₀ = 0) ∧
      ¬ ∀ α c, pd (fun y => ∑ μ, ∑ ν, (gpull g φ y)⁻¹ μ ν * Γ (gpull g φ) μ ν α y) c y₀ = 0 := by
  obtain ⟨U, h0, hg, hL, h1⟩ := Einstein1916.Hamilton.gsc_test
  have h1' : scal (Einstein1916.Hamilton.gq Einstein1916.Hamilton.H1) (ricci (Einstein1916.Hamilton.gq Einstein1916.Hamilton.H1)) 0
      = 1 := by rw [← h1]; exact (gsc_eq hg h0).symm
  obtain ⟨V, φ, y₀, hV, hy, hφ, w1, w2, w3, w4, w5, w6, -, w7, -, w8, w9⟩ :=
    (coordScalar U _ hg.1 hg.2.1 hg.2.2.1 hg.2.2.2 0 h0).2 (hL 0 h0) (fun α c => if α = 0 then (if c = 0 then 1 else if c = 1 then 2 else 0) else 0)
      (by rw [h1']; simp)
  refine ⟨U, _, hg, h0, hL 0 h0, h1', ⟨V, φ, y₀, hV, hy, hφ, w1, w2, w3, w4, w5, w6, w7, w8, w9⟩,
    fun V φ y₀ hV hy hφx hm hφ hJ k0 k2 => ?_⟩
  obtain ⟨o1, o2⟩ := coordScalar_only hg h0 hV hy hφx hm hφ hJ k0 k2
  exact ⟨fun k => one_ne_zero (h1'.symm.trans (o1 k)), fun k => one_ne_zero (h1'.symm.trans (o2 k))⟩

end Einstein1915.Nov25
