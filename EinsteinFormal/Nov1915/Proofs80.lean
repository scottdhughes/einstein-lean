import EinsteinFormal.Core.Interop
import EinsteinFormal.Nov1915.Proofs6
import EinsteinFormal.Nov1915.Statements80

/-!
# Proofs of the statements of leg 80 (4 November 1915)

Proves `EinsteinFormal.Nov1915.Statements80`.
* G_im is `Core.ricci`, whose transformation law is `pullbackMetric_ricci` (`Core/Interop`); it is `ricci_tlaw` here.
* S_im is the covariant derivative of ∂ lg√−g/∂x_i, by (6) (`S13b_eq_cov`); for determinant 1, lg√−g is a scalar, so
  S_im is a tensor, and R_im = G_im − S_im with it: the print's own route.
* An equation between arrays holds exactly when it holds between their transforms (`tlaw_iff`).
* `Cons784` and `Det785` put together `Eq784b`, `Eq20` and `Eq21a` of leg 3.
-/

namespace Einstein1915.Nov4

open Einstein1915.Nov11 EinsteinFormal.Core Filter Topology

variable {U V : Set Pt} {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {φ : Pt → Pt}

theorem tlaw_eq_mul (φ : Pt → Pt) (y : Pt) (A : Fin 4 → Fin 4 → ℝ) (i m : Fin 4) :
    tlaw φ y A i m = ((jac φ y).transpose * Matrix.of A * jac φ y) i m := by
  simp only [tlaw, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem tlaw_const_mul (φ : Pt → Pt) (y : Pt) (c : ℝ) (A : Fin 4 → Fin 4 → ℝ) (i m : Fin 4) :
    tlaw φ y (fun a b => c * A a b) i m = c * tlaw φ y A i m := by
  simp only [tlaw, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem tlaw_iff {y : Pt} (hJ : (jac φ y).det ≠ 0) (A B : Fin 4 → Fin 4 → ℝ) :
    (∀ a b, A a b = B a b) ↔ ∀ i m, tlaw φ y A i m = tlaw φ y B i m := by
  constructor
  · intro h i m
    rw [show A = B from funext fun a => funext (h a)]
  · intro h a b
    have hu : IsUnit (jac φ y).det := isUnit_iff_ne_zero.2 hJ
    have hut : IsUnit (jac φ y).transpose.det := by rwa [Matrix.det_transpose]
    have hc : ∀ D : Matrix (Fin 4) (Fin 4) ℝ,
        (jac φ y).transpose⁻¹ * ((jac φ y).transpose * D * jac φ y) * (jac φ y)⁻¹ = D := fun D => by
      rw [Matrix.mul_assoc (jac φ y).transpose, Matrix.nonsing_inv_mul_cancel_left _ _ hut,
        Matrix.mul_nonsing_inv_cancel_right _ _ hu]
    have e : (jac φ y).transpose * Matrix.of A * jac φ y = (jac φ y).transpose * Matrix.of B * jac φ y := by
      ext i m; rw [← tlaw_eq_mul, ← tlaw_eq_mul]; exact h i m
    have := hc (Matrix.of A)
    rw [e, hc] at this
    exact (congrFun (congrFun this a) b).symm

/-- Equations L_ab = −κ B_ab carried from x to x', for an L that transforms as a tensor. -/
theorem fieldEq_iff {y : Pt} (hJ : (jac φ y).det ≠ 0) {L B L' B' : Fin 4 → Fin 4 → ℝ} (κ : ℝ)
    (hL : ∀ i m, L' i m = tlaw φ y L i m) (hB : ∀ i m, B' i m = tlaw φ y B i m) :
    (∀ a b, L a b = -κ * B a b) ↔ ∀ i m, L' i m = -κ * B' i m := by
  rw [tlaw_iff hJ L fun a b => -κ * B a b]
  simp only [tlaw_const_mul, hL, hB]

theorem core_ricci_split (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt) (i m : Fin 4) :
    EinsteinFormal.Core.ricci g x i m = R13a g i m x + S13b g i m x := by
  have h : ∀ a b c : Fin 4, christoffel2 g a b c = chr g a b c := fun _ _ _ => rfl
  have h' : ∀ (f : Pt → ℝ) (c : Fin 4), pderiv f c x = pd f c x := fun _ _ => rfl
  simp only [EinsteinFormal.Core.ricci, EinsteinFormal.Core.riemann, R13a, S13b, Finset.sum_add_distrib,
    Finset.sum_sub_distrib, Finset.sum_neg_distrib, h, h']
  ring

theorem jac_C2 {y : Pt} (hφ : ∀ a, ContDiffAt ℝ 3 (fun z => φ z a) y) (a μ : Fin 4) :
    ContDiffAt ℝ 2 (fun z => jac φ z a μ) y :=
  ((hφ a).fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const

theorem gpull_C2 {y : Pt} (hφ : ∀ a, ContDiffAt ℝ 3 (fun z => φ z a) y)
    (hg : ∀ a b, ContDiffAt ℝ 2 (fun w => g w a b) (φ y)) (i m : Fin 4) :
    ContDiffAt ℝ 2 (fun z => gpull g φ z i m) y := by
  have hφ2 : ContDiffAt ℝ 2 φ y := contDiffAt_pi.2 fun a => (hφ a).of_le (by norm_num)
  have h : (fun z => gpull g φ z i m) =
      fun z => ∑ b, (∑ a, jac φ z a i * g (φ z) a b) * jac φ z b m := by
    funext z; simp only [gpull, Matrix.mul_apply, Matrix.transpose_apply]
  rw [h]
  exact ContDiffAt.sum fun b _ => (ContDiffAt.sum fun a _ =>
    (jac_C2 hφ a i).mul ((hg a b).comp y hφ2)).mul (jac_C2 hφ b m)

/-- G_im is a covariant tensor for arbitrary substitutions: G'_im = Σ_ab (∂x_a/∂x'_i)(∂x_b/∂x'_m) G_ab. -/
theorem ricci_tlaw (hU : IsOpen U) (hV : IsOpen V) (hm : ∀ y ∈ V, φ y ∈ U)
    (hφ : ∀ a, ContDiffOn ℝ 3 (fun z => φ z a) V) (hJ : ∀ y ∈ V, (jac φ y).det ≠ 0)
    (hg : ∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U)
    (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) (hd : ∀ y ∈ U, (g y).det ≠ 0)
    {y : Pt} (hy : y ∈ V) (i m : Fin 4) :
    Nov4.ricci (gpull g φ) i m y = tlaw φ y (fun a b => Nov4.ricci g a b (φ y)) i m := by
  have hφ' : ∀ z ∈ V, ∀ a, ContDiffAt ℝ 3 (fun z => φ z a) z := fun z hz a => (hφ a).contDiffAt (hV.mem_nhds hz)
  have hg' : ∀ z ∈ U, ∀ a b, ContDiffAt ℝ 2 (fun w => g w a b) z := fun z hz a b => (hg a b).contDiffAt (hU.mem_nhds hz)
  have hdp : ∀ z ∈ V, (gpull g φ z).det ≠ 0 := fun z hz => by
    rw [(eqDet1 g φ z).1]; exact mul_ne_zero (pow_ne_zero 2 (hJ z hz)) (hd _ (hm z hz))
  have hsp : ∀ z ∈ V, ∀ μ ν, gpull g φ z μ ν = gpull g φ z ν μ := fun z hz μ ν =>
    pullbackMetric_symm φ g z (hs _ (hm z hz)) μ ν
  have hcp : ∀ μ ν, ContDiffOn ℝ 2 (fun z => gpull g φ z μ ν) V := fun μ ν z hz =>
    (gpull_C2 (hφ' z hz) (hg' _ (hm z hz)) μ ν).contDiffWithinAt
  have e1 : ∀ a b, Nov4.ricci g a b (φ y) = EinsteinFormal.Core.ricci g (φ y) a b := fun a b => by
    obtain ⟨h1, h2⟩ := eq12_13 U g hU hg hs hd (φ y) (hm y hy) a b
    rw [h1, h2, core_ricci_split]
  have e2 : Nov4.ricci (gpull g φ) i m y = EinsteinFormal.Core.ricci (gpull g φ) y i m := by
    obtain ⟨h1, h2⟩ := eq12_13 V (gpull g φ) hV hcp hsp hdp y hy i m
    rw [h1, h2, core_ricci_split]
  rw [e2]
  simp only [tlaw, e1]
  exact pullbackMetric_ricci φ g y
    (eventually_of_mem (hU.mem_nhds (hm y hy)) hs) (hg' _ (hm y hy))
    (isUnit_iff_ne_zero.2 (hd _ (hm y hy))) (hφ' y hy) (isUnit_iff_ne_zero.2 (hJ y hy)) i m

/-- lg √−g as a function. -/
noncomputable def lgs (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt) : ℝ := Real.log (Real.sqrt (-(g x).det))

theorem contr_eq (hU : IsOpen U) (hg : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U)
    (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) (hd : ∀ y ∈ U, (g y).det < 0) {x : Pt} (hx : x ∈ U) (i : Fin 4) :
    ∑ l, chr g i l l x = pd (lgs g) i x := by
  obtain ⟨h1, h2, h3⟩ := eq6 U g hU hg hs hd x hx i
  have h : ∑ l, chr g i l l x = ∑ s, chr g s i s x :=
    Finset.sum_congr rfl fun l _ => by
      simp only [chr, br]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [pd_symm hU hs hx i l α]; ring
  rw [h, h1, h2, h3]; rfl

theorem S13b_eq_cov (hU : IsOpen U) (hg : ∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U)
    (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) (hd : ∀ y ∈ U, (g y).det < 0) {x : Pt} (hx : x ∈ U) (i m : Fin 4) :
    S13b g i m x = covDerivCovec g (fun z a => pd (lgs g) a z) x i m := by
  have hg1 : ∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U := fun μ ν => (hg μ ν).of_le (by norm_num)
  have hg' : ∀ a b, ContDiffAt ℝ 2 (fun w => g w a b) x := fun a b => (hg a b).contDiffAt (hU.mem_nhds hx)
  have hdc : ∀ l, DifferentiableAt ℝ (chr g i l l) x := fun l => by
    have : DifferentiableAt ℝ (fun y => ∑ α, (g y)⁻¹ l α * br g i l α y) x :=
      DifferentiableAt.fun_sum fun α _ => (Nov4.differentiableAt_inv
        (fun a b => (hg' a b).differentiableAt (by norm_num)) (hd x hx).ne l α).mul (differentiableAt_br hg' i l α)
    exact this
  have h1 : ∑ l, pd (chr g i l l) m x = pd (pd (lgs g) i) m x := by
    rw [← pd_sum hdc m]
    exact pd_eq_of_eventuallyEq
      (eventually_of_mem (hU.mem_nhds hx) fun z hz => contr_eq hU hg1 hs hd hz i) m
  unfold S13b covDerivCovec
  rw [h1, Finset.sum_comm]
  refine congrArg₂ (· - ·) rfl (Finset.sum_congr rfl fun ρ _ => ?_)
  rw [← Finset.mul_sum, contr_eq hU hg1 hs hd hx ρ]; rfl

/-- p. 782: for substitutions of determinant 1, S_im of (13b) is a covariant tensor (the extension of the covariant
four-vector ∂ lg√−g/∂x_i). -/
theorem S13b_tlaw (hU : IsOpen U) (hV : IsOpen V) (hm : ∀ y ∈ V, φ y ∈ U)
    (hφ : ∀ a, ContDiffOn ℝ 3 (fun z => φ z a) V) (hJ : ∀ y ∈ V, (jac φ y).det = 1)
    (hg : ∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U)
    (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) (hd : ∀ y ∈ U, (g y).det < 0)
    {y : Pt} (hy : y ∈ V) (i m : Fin 4) :
    S13b (gpull g φ) i m y = tlaw φ y (fun a b => S13b g a b (φ y)) i m := by
  have hφ' : ∀ z ∈ V, ∀ a, ContDiffAt ℝ 3 (fun z => φ z a) z := fun z hz a => (hφ a).contDiffAt (hV.mem_nhds hz)
  have hg' : ∀ z ∈ U, ∀ a b, ContDiffAt ℝ 2 (fun w => g w a b) z := fun z hz a b => (hg a b).contDiffAt (hU.mem_nhds hz)
  have hdet : ∀ z, (jac φ z).det = 1 → (gpull g φ z).det = (g (φ z)).det := fun z hz => by
    rw [(eqDet1 g φ z).1, hz]; ring
  have hdp : ∀ z ∈ V, (gpull g φ z).det < 0 := fun z hz => by rw [hdet z (hJ z hz)]; exact hd _ (hm z hz)
  have hsp : ∀ z ∈ V, ∀ μ ν, gpull g φ z μ ν = gpull g φ z ν μ := fun z hz μ ν =>
    pullbackMetric_symm φ g z (hs _ (hm z hz)) μ ν
  have hcp : ∀ μ ν, ContDiffOn ℝ 2 (fun z => gpull g φ z μ ν) V := fun μ ν z hz =>
    (gpull_C2 (hφ' z hz) (hg' _ (hm z hz)) μ ν).contDiffWithinAt
  have hl : ∀ z ∈ U, ContDiffAt ℝ 2 (lgs g) z := fun z hz => by
    have h0 : 0 < -(g z).det := neg_pos.2 (hd z hz)
    exact ((contDiffAt_det (hg' z hz)).neg.sqrt h0.ne').log (Real.sqrt_pos.2 h0).ne'
  have hv : ∀ z ∈ V, ∀ a, pd (lgs (gpull g φ)) a z = pullbackCovec φ (fun w b => pd (lgs g) b w) z a := by
    intro z hz a
    have he : lgs (gpull g φ) =ᶠ[𝓝 z] fun w => lgs g (φ w) :=
      eventually_of_mem (hV.mem_nhds hz) fun w hw => by simp only [lgs, hdet w (hJ w hw)]
    rw [pd_eq_of_eventuallyEq he a]
    exact pderiv_comp_map φ (lgs g) a z
      (differentiableAt_pi.2 fun b => (hφ' z hz b).differentiableAt (by norm_num))
      ((hl _ (hm z hz)).differentiableAt (by norm_num))
  rw [S13b_eq_cov hV hcp hsp hdp hy]
  have hc : covDerivCovec (gpull g φ) (fun z a => pd (lgs (gpull g φ)) a z) y i m =
      covDerivCovec (gpull g φ) (pullbackCovec φ (fun w b => pd (lgs g) b w)) y i m := by
    unfold covDerivCovec
    refine congrArg₂ (· - ·) (pd_eq_of_eventuallyEq
      (eventually_of_mem (hV.mem_nhds hy) fun z hz => hv z hz i) m) (Finset.sum_congr rfl fun τ _ => ?_)
    exact congrArg _ (hv y hy τ)
  rw [hc]
  simp only [tlaw, S13b_eq_cov hU hg hs hd (hm y hy)]
  exact pullbackMetric_covDerivCovec φ g _ y (hs _ (hm y hy))
    (fun a b => (hg' _ (hm y hy) a b).differentiableAt (by norm_num))
    (isUnit_iff_ne_zero.2 (hd _ (hm y hy)).ne) (fun a => (hφ' y hy a).of_le (by norm_num))
    (isUnit_iff_ne_zero.2 (show (jac φ y).det ≠ 0 by rw [hJ y hy]; exact one_ne_zero))
    (fun a => differentiableAt_pd (hl _ (hm y hy)) a) i m

/-- p. 782: for substitutions of determinant 1, R_im of (13a) is a covariant tensor. -/
theorem R13a_tlaw (hU : IsOpen U) (hV : IsOpen V) (hm : ∀ y ∈ V, φ y ∈ U)
    (hφ : ∀ a, ContDiffOn ℝ 3 (fun z => φ z a) V) (hJ : ∀ y ∈ V, (jac φ y).det = 1)
    (hg : ∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U)
    (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) (hd : ∀ y ∈ U, (g y).det < 0)
    {y : Pt} (hy : y ∈ V) (i m : Fin 4) :
    R13a (gpull g φ) i m y = tlaw φ y (fun a b => R13a g a b (φ y)) i m := by
  have hφ' : ∀ a, ContDiffAt ℝ 3 (fun z => φ z a) y := fun a => (hφ a).contDiffAt (hV.mem_nhds hy)
  have hG := pullbackMetric_ricci φ g y (eventually_of_mem (hU.mem_nhds (hm y hy)) hs)
    (fun a b => (hg a b).contDiffAt (hU.mem_nhds (hm y hy))) (isUnit_iff_ne_zero.2 (hd _ (hm y hy)).ne) hφ'
    (isUnit_iff_ne_zero.2 (show (jac φ y).det ≠ 0 by rw [hJ y hy]; exact one_ne_zero)) i m
  have hS := S13b_tlaw hU hV hm hφ hJ hg hs hd hy i m
  have hL : EinsteinFormal.Core.ricci (gpull g φ) y i m =
      tlaw φ y (fun a b => R13a g a b (φ y) + S13b g a b (φ y)) i m := by
    simp only [tlaw, ← core_ricci_split]; exact hG
  rw [core_ricci_split, hS] at hL
  simp only [tlaw, mul_add, Finset.sum_add_distrib] at hL ⊢
  linarith only [hL]

theorem eqSqrt779 : EqSqrt779 := by
  intro g φ y
  have h : Real.sqrt (-(gpull g φ y).det) = |(jac φ y).det| * Real.sqrt (-(g (φ y)).det) := by
    rw [(eqDet1 g φ y).1, ← mul_neg, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq_eq_abs]
  exact ⟨h, fun h1 => by rw [h, h1, abs_one, one_mul]⟩

theorem cov782 : Cov782 := by
  intro U V g φ hU hV hm hφ hJ hg hs hd y hy i m
  exact ⟨R13a_tlaw hU hV hm hφ hJ hg hs hd hy i m, S13b_tlaw hU hV hm hφ hJ hg hs hd hy i m⟩

theorem cov783 : Cov783 := by
  intro U V g φ hU hV hm hφ hJ hg hs hd κ T T' y hy hT
  exact fieldEq_iff (by rw [hJ y hy]; exact one_ne_zero) κ (R13a_tlaw hU hV hm hφ hJ hg hs hd hy) hT

theorem cons784 : Cons784 := by
  intro U g hU hg hs hd κ T hκ x hx hT hF σ h14
  exact (eq20 U g hU hg hs hd κ T hκ x hx hT hF σ).2
    ((eq784b U g hU (fun μ ν => (hg μ ν).of_le (by norm_num)) hs hd T x hx σ).1 h14)

theorem det785 : Det785 := by
  intro U g hU hg hs κ T hκ x hx hF h22 hne h
  have h1 : ∀ y ∈ U, (g y).det = -1 := fun y hy => by
    have := Real.sqrt_eq_one.1 (h y hy); linarith
  exact hne (eq21a_det U g hU h1 κ T hκ x hx
    (eq21a U g hU hg hs (fun y hy => by rw [h1 y hy]; norm_num) κ T x hx hF h22))

end Einstein1915.Nov4
