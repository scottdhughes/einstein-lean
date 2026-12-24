import EinsteinFormal.Grundlage1916.Statements28c
import EinsteinFormal.Grundlage1916.Proofs28b
import EinsteinFormal.Core.PaperBridge
import EinsteinFormal.Core.Interop

/-!
# Proofs of the statements of leg 28c

The tensor law is `pullbackMetric_riemann` of `EinsteinFormal.Core.Interop`. For the necessary part of `EqFlatIff`, a C²
change of coordinates to constant g_{μν} is C³, since its second derivatives are Σ_ϱ (∂x′_a/∂x_ϱ) {μν, ϱ}.
-/

set_option autoImplicit false

namespace Einstein1916.Grundlage

open Matrix Finset Filter Topology
open Einstein1915.Nov4 (Pt pd br)
open EinsteinFormal.Core
open scoped ContDiff

theorem eqRiemTensorRegion : EqRiemTensorRegion := by
  intro U V g φ hU hV hm hφ hJ hg hs hd y hy ρ μ σ τ
  have hsU : ∀ᶠ w in 𝓝 (φ y), ∀ a b, g w a b = g w b a := by
    filter_upwards [hU.mem_nhds (hm y hy)] with w hw using hs w hw
  have hsV : ∀ᶠ w in 𝓝 y, ∀ a b, pullbackMetric φ g w a b = pullbackMetric φ g w b a := by
    filter_upwards [hV.mem_nhds hy] with w hw
    exact fun a b => pullbackMetric_symm φ g w (hs _ (hm w hw)) a b
  have h := pullbackMetric_riemann φ g y hsU (fun a b => (hg a b).contDiffAt (hU.mem_nhds (hm y hy)))
    (isUnit_iff_ne_zero.mpr (hd _ (hm y hy))) (fun a => (hφ a).contDiffAt (hV.mem_nhds hy))
    (isUnit_iff_ne_zero.mpr (hJ y hy)) ρ μ σ τ
  rw [riemann_eq_B43 hsV] at h
  simp only [riemann_eq_B43 hsU] at h
  exact h

private lemma chr23_contDiffAt_two {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt}
    (hg : ∀ μ ν, ContDiffAt ℝ 3 (fun z => g z μ ν) y) (hd : (g y).det ≠ 0) (μ ν τ : Fin 4) :
    ContDiffAt ℝ 2 (chr23 g μ ν τ) y := by
  have hp : ∀ a b c, ContDiffAt ℝ 2 (pd (fun z => g z a b) c) y := fun a b c =>
    ((hg a b).fderiv_right (m := 2) (by norm_num)).clm_apply contDiffAt_const
  have hinv := contDiffAt_inv4 (n := 2) (fun i j => (hg i j).of_le (by norm_num)) hd
  have h : chr23 g μ ν τ = fun z => ∑ α, (g z)⁻¹ α τ * br g μ ν α z := funext fun z => by
    simp only [chr23, gup_apply]
  rw [h]
  refine ContDiffAt.sum fun α _ => (hinv α τ).mul ?_
  unfold br
  exact contDiffAt_const.mul (((hp _ _ _).add (hp _ _ _)).sub (hp _ _ _))

/-- A function on an open set, differentiable there, whose partial derivatives are C^k, is C^(k+1). -/
private lemma contDiffOn_succ_of_pd {f : Pt → ℝ} {W : Set Pt} (hW : IsOpen W) {k : ℕ}
    (hf : DifferentiableOn ℝ f W) (hp : ∀ c, ContDiffOn ℝ k (pd f c) W) : ContDiffOn ℝ (k + 1 : ℕ) f W := by
  have : ContDiffOn ℝ k (fderiv ℝ f) W := by
    have h : ∀ z, fderiv ℝ f z = ∑ c, pd f c z • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) c := by
      intro z
      ext c
      have hc : c = ∑ i, c i • (Pi.single i 1 : Pt) := by
        ext j; simp [Finset.sum_apply, Pi.single_apply]
      calc fderiv ℝ f z c = fderiv ℝ f z (∑ i, c i • (Pi.single i 1 : Pt)) := by rw [← hc]
        _ = ∑ i, c i * fderiv ℝ f z (Pi.single i 1) := by simp only [map_sum, map_smul, smul_eq_mul]
        _ = _ := by simp [pd, mul_comm]
    rw [funext h]
    exact ContDiffOn.sum fun c _ => (hp c).smul contDiffOn_const
  rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hW]
  exact ⟨hf, by simp, this⟩

theorem eqFlatIff : EqFlatIff := by
  intro g U hU hg hs hd
  constructor
  · intro h y₀ hy₀
    obtain ⟨e, h1, h2, h3, h4, -, h6⟩ := eqFlatSufficient g U y₀ hU hy₀ hg hs hd h
    exact ⟨e, g y₀, h1, h2, h3, h4, h6⟩
  · intro h y₀ hy₀ ρ μ σ τ
    obtain ⟨e, G, h1, h2, h3, h4, h6⟩ := h y₀ hy₀
    set W := e.source
    have hW : IsOpen W := e.open_source
    have hec : ∀ z ∈ W, ContDiffAt ℝ 2 e z := fun z hz => h3.contDiffAt (hW.mem_nhds hz)
    have heca : ∀ z ∈ W, ∀ a, ContDiffAt ℝ 2 (fun w => e w a) z := fun z hz a =>
      contDiffAt_pi.mp (hec z hz) a
    -- the Jacobian is invertible on W
    have hJ : ∀ z ∈ W, (jac e z).det ≠ 0 := by
      intro z hz
      have hz' : e z ∈ e.target := e.map_source hz
      have hsd : DifferentiableAt ℝ e.symm (e z) :=
        (h4.contDiffAt (e.open_target.mem_nhds hz')).differentiableAt (by norm_num)
      have hed : DifferentiableAt ℝ e z := (hec z hz).differentiableAt (by norm_num)
      have hid : (fun w => e.symm (e w)) =ᶠ[𝓝 z] id := by
        filter_upwards [hW.mem_nhds hz] with w hw using e.left_inv hw
      have hm : jac e.symm (e z) * jac e z = 1 := by
        ext a b
        have hc := pderiv_comp_map e (fun w => e.symm w a) b z hed (differentiableAt_pi.mp hsd a)
        have hl : pderiv (fun w => e.symm (e w) a) b z = (1 : Matrix (Fin 4) (Fin 4) ℝ) a b := by
          have : (fun w => e.symm (e w) a) =ᶠ[𝓝 z] fun w => w a := by
            filter_upwards [hid] with w hw
            rw [show e.symm (e w) = w from hw]
          unfold pderiv
          rw [this.fderiv_eq, (hasFDerivAt_apply a z).fderiv]
          simp [Matrix.one_apply, Pi.single_apply]
        rw [hl] at hc
        rw [Matrix.mul_apply, hc]
        exact Finset.sum_congr rfl fun c _ => mul_comm _ _
      intro h0
      have := congrArg Matrix.det hm
      rw [Matrix.det_mul, h0, mul_zero, Matrix.det_one] at this
      exact zero_ne_one this
    -- g is the pullback of the constant field G on W
    have hpull : ∀ z ∈ W, pullbackMetric e (fun _ => G) z = g z := by
      intro z hz
      have hu : IsUnit (jac e z).det := isUnit_iff_ne_zero.mpr (hJ z hz)
      have hcov : Matrix.of (cov2 (jac e z) (g z)) = (jac e z)⁻¹.transpose * g z * (jac e z)⁻¹ := by
        ext a b
        simp only [Matrix.of_apply, cov2, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      have h7 := h6 z hz
      rw [hcov] at h7
      show (jac e z).transpose * G * jac e z = g z
      rw [← h7]
      have e1 : (jac e z).transpose * (jac e z)⁻¹.transpose = 1 := by
        rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul _ hu, Matrix.transpose_one]
      calc (jac e z).transpose * ((jac e z)⁻¹.transpose * g z * (jac e z)⁻¹) * jac e z
          = ((jac e z).transpose * (jac e z)⁻¹.transpose) * g z * ((jac e z)⁻¹ * jac e z) := by
            simp only [Matrix.mul_assoc]
        _ = g z := by rw [e1, Matrix.nonsing_inv_mul _ hu, Matrix.one_mul, Matrix.mul_one]
    have hcongr : ∀ z ∈ W, pullbackMetric e (fun _ => G) =ᶠ[𝓝 z] g := fun z hz => by
      filter_upwards [hW.mem_nhds hz] with w hw using hpull w hw
    have hGdet : G.det ≠ 0 := by
      intro h0
      have := congrArg Matrix.det (hpull y₀ h1)
      apply hd y₀ hy₀
      rw [← this]
      show ((jac e y₀).transpose * G * jac e y₀).det = 0
      rw [Matrix.det_mul, Matrix.det_mul, h0]; ring
    have hGsym : ∀ a b, G a b = G b a := by
      intro a b
      have h7 := h6 y₀ h1
      rw [← h7]
      simp only [Matrix.of_apply, cov2]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs y₀ hy₀ j i]; ring
    -- ∂_ν J_aμ = Σ J_aρ {μν, ρ}: one more derivative for e
    have hstruct : ∀ z ∈ W, ∀ a m n, pd (pd (fun w => e w a) m) n z = ∑ r, jac e z a r * chr23 g m n r z := by
      intro z hz a m n
      have h := pullbackMetric_christoffel2 e (fun _ => G) z hGsym (fun _ _ => differentiableAt_const _)
        (isUnit_iff_ne_zero.mpr hGdet) (heca z hz) (isUnit_iff_ne_zero.mpr (hJ z hz)) a m n
      simp only [const_metric_christoffel2, mul_zero, Finset.sum_const_zero, zero_add] at h
      have h' : pderiv2 (fun w => e w a) m n z = pd (pd (fun w => e w a) m) n z := rfl
      rw [← h', ← h]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [christoffel2_congr_nhds (hcongr z hz) m n r,
        christoffel2_eq_chr23 (hs z (h2 hz))]
      rfl
    have hJ1 : ∀ a m, ContDiffOn ℝ 1 (pd (fun w => e w a) m) W := fun a m z hz =>
      (((heca z hz a).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).contDiffWithinAt
    have hJ2 : ∀ a m, ContDiffOn ℝ 2 (pd (fun w => e w a) m) W := by
      intro a m
      have := contDiffOn_succ_of_pd (k := 1) hW ((hJ1 a m).differentiableOn (by norm_num)) (fun n => ?_)
      · exact_mod_cast this
      · refine ContDiffOn.congr (f := fun z => ∑ r, pd (fun w => e w a) r z * chr23 g m n r z) ?_
          (fun z hz => hstruct z hz a m n)
        exact ContDiffOn.sum fun r _ => (by exact_mod_cast hJ1 a r : ContDiffOn ℝ ((1 : ℕ) : ℕ∞ω) _ W).mul
          fun z hz => ((chr23_contDiffAt_two (fun i j => (hg i j).contDiffAt (hU.mem_nhds (h2 hz)))
            (hd z (h2 hz)) m n r).of_le (by norm_num)).contDiffWithinAt
    have he3 : ∀ a, ContDiffOn ℝ 3 (fun w => e w a) W := by
      intro a
      have := contDiffOn_succ_of_pd (k := 2) hW
        (fun z hz => ((heca z hz a).differentiableAt (by norm_num)).differentiableWithinAt)
        (fun m => by exact_mod_cast hJ2 a m)
      exact_mod_cast this
    have hR := pullbackMetric_riemann e (fun _ => G) y₀ (Eventually.of_forall fun _ => hGsym)
      (fun _ _ => contDiffAt_const) (isUnit_iff_ne_zero.mpr hGdet)
      (fun a => (he3 a).contDiffAt (hW.mem_nhds h1)) (isUnit_iff_ne_zero.mpr (hJ y₀ h1)) ρ μ σ τ
    simp only [const_metric_riemann, mul_zero, Finset.sum_const_zero] at hR
    rw [riemann_congr_nhds (hcongr y₀ h1)] at hR
    rwa [riemann_eq_B43 (by filter_upwards [hU.mem_nhds hy₀] with w hw using hs w hw)] at hR

end Einstein1916.Grundlage
