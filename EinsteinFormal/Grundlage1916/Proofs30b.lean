import EinsteinFormal.Grundlage1916.Statements30b
import EinsteinFormal.Schwarzschild1916.Proofs61

/-!
# Proof of the statement of leg 30b

Constant g_{μν} have a vanishing Riemann tensor, so by its transformation law that of the exterior field would vanish
at a point, against the value 12 α²/r⁶ of its Kretschmann invariant (leg 61). -/

set_option autoImplicit false

namespace Einstein1916.Grundlage

open Matrix Finset Filter Topology EinsteinFormal.Core Einstein1916.Schwarzschild

theorem eqMassPoint803 : EqMassPoint803 := by
  intro α φ V G hα hV hc hφ hJ hG
  by_contra hne
  obtain ⟨y, hy⟩ := Set.ne_empty_iff_nonempty.mp hne
  obtain ⟨hr, hra, hsin⟩ := hc y hy
  have hsub : φ y 0 - α ≠ 0 := sub_ne_zero.mpr hra
  have hfac : 1 - α / φ y 0 ≠ 0 := by
    intro h; apply hra; field_simp at h; linarith
  have hsym : ∀ᶠ w in 𝓝 (φ y), ∀ a b, gSchw α w a b = gSchw α w b a := Eventually.of_forall fun w a b => by
    unfold gSchw
    by_cases h : a = b
    · rw [h]
    · rw [Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]
  have hdet : (gSchw α (φ y)).det ≠ 0 := by
    unfold gSchw
    rw [Matrix.det_diagonal, Fin.prod_univ_four]
    simp only [Matrix.cons_val]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hfac))
      (neg_ne_zero.mpr (pow_ne_zero 2 hr)))
      (neg_ne_zero.mpr (mul_ne_zero (pow_ne_zero 2 hr) (pow_ne_zero 2 hsin)))) hfac
  have h0 : ContDiffAt ℝ 2 (fun w : Point 4 => w 0) (φ y) := 
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0).contDiff.contDiffAt
  have h1 : ContDiffAt ℝ 2 (fun w : Point 4 => Real.sin (w 1)) (φ y) :=
    Real.contDiff_sin.contDiffAt.comp _ 
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 1).contDiff.contDiffAt
  have hf : ContDiffAt ℝ 2 (fun w : Point 4 => 1 - α / w 0) (φ y) := contDiffAt_const.sub (contDiffAt_const.div h0 hr)
  have hcd : ∀ a b, ContDiffAt ℝ 2 (fun w => gSchw α w a b) (φ y) := by
    intro a b
    unfold gSchw
    by_cases h : a = b
    · subst h
      simp only [Matrix.diagonal_apply_eq]
      fin_cases a <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val]
      · exact (hf.inv hfac).neg
      · exact (h0.pow 2).neg
      · exact ((h0.pow 2).mul (h1.pow 2)).neg
      · exact hf
    · simp only [Matrix.diagonal_apply_ne _ h]; exact contDiffAt_const
  have hcongr : pullbackMetric φ (gSchw α) =ᶠ[𝓝 y] fun _ => G := by
    filter_upwards [hV.mem_nhds hy] with w hw using hG w hw
  have hu : IsUnit (coordJac φ y).det := isUnit_iff_ne_zero.mpr (hJ y hy)
  -- the curvature of the point mass at φ y would vanish
  have hz : ∀ d a b c, riemann (gSchw α) (φ y) d a b c = 0 := by
    intro d a b c
    set J := coordJac φ y with hJd
    have key : ∀ m s t, ∑ a, ∑ b, ∑ c, J a m * J b s * J c t * riemann (gSchw α) (φ y) d a b c = 0 := by
      intro m s t
      have h := pullbackMetric_riemann_jac φ (gSchw α) y hsym hcd (isUnit_iff_ne_zero.mpr hdet)
        (fun a => (hφ a).contDiffAt (hV.mem_nhds hy)) hu d m s t
      rw [← h]
      exact Finset.sum_eq_zero fun r _ => by rw [riemann_congr_nhds hcongr, const_metric_riemann, mul_zero]
    have inj : ∀ f : Fin 4 → ℝ, (∀ m, ∑ a, J a m * f a = 0) → ∀ a, f a = 0 := by
      intro f hf' a
      have hv : f ᵥ* J = 0 := by
        ext m; simp only [Matrix.vecMul, dotProduct, Pi.zero_apply]
        rw [← hf' m]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have := congrArg (fun v => v ᵥ* J⁻¹) hv
      simp only [Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hu, Matrix.vecMul_one, Matrix.zero_vecMul] at this
      exact congrFun this a
    have s1 : ∀ s t a, ∑ b, ∑ c, J b s * J c t * riemann (gSchw α) (φ y) d a b c = 0 := fun s t =>
      inj _ fun m => by
        rw [← key m s t]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    have s2 : ∀ t a b, ∑ c, J c t * riemann (gSchw α) (φ y) d a b c = 0 := fun t a =>
      inj _ fun s => by
        rw [← s1 s t a]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    exact inj _ (fun t => s2 t a b) c
  have hK := eqSchwarzschildKretschmann α (φ y) ⟨hr, hra, hsin⟩
  have hK0 : kretschmann (gSchw α) (φ y) = 0 := by simp [kretschmann, hz]
  rw [hK0] at hK
  have : 12 * α ^ 2 / φ y 0 ^ 6 ≠ 0 := by positivity
  exact this hK.symm

end Einstein1916.Grundlage
