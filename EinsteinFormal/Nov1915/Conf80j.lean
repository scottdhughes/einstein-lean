import EinsteinFormal.Nov1915.Proofs80i

/-!
# Leg 80j: the inverse of a substitution near a point, and the field e^{2v} diag(−1, −1, −1, 1)

`exists_inverse_at`; the inverse array, the determinant, the first derivatives and Σ_μν g^{μν} Γ^α_μν of g_μν = e^{2v} diag(−1, −1, −1, 1).
-/

namespace Einstein1915.Nov25
open Einstein1915.Nov4 Einstein1915.Nov11 Einstein1916.Hamilton Filter Topology Set EinsteinCore.Jet EinsteinCore.Wave
open MvPolynomial (pderiv C)

/-- The inverse of a substitution near a point. -/
theorem exists_inverse_at {φ : Pt → Pt} {y₀ : Pt} {V : Set Pt} {N : ℕ} (hN : N ≠ 0) (hV : IsOpen V) (hy : y₀ ∈ V)
    (hφ : ∀ a, ContDiffOn ℝ N (fun z => φ z a) V) (hJ : (jac φ y₀).det ≠ 0) :
    ∃ (W : Set Pt) (Φ : Pt → Pt), IsOpen W ∧ φ y₀ ∈ W ∧ Φ (φ y₀) = y₀ ∧ (∀ z ∈ W, Φ z ∈ V) ∧ (∀ z ∈ W, φ (Φ z) = z) ∧
      (∀ a, ContDiffOn ℝ N (fun z => Φ z a) W) ∧ ∀ z ∈ W, jac φ (Φ z) * jac Φ z = 1 := by
  have hN' : (N : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hN
  have hcV : ∀ z ∈ V, ContDiffAt ℝ N φ z := fun z hz => contDiffAt_pi.2 fun a => (hφ a).contDiffAt (hV.mem_nhds hz)
  have hc := hcV y₀ hy
  have hd := hc.differentiableAt hN'
  have hdet : (fderiv ℝ φ y₀).det ≠ 0 := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', ← jac_eq_toMatrix hd]; exact hJ
  have h2 : HasFDerivAt φ (((fderiv ℝ φ y₀).toContinuousLinearEquivOfDetNeZero hdet : Pt ≃L[ℝ] Pt) : Pt →L[ℝ] Pt) y₀ := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]; exact hd.hasFDerivAt
  set e := hc.toOpenPartialHomeomorph φ h2 hN' with he
  have ecoe : (e : Pt → Pt) = φ := hc.toOpenPartialHomeomorph_coe h2 hN'
  have hxs : y₀ ∈ e.source := hc.mem_toOpenPartialHomeomorph_source h2 hN'
  have hxt : φ y₀ ∈ e.target := hc.image_mem_toOpenPartialHomeomorph_target h2 hN'
  have hφx : e.symm (φ y₀) = y₀ := by have := e.left_inv hxs; rwa [ecoe] at this
  have hC : ContDiffAt ℝ N e.symm (φ y₀) := hc.to_localInverse h2 hN'
  have hC' : ∀ᶠ z in 𝓝 (φ y₀), ContDiffAt ℝ N e.symm z := hC.eventually (by simp)
  have hS' : ∀ᶠ z in 𝓝 (φ y₀), e.symm z ∈ V := hC.continuousAt.eventually (by rw [hφx]; exact hV.mem_nhds hy)
  obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 ((hC'.and hS').and (e.open_target.eventually_mem hxt))
  have hr : ∀ z ∈ W, φ (e.symm z) = z := fun z hz => by have := e.right_inv (hW z hz).2; rwa [ecoe] at this
  refine ⟨W, e.symm, hWo, hxW, hφx, fun z hz => (hW z hz).1.2, hr,
    fun a z hz => (contDiffAt_pi.1 (hW z hz).1.1 a).contDiffWithinAt, fun z hz => ?_⟩
  rw [← (gpull_comp (g := fun _ => 1) (ψ := φ) (φ := e.symm) (y := z) ((hcV _ (hW z hz).1.2).differentiableAt hN')
    ((hW z hz).1.1.differentiableAt hN')).1, ← jac_id z]
  exact jac_congr (eventually_of_mem (hWo.mem_nhds hz) hr)

/-! ## The field e^{2v} diag(−1, −1, −1, 1) -/

theorem conf_inv (a : ℝ) : (Real.exp a • Matrix.diagonal sg)⁻¹ = Real.exp (-a) • Matrix.diagonal sg := by
  refine Matrix.inv_eq_right_inv ?_
  rw [Matrix.smul_mul, Matrix.mul_smul, eta_sq, smul_smul, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_smul]

theorem conf_det (a : ℝ) : (Real.exp a • Matrix.diagonal sg).det = -Real.exp a ^ 4 := by
  rw [Matrix.det_smul, Matrix.det_diagonal, Fin.prod_univ_four]; simp [sg]

theorem conf_pd {v : Pt → ℝ} {w : Pt} (hv : DifferentiableAt ℝ v w) (a b c : Fin 4) :
    pd (fun y => (Real.exp (2 * v y) • Matrix.diagonal sg) a b) c w = 2 * Real.exp (2 * v w) * pd v c w * Matrix.diagonal sg a b := by
  have h1 : HasFDerivAt (fun y => Real.exp (2 * v y) * Matrix.diagonal sg a b)
      (Matrix.diagonal sg a b • (Real.exp (2 * v w) • ((2 : ℝ) • fderiv ℝ v w))) w :=
    ((hv.hasFDerivAt.const_mul 2).exp).mul_const _
  show fderiv ℝ (fun y => Real.exp (2 * v y) * Matrix.diagonal sg a b) w (Pi.single c 1) = _
  rw [h1.fderiv]
  show Matrix.diagonal sg a b * (Real.exp (2 * v w) * (2 * fderiv ℝ v w (Pi.single c 1))) = _
  rw [pd]; ring

/-- Σ_μν g^{μν} Γ^α_μν of the field e^{2v} diag(−1, −1, −1, 1). -/
theorem conf_conG {v : Pt → ℝ} {w : Pt} (hv : DifferentiableAt ℝ v w) (α : Fin 4) :
    conG (fun y => Real.exp (2 * v y) • Matrix.diagonal sg) α w = 2 * Real.exp (-(2 * v w)) * sg α * pd v α w := by
  have hE : Real.exp (-(2 * v w)) * Real.exp (2 * v w) = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  simp only [conG, Γ, chr, br, conf_pd hv, conf_inv]
  generalize Real.exp (-(2 * v w)) = E' at *
  generalize Real.exp (2 * v w) = E at *
  generalize hp : (fun c => pd v c w) = p
  have hp' : ∀ c, pd v c w = p c := fun c => by rw [← hp]
  simp only [hp', Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply, Fin.sum_univ_four]
  fin_cases α <;> simp [sg]
  · linear_combination (-(2 * E' * p 0)) * hE
  · linear_combination (-(2 * E' * p 1)) * hE
  · linear_combination (-(2 * E' * p 2)) * hE
  · linear_combination (2 * E' * p 3) * hE

theorem chr_zero {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt} (h : ∀ a b c, pd (fun w => g w a b) c y = 0) (μ ν σ : Fin 4) :
    chr g μ ν σ y = 0 := by simp [chr, br, h]

end Einstein1915.Nov25
