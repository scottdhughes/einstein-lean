import EinsteinFormal.Core.FlatJet
import EinsteinFormal.Nov1915.Proofs80h

/-!
# Lemmas for leg 80i: a substitution given by its inverse

The new coordinates x' = Φ(x) are given as functions of the old ones; x = φ(x') is the inverse near a point (`exists_inverse`).
`conG_push`: Σ_μν g'^{μν} Γ'^α_μν at x' = Φ(x) from Σ_μν g^{μν} Γ^σ_μν and the derivatives of Φ at x. `det_push`: the determinant.
-/

namespace Einstein1915.Nov25
open Einstein1915.Nov4 Einstein1915.Nov11 Einstein1916.Hamilton Filter Topology Set Matrix Finset
open scoped ContDiff

theorem jac_congr {φ ψ : Pt → Pt} {y : Pt} (e : φ =ᶠ[𝓝 y] ψ) : jac φ y = jac ψ y := by
  ext i j
  exact pd_eq_of_eventuallyEq (e.mono fun z hz => by simp only [hz]) j

theorem jac_id (y : Pt) : jac (fun z => z) y = 1 := by
  ext i j
  have h : fderiv ℝ (fun z : Pt => z i) y = ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i).fderiv
  simp [jac, pd, h, Pi.single_apply, Matrix.one_apply]

theorem gpull_congr {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {φ ψ : Pt → Pt} {y : Pt} (e : φ =ᶠ[𝓝 y] ψ) : gpull g φ y = gpull g ψ y := by
  rw [gpull, gpull, jac_congr e, e.self_of_nhds]

/-- For N ≥ 1, a map Φ of class C^N whose derivative at x is invertible has an inverse φ near x, of class C^N on an open set W around Φ x. -/
theorem exists_inverse {Φ : Pt → Pt} {x : Pt} {N : ℕ} (hN : N ≠ 0) (hΦ : ContDiff ℝ N Φ) (hJ : (jac Φ x).det ≠ 0) {S : Set Pt}
    (hS : S ∈ 𝓝 x) :
    ∃ (W : Set Pt) (φ : Pt → Pt), IsOpen W ∧ Φ x ∈ W ∧ φ (Φ x) = x ∧ (∀ z ∈ W, φ z ∈ S) ∧ (∀ z ∈ W, Φ (φ z) = z) ∧
      (∀ a, ContDiffOn ℝ N (fun z => φ z a) W) ∧ (∀ z ∈ W, jac Φ (φ z) * jac φ z = 1) ∧
      ∀ z ∈ W, ∀ᶠ y in 𝓝 (φ z), φ (Φ y) = y := by
  have hN' : (N : WithTop ℕ∞) ≠ 0 := by exact_mod_cast hN
  have hd := (hΦ.differentiable hN') x
  have hdet : (fderiv ℝ Φ x).det ≠ 0 := by
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', ← jac_eq_toMatrix hd]; exact hJ
  have h2 : HasFDerivAt Φ (((fderiv ℝ Φ x).toContinuousLinearEquivOfDetNeZero hdet : Pt ≃L[ℝ] Pt) : Pt →L[ℝ] Pt) x := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]; exact hd.hasFDerivAt
  have hc : ContDiffAt ℝ N Φ x := hΦ.contDiffAt
  set e := hc.toOpenPartialHomeomorph Φ h2 hN' with he
  have ecoe : (e : Pt → Pt) = Φ := hc.toOpenPartialHomeomorph_coe h2 hN'
  have hxs : x ∈ e.source := hc.mem_toOpenPartialHomeomorph_source h2 hN'
  have hxt : Φ x ∈ e.target := hc.image_mem_toOpenPartialHomeomorph_target h2 hN'
  have hφx : e.symm (Φ x) = x := by have := e.left_inv hxs; rwa [ecoe] at this
  have hC : ContDiffAt ℝ N e.symm (Φ x) := hc.to_localInverse h2 hN'
  have hC' : ∀ᶠ z in 𝓝 (Φ x), ContDiffAt ℝ N e.symm z := hC.eventually (by simp)
  have hS' : ∀ᶠ z in 𝓝 (Φ x), e.symm z ∈ S := hC.continuousAt.eventually (by rw [hφx]; exact hS)
  obtain ⟨W, hW, hWo, hxW⟩ := eventually_nhds_iff.1 ((hC'.and hS').and (e.open_target.eventually_mem hxt))
  have hr : ∀ z ∈ W, Φ (e.symm z) = z := fun z hz => by have := e.right_inv (hW z hz).2; rwa [ecoe] at this
  refine ⟨W, e.symm, hWo, hxW, hφx, fun z hz => (hW z hz).1.2, hr,
    fun a z hz => (contDiffAt_pi.1 (hW z hz).1.1 a).contDiffWithinAt, fun z hz => ?_, fun z hz => ?_⟩
  · rw [← (gpull_comp (g := fun _ => 1) (ψ := Φ) (φ := e.symm) (y := z) (hΦ.differentiable hN' _)
      ((hW z hz).1.1.differentiableAt hN')).1, ← jac_id z]
    exact jac_congr (eventually_of_mem (hWo.mem_nhds hz) hr)
  · filter_upwards [e.open_source.mem_nhds (e.map_target (hW z hz).2)] with y hy
    have := e.left_inv hy; rwa [ecoe] at this

/-- g'_μν → g_μν: near y = φ(z) the g_μν come back from the g'_μν by the substitution x' = Φ(x). -/
theorem gpull_back {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {φ Φ : Pt → Pt} {y : Pt} (hΦ : Differentiable ℝ Φ)
    (hφ : ∀ᶠ w in 𝓝 y, DifferentiableAt ℝ φ (Φ w)) (h : ∀ᶠ w in 𝓝 y, φ (Φ w) = w) : g =ᶠ[𝓝 y] gpull (gpull g φ) Φ := by
  filter_upwards [hφ, h.eventually_nhds] with w h1 h2
  rw [(gpull_comp (g := g) (ψ := φ) (φ := Φ) h1 (hΦ w)).2, gpull_congr (ψ := fun z => z) h2, gpull, jac_id]
  simp

/-- Σ_μν g'^{μν} Γ'^α_μν at x' = Φ(x) is Σ_σ ∂x'_α/∂x_σ Σ_μν g^{μν} Γ^σ_μν + Σ_μν g^{μν} ∂²x'_α/∂x_μ∂x_ν at x (`g₂` the g', `g₁` the g). -/
theorem conG_push {g₁ g₂ : Pt → Matrix (Fin 4) (Fin 4) ℝ} {Φ : Pt → Pt} {y : Pt} (e : g₁ =ᶠ[𝓝 y] gpull g₂ Φ)
    (hs : ∀ a b, g₂ (Φ y) a b = g₂ (Φ y) b a) (hd : ∀ a b, DifferentiableAt ℝ (fun w => g₂ w a b) (Φ y)) (hdet : (g₂ (Φ y)).det ≠ 0)
    (hΦ : ∀ a, ContDiffAt ℝ 2 (fun z => Φ z a) y) (hJ : (jac Φ y).det ≠ 0) (α : Fin 4) :
    conG g₂ α (Φ y) = ∑ σ, jac Φ y α σ * conG g₁ σ y + ∑ μ, ∑ ν, (g₁ y)⁻¹ μ ν * pd2 (fun z => Φ z α) μ ν y := by
  have h1 : ∀ μ ν, ∑ σ, jac Φ y α σ * chr (gpull g₂ Φ) μ ν σ y
      = (∑ a, ∑ b, jac Φ y a μ * jac Φ y b ν * chr g₂ a b α (Φ y)) + pd2 (fun z => Φ z α) μ ν y := fun μ ν =>
    EinsteinFormal.Core.pullbackMetric_christoffel2 Φ g₂ y hs hd (isUnit_iff_ne_zero.2 hdet) hΦ (isUnit_iff_ne_zero.2 hJ) α μ ν
  have h2 : ∀ σ, conG g₁ σ y = conG (gpull g₂ Φ) σ y := (third_congr e).2.2.2.2.1
  have hJu : IsUnit (jac Φ y).det := isUnit_iff_ne_zero.2 hJ
  have hJtu : IsUnit (jac Φ y).transpose.det := by rwa [det_transpose]
  have h3 : jac Φ y * (gpull g₂ Φ y)⁻¹ * (jac Φ y).transpose = (g₂ (Φ y))⁻¹ := by
    rw [gpull, Matrix.mul_inv_rev, Matrix.mul_inv_rev, ← Matrix.mul_assoc, mul_nonsing_inv _ hJu, Matrix.one_mul, Matrix.mul_assoc,
      nonsing_inv_mul _ hJtu, Matrix.mul_one]
  have h4 : ∀ a b, ∑ μ, ∑ ν, (gpull g₂ Φ y)⁻¹ μ ν * (jac Φ y a μ * jac Φ y b ν) = (g₂ (Φ y))⁻¹ a b := fun a b => by
    rw [← h3, Matrix.mul_apply, sum_comm]
    refine sum_congr rfl fun ν _ => ?_
    rw [Matrix.mul_apply, sum_mul]
    exact sum_congr rfl fun μ _ => by rw [transpose_apply]; ring
  have h5 : ∑ σ, jac Φ y α σ * conG g₁ σ y = -∑ μ, ∑ ν, (gpull g₂ Φ y)⁻¹ μ ν * ∑ σ, jac Φ y α σ * chr (gpull g₂ Φ) μ ν σ y := by
    rw [sum_congr rfl fun σ _ => by rw [h2 σ]]
    simp only [conG, Γ, mul_sum]
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun μ _ => ?_
    rw [sum_comm, ← sum_neg_distrib]
    refine sum_congr rfl fun ν _ => ?_
    rw [← sum_neg_distrib]
    exact sum_congr rfl fun σ _ => by ring
  have h6 : ∑ μ, ∑ ν, (gpull g₂ Φ y)⁻¹ μ ν * ∑ a, ∑ b, jac Φ y a μ * jac Φ y b ν * chr g₂ a b α (Φ y)
      = ∑ a, ∑ b, (g₂ (Φ y))⁻¹ a b * chr g₂ a b α (Φ y) := by
    simp only [mul_sum]
    rw [EinsteinCore.Wave.sum4_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
    rw [← h4, sum_mul]
    refine sum_congr rfl fun μ _ => ?_
    rw [sum_mul]
    exact sum_congr rfl fun ν _ => by ring
  rw [h5, e.self_of_nhds]
  simp only [h1, mul_add, sum_add_distrib]
  rw [h6]
  simp only [conG, Γ, mul_neg, sum_neg_distrib]
  ring

/-- det g' at z, from the determinants of g and of ∂x'/∂x at x = φ(z). -/
theorem det_push {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {φ Φ : Pt → Pt} {z : Pt} (h : jac Φ (φ z) * jac φ z = 1) :
    (gpull g φ z).det = (g (φ z)).det / (jac Φ (φ z)).det ^ 2 := by
  have h1 := congrArg Matrix.det h
  rw [det_mul, det_one] at h1
  have h2 : (jac Φ (φ z)).det ≠ 0 := left_ne_zero_of_mul_eq_one h1
  rw [(eqDet1 g φ z).1, eq_div_iff (pow_ne_zero 2 h2)]
  calc _ = ((jac Φ (φ z)).det * (jac φ z).det) ^ 2 * (g (φ z)).det := by ring
    _ = _ := by rw [h1]; ring

end Einstein1915.Nov25
