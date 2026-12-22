import EinsteinFormal.Grundlage1916.Proofs25
import EinsteinFormal.Grundlage1916.Statements26
import EinsteinFormal.Nov1915.Proofs3

/-!
# Proofs for *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 10, leg 26

The twenty-five Props of `Statements26.lean`.

* Chain rule and the inverse substitution: ∂(f ∘ φ)/∂x_c = Σ_μ ∂f/∂x_μ(φ x) ∂φ_μ/∂x_c (`pd_comp`); the Jacobian of
  e⁻¹ at e(z) is the inverse of that of e at z (`jac_symm`). In K′ every field is read through e⁻¹: g′(w) =
  Kᵀ g(e⁻¹ w) K with K = `jac e.symm w` (`g'_apply`, `A'_apply`); the entries of K are C¹ (`jac_entry_contDiff`)
  and their derivatives H_{μαβ} = ∂²x_μ/∂x′_α∂x′_β are symmetric in α, β (`H_symm`, Schwarz).
* The law of the brackets: [αβ, λ]′ = K_μα K_νβ K_ρλ [μν, ρ] + g_{μρ} H_{μαβ} K_ρλ for symmetric g (`br_g'`, the
  algebra `br_jet`), and then of the Christoffel symbols contracted with any covector p:
  Σ_τ {αβ, τ}′ (Kᵀp)_τ = K_μα K_νβ Σ_τ {μν, τ} p_τ + Σ_μ H_{μαβ} p_μ (`chr_jet`, `chr_law`). This needs g
  differentiable, symmetric and det g ≠ 0 at the point only.
* The laws: the H terms of ∂′A′ and of the bracket cancel, for (24) (`grad_law`), (25) (`A25_law`), (26) in both
  bracket orders (`ext1_law`) and every rank (`extN_law`, through the derivative of a product over the places
  `pd_prod`, the reindexing of a sum over tuples at one place `sum_update_reindex`, and `chrK`, the law of the
  brackets at one index place); (27) is the rank-2 case (`extN_two`, `eq27`).
* The print's route to (25) (`eq25Route`): a geodesic of g on U is carried by e to a geodesic of g′ on
  e(U) = e⁻¹⁻¹(U) (`eqGeodesicImage`, through leg 25's `eqGeodesic` both ways and `stationary_coord_inv`); χ along
  each (`eqChiGeodesic`) is (25) contracted twice with dx/ds; φ′ ∘ e ∘ x = φ ∘ x and d(e ∘ x)/ds = J dx/ds
  (`deriv_comp_contra1`); then § 7 on the open cone of directions with g(v, v) > 0 (`eq25FromQuadratic`, by
  polarization: B(v₀ + tw) + B(v₀ − tw) − 2B(v₀) = 2t²B(w), with v₀ ± tw in the cone for small t).
* Controls: the Hessian of x₂ is 0 in K and has −2 at (1, 1) in K′ for x′₂ = x₂ + x₁² (`eqHessNotTensor`); no
  multiple of e₁ has w = 1 in the field (4) (`eqDirectionsControl`); (−x₂, x₁, 0, 0) is no gradient
  (`eqNotGradient`, ∂₂A₁ = −1 ≠ 1 = ∂₁A₂); the printed sum of p. 794 against (26) of ψ ∂φ/∂x_μ (`eqPsiPhi`).
* Further lemmas: the directions with a multiple of real ds/dλ = 1 in the field (4) are exactly the timelike ones
  (`unit_direction_iff`, `unit_ratio_iff`); (26) of f A for a function f (`ext1_mul`); each hypothesis of
  `Eq25FromQuadratic` but the test is needed (`quadratic_needs_pos`, `quadratic_needs_det`, `quadratic_needs_symm`);
  `Eq25` fails without det g ≠ 0 (`eq25_needs_det`), without the symmetry of g at y (`eq25_needs_symm`, through the
  Jacobian of `bend`⁻¹ and its derivatives, `jac_bend_symm`, `pd_jac_bend_symm`) and without the differentiability of g
  at y (`eq25_needs_diff`, through `pd_cusp_mul`); symmetry of g at y alone leaves the two bracket orders and the two
  orders of (25) different (`bracket_orders_differ`).
-/

open Einstein1915.Nov4 (Pt pd pd2 br pd_add pd_sub pd_mul pd_sum pd_sum2 pd_const pd_eq_of_eventuallyEq
  differentiableAt_pd pd2_comm contDiffAt_pd)
open Matrix Finset Filter Topology
open scoped ContDiff

namespace Einstein1916.Grundlage

theorem pd_comp {f : Pt → ℝ} {φ : Pt → Pt} {x : Pt} (hf : DifferentiableAt ℝ f (φ x))
    (hφ : DifferentiableAt ℝ φ x) (c : Fin 4) :
    pd (fun z => f (φ z)) c x = ∑ μ, pd f μ (φ x) * jac φ x μ c := by
  simp only [pd]
  rw [show (fun z => f (φ z)) = f ∘ φ from rfl, fderiv_comp x hf hφ, ContinuousLinearMap.comp_apply,
    fderiv_apply_sum]
  refine sum_congr rfl fun μ _ => ?_
  rw [mul_comm]; congr 1
  simp only [jac, of_apply, pd]
  have hσ : fderiv ℝ (fun y => φ y μ) x = (ContinuousLinearMap.proj μ).comp (fderiv ℝ φ x) := by
    have := (hasFDerivAt_apply μ (φ x)).comp x hφ.hasFDerivAt
    exact this.fderiv
  rw [hσ]; rfl

theorem jac_symm (e : Pt ≃ Pt) (he : ContDiff ℝ 2 e) (he' : ContDiff ℝ 2 e.symm) (z : Pt) :
    jac e.symm (e z) = (jac e z)⁻¹ := by
  have hd : DifferentiableAt ℝ e z := he.differentiable (by norm_num) z
  have hd' : DifferentiableAt ℝ e.symm (e z) := he'.differentiable (by norm_num) (e z)
  have hcomp : (fderiv ℝ e.symm (e z)).comp (fderiv ℝ e z) = ContinuousLinearMap.id ℝ Pt := by
    have h1 := hd'.hasFDerivAt.comp z hd.hasFDerivAt
    have hid : HasFDerivAt (e.symm ∘ e) (ContinuousLinearMap.id ℝ Pt) z := by
      have : (e.symm ∘ e) = id := funext e.symm_apply_apply
      rw [this]; exact hasFDerivAt_id z
    exact h1.unique hid
  have hmul : jac e.symm (e z) * jac e z = 1 := by
    rw [← toMatrix'_fderiv _ _ hd', ← toMatrix'_fderiv _ _ hd, ← LinearMap.toMatrix'_comp]
    have : ((fderiv ℝ e.symm (e z) : Pt →ₗ[ℝ] Pt) ∘ₗ (fderiv ℝ e z : Pt →ₗ[ℝ] Pt)) = LinearMap.id :=
      LinearMap.ext fun v => congrArg (fun L : Pt →L[ℝ] Pt => L v) hcomp
    rw [this, LinearMap.toMatrix'_id]
  exact (Matrix.inv_eq_left_inv hmul).symm

/-- The algebra of the bracket under a jet (K, H) of the inverse substitution. -/
theorem br_jet (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (K : Matrix (Fin 4) (Fin 4) ℝ)
    (H : Fin 4 → Fin 4 → Fin 4 → ℝ) (hG : ∀ μ ν, G μ ν = G ν μ) (hH : ∀ μ a b, H μ a b = H μ b a)
    (α β l : Fin 4) :
    1 / 2 * ((∑ μ, ∑ ν, (K μ α * K ν l * ∑ γ, D γ μ ν * K γ β + G μ ν * (K μ α * H ν l β + K ν l * H μ α β)))
      + (∑ μ, ∑ ν, (K μ β * K ν l * ∑ γ, D γ μ ν * K γ α + G μ ν * (K μ β * H ν l α + K ν l * H μ β α)))
      - (∑ μ, ∑ ν, (K μ α * K ν β * ∑ γ, D γ μ ν * K γ l + G μ ν * (K μ α * H ν β l + K ν β * H μ α l))))
    = ∑ μ, ∑ ν, ∑ ρ, K μ α * K ν β * K ρ l * (1 / 2 * (D ν μ ρ + D μ ν ρ - D ρ μ ν))
      + ∑ μ, ∑ ν, G μ ν * H μ α β * K ν l := by
  have hG' : G = Matrix.of fun μ ν => (G μ ν + G ν μ) / 2 := by
    ext μ ν; simp [hG μ ν]
  have hH' : H = fun μ a b => (H μ a b + H μ b a) / 2 := by
    funext μ a b; rw [hH μ a b]; ring
  rw [hG', hH']
  simp only [Fin.sum_univ_four, of_apply]
  ring

/-! ## The fields in K′ through the inverse substitution -/

section Coord

variable {e : Pt ≃ Pt} (he : ContDiff ℝ 2 e) (he' : ContDiff ℝ 2 e.symm)
include he he'

theorem g'_apply {g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ} (hg' : ∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z)))
    (w : Pt) (α σ : Fin 4) :
    g' w α σ = ∑ μ, ∑ ν, jac e.symm w μ α * jac e.symm w ν σ * g (e.symm w) μ ν := by
  have h := congrFun (congrFun (hg' (e.symm w)) α) σ
  rw [e.apply_symm_apply] at h
  rw [h, of_apply, cov2, ← jac_symm e he he' (e.symm w), e.apply_symm_apply]

theorem A'_apply {A A' : Pt → Fin 4 → ℝ} (hA' : ∀ z, A' (e z) = cov1 (jac e z) (A z)) (w : Pt) (σ : Fin 4) :
    A' w σ = ∑ ν, jac e.symm w ν σ * A (e.symm w) ν := by
  have h := congrFun (hA' (e.symm w)) σ
  rw [e.apply_symm_apply] at h
  rw [h, cov1, ← jac_symm e he he' (e.symm w), e.apply_symm_apply]

omit he in
theorem jac_entry_contDiff (μ α : Fin 4) : ContDiff ℝ 1 (fun w => jac e.symm w μ α) := by
  have hμ : ContDiff ℝ 2 (fun w => e.symm w μ) := contDiff_pi.mp he' μ
  show ContDiff ℝ 1 (fun w => fderiv ℝ (fun w => e.symm w μ) w (Pi.single α 1))
  exact (hμ.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

omit he in
theorem jac_entry_diff (μ α : Fin 4) (w : Pt) : DifferentiableAt ℝ (fun w => jac e.symm w μ α) w :=
  (jac_entry_contDiff he' μ α).differentiable (by norm_num) w

omit he in
/-- The second derivatives of the inverse substitution are symmetric. -/
theorem H_symm (w : Pt) (μ a b : Fin 4) :
    pd (fun w => jac e.symm w μ a) b w = pd (fun w => jac e.symm w μ b) a w := by
  have hμ : ContDiffAt ℝ 2 (fun w => e.symm w μ) w := (contDiff_pi.mp he' μ).contDiffAt
  show pd2 (fun w => e.symm w μ) a b w = pd2 (fun w => e.symm w μ) b a w
  exact pd2_comm hμ a b

omit he in
theorem diff_comp_symm {f : Pt → ℝ} {y : Pt} (hf : DifferentiableAt ℝ f y) :
    DifferentiableAt ℝ (fun w => f (e.symm w)) (e y) := by
  have h1 : DifferentiableAt ℝ f (e.symm (e y)) := by rw [e.symm_apply_apply]; exact hf
  exact h1.comp (e y) (he'.differentiable (by norm_num) (e y))

omit he in
theorem pd_comp_symm {f : Pt → ℝ} {y : Pt} (hf : DifferentiableAt ℝ f y) (ρ : Fin 4) :
    pd (fun w => f (e.symm w)) ρ (e y) = ∑ γ, pd f γ y * jac e.symm (e y) γ ρ := by
  have h1 : DifferentiableAt ℝ f (e.symm (e y)) := by rw [e.symm_apply_apply]; exact hf
  have := pd_comp (f := f) (φ := e.symm) h1 (he'.differentiable (by norm_num) (e y)) ρ
  rw [this, e.symm_apply_apply]

theorem pd_g' {g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ} (hg' : ∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z)))
    {y : Pt} (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) (ρ α σ : Fin 4) :
    pd (fun w => g' w α σ) ρ (e y) = ∑ μ, ∑ ν, (jac e.symm (e y) μ α * jac e.symm (e y) ν σ
        * ∑ γ, pd (fun z => g z μ ν) γ y * jac e.symm (e y) γ ρ
      + g y μ ν * (jac e.symm (e y) μ α * pd (fun w => jac e.symm w ν σ) ρ (e y)
        + jac e.symm (e y) ν σ * pd (fun w => jac e.symm w μ α) ρ (e y))) := by
  have hfun : (fun w => g' w α σ)
      = fun w => ∑ μ, ∑ ν, jac e.symm w μ α * jac e.symm w ν σ * g (e.symm w) μ ν :=
    funext fun w => g'_apply he he' hg' w α σ
  have hK := jac_entry_diff he'
  have hgc : ∀ μ ν, DifferentiableAt ℝ (fun w => g (e.symm w) μ ν) (e y) := fun μ ν =>
    diff_comp_symm he' (f := fun z => g z μ ν) (hg μ ν)
  rw [hfun, pd_sum2 (F := fun μ ν w => jac e.symm w μ α * jac e.symm w ν σ * g (e.symm w) μ ν)
    (fun μ ν => ((hK μ α (e y)).mul (hK ν σ (e y))).mul (hgc μ ν))]
  refine sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => ?_
  rw [pd_mul (f := fun w => jac e.symm w μ α * jac e.symm w ν σ) (h := fun w => g (e.symm w) μ ν)
    ((hK μ α (e y)).mul (hK ν σ (e y))) (hgc μ ν),
    pd_mul (hK μ α (e y)) (hK ν σ (e y)), pd_comp_symm he' (f := fun z => g z μ ν) (hg μ ν),
    e.symm_apply_apply]

/-- The bracket [αβ, λ] of g′ at e(y) through the jet of e⁻¹ (g symmetric at y). -/
theorem br_g' {g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ} (hg' : ∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z)))
    {y : Pt} (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) (hs : ∀ μ ν, g y μ ν = g y ν μ)
    (α β l : Fin 4) :
    br g' α β l (e y) = ∑ μ, ∑ ν, ∑ ρ, jac e.symm (e y) μ α * jac e.symm (e y) ν β * jac e.symm (e y) ρ l
        * br g μ ν ρ y
      + ∑ μ, ∑ ν, g y μ ν * pd (fun w => jac e.symm w μ α) β (e y) * jac e.symm (e y) ν l := by
  simp only [br]
  rw [pd_g' he he' hg' hg, pd_g' he he' hg' hg, pd_g' he he' hg' hg]
  exact br_jet (g y) (fun γ μ ν => pd (fun z => g z μ ν) γ y) (jac e.symm (e y))
    (fun μ a b => pd (fun w => jac e.symm w μ a) b (e y)) hs (fun μ a b => H_symm he' (e y) μ a b) α β l

end Coord

/-- The contraction behind the law of {αβ, τ}: J K = 1 on one side, G G⁻¹ on the other. -/
theorem chr_jet (J K G : Matrix (Fin 4) (Fin 4) ℝ) (hKJ : K * J = 1) (hG : G.det ≠ 0)
    (B B' H : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (hB' : ∀ a b l, B' a b l = ∑ μ, ∑ ν, ∑ ρ, K μ a * K ν b * K ρ l * B μ ν ρ
      + ∑ μ, ∑ ν, G μ ν * H μ a b * K ν l)
    (p : Fin 4 → ℝ) (a b : Fin 4) :
    ∑ τ, (∑ l, (J * gup G * Jᵀ) τ l * B' a b l) * ∑ ν, K ν τ * p ν
      = ∑ μ, ∑ ν, K μ a * K ν b * ∑ τ, (∑ ρ, gup G τ ρ * B μ ν ρ) * p τ + ∑ μ, H μ a b * p μ := by
  set q : Fin 4 → ℝ := G⁻¹ *ᵥ p with hq
  have hu : ∀ l, ∑ τ, (J * gup G * Jᵀ) τ l * ∑ ν, K ν τ * p ν = (J *ᵥ q) l := by
    have h1 : (fun l => ∑ τ, (J * gup G * Jᵀ) τ l * ∑ ν, K ν τ * p ν) = (J * gup G * Jᵀ)ᵀ *ᵥ (Kᵀ *ᵥ p) := by
      funext l; simp [mulVec, dotProduct, transpose_apply]
    have h2 : (J * gup G * Jᵀ)ᵀ *ᵥ (Kᵀ *ᵥ p) = J *ᵥ q := by
      rw [hq, mulVec_mulVec, mulVec_mulVec, gup_eq]
      have : Jᵀ * Kᵀ = 1 := by rw [← transpose_mul, hKJ, transpose_one]
      simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc, this, Matrix.mul_one]
    intro l
    exact congrFun (h1.trans h2) l
  have hKq : ∀ ρ, ∑ l, K ρ l * (J *ᵥ q) l = q ρ := by
    intro ρ
    have := congrFun (mulVec_mulVec q K J) ρ
    rw [hKJ, one_mulVec] at this
    simpa [mulVec, dotProduct] using this
  have hGq : ∀ μ, ∑ ν, G μ ν * q ν = p μ := by
    intro μ
    have := congrFun (mulVec_mulVec p G G⁻¹) μ
    rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hG), one_mulVec] at this
    simpa [mulVec, dotProduct, hq] using this
  have hgq : ∀ ρ, ∑ τ, gup G τ ρ * p τ = q ρ := by
    intro ρ; simp [hq, mulVec, dotProduct, gup_apply]
  calc ∑ τ, (∑ l, (J * gup G * Jᵀ) τ l * B' a b l) * ∑ ν, K ν τ * p ν
      = ∑ l, B' a b l * (J *ᵥ q) l := by
        simp only [← hu]
        simp only [Finset.sum_mul]
        conv_lhs => rw [Finset.sum_comm]
        refine sum_congr rfl fun l _ => ?_
        rw [Finset.mul_sum]
        exact sum_congr rfl fun τ _ => by ring
    _ = ∑ μ, ∑ ν, ∑ ρ, K μ a * K ν b * B μ ν ρ * (∑ l, K ρ l * (J *ᵥ q) l)
          + ∑ μ, ∑ ν, G μ ν * H μ a b * (∑ l, K ν l * (J *ᵥ q) l) := by
        simp only [hB']
        simp only [Fin.sum_univ_four]
        ring
    _ = ∑ μ, ∑ ν, ∑ ρ, K μ a * K ν b * B μ ν ρ * q ρ + ∑ μ, H μ a b * ∑ ν, G μ ν * q ν := by
        simp only [hKq, Finset.mul_sum]
        refine congrArg₂ (· + ·) rfl ?_
        exact sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => by ring
    _ = _ := by
        simp only [hGq]
        refine congrArg₂ (· + ·) ?_ rfl
        refine sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => ?_
        rw [Finset.mul_sum]
        simp only [← hgq, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact sum_congr rfl fun ρ _ => sum_congr rfl fun τ _ => by ring

/-! ## The law of {αβ, τ} and the tensor laws -/

section Laws

variable {e : Pt ≃ Pt} (he : ContDiff ℝ 2 e) (he' : ContDiff ℝ 2 e.symm)
include he he'

theorem jac_symm_mul (y : Pt) : jac e.symm (e y) * jac e y = 1 := by
  rw [jac_symm e he he' y]
  exact nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (det_jac_ne e he he' y))

/-- (*): Σ_τ {αβ, τ}′ (Kᵀp)_τ = Σ K_μα K_νβ {μν, τ} p_τ + Σ_μ H_μαβ p_μ, for g differentiable, symmetric and of
nonzero determinant at y. -/
theorem chr_law {g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ} (hg' : ∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z)))
    {y : Pt} (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) (hs : ∀ μ ν, g y μ ν = g y ν μ)
    (hd : (g y).det ≠ 0) (p : Fin 4 → ℝ) (α β : Fin 4) :
    ∑ τ, chr23 g' α β τ (e y) * ∑ ν, jac e.symm (e y) ν τ * p ν
      = ∑ μ, ∑ ν, jac e.symm (e y) μ α * jac e.symm (e y) ν β * ∑ τ, chr23 g μ ν τ y * p τ
        + ∑ μ, pd (fun w => jac e.symm w μ α) β (e y) * p μ := by
  have hJ := det_jac_ne e he he' y
  have hgup : gup (g' (e y)) = jac e y * gup (g y) * (jac e y)ᵀ := by
    rw [hg' y]; exact gup_cov2 _ _ hJ
  simp only [chr23, hgup]
  exact chr_jet (jac e y) (jac e.symm (e y)) (g y) (jac_symm_mul he he' y) hd (fun μ ν ρ => br g μ ν ρ y)
    (fun a b l => br g' a b l (e y)) (fun μ a b => pd (fun w => jac e.symm w μ a) b (e y))
    (fun a b l => br_g' he he' hg' hg hs a b l) p α β

theorem cov2_symm_apply (y : Pt) (X : Matrix (Fin 4) (Fin 4) ℝ) (σ τ : Fin 4) :
    cov2 (jac e y) X σ τ = ∑ μ, ∑ ν, jac e.symm (e y) μ σ * jac e.symm (e y) ν τ * X μ ν := by
  rw [cov2, ← jac_symm e he he' y]

omit he in
theorem tendsto_symm (y : Pt) : Tendsto e.symm (𝓝 (e y)) (𝓝 y) := by
  have := he'.continuous.tendsto (e y)
  rwa [e.symm_apply_apply] at this

/-- The law of (26) in both bracket orders, from the law of A near y. -/
theorem ext1_law {g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ} (hg' : ∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z)))
    {A A' : Pt → Fin 4 → ℝ} {y : Pt}
    (hA' : ∀ᶠ w in 𝓝 (e y), ∀ σ, A' w σ = ∑ ν, jac e.symm w ν σ * A (e.symm w) ν)
    (hA : ∀ μ, DifferentiableAt ℝ (fun z => A z μ) y)
    (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) (hs : ∀ μ ν, g y μ ν = g y ν μ)
    (hd : (g y).det ≠ 0) (σ τ : Fin 4) :
    ext1 g' A' (e y) σ τ = cov2 (jac e y) (ext1 g A y) σ τ
      ∧ ext1b g' A' (e y) σ τ = cov2 (jac e y) (ext1b g A y) σ τ := by
  have hK := jac_entry_diff he'
  have h0 : ∀ l, A' (e y) l = ∑ ν, jac e.symm (e y) ν l * A y ν := by
    intro l; rw [hA'.self_of_nhds l, e.symm_apply_apply]
  have hAc : ∀ ν, DifferentiableAt ℝ (fun w => A (e.symm w) ν) (e y) := fun ν =>
    diff_comp_symm he' (f := fun z => A z ν) (hA ν)
  have hpd : ∀ a b, pd (fun w => A' w a) b (e y)
      = ∑ ν, (jac e.symm (e y) ν a * ∑ γ, pd (fun z => A z ν) γ y * jac e.symm (e y) γ b
        + A y ν * pd (fun w => jac e.symm w ν a) b (e y)) := by
    intro a b
    have hev : (fun w => A' w a) =ᶠ[𝓝 (e y)] fun w => ∑ ν, jac e.symm w ν a * A (e.symm w) ν :=
      hA'.mono fun w hw => hw a
    rw [pd_eq_of_eventuallyEq hev, pd_sum (F := fun ν w => jac e.symm w ν a * A (e.symm w) ν)
      (fun ν => (hK ν a (e y)).mul (hAc ν))]
    refine sum_congr rfl fun ν _ => ?_
    rw [pd_mul (f := fun w => jac e.symm w ν a) (h := fun w => A (e.symm w) ν) (hK ν a (e y)) (hAc ν),
      pd_comp_symm he' (f := fun z => A z ν) (hA ν), e.symm_apply_apply]
  have hL1 := chr_law he he' hg' hg hs hd (A y) σ τ
  have hL2 := chr_law he he' hg' hg hs hd (A y) τ σ
  have hHs : ∀ μ, pd (fun w => jac e.symm w μ τ) σ (e y) = pd (fun w => jac e.symm w μ σ) τ (e y) :=
    fun μ => H_symm he' (e y) μ τ σ
  simp only [hHs] at hL2
  constructor
  · simp only [ext1, of_apply, hpd, cov2_symm_apply he he']
    simp only [h0]
    rw [hL1]
    simp only [Fin.sum_univ_four]
    ring
  · simp only [ext1b, of_apply, hpd, cov2_symm_apply he he']
    simp only [h0]
    rw [hL2]
    simp only [Fin.sum_univ_four]
    ring

theorem eventually_cov1 {A A' : Pt → Fin 4 → ℝ} (hA' : ∀ z, A' (e z) = cov1 (jac e z) (A z)) (y : Pt) :
    ∀ᶠ w in 𝓝 (e y), ∀ σ, A' w σ = ∑ ν, jac e.symm w ν σ * A (e.symm w) ν :=
  Eventually.of_forall fun w σ => A'_apply he he' hA' w σ

omit he in
theorem pd_scalar {φ φ' : Pt → ℝ} (hφ' : ∀ z, φ' (e z) = φ z) {z : Pt} (hφ : DifferentiableAt ℝ φ z)
    (σ : Fin 4) : pd φ' σ (e z) = ∑ μ, jac e.symm (e z) μ σ * pd φ μ z := by
  have hf : φ' = fun w => φ (e.symm w) := funext fun w => by rw [← hφ' (e.symm w), e.apply_symm_apply]
  rw [hf, pd_comp_symm he' hφ]
  exact sum_congr rfl fun μ _ => mul_comm _ _

theorem grad_law {φ φ' : Pt → ℝ} (hφ' : ∀ z, φ' (e z) = φ z) {y : Pt} (hφ : DifferentiableAt ℝ φ y) :
    grad φ' (e y) = cov1 (jac e y) (grad φ y) := by
  funext σ
  rw [grad, pd_scalar he' hφ' hφ, cov1, ← jac_symm e he he' y]
  rfl

set_option maxHeartbeats 1000000 in
theorem A25_law {g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ} (hg' : ∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z)))
    {φ φ' : Pt → ℝ} (hφ' : ∀ z, φ' (e z) = φ z) {y : Pt} (hφ : ContDiffAt ℝ 2 φ y)
    (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) (hs : ∀ μ ν, g y μ ν = g y ν μ)
    (hd : (g y).det ≠ 0) (σ τ : Fin 4) :
    A25 g' φ' (e y) σ τ = cov2 (jac e y) (A25 g φ y) σ τ := by
  have hev : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ 2 φ z := hφ.eventually (by simp)
  have hA' : ∀ᶠ w in 𝓝 (e y), ∀ σ, (fun w μ => pd φ' μ w) w σ
      = ∑ ν, jac e.symm w ν σ * (fun z μ => pd φ μ z) (e.symm w) ν := by
    filter_upwards [tendsto_symm he' y hev] with w hw σ
    have hw' : ContDiffAt ℝ 2 φ (e.symm w) := hw
    have := pd_scalar he' hφ' (hw'.differentiableAt (by norm_num)) σ
    rw [e.apply_symm_apply] at this
    exact this
  have h := (ext1_law he he' hg' hA' (fun μ => differentiableAt_pd hφ μ) hg hs hd σ τ).1
  have e1 : ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (φ : Pt → ℝ) (y : Pt),
      ext1 g (fun z μ => pd φ μ z) y = A25 g φ y := fun _ _ _ => rfl
  rwa [e1, e1] at h

end Laws

/-! ## Rank n -/

theorem pd_fsum {ι : Type*} [Fintype ι] {F : ι → Pt → ℝ} {x : Pt} (hF : ∀ i, DifferentiableAt ℝ (F i) x)
    (c : Fin 4) : pd (fun y => ∑ i, F i y) c x = ∑ i, pd (F i) c x := by
  simp only [pd, fderiv_fun_sum (fun i _ => hF i), _root_.sum_apply]

theorem pd_prod {n : ℕ} {F : Fin n → Pt → ℝ} {x : Pt} (hF : ∀ k, DifferentiableAt ℝ (F k) x) (c : Fin 4) :
    pd (fun w => ∏ k, F k w) c x = ∑ k, (∏ l ∈ univ.erase k, F l x) * pd (F k) c x := by
  have h := HasFDerivAt.finsetProd (u := univ) (fun k _ => (hF k).hasFDerivAt)
  rw [pd, h.fderiv]
  simp [pd]

theorem sum_snoc {n : ℕ} (F : (Fin (n + 1) → Fin 4) → ℝ) :
    ∑ J, F J = ∑ ρ : Fin 4, ∑ j : Fin n → Fin 4, F (Fin.snoc (α := fun _ => Fin 4) j ρ) := by
  rw [← (Fin.snocEquiv (fun _ => Fin 4)).sum_comp, Fintype.sum_prod_type]
  rfl

theorem sum_update_reindex {n : ℕ} (k : Fin n) (Φ : (Fin n → Fin 4) → Fin 4 → ℝ) :
    ∑ j : Fin n → Fin 4, ∑ τ : Fin 4, Φ (Function.update j k τ) (j k) = ∑ j, ∑ ν, Φ j ν := by
  let E : (Fin n → Fin 4) × Fin 4 ≃ (Fin n → Fin 4) × Fin 4 :=
    { toFun := fun p => (Function.update p.1 k p.2, p.1 k)
      invFun := fun p => (Function.update p.1 k p.2, p.1 k)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have h1 : ∑ j : Fin n → Fin 4, ∑ τ : Fin 4, Φ (Function.update j k τ) (j k)
      = ∑ p : (Fin n → Fin 4) × Fin 4, Φ (E p).1 (E p).2 :=
    (Fintype.sum_prod_type' (fun j τ => Φ (Function.update j k τ) (j k))).symm
  have h2 : ∑ j, ∑ ν, Φ j ν = ∑ p : (Fin n → Fin 4) × Fin 4, Φ p.1 p.2 := (Fintype.sum_prod_type' Φ).symm
  rw [h1, h2]
  exact E.sum_comp (fun p => Φ p.1 p.2)

theorem prod_update {n : ℕ} (F : Fin n → Fin 4 → ℝ) (j : Fin n → Fin 4) (k : Fin n) (τ : Fin 4) :
    ∏ l, F l (Function.update j k τ l) = F k τ * ∏ l ∈ univ.erase k, F l (j l) := by
  rw [← Finset.mul_prod_erase univ _ (mem_univ k), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]

section LawsN

variable {e : Pt ≃ Pt} (he : ContDiff ℝ 2 e) (he' : ContDiff ℝ 2 e.symm)
include he he'

/-- (*) for one component: Σ_τ {αβ, τ}′ K_{mτ} = Σ K_μα K_νβ {μν, m} + H_{mαβ}. -/
theorem chrK {g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ} (hg' : ∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z)))
    {y : Pt} (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) (hs : ∀ μ ν, g y μ ν = g y ν μ)
    (hd : (g y).det ≠ 0) (α β m : Fin 4) :
    ∑ τ, chr23 g' α β τ (e y) * jac e.symm (e y) m τ
      = ∑ μ, ∑ ν, jac e.symm (e y) μ α * jac e.symm (e y) ν β * chr23 g μ ν m y
        + pd (fun w => jac e.symm w m α) β (e y) := by
  have h := chr_law he he' hg' hg hs hd (Pi.single m 1) α β
  simpa [Pi.single_apply] using h

theorem T'_apply {n : ℕ} {T T' : Pt → Tensor n} (hT' : ∀ z, T' (e z) = covN (jac e z) (T z)) (w : Pt)
    (ι : Fin n → Fin 4) : T' w ι = ∑ j, (∏ k, jac e.symm w (j k) (ι k)) * T (e.symm w) j := by
  have h := congrFun (hT' (e.symm w)) ι
  rw [e.apply_symm_apply] at h
  rw [h, covN, ← jac_symm e he he' (e.symm w), e.apply_symm_apply]

theorem extN_law {n : ℕ} {g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ}
    (hg' : ∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z))) {T T' : Pt → Tensor n}
    (hT' : ∀ z, T' (e z) = covN (jac e z) (T z)) {y : Pt} (hT : ∀ i, DifferentiableAt ℝ (fun z => T z i) y)
    (hg : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) (hs : ∀ μ ν, g y μ ν = g y ν μ)
    (hd : (g y).det ≠ 0) : extN g' T' (e y) = covN (jac e y) (extN g T y) := by
  have hK := jac_entry_diff he'
  funext i
  -- the derivative term
  have hTc : ∀ j, DifferentiableAt ℝ (fun w => T (e.symm w) j) (e y) := fun j =>
    diff_comp_symm he' (f := fun z => T z j) (hT j)
  have hP : ∀ j : Fin n → Fin 4, DifferentiableAt ℝ (fun w => ∏ k, jac e.symm w (j k) (Fin.init i k)) (e y) :=
    fun j => (HasFDerivAt.finsetProd (u := univ) (g := fun k w => jac e.symm w (j k) (Fin.init i k))
      (fun k _ => (hK _ _ (e y)).hasFDerivAt)).differentiableAt
  have hA : pd (fun w => T' w (Fin.init i)) (i (Fin.last n)) (e y)
      = ∑ j, ((∏ l, jac e.symm (e y) (j l) (Fin.init i l))
          * ∑ γ, pd (fun z => T z j) γ y * jac e.symm (e y) γ (i (Fin.last n))
        + T y j * ∑ k, (∏ l ∈ univ.erase k, jac e.symm (e y) (j l) (Fin.init i l))
          * pd (fun w => jac e.symm w (j k) (Fin.init i k)) (i (Fin.last n)) (e y)) := by
    have hfun : (fun w => T' w (Fin.init i))
        = fun w => ∑ j, (∏ k, jac e.symm w (j k) (Fin.init i k)) * T (e.symm w) j :=
      funext fun w => T'_apply he he' hT' w _
    rw [hfun, pd_fsum (F := fun j w => (∏ k, jac e.symm w (j k) (Fin.init i k)) * T (e.symm w) j)
      (fun j => (hP j).mul (hTc j))]
    refine sum_congr rfl fun j _ => ?_
    rw [pd_mul (f := fun w => ∏ k, jac e.symm w (j k) (Fin.init i k)) (h := fun w => T (e.symm w) j) (hP j)
      (hTc j), pd_comp_symm he' (f := fun z => T z j) (hT j),
      pd_prod (F := fun k w => jac e.symm w (j k) (Fin.init i k)) (fun k => hK _ _ _), e.symm_apply_apply]
  -- the bracket terms
  have hB : ∀ k : Fin n, ∑ τ, chr23 g' (i (Fin.last n)) (i (Fin.castSucc k)) τ (e y)
        * T' (e y) (Function.update (Fin.init i) k τ)
      = ∑ j, T y j * (∏ l ∈ univ.erase k, jac e.symm (e y) (j l) (Fin.init i l))
        * (∑ μ, ∑ ν, jac e.symm (e y) μ (i (Fin.last n)) * jac e.symm (e y) ν (Fin.init i k)
            * chr23 g μ ν (j k) y
          + pd (fun w => jac e.symm w (j k) (i (Fin.last n))) (Fin.init i k) (e y)) := by
    intro k
    have hTe : ∀ τ, T' (e y) (Function.update (Fin.init i) k τ)
        = ∑ j, jac e.symm (e y) (j k) τ * (∏ l ∈ univ.erase k, jac e.symm (e y) (j l) (Fin.init i l)) * T y j := by
      intro τ
      rw [T'_apply he he' hT', e.symm_apply_apply]
      refine sum_congr rfl fun j _ => ?_
      rw [prod_update (fun l a => jac e.symm (e y) (j l) a)]
    simp only [hTe, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun j _ => ?_
    have hc := chrK he he' hg' hg hs hd (i (Fin.last n)) (Fin.init i k) (j k)
    have : ∑ τ, chr23 g' (i (Fin.last n)) (i (Fin.castSucc k)) τ (e y)
          * (jac e.symm (e y) (j k) τ * (∏ l ∈ univ.erase k, jac e.symm (e y) (j l) (Fin.init i l)) * T y j)
        = (∑ τ, chr23 g' (i (Fin.last n)) (Fin.init i k) τ (e y) * jac e.symm (e y) (j k) τ)
          * ((∏ l ∈ univ.erase k, jac e.symm (e y) (j l) (Fin.init i l)) * T y j) := by
      rw [Finset.sum_mul]
      exact sum_congr rfl fun τ _ => by simp only [Fin.init]; ring
    rw [this, hc]
    ring
  -- the law applied to the Erweiterung
  have hC : covN (jac e y) (extN g T y) i
      = ∑ ρ, ∑ j, (∏ l, jac e.symm (e y) (j l) (Fin.init i l)) * jac e.symm (e y) ρ (i (Fin.last n))
        * (pd (fun z => T z j) ρ y - ∑ k, ∑ τ, chr23 g ρ (j k) τ y * T y (Function.update j k τ)) := by
    rw [covN, ← jac_symm e he he' y, sum_snoc]
    refine sum_congr rfl fun ρ _ => sum_congr rfl fun j _ => ?_
    rw [Fin.prod_univ_castSucc]
    simp only [extN, Fin.init_snoc, Fin.snoc_last, Fin.snoc_castSucc, Fin.init]
  -- the three identities
  have e1 : ∑ j, (∏ l, jac e.symm (e y) (j l) (Fin.init i l))
        * ∑ γ, pd (fun z => T z j) γ y * jac e.symm (e y) γ (i (Fin.last n))
      = ∑ ρ, ∑ j, (∏ l, jac e.symm (e y) (j l) (Fin.init i l)) * jac e.symm (e y) ρ (i (Fin.last n))
        * pd (fun z => T z j) ρ y := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact sum_congr rfl fun ρ _ => sum_congr rfl fun j _ => by ring
  have hL : extN g' T' (e y) i = pd (fun w => T' w (Fin.init i)) (i (Fin.last n)) (e y)
      - ∑ k : Fin n, ∑ τ, chr23 g' (i (Fin.last n)) (i (Fin.castSucc k)) τ (e y)
        * T' (e y) (Function.update (Fin.init i) k τ) := rfl
  have e2 : ∑ j, T y j * ∑ k, (∏ l ∈ univ.erase k, jac e.symm (e y) (j l) (Fin.init i l))
          * pd (fun w => jac e.symm w (j k) (Fin.init i k)) (i (Fin.last n)) (e y)
      = ∑ k, ∑ j, (T y j * ∏ l ∈ univ.erase k, jac e.symm (e y) (j l) (Fin.init i l))
          * pd (fun w => jac e.symm w (j k) (i (Fin.last n))) (Fin.init i k) (e y) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => ?_
    rw [H_symm he' (e y) (j k) (i (Fin.last n)) (Fin.init i k)]
    ring
  have e3 : ∑ k, ∑ j, (T y j * ∏ l ∈ univ.erase k, jac e.symm (e y) (j l) (Fin.init i l))
          * ∑ μ, ∑ ν, jac e.symm (e y) μ (i (Fin.last n)) * jac e.symm (e y) ν (Fin.init i k)
            * chr23 g μ ν (j k) y
      = ∑ ρ, ∑ j, (∏ l, jac e.symm (e y) (j l) (Fin.init i l)) * jac e.symm (e y) ρ (i (Fin.last n))
          * ∑ k, ∑ τ, chr23 g ρ (j k) τ y * T y (Function.update j k τ) := by
    have hr : ∑ ρ, ∑ j, (∏ l, jac e.symm (e y) (j l) (Fin.init i l)) * jac e.symm (e y) ρ (i (Fin.last n))
          * ∑ k, ∑ τ, chr23 g ρ (j k) τ y * T y (Function.update j k τ)
        = ∑ k, ∑ j, ∑ τ, ∑ ρ, (∏ l, jac e.symm (e y) (j l) (Fin.init i l))
          * jac e.symm (e y) ρ (i (Fin.last n)) * (chr23 g ρ (j k) τ y * T y (Function.update j k τ)) := by
      simp only [Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      refine sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine sum_congr rfl fun k _ => ?_
      exact Finset.sum_comm
    rw [hr]
    refine sum_congr rfl fun k _ => ?_
    let Φ : (Fin n → Fin 4) → Fin 4 → ℝ := fun j ν =>
      (∏ l ∈ univ.erase k, jac e.symm (e y) (j l) (Fin.init i l)) * jac e.symm (e y) ν (Fin.init i k)
        * (∑ ρ, jac e.symm (e y) ρ (i (Fin.last n)) * chr23 g ρ ν (j k) y) * T y j
    calc ∑ j, (T y j * ∏ l ∈ univ.erase k, jac e.symm (e y) (j l) (Fin.init i l))
          * ∑ μ, ∑ ν, jac e.symm (e y) μ (i (Fin.last n)) * jac e.symm (e y) ν (Fin.init i k)
            * chr23 g μ ν (j k) y
        = ∑ j, ∑ ν, Φ j ν := by
          refine sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm]
          simp only [Φ, Finset.mul_sum, Finset.sum_mul]
          exact sum_congr rfl fun ν _ => sum_congr rfl fun μ _ => by ring
      _ = ∑ j, ∑ τ, Φ (Function.update j k τ) (j k) := (sum_update_reindex k Φ).symm
      _ = _ := by
          refine sum_congr rfl fun j _ => sum_congr rfl fun τ _ => ?_
          have hE : ∏ l ∈ univ.erase k, jac e.symm (e y) (Function.update j k τ l) (Fin.init i l)
              = ∏ l ∈ univ.erase k, jac e.symm (e y) (j l) (Fin.init i l) :=
            Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]
          have hPj : ∏ l, jac e.symm (e y) (j l) (Fin.init i l)
              = jac e.symm (e y) (j k) (Fin.init i k) * ∏ l ∈ univ.erase k, jac e.symm (e y) (j l) (Fin.init i l) :=
            (Finset.mul_prod_erase univ _ (mem_univ k)).symm
          simp only [Φ, hE, Function.update_self, hPj, Finset.mul_sum, Finset.sum_mul]
          exact sum_congr rfl fun ρ _ => by ring
  rw [hL, hA, hC]
  simp only [hB]
  simp only [Finset.sum_add_distrib, mul_add, Finset.sum_sub_distrib, mul_sub]
  linear_combination e1 + e2 - e3

end LawsN

/-! ## Small lemmas -/

theorem pd_coord' (x : Pt) (i c : Fin 4) : pd (fun y : Pt => y i) c x = if i = c then 1 else 0 := by
  simp only [pd]
  rw [(hasFDerivAt_apply i x).fderiv]
  simp [Pi.single_apply]

theorem pd_const' (r : ℝ) (c : Fin 4) (x : Pt) : pd (fun _ => r) c x = 0 := by
  simp [pd]

/-- {μν, τ} = {νμ, τ} at y where g is symmetric on an open set around y. -/
theorem chr23_symm {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} {y : Pt} (hU : IsOpen U) (hy : y ∈ U)
    (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) (μ ν τ : Fin 4) : chr23 g μ ν τ y = chr23 g ν μ τ y := by
  have hev : ∀ a b, (fun z => g z a b) =ᶠ[𝓝 y] fun z => g z b a := fun a b =>
    Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => hs z hz a b
  simp only [chr23, br]
  refine sum_congr rfl fun α _ => ?_
  rw [pd_eq_of_eventuallyEq (hev μ ν) α]
  ring

theorem A25_symm {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {φ : Pt → ℝ} {U : Set Pt} {y : Pt} (hU : IsOpen U)
    (hy : y ∈ U) (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) (hφ : ContDiffAt ℝ 2 φ y) (μ ν : Fin 4) :
    A25 g φ y μ ν = A25 g φ y ν μ := by
  simp only [A25, of_apply, pd2_comm hφ μ ν, chr23_symm hU hy hs μ ν]

/-- χ along a C² curve. -/
theorem chi_formula {φ : Pt → ℝ} {x : ℝ → Pt} {s : ℝ} (hx : ContDiff ℝ 2 x) (hφ : ContDiffAt ℝ 2 φ (x s)) :
    deriv (deriv (φ ∘ x)) s = ∑ μ, ∑ ν, pd2 φ μ ν (x s) * deriv x s μ * deriv x s ν
      + ∑ μ, pd φ μ (x s) * deriv (deriv x) s μ := by
  have hxd : ∀ t, DifferentiableAt ℝ x t := fun t => hx.differentiable (by norm_num) t
  have hv : HasDerivAt (deriv x) (deriv (deriv x) s) s :=
    ((deriv_C1 hx).differentiable (by norm_num) s).hasDerivAt
  have hvi : ∀ i, HasDerivAt (fun t => deriv x t i) (deriv (deriv x) s i) s := hasDerivAt_pi.mp hv
  -- near s, dφ/ds is ψ
  have hev : ∀ᶠ t in 𝓝 s, deriv (φ ∘ x) t = ∑ μ, pd φ μ (x t) * deriv x t μ := by
    have h1 : ∀ᶠ z in 𝓝 (x s), ContDiffAt ℝ 2 φ z := hφ.eventually (by simp)
    have h2 := (hx.continuous.tendsto s).eventually h1
    filter_upwards [h2] with t ht
    rw [fderiv_comp_deriv t (ht.differentiableAt (by norm_num)) (hxd t), fderiv_apply_sum]
    exact sum_congr rfl fun μ _ => mul_comm _ _
  have hψ : HasDerivAt (fun t => ∑ μ, pd φ μ (x t) * deriv x t μ)
      (∑ μ, ((∑ ν, deriv x s ν * pd (pd φ μ) ν (x s)) * deriv x s μ
        + pd φ μ (x s) * deriv (deriv x) s μ)) s := by
    apply HasDerivAt.fun_sum; intro μ _
    have hp : HasDerivAt (fun t => pd φ μ (x t)) (∑ ν, deriv x s ν * pd (pd φ μ) ν (x s)) s := by
      have := (differentiableAt_pd hφ μ).hasFDerivAt.comp_hasDerivAt s (hxd s).hasDerivAt
      rwa [fderiv_apply_sum] at this
    exact hp.mul (hvi μ)
  have hev' : deriv (φ ∘ x) =ᶠ[𝓝 s] fun t => ∑ μ, pd φ μ (x t) * deriv x t μ := hev
  rw [hev'.deriv_eq, hψ.deriv]
  simp only [pd2, Finset.sum_add_distrib, Finset.sum_mul]
  congr 1
  exact sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => by ring

/-! ## The Props -/

theorem eqSatz : EqSatz := by
  intro g g' e φ φ' he he' hg' hφ' c hc s0 s
  have hJ := det_jac_ne e he he'
  refine ⟨len_coord_inv e g' c s0 s fun l _ => ⟨hc l, he.differentiable (by norm_num) _, hJ _, hg' _⟩,
    dsdl_inv e g' c s (hc s) (he.differentiable (by norm_num) _) (hJ _) (hg' _), ?_⟩
  have : φ' ∘ (e ∘ c) = φ ∘ c := funext fun l => hφ' (c l)
  rw [this]

theorem eqDphiDs : EqDphiDs := by
  intro φ x s hx hφ
  rw [fderiv_comp_deriv s hφ hx, fderiv_apply_sum]
  exact sum_congr rfl fun μ _ => mul_comm _ _

theorem eqPsiInv : EqPsiInv := by
  intro e φ φ' y he he' hφ' hφ v
  have hKJ := jac_symm_mul he he' y
  have h1 : ∀ μ, pd φ' μ (e y) = ∑ a, jac e.symm (e y) a μ * pd φ a y := fun μ => pd_scalar he' hφ' hφ μ
  simp only [h1, contra1]
  have hv : ∀ a, ∑ μ, jac e.symm (e y) a μ * ∑ b, jac e y μ b * v b = v a := by
    intro a
    have := congrFun (mulVec_mulVec v (jac e.symm (e y)) (jac e y)) a
    rw [hKJ, one_mulVec] at this
    simpa [mulVec, dotProduct] using this
  calc ∑ μ, (∑ a, jac e.symm (e y) a μ * pd φ a y) * ∑ b, jac e y μ b * v b
      = ∑ a, pd φ a y * ∑ μ, jac e.symm (e y) a μ * ∑ b, jac e y μ b * v b := by
        simp only [Finset.sum_mul]
        conv_lhs => rw [Finset.sum_comm]
        refine sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        exact sum_congr rfl fun μ _ => by ring
    _ = _ := by simp only [hv]

theorem eq24 : Eq24 := fun _ _ _ _ he he' hφ' hφ => grad_law he he' hφ' hφ

theorem eqChi : EqChi := fun _ _ _ hx hφ => chi_formula hx hφ

theorem eqChiGeodesic : EqChiGeodesic := by
  intro g φ x s hx hφ hgeo
  have hacc : ∀ τ, deriv (deriv x) s τ
      = -∑ μ, ∑ ν, chr23 g μ ν τ (x s) * deriv x s μ * deriv x s ν := fun τ => by linarith [hgeo τ]
  rw [chi_formula hx hφ]
  simp only [hacc, A25, of_apply, Fin.sum_univ_four]
  ring

theorem eqSym25 : EqSym25 := fun _ _ _ _ hU hy hs hφ μ ν =>
  ⟨fun τ => chr23_symm hU hy hs μ ν τ, A25_symm hU hy hs hφ μ ν⟩

theorem eqDirectionsControl : EqDirectionsControl := by
  intro x s c hx
  have hw : wsq flatMetric x s = -c ^ 2 := by
    simp only [wsq, hx, quad, flatMetric, Fin.sum_univ_four, diagonal_apply, Pi.smul_apply,
      Pi.single_apply, smul_eq_mul]
    simp
    ring
  rw [dsdl, hw, Real.sqrt_eq_zero_of_nonpos (by nlinarith [sq_nonneg c])]
  norm_num

theorem eq25 : Eq25 := fun _ _ _ _ _ _ he he' hg' hφ' hφ hg hs hd σ τ =>
  A25_law he he' hg' hφ' hφ hg hs hd σ τ

theorem eq26 : Eq26 := fun _ _ _ _ _ y he he' hg' hA' hA hg hs hd σ τ =>
  ext1_law he he' hg' (eventually_cov1 he he' hA' y) hA hg hs hd σ τ

theorem eqExtN : EqExtN := fun _ _ _ _ _ _ _ he he' hg' hT' hT hg hs hd =>
  extN_law he he' hg' hT' hT hg hs hd

theorem eqSmuRep : EqSmuRep := by
  intro A y; funext μ
  simp [Smu, pd_coord']

theorem eqSmuCov : EqSmuCov := by
  intro e ψ φ ψ' φ' y he he' hψ' hφ' hφ
  have h1 : ∀ k μ, ψ' k (e y) * pd (φ' k) μ (e y)
      = ∑ ν, jac e.symm (e y) ν μ * (ψ k y * pd (φ k) ν y) := by
    intro k μ
    rw [hψ' k y, pd_scalar he' (hφ' k) (hφ k) μ, Finset.mul_sum]
    exact sum_congr rfl fun ν _ => by ring
  refine ⟨fun k => ?_, ?_⟩
  · funext μ; rw [h1, cov1, ← jac_symm e he he' y]
  · funext μ
    simp only [Smu, h1, cov1, ← jac_symm e he he' y, Finset.mul_sum]
    rw [Finset.sum_comm]

theorem eqFootnote : EqFootnote := by
  refine ⟨fun r μ ν => ?_, fun r μ ν => ?_, fun A => ?_⟩
  · by_cases h : μ = 0 <;> simp [prod2, Pi.single_apply, h]
  · by_cases h : ν = 0 <;> simp [prod2, Pi.single_apply, h]
  · ext μ ν
    simp [prod2, Matrix.sum_apply, Pi.single_apply]

theorem eq27Product : Eq27Product := by
  intro g A B y hA hB μ ν σ
  simp only [ext2, ext1b, prod2, of_apply]
  rw [pd_mul (f := fun z => A z μ) (h := fun z => B z ν) (hA μ) (hB ν)]
  simp only [Finset.sum_mul, Finset.mul_sum, mul_sub, sub_mul]
  have : ∀ τ, chr23 g σ ν τ y * (A y μ * B y τ) = A y μ * (chr23 g σ ν τ y * B y τ) := fun τ => by ring
  simp only [this]
  have : ∀ τ, chr23 g σ μ τ y * (A y τ * B y ν) = chr23 g σ μ τ y * A y τ * B y ν := fun τ => by ring
  simp only [this]
  ring

theorem eq_vec3 (i : Fin 3 → Fin 4) : i = ![i 0, i 1, i 2] := by
  ext k; fin_cases k <;> rfl

theorem extN_two (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (A : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (μ ν σ : Fin 4) :
    extN g (fun z i => A z (i 0) (i 1)) y ![μ, ν, σ] = ext2 g A y μ ν σ := by
  simp [extN, ext2, Fin.sum_univ_two, Fin.init, Function.update_apply]
  ring

theorem extN_one (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (A : Pt → Fin 4 → ℝ) (y : Pt) (μ ν : Fin 4) :
    extN g (fun z i => A z (i 0)) y ![μ, ν] = ext1b g A y μ ν := by
  simp [extN, ext1b, Fin.init, Function.update_apply]

theorem eqSpecialCases : EqSpecialCases := by
  refine ⟨extN_two, extN_one, fun g A U y hU hy hs => ?_, fun g φ y σ => ?_⟩
  · ext μ ν
    simp only [ext1b, ext1, of_apply]
    refine congrArg₂ (· - ·) rfl ?_
    exact sum_congr rfl fun τ _ => by rw [chr23_symm hU hy hs ν μ τ]
  · simp [extN, grad]

theorem eq27 : Eq27 := by
  intro g g' e A A' y he he' hg' hA' hA hg hs hd μ ν σ
  have hT' : ∀ z, (fun i : Fin 2 → Fin 4 => A' (e z) (i 0) (i 1)) = covN (jac e z) (fun i => A z (i 0) (i 1)) := by
    intro z; funext i
    rw [eq_vec2 i]
    rw [((eq9Rank1 (jac e z)).2 (A z) (i 0) (i 1)).2, hA' z]
    simp
  have h := congrFun (extN_law he he' hg' (T := fun z i => A z (i 0) (i 1)) (T' := fun z i => A' z (i 0) (i 1))
    hT' (fun i => hA (i 0) (i 1)) hg hs hd) ![μ, ν, σ]
  rw [extN_two] at h
  rw [h]
  congr 1
  funext i
  rw [eq_vec3 i, extN_two]
  simp

theorem eq26Linear : Eq26Linear := by
  refine ⟨fun g m F y hF => ?_, fun g c A y hA => ?_, fun J m X σ τ => ?_⟩
  · ext μ ν
    simp only [ext1, of_apply, Matrix.sum_apply]
    rw [pd_fsum (F := fun k z => F k z μ) (fun k => hF k μ)]
    simp only [Finset.mul_sum, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun τ k => chr23 g μ ν τ y * F k y τ)]
  · ext μ ν
    simp only [ext1, of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Einstein1915.Nov4.pd_const_mul (hA μ) c ν, mul_sub, Finset.mul_sum]
    congr 1
    exact sum_congr rfl fun τ _ => by ring
  · simp only [cov2, Matrix.sum_apply, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm]
    refine sum_congr rfl fun μ _ => ?_
    conv_rhs => rw [Finset.sum_comm]

theorem eq27Linear : Eq27Linear := by
  refine ⟨fun g m F y hF μ ν σ => ?_, fun g c A y hA μ ν σ => ?_⟩
  · simp only [ext2, Matrix.sum_apply]
    rw [pd_fsum (F := fun k z => F k z μ ν) (fun k => hF k μ ν)]
    simp only [Finset.mul_sum, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun τ k => chr23 g σ μ τ y * F k y τ ν),
      Finset.sum_comm (f := fun τ k => chr23 g σ ν τ y * F k y μ τ)]
  · simp only [ext2, Matrix.smul_apply, smul_eq_mul]
    rw [Einstein1915.Nov4.pd_const_mul (hA μ ν) c σ, mul_sub, mul_sub, Finset.mul_sum, Finset.mul_sum]
    refine congrArg₂ (· - ·) (congrArg₂ (· - ·) rfl ?_) ?_
    · exact sum_congr rfl fun τ _ => by ring
    · exact sum_congr rfl fun τ _ => by ring

theorem chr23_flat (μ ν τ : Fin 4) (y : Pt) : chr23 flatMetric μ ν τ y = 0 := by
  simp [chr23, br, flatMetric, pd_const']

theorem pd_coord_fun (i c : Fin 4) : pd (fun y : Pt => y i) c = fun _ => if i = c then 1 else 0 :=
  funext fun x => pd_coord' x i c

theorem eqPsiPhi : EqPsiPhi := by
  refine ⟨fun g ψ φ y hψ hφ μ ν => ?_, fun g ψ φ U y hU hy hs hψ hφ μ ν => ?_, fun y => ?_⟩
  · simp only [ext1, A25, of_apply, pd2]
    rw [pd_mul hψ (differentiableAt_pd hφ μ)]
    simp only [mul_sub, Finset.mul_sum]
    have : ∀ τ, chr23 g μ ν τ y * (ψ y * pd φ τ y) = ψ y * (chr23 g μ ν τ y * pd φ τ y) := fun τ => by ring
    simp only [this]
    ring
  · have ha : ∀ a b, ext1 g (fun z μ => ψ z * pd φ μ z) y a b = ψ y * A25 g φ y a b + pd ψ b y * pd φ a y := by
      intro a b
      simp only [ext1, A25, of_apply, pd2]
      rw [pd_mul hψ (differentiableAt_pd hφ a)]
      simp only [mul_sub, Finset.mul_sum]
      have : ∀ τ, chr23 g a b τ y * (ψ y * pd φ τ y) = ψ y * (chr23 g a b τ y * pd φ τ y) := fun τ => by ring
      simp only [this]
      ring
    rw [ha, A25_symm hU hy hs hφ ν μ]
  · simp only [A25, ext1, of_apply, pd2, chr23_flat, zero_mul, Finset.sum_const_zero, sub_zero,
      pd_coord_fun, pd_coord']
    simp [pd_const', pd_coord']

theorem eqNotGradient : EqNotGradient := by
  rintro y ⟨φ, hφ, hev⟩
  have h0 : pd φ 0 =ᶠ[𝓝 y] fun z => -z 1 := hev.mono fun z hz => by
    have := hz 0; simp at this; exact this.symm
  have h1 : pd φ 1 =ᶠ[𝓝 y] fun z => z 0 := hev.mono fun z hz => by
    have := hz 1; simp at this; exact this.symm
  have c := pd2_comm hφ 0 1
  simp only [pd2] at c
  rw [pd_eq_of_eventuallyEq h0, pd_eq_of_eventuallyEq h1, Einstein1915.Nov4.pd_neg, pd_coord', pd_coord'] at c
  norm_num at c

theorem bend_apply (x : Pt) : bend x = Function.update x 1 (x 1 + x 0 ^ 2) := rfl
theorem bend_symm_apply (x : Pt) : bend.symm x = Function.update x 1 (x 1 - x 0 ^ 2) := rfl

theorem eqHessNotTensor : EqHessNotTensor := by
  have hcd : ∀ (f : Pt → ℝ), ContDiff ℝ 2 f → ContDiff ℝ 2 (fun x : Pt => Function.update x 1 (f x)) := by
    intro f hf
    refine contDiff_pi.mpr fun i => ?_
    by_cases h : i = 1
    · subst h; simpa using hf
    · simp only [Function.update_of_ne h]; fun_prop
  have hpd1 : ∀ w : Pt, pd (fun x : Pt => x 1 - x 0 ^ 2) 0 w = -2 * w 0 := by
    intro w
    have hsq : (fun x : Pt => x 0 ^ 2) = fun x => x 0 * x 0 := funext fun x => sq (x 0)
    rw [pd_sub (differentiableAt_apply _ _) (by fun_prop), hsq,
      pd_mul (f := fun x : Pt => x 0) (h := fun x : Pt => x 0) (differentiableAt_apply _ _)
        (differentiableAt_apply _ _), pd_coord', pd_coord']
    norm_num; ring
  have hsym : ∀ x : Pt, bend.symm x 1 = x 1 - x 0 ^ 2 := fun x => by simp [bend_symm_apply]
  have hfun : (fun x : Pt => bend.symm x 1) = fun x => x 1 - x 0 ^ 2 := funext hsym
  refine ⟨hcd _ (by fun_prop), hcd _ (by fun_prop), fun z => by simp, fun y => ?_⟩
  have hz : ∀ μ ν, pd2 (fun x : Pt => x 1) μ ν y = 0 := by
    intro μ ν; simp only [pd2, pd_coord_fun, pd_const']
  have hm : pd2 (fun x => bend.symm x 1) 0 0 (bend y) = -2 := by
    rw [pd2, hfun, show pd (fun x : Pt => x 1 - x 0 ^ 2) 0 = fun w => -2 * w 0 from funext hpd1,
      Einstein1915.Nov4.pd_const_mul (differentiableAt_apply _ _), pd_coord']
    norm_num
  refine ⟨hz, hm, ?_⟩
  rw [hm]
  simp [cov2, hz]

theorem eq25FromQuadratic : Eq25FromQuadratic := by
  intro J G A A' hJ hA hA' ⟨v₀, hv₀⟩ hq
  have hlin : ∀ (v w : Fin 4 → ℝ) (t : ℝ), contra1 J (v + t • w) = contra1 J v + t • contra1 J w := by
    intro v w t; funext σ
    simp only [contra1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
      Finset.mul_sum]
    congr 1
    exact sum_congr rfl fun ν _ => by ring
  have hsm : ∀ (v : Fin 4 → ℝ) (t : ℝ), contra1 J (t • v) = t • contra1 J v := by
    intro v t; funext σ
    simp only [contra1, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact sum_congr rfl fun ν _ => by ring
  -- B vanishes on the open cone
  have hcone : ∀ v, 0 < quad G v → quad A' (contra1 J v) = quad A v := by
    intro v hv
    set r := Real.sqrt (quad G v) with hr
    have hr0 : 0 < r := Real.sqrt_pos.mpr hv
    have hu : quad G (r⁻¹ • v) = 1 := by
      rw [quad_smul, inv_pow, hr, Real.sq_sqrt hv.le, inv_mul_cancel₀ hv.ne']
    have := hq _ hu
    rw [hsm, quad_smul, quad_smul] at this
    have hne : (r⁻¹) ^ 2 ≠ 0 := by positivity
    exact mul_left_cancel₀ hne this
  -- polarization from the cone
  have hpol : ∀ (M : Matrix (Fin 4) (Fin 4) ℝ) (v w : Fin 4 → ℝ) (t : ℝ),
      quad M (v + t • w) + quad M (v + (-t) • w) - 2 * quad M v = 2 * t ^ 2 * quad M w := by
    intro M v w t
    simp only [quad, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_four]
    ring
  have hall : ∀ w, quad A' (contra1 J w) = quad A w := by
    intro w
    have hc : Continuous fun t : ℝ => quad G (v₀ + t • w) := by
      simp only [quad, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop
    have h0 : 0 < quad G (v₀ + (0 : ℝ) • w) := by simpa using hv₀
    have hev := (hc.tendsto 0).eventually (lt_mem_nhds h0)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
    set t := ε / 2 with ht
    have ht0 : t ≠ 0 := by positivity
    have hp : 0 < quad G (v₀ + t • w) := hball (by rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]; linarith)
    have hm : 0 < quad G (v₀ + (-t) • w) :=
      hball (by rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos (by positivity)]; linarith)
    have e1 := hcone _ hp
    have e2 := hcone _ hm
    have e0 := hcone _ hv₀
    rw [hlin] at e1 e2
    have p1 := hpol A' (contra1 J v₀) (contra1 J w) t
    have p2 := hpol A v₀ w t
    have : 2 * t ^ 2 * quad A' (contra1 J w) = 2 * t ^ 2 * quad A w := by
      rw [← p1, ← p2, e1, e2, e0]
    have hne : 2 * t ^ 2 ≠ 0 := by positivity
    exact mul_left_cancel₀ hne this
  exact eq786SymmetricForm J hJ A A' hA hA' hall


/-- g′ is symmetric on the image e(U) = e⁻¹⁻¹(U) where g is symmetric on U. -/
theorem g'_symm_on {g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ} {e : Pt ≃ Pt}
    (hg' : ∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z))) {U : Set Pt}
    (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) : ∀ w ∈ e.symm ⁻¹' U, ∀ μ ν, g' w μ ν = g' w ν μ := by
  intro w hw μ ν
  have h := hg' (e.symm w)
  rw [e.apply_symm_apply] at h
  simp only [h, of_apply]
  exact ((eq14Invariant.1 (jac e (e.symm w)) (g (e.symm w)) (hs _ hw)) μ ν).2

/-- dx′/ds = J dx/ds along a curve (the law (5a) of the tangent). -/
theorem deriv_comp_contra1 (e : Pt → Pt) (c : ℝ → Pt) (l : ℝ) (hc : DifferentiableAt ℝ c l)
    (he : DifferentiableAt ℝ e (c l)) : deriv (e ∘ c) l = contra1 (jac e (c l)) (deriv c l) := by
  have hJ : (fderiv ℝ e (c l)) (deriv c l) = jac e (c l) *ᵥ deriv c l := by
    rw [← toMatrix'_fderiv e (c l) he, LinearMap.toMatrix'_mulVec]; rfl
  rw [fderiv_comp_deriv l he hc, hJ]
  funext σ
  simp [contra1, Matrix.mulVec, dotProduct]

/-- The image of a geodesic of g is a geodesic of g′: (22) ⟹ stationary (leg 25), stationary is coordinate-free
(leg 25), stationary ⟹ (22) of g′ on e(U). -/
theorem eqGeodesicImage : EqGeodesicImage := by
  intro g g' e U x l1 l2 he he' hg' hU hgC hs hdet hx hl hxU hgeo
  have hU'o : IsOpen (e.symm ⁻¹' U) := hU.preimage he'.continuous
  have hg'C : ∀ μ ν, ContDiffOn ℝ 1 (fun w => g' w μ ν) (e.symm ⁻¹' U) := by
    intro μ ν
    have hfun : (fun w => g' w μ ν)
        = fun w => ∑ a, ∑ b, jac e.symm w a μ * jac e.symm w b ν * g (e.symm w) a b :=
      funext fun w => g'_apply he he' hg' w μ ν
    rw [hfun]
    refine ContDiffOn.sum fun a _ => ContDiffOn.sum fun b _ => ?_
    refine ((jac_entry_contDiff he' a μ).contDiffOn.mul (jac_entry_contDiff he' b ν).contDiffOn).mul ?_
    exact (hgC a b).comp (he'.of_le (by norm_num)).contDiffOn (fun w hw => hw)
  have hdet' : ∀ w ∈ e.symm ⁻¹' U, (g' w).det ≠ 0 := by
    intro w hw
    have h := hg' (e.symm w)
    rw [e.apply_symm_apply] at h
    rw [h, det_cov2]
    exact mul_ne_zero (pow_ne_zero _ (det_inv_ne _ (det_jac_ne e he he' _))) (hdet _ hw)
  have hexU : ∀ s ∈ Set.Icc l1 l2, (e ∘ x) s ∈ e.symm ⁻¹' U := fun s hs' => by
    show e.symm (e (x s)) ∈ U
    rw [e.symm_apply_apply]; exact hxU s hs'
  have hds : ∀ s ∈ Set.Icc l1 l2, dsdl g' (e ∘ x) s = 1 := fun s hs' => by
    rw [dsdl_inv e g' x s (hx.differentiable (by norm_num) s) (he.differentiable (by norm_num) _)
      (det_jac_ne e he he' _) (hg' _)]
    exact (hgeo s hs').1
  have hst : Stationary g x l1 l2 :=
    (eqGeodesic g U x l1 l2 hU hgC hs hdet hx hl hxU fun s hs' => (hgeo s hs').1).mpr
      fun s hs' => (hgeo s hs').2
  have hst' := (stationary_coord_inv e he he' g' hg' x l1 l2).mp hst
  have h22 := (eqGeodesic g' (e.symm ⁻¹' U) (e ∘ x) l1 l2 hU'o hg'C (g'_symm_on hg' hs) hdet' (he.comp hx) hl
    hexU hds).mp hst'
  exact fun s hs' => ⟨hds s hs', h22 s hs'⟩


/-- The print's route to (25), not through `Eq25`: χ along the geodesic through y in direction v, its image in K′,
χ invariant, and § 7 on the open cone. -/
theorem eq25Route : Eq25Route := by
  intro g g' e φ φ' U y he he' hg' hφ' hU hy hgC hs hdet hφ hv₀ hgeo σ τ
  have hU'o : IsOpen (e.symm ⁻¹' U) := hU.preimage he'.continuous
  have hy' : e y ∈ e.symm ⁻¹' U := show e.symm (e y) ∈ U by rw [e.symm_apply_apply]; exact hy
  have hφ'fun : φ' = φ ∘ e.symm := funext fun w => by
    have := hφ' (e.symm w); rw [e.apply_symm_apply] at this; exact this
  have hφ'C : ContDiffAt ℝ 2 φ' (e y) := by
    rw [hφ'fun]
    have : ContDiffAt ℝ 2 φ (e.symm (e y)) := by rw [e.symm_apply_apply]; exact hφ
    exact this.comp (e y) he'.contDiffAt
  refine eq25FromQuadratic (jac e y) (g y) (A25 g φ y) (A25 g' φ' (e y)) (det_jac_ne e he he' y)
    (fun μ ν => A25_symm hU hy hs hφ μ ν) (fun μ ν => A25_symm hU'o hy' (g'_symm_on hg' hs) hφ'C μ ν) hv₀
    (fun v hv => ?_) σ τ
  obtain ⟨x, hx, hx0, hdx, ε, hε, hxε⟩ := hgeo v hv
  have hl : -ε < ε := by linarith
  have h0 : (0 : ℝ) ∈ Set.Icc (-ε) ε := ⟨by linarith, hε.le⟩
  have himg := eqGeodesicImage g g' e U x (-ε) ε he he' hg' hU hgC hs hdet hx hl (fun s hs' => (hxε s hs').1)
    (fun s hs' => (hxε s hs').2) 0 h0
  have hχ := eqChiGeodesic g φ x 0 hx (by rw [hx0]; exact hφ) (hxε 0 h0).2.2
  have hχ' := eqChiGeodesic g' φ' (e ∘ x) 0 (he.comp hx) (by rw [Function.comp_apply, hx0]; exact hφ'C) himg.2
  have hcomp : φ' ∘ (e ∘ x) = φ ∘ x := funext fun s => hφ' (x s)
  have hd : deriv (e ∘ x) 0 = contra1 (jac e y) v := by
    rw [deriv_comp_contra1 e x 0 (hx.differentiable (by norm_num) 0) (he.differentiable (by norm_num) _), hx0, hdx]
  have e1 : deriv (deriv (φ ∘ x)) 0 = quad (A25 g φ y) v := by
    rw [hχ, hx0, hdx]; simp only [quad]
  have e2 : deriv (deriv (φ' ∘ (e ∘ x))) 0 = quad (A25 g' φ' (e y)) (contra1 (jac e y) v) := by
    rw [hχ', hd]; simp only [Function.comp_apply, hx0, quad]
  rw [← e1, ← e2, hcomp]

/-! ## Further lemmas -/

/-- On "frei wählbarem Verhältnis der Komponenten" (p. 793): in the field (4) a direction v is the velocity, up to a
factor, of a curve with real ds/dλ = 1 exactly when it is timelike, v₁² + v₂² + v₃² < v₄²; for the ratios (r₁ : r₂ : r₃
: 1) exactly when r₁² + r₂² + r₃² < 1. `EqDirectionsControl` is the case v = e₁. -/
theorem unit_direction_iff (v : Pt) :
    (∃ (x : ℝ → Pt) (s c : ℝ), deriv x s = c • v ∧ dsdl flatMetric x s = 1) ↔
      v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 < v 3 ^ 2 := by
  have hq : ∀ (z : Pt) (c : ℝ), quad (flatMetric z) (c • v) = c ^ 2 * (v 3 ^ 2 - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) := by
    intro z c
    simp [quad, flatMetric, Fin.sum_univ_four, diagonal_apply]
    ring
  constructor
  · rintro ⟨x, s, c, hx, h1⟩
    rw [dsdl, Real.sqrt_eq_one, wsq, hx, hq] at h1
    by_contra h
    have h' := not_lt.mp h
    nlinarith [sq_nonneg c]
  · intro h
    have hpos : 0 < v 3 ^ 2 - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by linarith
    set c := 1 / Real.sqrt (v 3 ^ 2 - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) with hc
    have hd : ∀ s, deriv (fun l : ℝ => l • (c • v)) s = c • v := fun s => by
      have := (hasDerivAt_id' s).smul_const (c • v)
      rw [one_smul] at this
      exact this.deriv
    refine ⟨fun l => l • (c • v), 0, c, hd 0, ?_⟩
    rw [dsdl, Real.sqrt_eq_one, wsq, hd, hq, hc, div_pow, one_pow, Real.sq_sqrt hpos.le]
    field_simp

/-- The same for the ratios (r₁ : r₂ : r₃ : 1). -/
theorem unit_ratio_iff (r : Fin 3 → ℝ) :
    (∃ (x : ℝ → Pt) (s c : ℝ), deriv x s = c • ![r 0, r 1, r 2, 1] ∧ dsdl flatMetric x s = 1) ↔
      r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 < 1 := by
  rw [unit_direction_iff]
  simp

/-- On `Eq26Linear`: (26) is linear over constants only. For a function f differentiable at y, (26) of f A is f
(26)(A) + ∂f/∂x_ν A_μ. -/
theorem ext1_mul (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (f : Pt → ℝ) (A : Pt → Fin 4 → ℝ) (y : Pt)
    (hf : DifferentiableAt ℝ f y) (hA : ∀ μ, DifferentiableAt ℝ (fun z => A z μ) y) (μ ν : Fin 4) :
    ext1 g (fun z μ => f z * A z μ) y μ ν = f y * ext1 g A y μ ν + pd f ν y * A y μ := by
  simp only [ext1, of_apply]
  rw [pd_mul hf (hA μ)]
  simp only [mul_sub, Finset.mul_sum]
  have : ∀ τ, chr23 g μ ν τ y * (f y * A y τ) = f y * (chr23 g μ ν τ y * A y τ) := fun τ => by ring
  simp only [this]
  ring

/-- For `Eq25FromQuadratic`: without a vector of positive G(v, v) the test is empty. G = −1, J = 1, A = 0, A′ = 1: no v
has G(v, v) = 1, and A′ ≠ the law (11) of A. -/
theorem quadratic_needs_pos : ¬ ∀ J G A A' : Matrix (Fin 4) (Fin 4) ℝ, J.det ≠ 0 → (∀ μ ν, A μ ν = A ν μ) →
    (∀ σ τ, A' σ τ = A' τ σ) → (∀ v, quad G v = 1 → quad A' (contra1 J v) = quad A v) →
    ∀ σ τ, A' σ τ = cov2 J A σ τ := by
  intro h
  have htest : ∀ v, quad (-1 : Matrix (Fin 4) (Fin 4) ℝ) v = 1 →
      quad (1 : Matrix (Fin 4) (Fin 4) ℝ) (contra1 1 v) = quad 0 v := by
    intro v hv
    exfalso
    have : quad (-1 : Matrix (Fin 4) (Fin 4) ℝ) v = -(v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2) := by
      simp [quad, Fin.sum_univ_four, Matrix.one_apply]; ring
    nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2), sq_nonneg (v 3)]
  have := h 1 (-1) 0 1 (by simp) (fun _ _ => rfl) (fun σ τ => by simp [Matrix.one_apply, eq_comm]) htest 0 0
  simp [cov2] at this

/-- Without det J ≠ 0: J = 0, G = 1, A = 0, A′ = 1 meet every test (both sides 0), and A′ ≠ the law (11) of A. -/
theorem quadratic_needs_det : ¬ ∀ J G A A' : Matrix (Fin 4) (Fin 4) ℝ, (∀ μ ν, A μ ν = A ν μ) →
    (∀ σ τ, A' σ τ = A' τ σ) → (∃ v₀, 0 < quad G v₀) → (∀ v, quad G v = 1 → quad A' (contra1 J v) = quad A v) →
    ∀ σ τ, A' σ τ = cov2 J A σ τ := by
  intro h
  have hpos : ∃ v₀, 0 < quad (1 : Matrix (Fin 4) (Fin 4) ℝ) v₀ :=
    ⟨Pi.single 0 1, by simp [quad, Matrix.one_apply, Pi.single_apply]⟩
  have htest : ∀ v, quad (1 : Matrix (Fin 4) (Fin 4) ℝ) v = 1 →
      quad (1 : Matrix (Fin 4) (Fin 4) ℝ) (contra1 0 v) = quad 0 v := fun v _ => by
    simp [quad, contra1]
  have := h 0 1 0 1 (fun _ _ => rfl) (fun σ τ => by simp [Matrix.one_apply, eq_comm]) hpos htest 0 0
  simp [cov2] at this

/-- Without the symmetry of A′, or of A: S with S₁₂ = 1, S₂₁ = −1 (else 0) has S(v, v) = 0 for every v, so J = G = 1
with (A, A′) = (0, S) or (S, 0) meets every test, and A′ ≠ the law (11) of A at (1, 2). -/
theorem quadratic_needs_symm :
    (¬ ∀ J G A A' : Matrix (Fin 4) (Fin 4) ℝ, J.det ≠ 0 → (∀ μ ν, A μ ν = A ν μ) → (∃ v₀, 0 < quad G v₀) →
      (∀ v, quad G v = 1 → quad A' (contra1 J v) = quad A v) → ∀ σ τ, A' σ τ = cov2 J A σ τ) ∧
    (¬ ∀ J G A A' : Matrix (Fin 4) (Fin 4) ℝ, J.det ≠ 0 → (∀ σ τ, A' σ τ = A' τ σ) → (∃ v₀, 0 < quad G v₀) →
      (∀ v, quad G v = 1 → quad A' (contra1 J v) = quad A v) → ∀ σ τ, A' σ τ = cov2 J A σ τ) := by
  set S : Matrix (Fin 4) (Fin 4) ℝ := !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 0; 0, 0, 0, 0] with hS
  have hqS : ∀ v, quad S v = 0 := fun v => by simp [quad, hS, Fin.sum_univ_four]; ring
  have hc1 : ∀ v, contra1 1 v = v := fun v => by funext σ; simp [contra1, Matrix.one_apply]
  have hpos : ∃ v₀, 0 < quad (1 : Matrix (Fin 4) (Fin 4) ℝ) v₀ :=
    ⟨Pi.single 0 1, by simp [quad, Matrix.one_apply, Pi.single_apply]⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have htest : ∀ v, quad (1 : Matrix (Fin 4) (Fin 4) ℝ) v = 1 → quad S (contra1 1 v) = quad 0 v := fun v _ => by
      rw [hc1, hqS]; simp [quad]
    have := h 1 1 0 S (by simp) (fun _ _ => rfl) hpos htest 0 1
    simp [cov2, hS] at this
  · have htest : ∀ v, quad (1 : Matrix (Fin 4) (Fin 4) ℝ) v = 1 → quad 0 (contra1 1 v) = quad S v := fun v _ => by
      rw [hqS]; simp [quad]
    have := h 1 1 S 0 (by simp) (fun _ _ => rfl) hpos htest 0 1
    simp [cov2, hS, Matrix.one_apply] at this

/-- g^{μν} is 0 where det g = 0 (Lean's convention: the minors divided by 0). -/
theorem gup_det_zero (M : Matrix (Fin 4) (Fin 4) ℝ) (hM : M.det = 0) : gup M = 0 := by
  ext μ ν; simp [gup, hM]

/-- `Eq25` fails without det g ≠ 0 at y. For the constant field G = diag(1, 0, 1, 1), `bend` and φ = x₂ (φ′ = x′₂ −
x′₁²), g^{μν} is 0 on both sides, so (25) is the matrix of second derivatives: 0 in K, −2 at (1, 1) in K′
(`eqHessNotTensor`). G is constant, symmetric and has g(v, v) > 0 for v = e₁. -/
theorem eq25_needs_det : ¬ ∀ (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (e : Pt ≃ Pt) (φ φ' : Pt → ℝ) (y : Pt),
    ContDiff ℝ 2 e → ContDiff ℝ 2 e.symm → (∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z))) →
    (∀ z, φ' (e z) = φ z) → ContDiffAt ℝ 2 φ y → (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) →
    (∀ μ ν, g y μ ν = g y ν μ) → ∀ σ τ, A25 g' φ' (e y) σ τ = cov2 (jac e y) (A25 g φ y) σ τ := by
  intro h
  obtain ⟨hb, hb', hφ', hfor⟩ := eqHessNotTensor
  set G : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 0, 1, 1] with hG
  have hGd : G.det = 0 := by simp [hG, det_diagonal, Fin.prod_univ_four]
  set g' : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun w => Matrix.of (cov2 (jac bend (bend.symm w)) G) with hg'def
  have hg' : ∀ z, g' (bend z) = Matrix.of (cov2 (jac bend z) ((fun _ => G) z)) := fun z => by
    simp only [hg'def, Equiv.symm_apply_apply]
  have hchr' : ∀ μ ν τ, chr23 g' μ ν τ (bend 0) = 0 := by
    intro μ ν τ
    have : (g' (bend 0)).det = 0 := by rw [hg', det_cov2, hGd, mul_zero]
    simp [chr23, gup_det_zero _ this]
  have hchr : ∀ μ ν τ, chr23 (fun _ => G) μ ν τ 0 = 0 := by
    intro μ ν τ; simp [chr23, gup_det_zero _ hGd]
  have := h (fun _ => G) g' bend (fun x => x 1) (fun x => bend.symm x 1) 0 hb hb' hg' hφ' (by fun_prop)
    (fun _ _ => differentiableAt_const _) (fun μ ν => by
      by_cases hμν : μ = ν
      · subst hμν; rfl
      · simp [hG, hμν, Ne.symm hμν]) 0 0
  obtain ⟨hz, hm, -⟩ := hfor 0
  simp only [A25, of_apply, hchr', hchr, zero_mul, Finset.sum_const_zero, sub_zero, hm] at this
  simp [cov2, hz] at this

/-- Symmetry of g at y does not make the two bracket orders agree, nor (25) symmetric. For g = 1 + x₁ E₁₂ (g₁₂ = x₁,
else the unit matrix; symmetric at 0, det 1 there), {12, 1} = −½ and {21, 1} = 0 at 0, so for the constant field A = e₁,
(26) as printed and with the bracket of p. 795 differ at (1, 2), and (25) of φ = x₁ is not symmetric there: `EqSym25`
and the third part of `EqSpecialCases` need the symmetry of g near y. -/
theorem bracket_orders_differ : ∃ g : Pt → Matrix (Fin 4) (Fin 4) ℝ, (∀ μ ν, g 0 μ ν = g 0 ν μ) ∧ (g 0).det ≠ 0 ∧
    (∀ μ ν, ContDiff ℝ 2 (fun z => g z μ ν)) ∧
    ext1 g (fun _ => Pi.single 0 1) 0 0 1 = 1 / 2 ∧ ext1b g (fun _ => Pi.single 0 1) 0 0 1 = 0 ∧
    A25 g (fun z => z 0) 0 0 1 = 1 / 2 ∧ A25 g (fun z => z 0) 0 1 0 = 0 := by
  set g : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun z => !![1, z 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] with hg
  have hg0 : g 0 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hg]
  have hpd : ∀ μ ν c, pd (fun z => g z μ ν) c 0 = if μ = 0 ∧ ν = 1 ∧ c = 0 then 1 else 0 := by
    intro μ ν c
    by_cases h : μ = 0 ∧ ν = 1
    · obtain ⟨rfl, rfl⟩ := h
      have he : (fun z => g z 0 1) = fun z : Pt => z 0 := by funext z; simp [hg]
      rw [he, pd_coord']
      by_cases hc : c = 0 <;> simp [hc, eq_comm]
    · have he : (fun z => g z μ ν) = fun _ => g 0 μ ν := by
        funext z
        fin_cases μ <;> fin_cases ν <;> simp_all
      have h' : ¬(μ = 0 ∧ ν = 1 ∧ c = 0) := fun h' => h ⟨h'.1, h'.2.1⟩
      rw [he, pd_const']
      simp [h']
  have hchr : ∀ μ ν τ, chr23 g μ ν τ 0 = br g μ ν τ 0 := by
    intro μ ν τ
    simp [chr23, hg0, gup_apply, Matrix.one_apply]
  have h010 : chr23 g 0 1 0 0 = -1 / 2 := by
    rw [hchr]; simp [br, hpd]; norm_num
  have h100 : chr23 g 1 0 0 0 = 0 := by
    rw [hchr]; simp [br, hpd]
  have hext : ∀ μ ν, ext1 g (fun _ => Pi.single 0 1) 0 μ ν = -chr23 g μ ν 0 0 := by
    intro μ ν
    simp [ext1, pd_const', Pi.single_apply]
  have hextb : ∀ μ ν, ext1b g (fun _ => Pi.single 0 1) 0 μ ν = -chr23 g ν μ 0 0 := by
    intro μ ν
    simp [ext1b, pd_const', Pi.single_apply]
  have hA : ∀ μ ν, A25 g (fun z => z 0) 0 μ ν = -chr23 g μ ν 0 0 := by
    intro μ ν
    simp [A25, pd2, pd_coord_fun, pd_const', pd_coord']
  refine ⟨g, fun μ ν => by rw [hg0]; simp [Matrix.one_apply, eq_comm], by rw [hg0]; simp, fun μ ν => ?_,
    by rw [hext, h010]; norm_num, by rw [hextb, h100]; norm_num, by rw [hA, h010]; norm_num,
    by rw [hA, h100]; norm_num⟩
  fin_cases μ <;> fin_cases ν <;> simp [hg] <;> fun_prop

theorem bend_zero : bend 0 = 0 := by
  funext i; simp [bend_apply]

/-- The Jacobian of x = bend⁻¹(x′): the unit matrix with ∂x₂/∂x′₁ = −2x′₁. -/
theorem jac_bend_symm (w : Pt) (μ a : Fin 4) :
    jac bend.symm w μ a = (if μ = a then 1 else 0) - (if μ = 1 ∧ a = 0 then 2 * w 0 else 0) := by
  simp only [jac, of_apply]
  by_cases hμ : μ = 1
  · subst hμ
    have hfun : (fun z : Pt => bend.symm z 1) = fun z => z 1 - z 0 * z 0 :=
      funext fun z => by simp [bend_symm_apply, sq]
    rw [hfun, pd_sub (f := fun z : Pt => z 1) (h := fun z : Pt => z 0 * z 0) (differentiableAt_apply _ _)
        (by fun_prop),
      pd_mul (f := fun z : Pt => z 0) (h := fun z : Pt => z 0) (differentiableAt_apply _ _)
        (differentiableAt_apply _ _), pd_coord', pd_coord']
    fin_cases a <;> simp
    ring
  · have hfun : (fun z : Pt => bend.symm z μ) = fun z => z μ := funext fun z => by simp [bend_symm_apply, hμ]
    rw [hfun, pd_coord']
    simp [hμ]

/-- Its derivatives H_{μαβ}: −2 for (μ, α, β) = (2, 1, 1), else 0. -/
theorem pd_jac_bend_symm (w : Pt) (μ a ρ : Fin 4) :
    pd (fun w => jac bend.symm w μ a) ρ w = if μ = 1 ∧ a = 0 ∧ ρ = 0 then -2 else 0 := by
  have hfun : (fun w => jac bend.symm w μ a)
      = fun w : Pt => (if μ = a then 1 else 0) - (if μ = 1 ∧ a = 0 then 2 else 0) * w 0 := by
    funext w; rw [jac_bend_symm]; split_ifs <;> ring
  rw [hfun, pd_sub (differentiableAt_const _) ((differentiableAt_apply _ _).const_mul _), pd_const',
    Einstein1915.Nov4.pd_const_mul (f := fun w : Pt => w 0) (differentiableAt_apply _ _), pd_coord']
  by_cases h : μ = 1 ∧ a = 0
  · by_cases hρ : ρ = 0 <;> simp [h, hρ, eq_comm]
  · have h' : ¬(μ = 1 ∧ a = 0 ∧ ρ = 0) := fun h' => h ⟨h'.1, h'.2.1⟩
    simp [h, h']

/-- `Eq25` fails without the symmetry of g at y. For the constant field G = [[1, 1], [0, 1]] ⊕ 1 ⊕ 1 (det 1), `bend` and
φ = x₁ (φ′ = x′₁): (25) is 0 in K, while at bend(0) = 0 ∂₁g′₁₁ = −2, [11, 1]′ = −1, {11, 1}′ = −1 and (25)′ is 1 at (1,
1). -/
theorem eq25_needs_symm : ¬ ∀ (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (e : Pt ≃ Pt) (φ φ' : Pt → ℝ) (y : Pt),
    ContDiff ℝ 2 e → ContDiff ℝ 2 e.symm → (∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z))) →
    (∀ z, φ' (e z) = φ z) → ContDiffAt ℝ 2 φ y → (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) →
    (g y).det ≠ 0 → ∀ σ τ, A25 g' φ' (e y) σ τ = cov2 (jac e y) (A25 g φ y) σ τ := by
  intro h
  obtain ⟨hb, hb', -, -⟩ := eqHessNotTensor
  set G : Matrix (Fin 4) (Fin 4) ℝ := !![1, 1, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] with hG
  set Gi : Matrix (Fin 4) (Fin 4) ℝ := !![1, -1, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] with hGi
  have hmul : G * Gi = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hG, hGi, Matrix.mul_apply, Fin.sum_univ_four]
  have hinv : G⁻¹ = Gi := Matrix.inv_eq_right_inv hmul
  have hdet : G.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hmul
    rw [det_mul, h0, zero_mul, det_one] at this
    norm_num at this
  set g' : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun w => Matrix.of (cov2 (jac bend (bend.symm w)) G) with hg'def
  have hg' : ∀ z, g' (bend z) = Matrix.of (cov2 (jac bend z) ((fun _ => G) z)) := fun z => by
    simp only [hg'def, Equiv.symm_apply_apply]
  have hK0 : ∀ μ a, jac bend.symm (bend 0) μ a = if μ = a then 1 else 0 := by
    intro μ a; rw [jac_bend_symm, bend_zero]; simp
  have hgc : ∀ μ ν, DifferentiableAt ℝ (fun z => (fun _ => G) z μ ν) (0 : Pt) :=
    fun _ _ => differentiableAt_const _
  have hg'0 : g' (bend 0) = G := by
    ext σ τ
    rw [hg', of_apply, cov2_symm_apply hb hb' 0 G σ τ]
    simp [hK0]
  have hpd : pd (fun w => g' w 0 0) 0 (bend 0) = -2 := by
    rw [pd_g' hb hb' hg' hgc]
    simp [hK0, pd_jac_bend_symm, pd_const', hG, Fin.sum_univ_four]
  have hchr : chr23 g' 0 0 0 (bend 0) = -1 := by
    simp only [chr23, br, hg'0, gup_apply, hinv]
    simp [hGi, Fin.sum_univ_four, hpd]
  have hL : A25 g' (fun x => x 0) (bend 0) 0 0 = 1 := by
    simp [A25, pd2, pd_coord_fun, pd_const', pd_coord', hchr]
  have hR : A25 (fun _ => G) (fun x => x 0) 0 = 0 := by
    ext μ ν; simp [A25, chr23, br, pd2, pd_coord_fun, pd_const']
  have := h (fun _ => G) g' bend (fun x => x 0) (fun x => x 0) 0 hb hb' hg' (fun z => by simp [bend_apply])
    (by fun_prop) hgc hdet 0 0
  rw [hL, hR] at this
  simp [cov2] at this

/-- A cusp factor kills the derivative: where c is differentiable with c(y₀) ≠ 0 and y₀₁ = 0, (1 + |x₁|) c is not
differentiable at y₀, so Lean's ∂/∂x_ρ of it is 0 there. -/
theorem pd_cusp_mul {c : Pt → ℝ} {y0 : Pt} (hy0 : y0 0 = 0) (hc : DifferentiableAt ℝ c y0) (hc0 : c y0 ≠ 0)
    (ρ : Fin 4) : pd (fun w => (1 + |w 0|) * c w) ρ y0 = 0 := by
  have hnd : ¬ DifferentiableAt ℝ (fun w => (1 + |w 0|) * c w) y0 := by
    intro hF
    have hev : (fun w : Pt => 1 + |w 0|) =ᶠ[𝓝 y0] fun w => (1 + |w 0|) * c w * (c w)⁻¹ := by
      filter_upwards [hc.continuousAt.eventually_ne hc0] with w hw
      exact (mul_inv_cancel_right₀ hw _).symm
    have h1 : DifferentiableAt ℝ (fun w : Pt => 1 + |w 0|) y0 :=
      (hF.mul (hc.inv hc0)).congr_of_eventuallyEq hev
    have hl : DifferentiableAt ℝ (fun t : ℝ => y0 + t • (Pi.single 0 1 : Pt)) 0 := by fun_prop
    have h1' : DifferentiableAt ℝ (fun w : Pt => 1 + |w 0|) (y0 + (0 : ℝ) • (Pi.single 0 1 : Pt)) := by
      simpa using h1
    have h2 := h1'.comp 0 hl
    have h3 : ((fun w : Pt => 1 + |w 0|) ∘ fun t : ℝ => y0 + t • (Pi.single 0 1 : Pt)) = fun t => 1 + |t| := by
      funext t; simp [hy0]
    rw [h3] at h2
    have h4 : DifferentiableAt ℝ (fun t : ℝ => |t|) 0 := by
      have := h2.sub (differentiableAt_const (1 : ℝ)); simpa using this
    exact not_differentiableAt_abs_zero h4
  simp [pd, fderiv_zero_of_not_differentiableAt hnd]

/-- `Eq25` fails without the differentiability of g at y. For g = (1 + |x₁|) G with G = ½(1 + 𝟙𝟙ᵀ) (1 on the diagonal, ½
off it: symmetric, det G ≠ 0), `bend` and φ = x₂: every entry of g at 0 and of g′ at bend(0) = 0 is (1 + |x₁|) times a
function nonzero there, so Lean's derivatives of all of them are 0, both Christoffel symbols are 0, and (25) is the
matrix of second derivatives: 0 in K, −2 at (1, 1) in K′. -/
theorem eq25_needs_diff : ¬ ∀ (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (e : Pt ≃ Pt) (φ φ' : Pt → ℝ) (y : Pt),
    ContDiff ℝ 2 e → ContDiff ℝ 2 e.symm → (∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z))) →
    (∀ z, φ' (e z) = φ z) → ContDiffAt ℝ 2 φ y → (∀ μ ν, g y μ ν = g y ν μ) → (g y).det ≠ 0 →
    ∀ σ τ, A25 g' φ' (e y) σ τ = cov2 (jac e y) (A25 g φ y) σ τ := by
  intro h
  obtain ⟨hb, hb', hφ', hfor⟩ := eqHessNotTensor
  set G : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun μ ν => if μ = ν then 1 else 1 / 2 with hG
  set Gi : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun μ ν => if μ = ν then 8 / 5 else -2 / 5 with hGi
  have hmul : G * Gi = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hG, hGi, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hdet : G.det ≠ 0 := by
    intro h0
    have := congrArg Matrix.det hmul
    rw [det_mul, h0, zero_mul, det_one] at this
    norm_num at this
  have hG0 : ∀ μ ν, G μ ν ≠ 0 := fun μ ν => by
    simp only [hG, of_apply]; split_ifs <;> norm_num
  set g : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun z => (1 + |z 0|) • G with hg
  set g' : Pt → Matrix (Fin 4) (Fin 4) ℝ :=
    fun w => Matrix.of (cov2 (jac bend (bend.symm w)) (g (bend.symm w))) with hg'def
  have hg' : ∀ z, g' (bend z) = Matrix.of (cov2 (jac bend z) (g z)) := fun z => by
    simp only [hg'def, Equiv.symm_apply_apply]
  have hK0 : ∀ μ a, jac bend.symm (bend 0) μ a = if μ = a then 1 else 0 := by
    intro μ a; rw [jac_bend_symm, bend_zero]; simp
  have hpdg : ∀ μ ν ρ, pd (fun z => g z μ ν) ρ 0 = 0 := by
    intro μ ν ρ
    have hf : (fun z => g z μ ν) = fun w => (1 + |w 0|) * (fun _ => G μ ν) w := funext fun z => by simp [hg]
    rw [hf]
    exact pd_cusp_mul rfl (differentiableAt_const _) (hG0 μ ν) ρ
  have hpdg' : ∀ α σ ρ, pd (fun w => g' w α σ) ρ (bend 0) = 0 := by
    intro α σ ρ
    have hf : (fun w => g' w α σ)
        = fun w => (1 + |w 0|) * ∑ μ, ∑ ν, jac bend.symm w μ α * jac bend.symm w ν σ * G μ ν := by
      funext w
      have h1 := cov2_symm_apply hb hb' (bend.symm w) (g (bend.symm w)) α σ
      rw [Equiv.apply_symm_apply] at h1
      have h0 : (bend.symm w) 0 = w 0 := by simp [bend_symm_apply]
      rw [show g' w α σ = cov2 (jac bend (bend.symm w)) (g (bend.symm w)) α σ from rfl, h1]
      simp only [hg, Matrix.smul_apply, smul_eq_mul, h0, Finset.mul_sum]
      exact sum_congr rfl fun μ _ => sum_congr rfl fun ν _ => by ring
    have hK := jac_entry_diff hb'
    have hcd : DifferentiableAt ℝ (fun w => ∑ μ, ∑ ν, jac bend.symm w μ α * jac bend.symm w ν σ * G μ ν)
        (bend 0) :=
      DifferentiableAt.fun_sum fun μ _ => DifferentiableAt.fun_sum fun ν _ =>
        ((hK μ α _).mul (hK ν σ _)).mul_const _
    have hc0 : ∑ μ, ∑ ν, jac bend.symm (bend 0) μ α * jac bend.symm (bend 0) ν σ * G μ ν ≠ 0 := by
      simpa [hK0] using hG0 α σ
    rw [hf]
    exact pd_cusp_mul (by rw [bend_zero]; rfl) hcd hc0 ρ
  have hchr' : ∀ μ ν τ, chr23 g' μ ν τ (bend 0) = 0 := by
    intro μ ν τ; simp [chr23, br, hpdg']
  have hchr : ∀ μ ν τ, chr23 g μ ν τ 0 = 0 := by
    intro μ ν τ; simp [chr23, br, hpdg]
  have hsymm : ∀ μ ν, g 0 μ ν = g 0 ν μ := fun μ ν => by
    by_cases hμν : μ = ν
    · subst hμν; rfl
    · simp [hg, hG, hμν, Ne.symm hμν]
  have hd0 : (g 0).det ≠ 0 := by
    have : g 0 = G := by simp [hg]
    rw [this]; exact hdet
  have := h g g' bend (fun x => x 1) (fun x => bend.symm x 1) 0 hb hb' hg' hφ' (by fun_prop) hsymm hd0 0 0
  obtain ⟨hz, hm, -⟩ := hfor 0
  simp only [A25, of_apply, hchr', hchr, zero_mul, Finset.sum_const_zero, sub_zero, hm] at this
  simp [cov2, hz] at this

end Einstein1916.Grundlage
