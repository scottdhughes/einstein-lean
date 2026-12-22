import EinsteinFormal.Core.ArithCongr
import EinsteinFormal.Kosmologie1917.Statements49
import EinsteinFormal.Kosmologie1917.Proofs48
import EinsteinFormal.Grundlage1916.Proofs38

/-!
# Proofs for *Kosmologische Betrachtungen zur allgemeinen Relativitätstheorie* (1917), § 3, leg 49

The nine Props of `Statements49.lean`; the body below is that file's, verbatim. Lemmas of earlier legs are opened by
name: leg 1's `pd_eq_of_eventuallyEq`, `pd_const`, `pd_add`, `pd_sub`, `pd_mul`, `pd_neg`, `pd_const_mul`; leg 24's
`gup_apply`, `gup_eq`; leg 34's `fderiv_zero_of_pd`; leg 48's `eq5b`.

With D = R² − (x₁² + x₂² + x₃²) (`dE`), P_μ = x_μ for μ = 1, 2, 3 and P₄ = 0 (`pj`), δ the spatial `sd`:

* The field (`hE_eq`, `pd_hE`, `pd_gE`, `br_gE`): h_μν = δ_μν + P_μ P_ν/D has ∂_c h_μν = (δ_cμ P_ν + P_μ δ_cν)/D +
  2 P_μ P_ν P_c/D², so [μν, α] = −P_α h_μν/D.
* The inverse (`gupE`, `gE_mul_gupE`, `gup_gE`): g^{μν} = τ_μν − δ_μν + P_μ P_ν/R², τ the entry 1 at (4, 4), by the
  right inverse.
* The curvature, on the open ball, the closed forms passed through `pd` by `pd_eq_of_eventuallyEq` (`isOpen_ball_dE`,
  `chr23_gE_ev`, `pd_chr23_gE`): {μν, τ} = P_τ h_μν/R² (`chr23_gE`); Σ_α P_α h_ατ = P_τ R²/D (`sum_pj_hE`);
  B^ρ_{μστ} = (δ_σρ h_μτ − δ_τρ h_μσ)/R² for all 256 components at once (`B43_gE`), B_μν = −(2/R²) h_μν (`B44_gE`),
  and the sectional numerator (`sect_gE`, three `Finset.sum_comm` move the sum over the raised index inward, whence
  `sum_hE_sd`, for all u and v: the hypotheses u₄ = v₄ = 0 of the Prop are not used).
* (6) (`eq6`): leg 48's `eq5b` for T⁴⁴ = ρ/b at rest.
* The rest condition (`eqMotion149`): `sum_rest`, `chr23_33` ({44, ν} = −½ Σ_α g^{να} ∂_α g₄₄ when ∂₄g_4α = 0), and
  `grad_zero_of_up` (w = g⁻¹ᵀ v, the three w_i = 0, so v_α = g_4α w₄, and v₄ = 0 with g₄₄ ≠ 0 gives w₄ = 0, hence v =
  0); the region by `IsOpen.is_const_of_fderiv_eq_zero` through leg 34's `fderiv_zero_of_pd`.
* (7), (8) (`eq7`, `eq8`): `Matrix.inv_eq_right_inv` for the diagonal J, `cov2_diag`.
* (9), (10) (`eqHyper149`): the sign of ξ₄ for ε, `Real.sqrt_sq_eq_abs`; compact as closed and bounded
  (`Metric.isCompact_of_isClosed_isBounded`, `pi_norm_le_iff_of_nonneg`).
* (11) (`eq11`, `dsig11_form`): the tangent condition gives Σ ξ_i dξ_i = −ξ₄ dξ₄; along a curve `HasDerivAt.sqrt`
  for ξ₄ and `hasDerivAt_pi`; (iv) as t·t·A(t) at t = 0; det γ by `Matrix.det_fin_three`.
* (12) (`eq12`, `det_gE`): the determinant by cofactors and `Real.sqrt_div`, `Real.sqrt_sq` for √−g.
* The rest line (`eqRods150`, `ds5_gE`, `hasDerivAt_restLine`): the velocity is (0, 0, 0, 1) and h₄₄ = 0.
* Further lemmas. One resting point against a region (`rest_point_not_region`); the shear (`shear_stationary`); the
  hypotheses of `EqMotion149` (iii) and a g₄₄ that is not differentiable (`g44_needed`, `kink_pd`); `eq6_rho_zero`; a
  nonvacuous region (`gE_rest_region`); the total functions at the equator, outside the ball and at R = 0
  (`chart10_exterior`, `equator_gam`, `equator_tangent`, `exterior_rod`, `zero_radius_degenerate`,
  `gam_zero_radius_jump`, `gE_zero_radius_jump`, `gE_equator`, `hyper_zero_radius`, `eq11_zero_radius_empty`); on the
  ball the rod is positive (`rod_pos`); the sectional curvature as a quotient (`sect_quot`, `sect_witness`).
-/

set_option autoImplicit false

open Einstein1915.Nov4 (Pt pd br pd_eq_of_eventuallyEq pd_const pd_add pd_sub pd_mul pd_neg pd_const_mul)
open Einstein1916.Grundlage (chr23 gup gup_apply B43 B44 sqrtg rhs46 Motion46 Gam45 flatMetric cov2)
open Matrix Finset Filter Topology

namespace Einstein1917.Kosmologie

/-! ## Calculus of the coordinates, of R² − r² and of h_μν -/

theorem sd_comm (a b : Fin 4) : sd a b = sd b a := by
  fin_cases a <;> fin_cases b <;> simp [sd]

theorem dmul {f g : Pt → ℝ} {x : Pt} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun z => f z * g z) x := hf.mul hg

theorem dadd {f g : Pt → ℝ} {x : Pt} (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    DifferentiableAt ℝ (fun z => f z + g z) x := hf.add hg

theorem differentiable_pj (μ : Fin 4) : Differentiable ℝ (fun z : Pt => pj z μ) := by
  by_cases h : μ = 3
  · simp [pj, h]
  · simp only [pj, h, ite_false]; exact differentiable_apply μ

theorem pd_pj (x : Pt) (c μ : Fin 4) : pd (fun z => pj z μ) c x = sd c μ := by
  by_cases h : μ = 3
  · subst h; simp only [pj, ite_true]; rw [pd_const]; fin_cases c <;> simp [sd]
  · simp only [pj, h, ite_false, pd]
    rw [(hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 4 => ℝ) μ x).fderiv]
    fin_cases c <;> fin_cases μ <;> simp_all [sd]

/-- R² − (x₁² + x₂² + x₃²). -/
noncomputable def dE (R : ℝ) (x : Pt) : ℝ := R ^ 2 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)

theorem dE_eq_pj (R : ℝ) (z : Pt) : dE R z = R ^ 2 - (pj z 0 * pj z 0 + pj z 1 * pj z 1 + pj z 2 * pj z 2) := by
  simp [dE, pj]; ring

theorem differentiable_dE (R : ℝ) : Differentiable ℝ (dE R) := by
  have : dE R = fun z => R ^ 2 - (pj z 0 * pj z 0 + pj z 1 * pj z 1 + pj z 2 * pj z 2) := funext (dE_eq_pj R)
  rw [this]
  have h := differentiable_pj
  exact (differentiable_const _).sub ((((h 0).mul (h 0)).add ((h 1).mul (h 1))).add ((h 2).mul (h 2)))

theorem pd_dE (R : ℝ) (x : Pt) (c : Fin 4) : pd (dE R) c x = -2 * pj x c := by
  have e : dE R = fun z => R ^ 2 - (pj z 0 * pj z 0 + pj z 1 * pj z 1 + pj z 2 * pj z 2) := funext (dE_eq_pj R)
  have h := fun μ => (differentiable_pj μ) x
  rw [e, pd_sub (differentiableAt_const _)
      (dadd (dadd (dmul (h 0) (h 0)) (dmul (h 1) (h 1))) (dmul (h 2) (h 2))), pd_const,
    pd_add (dadd (dmul (h 0) (h 0)) (dmul (h 1) (h 1))) (dmul (h 2) (h 2)),
    pd_add (dmul (h 0) (h 0)) (dmul (h 1) (h 1)), pd_mul (h 0) (h 0), pd_mul (h 1) (h 1), pd_mul (h 2) (h 2)]
  simp only [pd_pj]
  fin_cases c <;> simp [sd, pj] <;> ring

theorem pd_inv_dE (R : ℝ) {x : Pt} (hd : dE R x ≠ 0) (c : Fin 4) :
    pd (fun z => (dE R z)⁻¹) c x = 2 * pj x c / dE R x ^ 2 := by
  have hf := (differentiable_dE R x).hasFDerivAt
  have h2 : HasFDerivAt (fun z => (dE R z)⁻¹) ((-(dE R x ^ 2)⁻¹) • fderiv ℝ (dE R) x) x :=
    (hasDerivAt_inv hd).comp_hasFDerivAt x hf
  have e := pd_dE R x c
  simp only [pd] at e
  simp only [pd, h2.fderiv, _root_.smul_apply, smul_eq_mul, e]
  field_simp

theorem hE_eq (R : ℝ) (z : Pt) (μ ν : Fin 4) : hE R z μ ν = sd μ ν + pj z μ * pj z ν * (dE R z)⁻¹ := by
  simp [hE, dE, div_eq_mul_inv]

theorem hE_comm (R : ℝ) (z : Pt) (μ ν : Fin 4) : hE R z μ ν = hE R z ν μ := by
  simp only [hE_eq, sd_comm μ ν]; ring

theorem differentiableAt_hE (R : ℝ) {x : Pt} (hd : dE R x ≠ 0) (μ ν : Fin 4) :
    DifferentiableAt ℝ (fun z => hE R z μ ν) x := by
  have e : (fun z => hE R z μ ν) = fun z => sd μ ν + pj z μ * pj z ν * (dE R z)⁻¹ := funext fun z => hE_eq R z μ ν
  rw [e]
  have h := fun μ => (differentiable_pj μ) x
  have hi : DifferentiableAt ℝ (fun z => (dE R z)⁻¹) x := (differentiable_dE R x).inv hd
  exact dadd (differentiableAt_const _) (dmul (dmul (h μ) (h ν)) hi)

theorem pd_hE (R : ℝ) {x : Pt} (hd : dE R x ≠ 0) (μ ν c : Fin 4) :
    pd (fun z => hE R z μ ν) c x
      = (sd c μ * pj x ν + pj x μ * sd c ν) / dE R x + 2 * pj x μ * pj x ν * pj x c / dE R x ^ 2 := by
  have e : (fun z => hE R z μ ν) = fun z => sd μ ν + pj z μ * pj z ν * (dE R z)⁻¹ := funext fun z => hE_eq R z μ ν
  have h := fun μ => (differentiable_pj μ) x
  have hi : DifferentiableAt ℝ (fun z => (dE R z)⁻¹) x := (differentiable_dE R x).inv hd
  rw [e, pd_add (differentiableAt_const _) (dmul (dmul (h μ) (h ν)) hi), pd_const, pd_mul (dmul (h μ) (h ν)) hi,
    pd_mul (h μ) (h ν), pd_inv_dE R hd]
  simp only [pd_pj]
  field_simp
  ring

theorem pd_gE (R : ℝ) {x : Pt} (hd : dE R x ≠ 0) (μ ν c : Fin 4) :
    pd (fun z => gE R z μ ν) c x
      = -((sd c μ * pj x ν + pj x μ * sd c ν) / dE R x + 2 * pj x μ * pj x ν * pj x c / dE R x ^ 2) := by
  have e : (fun z => gE R z μ ν) = fun z => (if μ = 3 ∧ ν = 3 then (1 : ℝ) else 0) - hE R z μ ν := rfl
  rw [e, pd_sub (differentiableAt_const _) (differentiableAt_hE R hd μ ν), pd_const, pd_hE R hd]
  ring

/-- The bracket [μν, α] of the field (7), (8), (12). -/
theorem br_gE (R : ℝ) {x : Pt} (hd : dE R x ≠ 0) (μ ν α : Fin 4) :
    br (gE R) μ ν α x = -(pj x α * hE R x μ ν / dE R x) := by
  simp only [br, pd_gE R hd, hE_eq]
  rw [sd_comm ν μ, sd_comm ν α, sd_comm μ α]
  field_simp
  ring

/-- The explicit inverse. -/
noncomputable def gupE (R : ℝ) (x : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => (if μ = 3 ∧ ν = 3 then 1 else 0) - sd μ ν + pj x μ * pj x ν / R ^ 2

theorem gE_mul_gupE {R : ℝ} {x : Pt} (hR : R ≠ 0) (hd : dE R x ≠ 0) : gE R x * gupE R x = 1 := by
  have hd' : R ^ 2 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≠ 0 := hd
  ext i j
  simp only [Matrix.mul_apply, Fin.sum_univ_four, gE, gupE, hE, Matrix.of_apply]
  fin_cases i <;> fin_cases j <;> simp [sd, pj] <;> field_simp <;> ring

theorem gup_gE {R : ℝ} {x : Pt} (hR : R ≠ 0) (hd : dE R x ≠ 0) (μ ν : Fin 4) :
    gup (gE R x) μ ν = (if μ = 3 ∧ ν = 3 then 1 else 0) - sd μ ν + pj x μ * pj x ν / R ^ 2 := by
  rw [gup_apply, Matrix.inv_eq_right_inv (gE_mul_gupE hR hd)]
  simp only [gupE, Matrix.of_apply, sd_comm ν μ, and_comm (a := ν = 3)]
  ring

/-- {μν, τ} = x_τ h_μν/R². -/
theorem chr23_gE {R : ℝ} {x : Pt} (hR : R ≠ 0) (hd : dE R x ≠ 0) (μ ν τ : Fin 4) :
    chr23 (gE R) μ ν τ x = pj x τ * hE R x μ ν / R ^ 2 := by
  have hd' : R ^ 2 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≠ 0 := hd
  simp only [chr23, gup_gE hR hd, br_gE R hd, Fin.sum_univ_four, dE]
  fin_cases τ <;> simp [sd, pj] <;> field_simp <;> ring

theorem isOpen_ball_dE (R : ℝ) : IsOpen {z : Pt | 0 < dE R z} :=
  isOpen_lt continuous_const (differentiable_dE R).continuous

theorem chr23_gE_ev {R : ℝ} {x : Pt} (hR : R ≠ 0) (hd : 0 < dE R x) (μ ν τ : Fin 4) :
    chr23 (gE R) μ ν τ =ᶠ[𝓝 x] fun z => pj z τ * hE R z μ ν / R ^ 2 := by
  filter_upwards [(isOpen_ball_dE R).mem_nhds hd] with z hz
  exact chr23_gE hR (ne_of_gt hz) μ ν τ

theorem pd_chr23_gE {R : ℝ} {x : Pt} (hR : R ≠ 0) (hd : 0 < dE R x) (μ ν τ c : Fin 4) :
    pd (chr23 (gE R) μ ν τ) c x
      = (pj x τ * ((sd c μ * pj x ν + pj x μ * sd c ν) / dE R x + 2 * pj x μ * pj x ν * pj x c / dE R x ^ 2)
          + hE R x μ ν * sd c τ) / R ^ 2 := by
  have hd0 : dE R x ≠ 0 := ne_of_gt hd
  have h : (fun z => pj z τ * hE R z μ ν / R ^ 2) = fun z => (R ^ 2)⁻¹ * (pj z τ * hE R z μ ν) := by
    funext z; rw [div_eq_inv_mul]
  rw [pd_eq_of_eventuallyEq (chr23_gE_ev hR hd μ ν τ) c, h,
    pd_const_mul (dmul ((differentiable_pj τ) x) (differentiableAt_hE R hd0 μ ν)),
    pd_mul ((differentiable_pj τ) x) (differentiableAt_hE R hd0 μ ν), pd_pj, pd_hE R hd0]
  ring

theorem sum_pj_hE (R : ℝ) {x : Pt} (hd : dE R x ≠ 0) (τ : Fin 4) :
    ∑ α, pj x α * hE R x α τ = pj x τ * R ^ 2 / dE R x := by
  have hd' : R ^ 2 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≠ 0 := hd
  simp only [Fin.sum_univ_four, hE, dE]
  fin_cases τ <;> simp [sd, pj] <;> field_simp <;> ring

/-- B^ρ_{μστ} on the ball. -/
theorem B43_gE {R : ℝ} {x : Pt} (hR : R ≠ 0) (hd : 0 < dE R x) (ρ μ σ τ : Fin 4) :
    B43 (gE R) x ρ μ σ τ = (sd σ ρ * hE R x μ τ - sd τ ρ * hE R x μ σ) / R ^ 2 := by
  have hd0 : dE R x ≠ 0 := ne_of_gt hd
  have s1 : ∀ A : ℝ, ∀ τ' : Fin 4, ∑ α, (pj x α * A / R ^ 2) * (pj x ρ * hE R x α τ' / R ^ 2)
      = A * pj x ρ / R ^ 4 * (pj x τ' * R ^ 2 / dE R x) := by
    intro A τ'
    rw [← sum_pj_hE R hd0 τ']
    simp only [Fin.sum_univ_four]
    field_simp
  simp only [B43, pd_chr23_gE hR hd, chr23_gE hR hd0, s1]
  simp only [hE_eq]
  rw [sd_comm τ μ, sd_comm σ μ, sd_comm τ σ]
  field_simp
  ring


/-! ## `EqCurv150` -/

theorem hE_3 (R : ℝ) (x : Pt) (μ : Fin 4) : hE R x μ 3 = 0 := by
  fin_cases μ <;> simp [hE, sd, pj]

theorem B44_gE {R : ℝ} {x : Pt} (hR : R ≠ 0) (hd : 0 < dE R x) (μ ν : Fin 4) :
    B44 (gE R) x μ ν = -(2 / R ^ 2) * hE R x μ ν := by
  simp only [B44, B43_gE hR hd, Fin.sum_univ_four]
  fin_cases ν <;> simp [sd, hE_3] <;> field_simp <;> ring

theorem sum_hE_sd (R : ℝ) (x : Pt) (ρ σ : Fin 4) : ∑ l, hE R x ρ l * sd σ l = hE R x ρ σ := by
  fin_cases σ <;> simp [sd, hE_3]

set_option maxRecDepth 100000 in
theorem sect_gE {R : ℝ} {x : Pt} (hR : R ≠ 0) (hd : 0 < dE R x) (u v : Fin 4 → ℝ) :
    ∑ ρ, ∑ l, ∑ μ, ∑ σ, ∑ τ, hE R x ρ l * B43 (gE R) x l μ σ τ * u ρ * v μ * u σ * v τ
      = (hq R x u u * hq R x v v - hq R x u v ^ 2) / R ^ 2 := by
  have step : ∀ ρ μ σ τ : Fin 4,
      ∑ l, hE R x ρ l * B43 (gE R) x l μ σ τ * u ρ * v μ * u σ * v τ
        = (hE R x ρ σ * hE R x μ τ - hE R x ρ τ * hE R x σ μ) / R ^ 2 * u ρ * v μ * u σ * v τ := by
    intro ρ μ σ τ
    simp only [B43_gE hR hd]
    rw [← sum_hE_sd R x ρ σ, ← sum_hE_sd R x ρ τ, hE_comm R x σ μ]
    simp only [Fin.sum_univ_four]
    ring
  have swap : ∀ ρ : Fin 4, ∑ l, ∑ μ, ∑ σ, ∑ τ, hE R x ρ l * B43 (gE R) x l μ σ τ * u ρ * v μ * u σ * v τ
      = ∑ μ, ∑ σ, ∑ τ, ∑ l, hE R x ρ l * B43 (gE R) x l μ σ τ * u ρ * v μ * u σ * v τ := by
    intro ρ
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.sum_comm]
  simp only [swap, step]
  simp only [hq, Fin.sum_univ_four]
  ring

theorem eqCurv150 : EqCurv150 := by
  refine ⟨fun R x hR hx => ?_, fun R hR => ?_⟩
  · have hd : 0 < dE R x := sub_pos.2 hx
    exact ⟨chr23_gE hR.ne' hd.ne', B43_gE hR.ne' hd, B44_gE hR.ne' hd,
      fun u v _ _ => sect_gE hR.ne' hd u v⟩
  · have hd : 0 < dE R (0 : Pt) := by simpa [dE] using pow_pos hR 2
    refine ⟨fun i => ?_, ?_⟩
    · rw [B44_gE hR.ne' hd]
      fin_cases i <;> simp [hE, sd, pj]
    · rw [B44_gE hR.ne' hd, hE_3]; simp

/-! ## `Eq6` -/

theorem eq6 : Eq6 := by
  refine ⟨fun a ρ => ?_, fun a b ρ hb hρ => ?_⟩
  · ext μ ν
    fin_cases μ <;> fin_cases ν <;> simp [T5b, uIso, T6]
  · have key := (eq5b.2.2 a b ρ hb).2.1
    constructor
    · intro h
      have h3 := congrFun (congrFun h 3) 3
      simp only [Matrix.of_apply] at h3
      rw [key] at h3
      simp only [T6] at h3
      have h4 : ρ / b = ρ := by simpa using h3
      field_simp at h4
      linarith
    · rintro rfl
      ext μ ν
      fin_cases μ <;> fin_cases ν <;> simp [T5b, uIso, T6]

/-! ## `EqMotion149` -/

theorem sum_rest (F : Fin 4 → Fin 4 → ℝ) (u₄ : ℝ) :
    ∑ α, ∑ β, F α β * (![0, 0, 0, u₄] : Fin 4 → ℝ) α * (![0, 0, 0, u₄] : Fin 4 → ℝ) β = F 3 3 * u₄ ^ 2 := by
  simp [Fin.sum_univ_four]; ring

theorem chr23_33 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (h : ∀ α, pd (fun z => g z 3 α) 3 y = 0) (ν : Fin 4) :
    chr23 g 3 3 ν y = -(1 / 2) * ∑ α, gup (g y) ν α * pd (fun z => g z 3 3) α y := by
  simp only [chr23, br, h, Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  ring

theorem grad_zero_of_up (G : Matrix (Fin 4) (Fin 4) ℝ) (v : Fin 4 → ℝ) (hdet : G.det ≠ 0) (h33 : G 3 3 ≠ 0)
    (hv : v 3 = 0)
    (hw : ∀ i : Fin 3, ∑ α, gup G i.castSucc α * v α = 0) : ∀ α, v α = 0 := by
  set w : Fin 4 → ℝ := fun ν => ∑ α, gup G ν α * v α with hwdef
  have hwv : w = G⁻¹ᵀ *ᵥ v := by
    funext ν
    simp only [hwdef, Einstein1916.Grundlage.gup_eq, Matrix.mulVec, dotProduct]
  have hvw : v = Gᵀ *ᵥ w := by
    have hu : IsUnit G.det := isUnit_iff_ne_zero.2 hdet
    rw [hwv, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, Matrix.nonsing_inv_mul G hu, Matrix.transpose_one,
      Matrix.one_mulVec]
  have w0 : w 0 = 0 := hw 0
  have w1 : w 1 = 0 := hw 1
  have w2 : w 2 = 0 := hw 2
  have val : ∀ α, v α = G 3 α * w 3 := by
    intro α
    conv_lhs => rw [hvw]
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, w0, w1, w2]
  have w3 : w 3 = 0 := by
    have := val 3
    rw [hv] at this
    exact (mul_eq_zero.1 this.symm).resolve_left h33
  intro α
  rw [val α, w3, mul_zero]

theorem eqMotion149 : EqMotion149 := by
  refine ⟨fun g y a u ν => ?_, fun g y a u₄ ν hst => ?_, fun g y a u₄ hdet h33 hu hst ha => ?_,
    fun g U hU hpc h y hy z hz => ?_⟩
  · simp only [geo149, rhs46, Einstein1916.Grundlage.Gam45, neg_mul, Finset.sum_neg_distrib]
    constructor <;> intro h <;> linarith
  · simp only [geo149, sum_rest (fun α β => chr23 g α β ν y), chr23_33 g y hst ν]
    ring
  · have e : ∀ i : Fin 3, geo149 g y a ![0, 0, 0, u₄] i.castSucc
        = a i.castSucc - u₄ ^ 2 / 2 * ∑ α, gup (g y) i.castSucc α * pd (fun z => g z 3 3) α y := by
      intro i
      simp only [geo149, sum_rest (fun α β => chr23 g α β i.castSucc y), chr23_33 g y hst i.castSucc]
      ring
    constructor
    · intro h
      apply grad_zero_of_up (g y) _ hdet h33 (hst 3)
      intro i
      have h1 := h i
      rw [e i, ha i, zero_sub, neg_eq_zero] at h1
      exact (mul_eq_zero.1 h1).resolve_left (by positivity)
    · intro h i
      rw [e i, ha i]
      simp [h]
  · have hgrad : ∀ w ∈ U, ∀ α, pd (fun z => g z 3 3) α w = 0 := by
      intro w hw
      obtain ⟨hdet, h33, _, hst, hchr⟩ := h w hw
      apply grad_zero_of_up (g w) _ hdet h33 (hst 3)
      intro i
      have h1 := hchr i
      rw [chr23_33 g w hst] at h1
      linarith
    exact hU.is_const_of_fderiv_eq_zero hpc (fun w hw => (h w hw).2.2.1.differentiableWithinAt)
      (fun w hw => Einstein1916.Grundlage.fderiv_zero_of_pd (hgrad w hw)) hy hz

/-! ## `Eq7` and `Eq8` -/

theorem cov2_diag {J : Matrix (Fin 4) (Fin 4) ℝ} {e : Fin 4 → ℝ} (h : J⁻¹ = Matrix.diagonal e)
    (G : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4) : cov2 J G μ ν = e μ * e ν * G μ ν := by
  simp only [cov2, h, Matrix.diagonal_apply]
  fin_cases μ <;> fin_cases ν <;> simp

theorem eq7 : Eq7 := by
  intro G c hc h33
  have hs : Real.sqrt c ≠ 0 := (Real.sqrt_pos.2 hc).ne'
  have hinv : (Matrix.diagonal ![1, 1, 1, Real.sqrt c] : Matrix (Fin 4) (Fin 4) ℝ)⁻¹
      = Matrix.diagonal ![1, 1, 1, (Real.sqrt c)⁻¹] := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal]
    rw [← Matrix.diagonal_one]
    arith_congr
    funext i
    fin_cases i <;> simp [hs]
  refine ⟨?_, fun i j => ?_, fun i => ⟨?_, ?_⟩⟩
  · rw [cov2_diag hinv, h33]
    have := Real.mul_self_sqrt hc.le
    simp only [Matrix.cons_val]
    field_simp
    nlinarith
  · rw [cov2_diag hinv]; fin_cases i <;> fin_cases j <;> simp
  · rw [cov2_diag hinv]; fin_cases i <;> simp <;> field_simp
  · rw [cov2_diag hinv]; fin_cases i <;> simp <;> field_simp

theorem eq8 : Eq8 := by
  intro G
  have hinv : (Matrix.diagonal ![1, 1, 1, -1] : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ = Matrix.diagonal ![1, 1, 1, -1] := by
    apply Matrix.inv_eq_right_inv
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    arith_congr
    funext i
    fin_cases i <;> simp
  constructor
  · intro h i
    have h1 := h i.castSucc 3
    have h2 := h 3 i.castSucc
    rw [cov2_diag hinv] at h1 h2
    constructor
    · fin_cases i <;> simp at h1 ⊢ <;> linarith
    · fin_cases i <;> simp at h2 ⊢ <;> linarith
  · intro h μ ν
    rw [cov2_diag hinv]
    have h0 := h 0
    have h1 := h 1
    have h2 := h 2
    simp only [Fin.castSucc_zero, Fin.castSucc_one] at h0 h1
    have h2' : G 2 3 = 0 ∧ G 3 2 = 0 := h2
    fin_cases μ <;> fin_cases ν <;> simp [h0.1, h0.2, h1.1, h1.2, h2'.1, h2'.2]

/-! ## `EqHyper149` -/

theorem rho2_proj (p : Fin 4 → ℝ) : rho2 (proj p) = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  simp [rho2, proj]

theorem eqHyper149 : EqHyper149 := by
  refine ⟨fun ε R ξ hε hle => ?_, fun R p hp h3 => ?_, fun R p hp => ?_, fun R hR => ?_, fun R => ?_⟩
  · refine ⟨?_, ?_⟩
    · simp only [sumSq, chart10]
      have h := Real.sq_sqrt (sub_nonneg.2 hle)
      simp only [Matrix.cons_val]
      rw [mul_pow, hε, h, rho2]
      ring
    · funext i
      fin_cases i <;> simp [proj, chart10]
  · have e : R ^ 2 - rho2 (proj p) = p 3 ^ 2 := by
      rw [rho2_proj, ← hp, sumSq]; ring
    have hpos : 0 < p 3 ^ 2 := by positivity
    refine ⟨by linarith, ?_⟩
    rcases lt_or_gt_of_ne h3 with h | h
    · refine ⟨-1, by norm_num, ?_⟩
      funext i
      fin_cases i <;> simp [chart10, proj, e, Real.sqrt_sq_eq_abs, abs_of_neg h]
    · refine ⟨1, by norm_num, ?_⟩
      funext i
      fin_cases i <;> simp [chart10, proj, e, Real.sqrt_sq_eq_abs, abs_of_pos h]
  · have e : R ^ 2 = rho2 (proj p) + p 3 ^ 2 := by rw [rho2_proj, ← hp, sumSq]
    constructor
    · intro h; rw [e, h]; ring
    · intro h
      have : p 3 ^ 2 = 0 := by linarith
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
  · refine ⟨?_, ?_⟩
    · ext p
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨h1, h2⟩
        have h0 : p 0 = 0 := congrFun h2 0
        have h11 : p 1 = 0 := congrFun h2 1
        have h22 : p 2 = 0 := congrFun h2 2
        have h3 : p 3 ^ 2 = R ^ 2 := by simpa [sumSq, h0, h11, h22] using h1
        rcases sq_eq_sq_iff_eq_or_eq_neg.1 h3 with h | h
        · left; funext i; fin_cases i <;> simp [h0, h11, h22, h]
        · right; funext i; fin_cases i <;> simp [h0, h11, h22, h]
      · rintro (h | h) <;> subst h
        · refine ⟨by simp [sumSq], ?_⟩
          funext i; fin_cases i <;> simp [proj]
        · refine ⟨by simp [sumSq], ?_⟩
          funext i; fin_cases i <;> simp [proj]
    · intro h
      have := congrFun h 3
      simp at this
      linarith
  · apply Metric.isCompact_of_isClosed_isBounded
    · apply isClosed_eq
      · unfold sumSq; fun_prop
      · exact continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : Fin 4 → ℝ)) (r := |R|)).subset ?_
      intro p hp
      have hp' : sumSq p = R ^ 2 := hp
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg (abs_nonneg R)]
      intro i
      rw [Real.norm_eq_abs, ← sq_le_sq₀ (abs_nonneg _) (abs_nonneg _), sq_abs, sq_abs, ← hp']
      unfold sumSq
      fin_cases i <;> simp <;> nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]

/-! ## `Eq11` -/

theorem dsig11_form (R : ℝ) (ξ dξ : Fin 3 → ℝ) :
    dsig11 R ξ dξ = rho2 dξ + (∑ i, ξ i * dξ i) ^ 2 / (R ^ 2 - rho2 ξ) := by
  simp only [dsig11, gam11, Fin.sum_univ_three]
  generalize R ^ 2 - rho2 ξ = d
  simp [rho2]
  ring

theorem eq11 : Eq11 := by
  refine ⟨fun R p dξ hp h3 ht => ?_, fun ε R ξ v t hε hb hξ => ?_, fun R i j => ?_, fun R w i j hR => ?_,
    dsig11_form, fun R ξ dξ hb => ?_, fun R ξ hb => ?_, fun R ξ i j => ?_⟩
  · have e : R ^ 2 - rho2 (proj p) = p 3 ^ 2 := by rw [rho2_proj, ← hp, sumSq]; ring
    rw [dsig11_form, e]
    have hs : ∑ i, proj p i * proj dξ i = -(p 3 * dξ 3) := by
      have := ht
      rw [Fin.sum_univ_four] at this
      simp only [proj, Fin.sum_univ_three, Fin.castSucc_zero, Fin.castSucc_one]
      have h2 : ((2 : Fin 3).castSucc : Fin 4) = 2 := rfl
      rw [h2]
      linarith
    rw [hs, rho2_proj]
    simp only [sumSq]
    field_simp
  · set D := R ^ 2 - rho2 (ξ t) with hD
    have hDpos : 0 < D := sub_pos.2 hb
    have hs : Real.sqrt D ≠ 0 := (Real.sqrt_pos.2 hDpos).ne'
    have hc : ∀ i : Fin 3, HasDerivAt (fun τ => ξ τ i) (v i) t := fun i => hasDerivAt_pi.1 hξ i
    have hr : HasDerivAt (fun τ => R ^ 2 - rho2 (ξ τ)) (-(2 * ∑ i, ξ t i * v i)) t := by
      have h := (((hc 0).pow 2).add ((hc 1).pow 2)).add ((hc 2).pow 2)
      have h' := h.const_sub (R ^ 2)
      refine h'.congr_deriv ?_
      simp [Fin.sum_univ_three]; ring
    have hq4 : HasDerivAt (fun τ => ε * Real.sqrt (R ^ 2 - rho2 (ξ τ)))
        (ε * (-(2 * ∑ i, ξ t i * v i) / (2 * Real.sqrt D))) t := (hr.sqrt hDpos.ne').const_mul ε
    refine ⟨![v 0, v 1, v 2, ε * (-(2 * ∑ i, ξ t i * v i) / (2 * Real.sqrt D))], ?_, ?_, ?_⟩
    · rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · exact hc 0
      · exact hc 1
      · exact hc 2
      · exact hq4
    · funext i; fin_cases i <;> simp [proj]
    · rw [dsig11_form, ← hD]
      simp only [sumSq, rho2, Matrix.cons_val]
      have := Real.sq_sqrt hDpos.le
      field_simp
      rw [hε, this]
      ring
  · simp [gam11, rho2]
  · have hr : (R ^ 2 : ℝ) - 0 ≠ 0 := by simpa using hR
    have e : (fun t : ℝ => gam11 R (t • w) i j)
        = fun t => (if i = j then (1 : ℝ) else 0) + t * t * (w i * w j / (R ^ 2 - t ^ 2 * rho2 w)) := by
      funext t
      simp only [gam11, rho2, Pi.smul_apply, smul_eq_mul]
      arith_congr
      have : (t * w 0) ^ 2 + (t * w 1) ^ 2 + (t * w 2) ^ 2 = t ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) := by ring
      rw [this]
      ring
    rw [e]
    have hden : HasDerivAt (fun t : ℝ => R ^ 2 - t ^ 2 * rho2 w) (-(2 * (0 : ℝ) * rho2 w)) 0 := by
      have := ((hasDerivAt_id' (0 : ℝ)).pow 2).mul_const (rho2 w)
      have h2 := this.const_sub (R ^ 2)
      convert h2 using 1
      simp
    have hd0 : (R ^ 2 - (0 : ℝ) ^ 2 * rho2 w) ≠ 0 := by simpa using hR
    have hA := (hasDerivAt_const (0 : ℝ) (w i * w j)).div hden hd0
    have htt := (hasDerivAt_id' (0 : ℝ)).mul (hasDerivAt_id' (0 : ℝ))
    have hall := (htt.mul hA).const_add (if i = j then (1 : ℝ) else 0)
    convert hall using 1
    simp
  · rw [dsig11_form]
    have hD : 0 < R ^ 2 - rho2 ξ := sub_pos.2 hb
    have : 0 ≤ (∑ i, ξ i * dξ i) ^ 2 / (R ^ 2 - rho2 ξ) := by positivity
    linarith
  · have hD : R ^ 2 - rho2 ξ ≠ 0 := (sub_pos.2 hb).ne'
    generalize hd : R ^ 2 - rho2 ξ = d at hD ⊢
    have h : R ^ 2 = d + rho2 ξ := by linarith
    simp only [Matrix.det_fin_three, Matrix.of_apply, gam11, hd]
    simp
    rw [h]
    simp only [rho2]
    field_simp
    ring
  · simp [gam11, rho2]

/-! ## `Eq12` -/

theorem det_gE {R : ℝ} {x : Pt} (hd : dE R x ≠ 0) :
    (gE R x).det = -(R ^ 2 / dE R x) := by
  have hd' : R ^ 2 - (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) ≠ 0 := hd
  simp only [gE, hE]
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove, sd, pj]
  simp only [dE] at *
  field_simp
  ring

theorem eq12 : Eq12 := by
  refine ⟨fun R x => ⟨fun i j => ?_, ?_, fun i => ⟨?_, ?_⟩, fun μ ν => ?_, fun i j => ?_⟩, fun R x hR hx => ?_,
    fun R x μ ν hx => ?_, fun R => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [gE, hE, sd, pj]
  · simp [gE, hE, sd, pj]
  · fin_cases i <;> simp [gE, hE, sd, pj]
  · fin_cases i <;> simp [gE, hE, sd, pj]
  · simp only [gE, Matrix.of_apply, hE_comm R x μ ν, and_comm (a := μ = 3)]
  · simp only [gam11, rho2_proj]
    fin_cases i <;> fin_cases j <;> simp [gE, hE, sd, pj, proj]
  · have hd : 0 < dE R x := sub_pos.2 hx
    have hdet := det_gE hd.ne'
    refine ⟨hdet, ?_, gup_gE hR.ne' hd.ne'⟩
    simp only [sqrtg, hdet, neg_neg]
    rw [Real.sqrt_div (by positivity), Real.sqrt_sq hR.le]
    rfl
  · have hd : 0 < dE R x := sub_pos.2 hx
    rw [pd_gE R hd.ne']
    fin_cases μ <;> fin_cases ν <;> simp [sd, pj]
  · ext μ ν
    fin_cases μ <;> fin_cases ν <;> simp [gE, hE, sd, pj, flatMetric]

/-! ## `EqRods150` -/

theorem ds5_gE (R : ℝ) (x : Pt) (dx : Fin 4 → ℝ) :
    ds5 (gE R) x dx = -dsig11 R (proj x) (proj dx) + dx 3 ^ 2 := by
  rw [dsig11_form, rho2_proj]
  simp only [ds5, gE, hE, Matrix.of_apply, Fin.sum_univ_four, Fin.sum_univ_three, proj, rho2]
  simp [sd, pj]
  ring

theorem hasDerivAt_restLine (a : Fin 3 → ℝ) (s : ℝ) : HasDerivAt (restLine a) ![0, 0, 0, 1] s := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i
  · exact hasDerivAt_const s _
  · exact hasDerivAt_const s _
  · exact hasDerivAt_const s _
  · exact hasDerivAt_id s

theorem eqRods150 : EqRods150 := by
  refine ⟨fun R x dx => ⟨ds5_gE R x dx, fun h => ?_, fun h => ?_, ?_⟩, fun R a s hR ha => ?_⟩
  · rw [ds5_gE, h, dsig11_form]
    simp [rho2]
  · rw [ds5_gE, h]; ring
  · rw [ds5_gE]
    constructor <;> intro h <;> linarith
  · have hd : 0 < dE R (restLine a s) := by
      have : rho2 a = restLine a s 0 ^ 2 + restLine a s 1 ^ 2 + restLine a s 2 ^ 2 := by simp [rho2, restLine]
      simp only [dE]
      linarith
    have h1 : deriv (restLine a) = fun _ => ![0, 0, 0, 1] := funext fun s => (hasDerivAt_restLine a s).deriv
    intro τ
    simp only [h1]
    simp only [rhs46, Einstein1916.Grundlage.Gam45, chr23_gE hR.ne' hd.ne', Fin.sum_univ_four]
    simp [hE, sd, pj]

/-! ## Further lemmas -/

/-- For ρ = 0 the array of the second (5) at rest is (6) for every a and b, so `Eq6` (ii) needs ρ ≠ 0. -/
theorem eq6_rho_zero (a b : ℝ) : (Matrix.of fun μ ν => T5b 0 (uIso a b 0) μ ν) = T6 0 := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;> simp [T5b, T6]

/-! ## One resting point against a region -/

/-- A field: g = diag(−1, −1, −1, 1 + x₁² + x₂² + x₃²). -/
noncomputable def gQ : Pt → Matrix (Fin 4) (Fin 4) ℝ :=
  fun z => Matrix.diagonal ![-1, -1, -1, 1 + (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2)]

theorem pd_gQ33 (c : Fin 4) : pd (fun z => gQ z 3 3) c 0 = 0 := by
  have e : (fun z => gQ z 3 3) = fun z => 1 - dE 0 z := by
    funext z; simp [gQ, dE]; ring
  rw [e, pd_sub (differentiableAt_const _) ((differentiable_dE 0) 0), pd_const, pd_dE]
  fin_cases c <;> simp [pj]

theorem pd_gQ_row (α : Fin 4) : pd (fun z => gQ z 3 α) 3 0 = 0 := by
  fin_cases α
  · have : (fun z => gQ z 3 ((fun i => i) 0)) = fun _ => (0 : ℝ) := by funext z; simp [gQ]
    simpa using (this ▸ pd_const (x := (0 : Pt)) (0 : ℝ) 3)
  · have : (fun z => gQ z 3 ((fun i => i) 1)) = fun _ => (0 : ℝ) := by funext z; simp [gQ]
    simpa using (this ▸ pd_const (x := (0 : Pt)) (0 : ℝ) 3)
  · have : (fun z => gQ z 3 ((fun i => i) 2)) = fun _ => (0 : ℝ) := by funext z; simp [gQ]
    simpa using (this ▸ pd_const (x := (0 : Pt)) (0 : ℝ) 3)
  · exact pd_gQ33 3

/-- The point at the origin satisfies the three spatial equations of motion at rest, and g₄₄ is constant on no
neighbourhood of the origin. -/
theorem rest_point_not_region :
    (∀ i : Fin 3, geo149 gQ 0 0 ![0, 0, 0, 1] i.castSucc = 0)
    ∧ ∀ ε : ℝ, 0 < ε → ∃ z : Pt, ‖z‖ < ε ∧ gQ z 3 3 ≠ gQ 0 3 3 := by
  refine ⟨fun i => ?_, fun ε hε => ?_⟩
  · rw [eqMotion149.2.1 gQ 0 0 1 i.castSucc pd_gQ_row]
    simp [pd_gQ33]
  · refine ⟨![ε / 2, 0, 0, 0], ?_, ?_⟩
    · rw [pi_norm_lt_iff hε]
      intro i
      fin_cases i <;> simp [abs_of_pos hε, hε]
    · simp only [gQ, Matrix.diagonal_apply_eq]
      simp
      positivity

/-! ## (8) and independence of x₄ -/

/-- The array of the shear t = T + aX₁. -/
def shearG (a : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := !![a ^ 2 - 1, 0, 0, -a; 0, -1, 0, 0; 0, 0, -1, 0; -a, 0, 0, 1]

/-- a constant field (so independent of x₄), symmetric, with determinant −1 and g₄₄ = 1, is for a ≠ 0 not fixed by the
reversal of `Eq8`: independence of x₄ does not give (8). -/
theorem shear_stationary (a : ℝ) :
    (shearG a).det = -1 ∧ shearG a 3 3 = 1 ∧ (∀ μ ν, shearG a μ ν = shearG a ν μ)
    ∧ (∀ (μ ν : Fin 4) (x : Pt), pd (fun _ => shearG a μ ν) 3 x = 0)
    ∧ (a ≠ 0 → ¬ ∀ μ ν, cov2 (Matrix.diagonal ![1, 1, 1, -1]) (shearG a) μ ν = shearG a μ ν) := by
  refine ⟨?_, by simp [shearG], fun μ ν => ?_, fun μ ν x => pd_const _ _, fun ha h => ?_⟩
  · simp [shearG, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    ring
  · fin_cases μ <;> fin_cases ν <;> simp [shearG]
  · have h0 := ((eq8 (shearG a)).1 h 0).1
    simp [shearG] at h0
    exact ha h0

/-! ## The hypotheses of `EqMotion149` (iii) -/

/-- A field with g₄₄ = x₁ and g₁₄ = 1. -/
noncomputable def gNull : Pt → Matrix (Fin 4) (Fin 4) ℝ :=
  fun z => !![0, 0, 0, 1; 0, -1, 0, 0; 0, 0, -1, 0; 1, 0, 0, z 0]

theorem gNull_inv : (gNull 0)⁻¹ = gNull 0 := by
  apply Matrix.inv_eq_right_inv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four, gNull]

theorem pd_gNull33 (c : Fin 4) : pd (fun z => gNull z 3 3) c 0 = sd c 0 := by
  have e : (fun z => gNull z 3 3) = fun z => pj z 0 := by funext z; simp [gNull, pj]
  rw [e, pd_pj]

/-- Without g₄₄ ≠ 0 the three spatial equations of `EqMotion149` (iii) hold while ∂g₄₄/∂x₁ = 1. -/
theorem g44_needed :
    (gNull 0).det = -1 ∧ gNull 0 3 3 = 0 ∧ (∀ i : Fin 3, geo149 gNull 0 0 ![0, 0, 0, 1] i.castSucc = 0)
    ∧ pd (fun z => gNull z 3 3) 0 0 = 1 := by
  have hst : ∀ α, pd (fun z => gNull z 3 α) 3 0 = 0 := by
    intro α
    fin_cases α
    · have : (fun z => gNull z 3 ((fun i => i) 0)) = fun _ => (1 : ℝ) := by funext z; simp [gNull]
      simpa using (this ▸ pd_const (x := (0 : Pt)) (1 : ℝ) 3)
    · have : (fun z => gNull z 3 ((fun i => i) 1)) = fun _ => (0 : ℝ) := by funext z; simp [gNull]
      simpa using (this ▸ pd_const (x := (0 : Pt)) (0 : ℝ) 3)
    · have : (fun z => gNull z 3 ((fun i => i) 2)) = fun _ => (0 : ℝ) := by funext z; simp [gNull]
      simpa using (this ▸ pd_const (x := (0 : Pt)) (0 : ℝ) 3)
    · have h := pd_gNull33 3
      simpa [sd] using h
  refine ⟨?_, by simp [gNull], fun i => ?_, by simp [pd_gNull33, sd]⟩
  · simp [gNull, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
    norm_num
  · rw [eqMotion149.2.1 gNull 0 0 1 i.castSucc hst]
    simp only [pd_gNull33, Fin.sum_univ_four, gup_apply, gNull_inv]
    fin_cases i <;> simp [sd, gNull]

/-! ## A nondifferentiable g₄₄ -/

/-- A field: g₄₄ = 1 + x₁ + |x₂|. -/
noncomputable def gKink : Pt → Matrix (Fin 4) (Fin 4) ℝ :=
  fun z => Matrix.diagonal ![-1, -1, -1, 1 + z 0 + |z 1|]

/-- g₄₄ = 1 + x₁ + |x₂| is not differentiable at 0, so every `pd` of it is 0 there by convention, and the three spatial
equations hold with it at rest; its ordinary x₁ partial derivative is 1. -/
theorem kink_pd :
    ¬ DifferentiableAt ℝ (fun z : Pt => gKink z 3 3) 0
    ∧ (∀ α, pd (fun z => gKink z 3 3) α 0 = 0)
    ∧ (∀ i : Fin 3, geo149 gKink 0 0 ![0, 0, 0, 1] i.castSucc = 0)
    ∧ ∀ h : ℝ, h ≠ 0 → (gKink ![h, 0, 0, 0] 3 3 - gKink 0 3 3) / h = 1 := by
  have hnd : ¬ DifferentiableAt ℝ (fun z : Pt => gKink z 3 3) 0 := by
    intro h
    have hL : HasDerivAt (fun t : ℝ => (![0, t, 0, 0] : Pt)) ![0, 1, 0, 0] 0 := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · exact hasDerivAt_const _ _
      · exact hasDerivAt_id _
      · exact hasDerivAt_const _ _
      · exact hasDerivAt_const _ _
    have h0 : (![0, (0 : ℝ), 0, 0] : Pt) = 0 := by
      funext i; fin_cases i <;> rfl
    have h' : DifferentiableAt ℝ (fun z : Pt => gKink z 3 3) ((fun t : ℝ => (![0, t, 0, 0] : Pt)) 0) := by
      simpa only [h0] using h
    have hc := DifferentiableAt.comp (0 : ℝ) h' hL.differentiableAt
    have e : ((fun z : Pt => gKink z 3 3) ∘ fun t : ℝ => (![0, t, 0, 0] : Pt)) = fun t => 1 + |t| := by
      funext t; simp [gKink]
    rw [e] at hc
    have hc2 : DifferentiableAt ℝ (abs : ℝ → ℝ) 0 := by
      have := hc.sub (differentiableAt_const (1 : ℝ))
      have e2 : (fun t : ℝ => 1 + |t| - 1) = (abs : ℝ → ℝ) := by funext t; ring
      simpa only [Pi.sub_def, e2] using this
    exact not_differentiableAt_abs_zero hc2
  have hpd : ∀ α, pd (fun z => gKink z 3 3) α 0 = 0 := by
    intro α
    simp [pd, fderiv_zero_of_not_differentiableAt hnd]
  have hst : ∀ α, pd (fun z => gKink z 3 α) 3 0 = 0 := by
    intro α
    fin_cases α
    · have : (fun z => gKink z 3 ((fun i => i) 0)) = fun _ => (0 : ℝ) := by funext z; simp [gKink]
      simpa using (this ▸ pd_const (x := (0 : Pt)) (0 : ℝ) 3)
    · have : (fun z => gKink z 3 ((fun i => i) 1)) = fun _ => (0 : ℝ) := by funext z; simp [gKink]
      simpa using (this ▸ pd_const (x := (0 : Pt)) (0 : ℝ) 3)
    · have : (fun z => gKink z 3 ((fun i => i) 2)) = fun _ => (0 : ℝ) := by funext z; simp [gKink]
      simpa using (this ▸ pd_const (x := (0 : Pt)) (0 : ℝ) 3)
    · exact hpd 3
  refine ⟨hnd, hpd, fun i => ?_, fun h hh => ?_⟩
  · rw [eqMotion149.2.1 gKink 0 0 1 i.castSucc hst]
    simp [hpd]
  · simp [gKink, hh]

/-- `gE` meets every hypothesis of `EqMotion149` (iv) on the ball, so that clause is not vacuous there. -/
theorem gE_rest_region {R : ℝ} (hR : 0 < R) (y : Pt) (hy : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 < R ^ 2) :
    (gE R y).det ≠ 0 ∧ gE R y 3 3 ≠ 0 ∧ DifferentiableAt ℝ (fun z => gE R z 3 3) y
      ∧ (∀ α, pd (fun z => gE R z 3 α) 3 y = 0) ∧ ∀ i : Fin 3, chr23 (gE R) 3 3 i.castSucc y = 0 := by
  have hd : 0 < dE R y := sub_pos.2 hy
  refine ⟨?_, by simp [gE, hE, sd, pj], ?_, fun α => eq12.2.2.1 R y 3 α hy, fun i => ?_⟩
  · rw [det_gE hd.ne']
    have : 0 < R ^ 2 / dE R y := by positivity
    exact neg_ne_zero.2 this.ne'
  · have e : (fun z => gE R z 3 3) = fun _ => (1 : ℝ) := by funext z; simp [gE, hE, sd, pj]
    rw [e]
    exact differentiableAt_const _
  · rw [chr23_gE hR.ne' hd.ne', hE_3]
    simp

/-! ## The total functions outside the sphere -/

/-- For ρ² > R², `chart10` is not a point of (10): its sum of squares is ρ². -/
theorem chart10_exterior (ε R : ℝ) (ξ : Fin 3 → ℝ) (h : R ^ 2 < rho2 ξ) : sumSq (chart10 ε R ξ) = rho2 ξ := by
  have : Real.sqrt (R ^ 2 - rho2 ξ) = 0 := Real.sqrt_eq_zero_of_nonpos (by linarith)
  simp only [sumSq, chart10, this]
  simp [rho2]

/-- At the equator (D = 0) `dsig11` is the value of the artificial γ = δ. -/
theorem equator_gam : dsig11 1 ![1, 0, 0] ![1, 0, 0] = 1 := by
  rw [dsig11_form]
  simp [rho2, Fin.sum_univ_three]

/-- The tangent direction of (10) at a point with ξ₄ = 0 that the projection loses: (9) gives 1, (11) gives 0, so `Eq11`
(i) needs ξ₄ ≠ 0. -/
theorem equator_tangent :
    sumSq ![1, 0, 0, 0] = (1 : ℝ) ^ 2 ∧ ∑ i, (![1, 0, 0, 0] : Fin 4 → ℝ) i * (![0, 0, 0, 1] : Fin 4 → ℝ) i = 0
      ∧ sumSq ![0, 0, 0, 1] = 1 ∧ dsig11 1 (proj ![1, 0, 0, 0]) (proj ![0, 0, 0, 1]) = 0 := by
  refine ⟨by simp [sumSq], by simp [Fin.sum_univ_four], by simp [sumSq], ?_⟩
  rw [dsig11_form]
  simp [rho2, proj, Fin.sum_univ_three]

/-- Outside the ball the "rod" of `EqRods150` (iii) has a negative square: R = 1, x = (2, 0, 0, 0). -/
theorem exterior_rod :
    ds5 (gE 1) ![2, 0, 0, 0] ![1, 0, 0, 0] = 1 / 3 ∧ dsig11 1 (proj ![2, 0, 0, 0]) (proj ![1, 0, 0, 0]) = -1 / 3 := by
  have h : dsig11 1 (proj ![2, 0, 0, 0]) (proj ![1, 0, 0, 0]) = -1 / 3 := by
    rw [dsig11_form]
    simp [rho2, proj, Fin.sum_univ_three]
    norm_num
  refine ⟨?_, h⟩
  rw [ds5_gE, h]
  simp
  norm_num

/-- For R = 0 and x = (1, 0, 0, 0) the array is degenerate, and `EqRods150` (iv) is 0 = 0 for dx = (1, 0, 0, 0). -/
theorem zero_radius_degenerate :
    (gE 0 ![1, 0, 0, 0]).det = 0 ∧ ds5 (gE 0) ![1, 0, 0, 0] ![1, 0, 0, 0] = 0
      ∧ dsig11 0 (proj ![1, 0, 0, 0]) (proj ![1, 0, 0, 0]) = 0 := by
  have h : dsig11 0 (proj ![1, 0, 0, 0]) (proj ![1, 0, 0, 0]) = 0 := by
    rw [dsig11_form]
    simp [rho2, proj, Fin.sum_univ_three]
  refine ⟨?_, ?_, h⟩
  · simp [gE, hE, sd, pj, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  · rw [ds5_gE, h]
    simp

/-- For R = 0, γ₁₁ along the x₁ axis is 0 off the origin and 1 at it. -/
theorem gam_zero_radius_jump (t : ℝ) (ht : t ≠ 0) :
    gam11 0 (t • ![1, 0, 0]) 0 0 = 0 ∧ gam11 0 0 0 0 = 1 := by
  constructor
  · simp [gam11, rho2]
    field_simp
    ring
  · simp [gam11, rho2]

/-- For R = 0, g₁₁ is 0 off the origin along the x₁ axis and −1 at it. -/
theorem gE_zero_radius_jump (t : ℝ) (ht : t ≠ 0) : gE 0 ![t, 0, 0, 0] 0 0 = 0 ∧ gE 0 0 0 0 = -1 := by
  constructor
  · simp [gE, hE, sd, pj]
    field_simp
    ring
  · simp [gE, hE, sd, pj]

/-- At the equator point (1, 0, 0, 0) of R = 1 the total array is the constant array of `flatMetric`. -/
theorem gE_equator : gE 1 ![1, 0, 0, 0] = flatMetric ![1, 0, 0, 0] := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;> simp [gE, hE, sd, pj, flatMetric]

/-- For R = 0 the hypersurface (10) is the single point 0. -/
theorem hyper_zero_radius : {p : Fin 4 → ℝ | sumSq p = (0 : ℝ) ^ 2} = {0} := by
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro h
    have h' : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 = 0 := by simpa [sumSq] using h
    have n0 := sq_nonneg (p 0)
    have n1 := sq_nonneg (p 1)
    have n2 := sq_nonneg (p 2)
    have n3 := sq_nonneg (p 3)
    have h0 : p 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have h1 : p 1 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have h2 : p 2 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    have h3 : p 3 = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
    funext i
    fin_cases i <;> simp [h0, h1, h2, h3]
  · rintro rfl
    simp [sumSq]

/-- For R = 0 the premises of `Eq11` (i) and (ii) cannot hold. -/
theorem eq11_zero_radius_empty :
    (¬ ∃ p : Fin 4 → ℝ, sumSq p = (0 : ℝ) ^ 2 ∧ p 3 ≠ 0) ∧ ∀ ξ : Fin 3 → ℝ, ¬ rho2 ξ < (0 : ℝ) ^ 2 := by
  constructor
  · rintro ⟨p, h, h3⟩
    have hp : p ∈ ({0} : Set (Fin 4 → ℝ)) := by
      rw [← hyper_zero_radius]
      exact h
    exact h3 (by simpa using congrFun hp 3)
  · intro ξ h
    simp only [rho2] at h
    nlinarith [sq_nonneg (ξ 0), sq_nonneg (ξ 1), sq_nonneg (ξ 2)]

/-- On the ball, a rod at one time with a nonzero spatial part has a positive square. -/
theorem rod_pos {R : ℝ} {x : Pt} (dx : Fin 4 → ℝ) (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < R ^ 2) (h3 : dx 3 = 0)
    (hne : rho2 (proj dx) ≠ 0) : 0 < -ds5 (gE R) x dx := by
  have hb : rho2 (proj x) < R ^ 2 := by rw [rho2_proj]; exact hx
  have h1 := (eq11.2.2.2.2.2.1) R (proj x) (proj dx) hb
  have h2 : 0 ≤ rho2 (proj dx) := by
    simp only [rho2]
    positivity
  have h4 : 0 < rho2 (proj dx) := lt_of_le_of_ne h2 (Ne.symm hne)
  rw [ds5_gE, h3]
  simp
  linarith

/-! ## The sectional curvature as a quotient -/

/-- For a plane of nonzero area the quotient of `EqCurv150` (iv) is 1/R². -/
theorem sect_quot {R : ℝ} {x : Pt} (u v : Fin 4 → ℝ) (hR : 0 < R) (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < R ^ 2)
    (hA : hq R x u u * hq R x v v - hq R x u v ^ 2 ≠ 0) :
    (∑ ρ, ∑ l, ∑ μ, ∑ σ, ∑ τ, hE R x ρ l * B43 (gE R) x l μ σ τ * u ρ * v μ * u σ * v τ)
      / (hq R x u u * hq R x v v - hq R x u v ^ 2) = 1 / R ^ 2 := by
  have hd : 0 < dE R x := sub_pos.2 hx
  rw [sect_gE hR.ne' hd]
  field_simp

/-- The area of the plane of x₁ and x₂ at the origin is 1, so `sect_quot` is not vacuous. -/
theorem sect_witness (R : ℝ) :
    hq R 0 ![1, 0, 0, 0] ![1, 0, 0, 0] * hq R 0 ![0, 1, 0, 0] ![0, 1, 0, 0]
      - hq R 0 ![1, 0, 0, 0] ![0, 1, 0, 0] ^ 2 = 1 := by
  simp [hq, hE, sd, pj, Fin.sum_univ_four]

end Einstein1917.Kosmologie
