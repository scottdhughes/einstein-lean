import EinsteinFormal.Core.ArithCongr
import EinsteinFormal.Grundlage1916.Proofs28
import EinsteinFormal.Grundlage1916.Statements29
import EinsteinFormal.Nov1915.Defs9

/-!
# Proofs for *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 13, leg 29

The eleven Props of `Statements29.lean`.

* Regularity: the determinant, the adjugate and the inverse of a 4 × 4 array of C^n entries are C^n where the
  determinant is not 0 (`contDiffAt_det4`, `contDiffAt_adjugate4`, `contDiffAt_inv4`); so {μν, τ} is C¹ at y where
  the g_{μν} are C² at y and g ≠ 0 there (`contDiffAt_pd1`, `contDiffAt_br1`, `contDiffAt_chr23`).
* `EqDetermines`: (46) as the first-order system (x, u)′ = (u, Γ(x)(u, u)) on Pt × Pt (`F46`), C¹ near (y, u)
  (`contDiffAt_F46`); existence by Mathlib's local existence theorem for a C¹ field
  (`ContDiffAt.exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀`, `eqDetermines_exists`); uniqueness
  near each point of agreement by `ODE_solution_unique_of_eventually` with the local Lipschitz bound of a C¹ field
  (`ContDiffAt.exists_lipschitzOnWith`), then on all of (a, b) by connectedness: the set where the two solutions agree
  with their derivatives is open and closed in (a, b) (`eqDetermines_unique`).
* (46) ⟺ (22) by (45) (`rhs46_eq`, `eq46`); Γ at y depends on g(y) and ∂g(y) only (`eqFirstDerivatives`); the image
  of a solution is a solution through leg 26's `eqGeodesicImage` (`eq46Covariant`).
* `EqArcConserved`: with u = dx/ds and A = d²x/ds², d(w²)/ds = ∂g_{μν}/∂x_σ u_σ u_μ u_ν + g_{μν}(A_μ u_ν + u_μ A_ν);
  (46) with leg 25's contraction (`eq22`: g_{ασ} A_α = −[μν, σ] u_μ u_ν, g symmetric) makes it 0; then w² is constant
  on the interval (`IsOpen.is_const_of_deriv_eq_zero`).
* `EqDeviation`: leg 26's polarization on the cone (`eq25FromQuadratic`, with J = 1) and the symmetry of {μν, τ}
  where g is symmetric near y (`chr23_symm`).
* `EqGammaZero`: Γ = 0 along x gives d²x/ds² = 0, so x is the line (`line_of_dd_zero`).
* The field (4): every {μν, τ} is 0 (`gam_flat`); a line with g(b, b) = 1 has w = 1 (`line_unit`) and is stationary
  (`line_stationary`, leg 25's `eqGeodesic`); a stationary C² curve with w = 1 satisfies (22), so d²x/ds² = 0
  (`eqStraightGeodesic`); its image under e is a solution of (46) of g′ and stationary (`eq46K1`, leg 26's
  `eqGeodesicImage`, leg 25's `eqCoordInv`).
* `EqNoRelations`: the substitution φ(z) = y + M(z − y) + ½ Q(z − y)(z − y) (`phiNR`) with
  Q_{κμρ} = Σ_l ε_κ (M⁻¹)_{lκ} c_{μlρ} and c_{μνρ} = ½(D_{μνρ} + D_{ρνμ} − D_{μρν}) (`cNR`, `QNR`): c is symmetric in
  μ, ρ (`cNR_symm`), so Q in its last two indices (`QNR_symm`), and c_{μνρ} + c_{νμρ} = D_{μνρ} (`cNR_add`); the
  Jacobian of φ at z is M + Q(z − y) (`jac_phiNR`, `JNR`), and Σ_κ ε_κ M_{κν} Q_{κμρ} = c_{μνρ} (`QNR_key`, ε_κ² = 1
  and M⁻¹M = 1).
* `EqFootnoteSecond`: the inverse of diag(−1, −(1 + x₁²), −1, 1) is diag(−1, −(1 + x₁²)⁻¹, −1, 1) (`fnField_inv`), so
  {μν, τ} is the τ-th entry of that diagonal times [μν, τ] (`chr23_fnField`); {22, 1} = −x₁, {21, 1} = 0, and every
  {μν, τ} is 0 at the origin, so B¹_{221} = −∂(−x₁)/∂x₁ = 1 there.
* Unprinted: Γ^τ_{μν} of (45) is the Γ of 4 November (15) where g is symmetric at the point (`gam45_eq_nov4`), so the
  right side of (46) is that of 18 November (7) (`rhs46_eq_rhs7`); `flatPull φ` is the law (11) of the values (4) with
  J = (∂φ/∂x′)⁻¹ (`g3_inv`, `flatPull_eq_cov2`, where det ∂φ/∂x′ ≠ 0), and the field g′ of `Eq46K1` is `flatPull e⁻¹`
  (`eq46K1_field`).
* Further lemmas: det g ≠ 0 is needed for `EqArcConserved` (`eqArcConserved_needs_det`: for g = diag(e^{x₁}, 0, 0, 0)
  every {μν, τ} is 0 and w² = e^s along a line); the second part of `EqGammaZero` needs dx₄/ds(0) ≠ 0
  (`eqGammaZero_needs_time`); `EqDeviation` needs a direction of real ds (`eqDeviation_needs_pos`) and the symmetry of g
  near y, not only at y (`eqDeviation_needs_local_symm`: the values (4) plus Σ_c ε_{abc} x_c); (46) as printed, read as
  a sum over μ and ν (`Printed46Sum`: the reading, adding two sums the printed index pattern does not license), fails
  for a solution of (46) with w = 1 (`printed46_false`); and the "(und ersten)" of the footnote: a field with the values
  and the second derivatives of (4) at a point has B¹_{221} = −1 there (`footnote_first_derivatives`).
-/

open Einstein1915.Nov4 (Pt pd pd2 br pd_add pd_sub pd_mul pd_sum pd_const pd_eq_of_eventuallyEq pd_neg
  pd_const_mul differentiableAt_pd pd2_comm)
open Einstein1915.Nov18 (eta4)
open Matrix Finset Filter Topology
open scoped ContDiff

namespace Einstein1916.Grundlage

/-! ## C¹ of {μν, τ} -/

section C1

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem contDiffAt_det4 {F : E → Matrix (Fin 4) (Fin 4) ℝ} {x : E} {n : WithTop ℕ∞}
    (hF : ∀ i j, ContDiffAt ℝ n (fun z => F z i j) x) : ContDiffAt ℝ n (fun z => (F z).det) x := by
  simp only [Matrix.det_apply']
  exact ContDiffAt.sum fun σ _ => contDiffAt_const.mul (contDiffAt_prod fun i _ => hF (σ i) i)

theorem contDiffAt_adjugate4 {F : E → Matrix (Fin 4) (Fin 4) ℝ} {x : E} {n : WithTop ℕ∞}
    (hF : ∀ i j, ContDiffAt ℝ n (fun z => F z i j) x) (k i : Fin 4) :
    ContDiffAt ℝ n (fun z => adjugate (F z) k i) x := by
  simp_rw [adjugate_apply]
  refine contDiffAt_det4 fun a b => ?_
  simp only [updateRow_apply]
  split_ifs
  · exact contDiffAt_const
  · exact hF a b

theorem contDiffAt_inv4 {F : E → Matrix (Fin 4) (Fin 4) ℝ} {x : E} {n : WithTop ℕ∞}
    (hF : ∀ i j, ContDiffAt ℝ n (fun z => F z i j) x) (hd : (F x).det ≠ 0) (k i : Fin 4) :
    ContDiffAt ℝ n (fun z => (F z)⁻¹ k i) x := by
  simp_rw [inv_apply_det]
  exact ((contDiffAt_det4 hF).inv hd).mul (contDiffAt_adjugate4 hF k i)

end C1

theorem contDiffAt_pd1 {f : Pt → ℝ} {y : Pt} (hf : ContDiffAt ℝ 2 f y) (c : Fin 4) :
    ContDiffAt ℝ 1 (pd f c) y := by
  show ContDiffAt ℝ 1 (fun z => fderiv ℝ f z (Pi.single c 1)) y
  exact (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const

theorem contDiffAt_br1 {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt}
    (hg : ∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) y) (μ ν α : Fin 4) : ContDiffAt ℝ 1 (br g μ ν α) y := by
  show ContDiffAt ℝ 1 (fun x => 1 / 2 * (pd (fun y => g y μ α) ν x + pd (fun y => g y ν α) μ x
    - pd (fun y => g y μ ν) α x)) y
  exact contDiffAt_const.mul (((contDiffAt_pd1 (hg μ α) ν).add (contDiffAt_pd1 (hg ν α) μ)).sub
    (contDiffAt_pd1 (hg μ ν) α))

/-- {μν, τ} is C¹ at y where g is C² at y with det g ≠ 0. -/
theorem contDiffAt_chr23 {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt}
    (hg : ∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) y) (hd : (g y).det ≠ 0) (μ ν τ : Fin 4) :
    ContDiffAt ℝ 1 (chr23 g μ ν τ) y := by
  have hinv := contDiffAt_inv4 (n := 1) (fun i j => (hg i j).of_le (by norm_num)) hd
  have h : chr23 g μ ν τ = fun z => ∑ α, (g z)⁻¹ α τ * br g μ ν α z := funext fun z => by
    simp only [chr23, gup_apply]
  rw [h]
  exact ContDiffAt.sum fun α _ => (hinv α τ).mul (contDiffAt_br1 hg μ ν α)

/-! ## (46) as a first-order system -/

/-- The vector field of (46) on positions and velocities: (x, u) ↦ (u, Γ^τ_{μν}(x) u_μ u_ν). -/
noncomputable def F46 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p : Pt × Pt) : Pt × Pt := (p.2, fun τ => rhs46 g p.1 p.2 τ)

theorem contDiffAt_F46 {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y u : Pt}
    (hg : ∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) y) (hd : (g y).det ≠ 0) : ContDiffAt ℝ 1 (F46 g) (y, u) := by
  have hc : ∀ μ ν τ, ContDiffAt ℝ 1 (fun p : Pt × Pt => Gam45 g μ ν τ p.1) (y, u) := fun μ ν τ =>
    ((contDiffAt_chr23 hg hd μ ν τ).comp (y, u) contDiffAt_fst).neg
  refine contDiffAt_snd.prodMk (contDiffAt_pi.mpr fun τ => ?_)
  simp only [rhs46]
  refine ContDiffAt.sum fun μ _ => ContDiffAt.sum fun ν _ => ?_
  refine ((hc μ ν τ).mul ?_).mul ?_
  · exact (contDiffAt_apply ℝ (fun _ : Fin 4 => ℝ) μ u).comp (y, u) contDiffAt_snd
  · exact (contDiffAt_apply ℝ (fun _ : Fin 4 => ℝ) ν u).comp (y, u) contDiffAt_snd

/-- A curve differentiable with dx/ds differentiable and (46) at s gives the system (x, dx/ds) its derivative. -/
theorem hasDerivAt_F46 {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {x : ℝ → Pt} {s : ℝ} (h1 : DifferentiableAt ℝ x s)
    (h2 : DifferentiableAt ℝ (deriv x) s) (hm : Motion46 g x s) :
    HasDerivAt (fun r => (x r, deriv x r)) (F46 g (x s, deriv x s)) s := by
  have : deriv (deriv x) s = fun τ => rhs46 g (x s) (deriv x s) τ := funext hm
  exact h1.hasDerivAt.prodMk (this ▸ h2.hasDerivAt)

theorem eqDetermines_exists (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y u : Pt)
    (hg : ∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) y) (hd : (g y).det ≠ 0) :
    ∃ (x : ℝ → Pt) (ε : ℝ), 0 < ε ∧ x 0 = y ∧ deriv x 0 = u ∧
      ∀ s ∈ Set.Ioo (-ε) ε, DifferentiableAt ℝ x s ∧ DifferentiableAt ℝ (deriv x) s ∧ Motion46 g x s := by
  obtain ⟨α, hα0, ε, hε, hα⟩ :=
    (contDiffAt_F46 (u := u) hg hd).exists_forall_mem_closedBall_exists_eq_forall_mem_Ioo_hasDerivAt₀ 0
  simp only [zero_sub, zero_add] at hα
  have hx : ∀ s ∈ Set.Ioo (-ε) ε, HasDerivAt (fun r => (α r).1) (α s).2 s := fun s hs => (hα s hs).fst
  have hv : ∀ s ∈ Set.Ioo (-ε) ε, HasDerivAt (fun r => (α r).2) (F46 g (α s)).2 s := fun s hs => (hα s hs).snd
  have hdx : ∀ s ∈ Set.Ioo (-ε) ε, deriv (fun r => (α r).1) =ᶠ[𝓝 s] fun r => (α r).2 := fun s hs =>
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) fun r hr => (hx r hr).deriv
  have h0 : (0 : ℝ) ∈ Set.Ioo (-ε) ε := ⟨by linarith, hε⟩
  refine ⟨fun r => (α r).1, ε, hε, by simp [hα0], by rw [(hx 0 h0).deriv, hα0], fun s hs => ⟨(hx s hs).differentiableAt,
    (hv s hs).differentiableAt.congr_of_eventuallyEq (hdx s hs), fun τ => ?_⟩⟩
  rw [(hdx s hs).deriv_eq, (hv s hs).deriv, (hx s hs).deriv]
  rfl

theorem eqDetermines_unique (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (x x' : ℝ → Pt) (a b s₀ : ℝ)
    (hU : IsOpen U) (hg : ∀ μ ν, ContDiffOn ℝ 2 (fun z => g z μ ν) U) (hd : ∀ z ∈ U, (g z).det ≠ 0)
    (hs₀ : s₀ ∈ Set.Ioo a b)
    (hx : ∀ s ∈ Set.Ioo a b, x s ∈ U ∧ DifferentiableAt ℝ x s ∧ DifferentiableAt ℝ (deriv x) s ∧ Motion46 g x s)
    (hx' : ∀ s ∈ Set.Ioo a b, x' s ∈ U ∧ DifferentiableAt ℝ x' s ∧ DifferentiableAt ℝ (deriv x') s ∧
      Motion46 g x' s)
    (h0 : x s₀ = x' s₀) (h0' : deriv x s₀ = deriv x' s₀) : ∀ s ∈ Set.Ioo a b, x s = x' s := by
  set α : ℝ → Pt × Pt := fun r => (x r, deriv x r)
  set β : ℝ → Pt × Pt := fun r => (x' r, deriv x' r)
  have hα : ∀ s ∈ Set.Ioo a b, HasDerivAt α (F46 g (α s)) s := fun s hs =>
    hasDerivAt_F46 (hx s hs).2.1 (hx s hs).2.2.1 (hx s hs).2.2.2
  have hβ : ∀ s ∈ Set.Ioo a b, HasDerivAt β (F46 g (β s)) s := fun s hs =>
    hasDerivAt_F46 (hx' s hs).2.1 (hx' s hs).2.2.1 (hx' s hs).2.2.2
  -- local uniqueness at every point of (a, b) where α and β meet
  have hloc : ∀ t ∈ Set.Ioo a b, α t = β t → α =ᶠ[𝓝 t] β := by
    intro t ht he
    have hgt : ∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) (x t) := fun μ ν =>
      (hg μ ν).contDiffAt (hU.mem_nhds (hx t ht).1)
    obtain ⟨K, W, hW, hL⟩ := (contDiffAt_F46 (u := deriv x t) hgt (hd _ (hx t ht).1)).exists_lipschitzOnWith
    have hIoo : ∀ᶠ r in 𝓝 t, r ∈ Set.Ioo a b := isOpen_Ioo.mem_nhds ht
    have hαW : ∀ᶠ r in 𝓝 t, α r ∈ W := (hα t ht).continuousAt.preimage_mem_nhds hW
    have hβW : ∀ᶠ r in 𝓝 t, β r ∈ W := (hβ t ht).continuousAt.preimage_mem_nhds (he ▸ hW)
    exact ODE_solution_unique_of_eventually (v := fun _ => F46 g) (s := fun _ => W) (K := K)
      (Filter.Eventually.of_forall fun _ => hL)
      ((hIoo.and hαW).mono fun r hr => ⟨hα r hr.1, hr.2⟩)
      ((hIoo.and hβW).mono fun r hr => ⟨hβ r hr.1, hr.2⟩) he
  have hsub : Set.Ioo a b ⊆ {t | α =ᶠ[𝓝 t] β} := by
    refine isPreconnected_Ioo.subset_of_closure_inter_subset isOpen_setOfPred_eventually_nhds
      ⟨s₀, hs₀, hloc s₀ hs₀ (Prod.ext h0 h0')⟩ ?_
    rintro t ⟨htc, ht⟩
    refine hloc t ht ?_
    have hfr : ∃ᶠ r in 𝓝 t, α r = β r :=
      (mem_closure_iff_frequently.mp htc).mono fun r hr => hr.eq_of_nhds
    exact tendsto_nhds_unique_of_frequently_eq (hα t ht).continuousAt (hβ t ht).continuousAt hfr
  intro s hs
  exact congrArg Prod.fst (hsub hs).eq_of_nhds

theorem eqDetermines : EqDetermines :=
  ⟨eqDetermines_exists, eqDetermines_unique⟩


/-! ## (46) and (22) -/

theorem rhs46_eq (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y u : Pt) (τ : Fin 4) :
    rhs46 g y u τ = -∑ μ, ∑ ν, chr23 g μ ν τ y * u μ * u ν := by
  simp only [rhs46, Gam45, neg_mul, Finset.sum_neg_distrib]

theorem eq46 : Eq46 := fun g x s => by
  simp only [Motion46, rhs46_eq]
  exact forall_congr' fun τ => by constructor <;> intro h <;> linarith

theorem eqFirstDerivatives : EqFirstDerivatives := by
  intro g h y hv hp
  have hG : ∀ μ ν τ, Gam45 g μ ν τ y = Gam45 h μ ν τ y := by
    intro μ ν τ; simp only [Gam45, chr23, br, hv, hp]
  exact ⟨hG, fun u τ => by simp only [rhs46, hG]⟩

theorem eq46Covariant : Eq46Covariant := by
  intro g g' e U x s₁ s₂ he he' hg' hU hg hs hd hx hlt hxU hm s hsI
  have h := eqGeodesicImage g g' e U x s₁ s₂ he he' hg' hU hg hs hd hx hlt hxU
    (fun r hr => ⟨(hm r hr).1, (eq46 g x r).1 (hm r hr).2⟩) s hsI
  exact ⟨h.1, (eq46 g' (e ∘ x) s).2 h.2⟩

/-! ## w² along a solution -/

theorem eqArcConserved : EqArcConserved := by
  intro g U x a b hU hg hs hd hx s₁ hs₁ s₂ hs₂
  have hder : ∀ s ∈ Set.Ioo a b, HasDerivAt (wsq g x) 0 s := by
    intro s hsI
    obtain ⟨hxU, h1, h2, hm⟩ := hx s hsI
    set u := deriv x s with hu
    set A := deriv (deriv x) s with hA
    have hgd : ∀ σ τ, DifferentiableAt ℝ (fun z => g z σ τ) (x s) := fun σ τ =>
      ((hg σ τ).contDiffAt (hU.mem_nhds hxU)).differentiableAt (by norm_num)
    have hG : ∀ σ τ, HasDerivAt (fun r => g (x r) σ τ) (∑ ρ, pd (fun z => g z σ τ) ρ (x s) * u ρ) s := by
      intro σ τ
      have h := ((hgd σ τ).comp s h1).hasDerivAt
      rwa [eqDphiDs _ x s h1 (hgd σ τ)] at h
    have hV : ∀ σ, HasDerivAt (fun r => deriv x r σ) (A σ) s := fun σ => hasDerivAt_pi.1 h2.hasDerivAt σ
    have hW : HasDerivAt (wsq g x) (∑ σ, ∑ τ, ((∑ ρ, pd (fun z => g z σ τ) ρ (x s) * u ρ) * u σ * u τ
        + g (x s) σ τ * A σ * u τ + g (x s) σ τ * u σ * A τ)) s := by
      have hw : wsq g x = fun r => ∑ σ, ∑ τ, g (x r) σ τ * deriv x r σ * deriv x r τ := rfl
      rw [hw]
      refine HasDerivAt.fun_sum fun σ _ => HasDerivAt.fun_sum fun τ _ => ?_
      have h := ((hG σ τ).mul (hV σ)).mul (hV τ)
      convert h using 1
      simp only [Pi.mul_apply, ← hu]
      ring
    convert hW using 1
    set W : Pt := fun σ => ∑ μ, ∑ ν, br g μ ν σ (x s) * u μ * u ν with hWdef
    have h22 := (eq22 g (x s) (fun μ ν => hs _ hxU μ ν) (hd _ hxU) u A).2 ((eq46 g x s).1 hm)
    have h20d : ∀ σ, ∑ α, g (x s) α σ * A α = -W σ := fun σ => by
      have := h22 σ; simp only [hWdef]; linarith
    have hT2 : ∑ σ, ∑ τ, g (x s) σ τ * A σ * u τ = -∑ τ, u τ * W τ := by
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun τ _ => ?_
      rw [← Finset.sum_mul, h20d τ]; ring
    have hT3 : ∑ σ, ∑ τ, g (x s) σ τ * u σ * A τ = -∑ σ, u σ * W σ := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      have h : ∑ τ, g (x s) σ τ * u σ * A τ = u σ * ∑ τ, g (x s) τ σ * A τ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun τ _ => by rw [hs _ hxU σ τ]; ring
      rw [h, h20d σ]; ring
    simp only [Finset.sum_add_distrib]
    rw [hT2, hT3]
    simp only [hWdef, br, Fin.sum_univ_four]
    ring
  exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
    (fun s hs => (hder s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => (hder s hs).deriv) hs₁ hs₂

/-! ## The deviation and Γ = 0 -/

theorem eqDeviation : EqDeviation := by
  intro g U y hU hy hs hv₀
  constructor
  · intro h μ ν τ
    have hA : ∀ μ ν, (Matrix.of fun μ ν => Gam45 g μ ν τ y) μ ν = (Matrix.of fun μ ν => Gam45 g μ ν τ y) ν μ :=
      fun μ ν => by simp only [of_apply, Gam45, chr23_symm hU hy hs μ ν τ]
    have hq : ∀ v, quad (g y) v = 1 →
        quad (0 : Matrix (Fin 4) (Fin 4) ℝ) (contra1 1 v) = quad (Matrix.of fun μ ν => Gam45 g μ ν τ y) v := by
      intro v hv
      have := h v hv τ
      simp only [rhs46] at this
      simp only [quad, of_apply, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, this]
    have := eq25FromQuadratic 1 (g y) (Matrix.of fun μ ν => Gam45 g μ ν τ y) 0 (by simp) hA
      (fun _ _ => rfl) hv₀ hq μ ν
    simp [cov2, Matrix.one_apply] at this
    linarith
  · intro h u _ τ
    simp [rhs46, h]

theorem differentiable_deriv_of_C2 {x : ℝ → Pt} (hx : ContDiff ℝ 2 x) : Differentiable ℝ (deriv x) :=
  (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) x from hx)).2.2.differentiable (by norm_num)

theorem line_of_dd_zero {x : ℝ → Pt} (hx : ContDiff ℝ 2 x) (h : ∀ s, deriv (deriv x) s = 0) :
    x = line (x 0) (deriv x 0) := by
  have h1 : Differentiable ℝ x := hx.differentiable (by norm_num)
  have hc : ∀ s, deriv x s = deriv x 0 := fun s =>
    is_const_of_deriv_eq_zero (differentiable_deriv_of_C2 hx) h s 0
  have hf : Differentiable ℝ (fun s => x s - s • deriv x 0) := h1.sub (differentiable_id.smul_const _)
  have hf' : ∀ s, deriv (fun s => x s - s • deriv x 0) s = 0 := fun s => by
    have hd : HasDerivAt (fun s => x s - s • deriv x 0) (deriv x s - (1 : ℝ) • deriv x 0) s :=
      (h1 s).hasDerivAt.sub ((hasDerivAt_id s).smul_const _)
    rw [hd.deriv, hc s, one_smul, sub_self]
  funext s
  have := is_const_of_deriv_eq_zero hf hf' s 0
  simp only [zero_smul, sub_zero] at this
  simp only [line]
  rw [← this]; abel

theorem eqGammaZero : EqGammaZero := by
  intro g x hx hm hΓ
  have hdd : ∀ s, deriv (deriv x) s = 0 := fun s => funext fun τ => by
    rw [hm s τ]; simp [rhs46, hΓ s]
  have hl := line_of_dd_zero hx hdd
  refine ⟨hl, fun h3 s i => ?_⟩
  have hs : ∀ j, x s j = x 0 j + s * deriv x 0 j := fun j => by
    conv_lhs => rw [hl]
    simp [line]
  rw [hs i, hs 3]
  field_simp
  ring

/-! ## K₀ and K₁ -/

theorem det_flat (y : Pt) : (flatMetric y).det ≠ 0 := by
  simp [flatMetric, Matrix.det_diagonal, Fin.prod_univ_four]

theorem flat_C1 (U : Set Pt) (μ ν : Fin 4) : ContDiffOn ℝ 1 (fun z => flatMetric z μ ν) U := contDiffOn_const

theorem line_hasDerivAt (a b : Pt) (s : ℝ) : HasDerivAt (line a b) b s := by
  have := ((hasDerivAt_id s).smul_const b).const_add a
  rw [one_smul] at this
  exact this

theorem deriv_line (a b : Pt) : deriv (line a b) = fun _ => b := funext fun s => (line_hasDerivAt a b s).deriv

theorem contDiff_line (a b : Pt) : ContDiff ℝ 2 (line a b) := by
  unfold line; fun_prop

theorem gam_flat (μ ν τ : Fin 4) (y : Pt) : Gam45 flatMetric μ ν τ y = 0 := by
  simp [Gam45, chr23_flat]

theorem line_unit {a b : Pt} (hb : quad (flatMetric 0) b = 1) (s : ℝ) :
    dsdl flatMetric (line a b) s = 1 ∧
      ∀ τ, deriv (deriv (line a b)) s τ + ∑ μ, ∑ ν, chr23 flatMetric μ ν τ (line a b s)
        * deriv (line a b) s μ * deriv (line a b) s ν = 0 := by
  refine ⟨?_, fun τ => ?_⟩
  · simp only [dsdl, wsq, deriv_line]
    rw [show flatMetric (line a b s) = flatMetric 0 from rfl, hb, Real.sqrt_one]
  · simp [deriv_line, chr23_flat]

theorem line_stationary {a b : Pt} (hb : quad (flatMetric 0) b = 1) (s₁ s₂ : ℝ) (h : s₁ < s₂) :
    Stationary flatMetric (line a b) s₁ s₂ :=
  (eqGeodesic flatMetric Set.univ (line a b) s₁ s₂ isOpen_univ (fun μ ν => flat_C1 _ μ ν)
    (fun z _ μ ν => flat_symm z μ ν) (fun z _ => det_flat z) (contDiff_line a b) h (fun _ _ => trivial)
    (fun s _ => (line_unit hb s).1)).2 fun s _ => (line_unit hb s).2

theorem eqStraightGeodesic : EqStraightGeodesic := by
  refine ⟨fun μ ν τ y => gam_flat μ ν τ y, fun a b hb => ⟨fun s => ⟨(line_unit hb s).1,
    (eq46 _ _ s).2 (line_unit hb s).2⟩, fun s₁ s₂ h => line_stationary hb s₁ s₂ h⟩, ?_⟩
  intro x hx h1 hst
  refine line_of_dd_zero hx fun s => ?_
  have h := (eqGeodesic flatMetric Set.univ x (s - 1) (s + 1) isOpen_univ (fun μ ν => flat_C1 _ μ ν)
    (fun z _ μ ν => flat_symm z μ ν) (fun z _ => det_flat z) hx (by linarith) (fun _ _ => trivial)
    (fun r _ => h1 r)).1 (hst _ _ (by linarith)) s ⟨by linarith, by linarith⟩
  funext τ
  simpa [chr23_flat] using h τ

theorem eq46K1 : Eq46K1 := by
  intro g' e he he' hg' a b hb
  refine ⟨fun s => ?_, fun s₁ s₂ h => ?_⟩
  · have h := eqGeodesicImage flatMetric g' e Set.univ (line a b) (s - 1) (s + 1) he he' hg' isOpen_univ
      (fun μ ν => flat_C1 _ μ ν) (fun z _ μ ν => flat_symm z μ ν) (fun z _ => det_flat z) (contDiff_line a b)
      (by linarith) (fun _ _ => trivial) (fun r _ => line_unit hb r) s ⟨by linarith, by linarith⟩
    exact ⟨h.1, (eq46 g' _ s).2 h.2⟩
  · exact (eqCoordInv flatMetric g' e he he' hg' (line a b) s₁ s₂).1 (line_stationary hb s₁ s₂ h)

/-! ## `EqFootnoteSecond`: diag(−1, −(1 + x₁²), −1, 1) -/

theorem pd_fn11 (c : Fin 4) (w : Pt) :
    pd (fun z : Pt => -(1 + z 0 ^ 2)) c w = -(2 * w 0 * if (0 : Fin 4) = c then 1 else 0) := by
  have hfun : (fun z : Pt => -(1 + z 0 ^ 2)) = fun z => -(1 + z 0 * z 0) := funext fun z => by ring
  rw [hfun, pd_neg (fun z : Pt => 1 + z 0 * z 0),
    pd_add (f := fun _ : Pt => (1 : ℝ)) (h := fun z : Pt => z 0 * z 0) (differentiableAt_const _)
      ((differentiableAt_apply _ _).mul (differentiableAt_apply _ _)), pd_const',
    pd_mul (f := fun z : Pt => z 0) (h := fun z : Pt => z 0) (differentiableAt_apply _ _)
      (differentiableAt_apply _ _), pd_coord']
  ring

theorem fnField_apply (z : Pt) (μ ν : Fin 4) :
    fnField z μ ν = if μ = 1 ∧ ν = 1 then -(1 + z 0 ^ 2) else flatMetric 0 μ ν := by
  fin_cases μ <;> fin_cases ν <;> simp [fnField, flatMetric]

theorem pd_fnField (μ ν c : Fin 4) (w : Pt) :
    pd (fun z => fnField z μ ν) c w = if μ = 1 ∧ ν = 1 ∧ c = 0 then -2 * w 0 else 0 := by
  by_cases h : μ = 1 ∧ ν = 1
  · have hfun : (fun z => fnField z μ ν) = fun z : Pt => -(1 + z 0 ^ 2) :=
      funext fun z => by rw [fnField_apply, ite_eq_left h]
    rw [hfun, pd_fn11]
    by_cases hc : c = 0
    · subst hc; rw [ite_eq_left rfl, ite_eq_left ⟨h.1, h.2, rfl⟩]; ring
    · rw [ite_eq_right (Ne.symm hc), ite_eq_right (fun h' => hc h'.2.2)]; ring
  · have hfun : (fun z => fnField z μ ν) = fun _ : Pt => flatMetric 0 μ ν :=
      funext fun z => by rw [fnField_apply, ite_eq_right h]
    rw [hfun, pd_const', ite_eq_right (fun h' => h ⟨h'.1, h'.2.1⟩)]

theorem fnField_inv (z : Pt) : (fnField z)⁻¹ = Matrix.diagonal ![-1, -(1 + z 0 ^ 2)⁻¹, -1, 1] := by
  have hpos : (1 + z 0 ^ 2) ≠ 0 := by positivity
  refine Matrix.inv_eq_right_inv ?_
  simp only [fnField]
  rw [diagonal_mul_diagonal, ← diagonal_one]
  arith_congr
  funext i
  fin_cases i <;> simp
  rw [show -z 0 ^ 2 + -1 = -(1 + z 0 ^ 2) by ring, neg_mul, neg_neg, mul_inv_cancel₀ hpos]

theorem chr23_fnField (μ ν τ : Fin 4) (z : Pt) :
    chr23 fnField μ ν τ z = ![-1, -(1 + z 0 ^ 2)⁻¹, -1, 1] τ * br fnField μ ν τ z := by
  simp only [chr23, gup_apply, fnField_inv, diagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true]

theorem eqFootnoteSecond : EqFootnoteSecond := by
  have h110 : chr23 fnField 1 1 0 = fun z => -z 0 := by
    funext z; rw [chr23_fnField]; simp [br, pd_fnField]
  have h100 : chr23 fnField 1 0 0 = fun _ => 0 := by
    funext z; rw [chr23_fnField]; simp [br, pd_fnField]
  have h0 : ∀ μ ν τ, chr23 fnField μ ν τ 0 = 0 := by
    intro μ ν τ; rw [chr23_fnField]; simp [br, pd_fnField]
  refine ⟨fun y ρ μ σ τ => B43_const _ y ρ μ σ τ, fun μ ν => ?_, ?_, fun μ ν σ => ?_, ?_⟩
  · by_cases h : μ = 1 ∧ ν = 1
    · rw [show (fun z => fnField z μ ν) = fun z : Pt => -(1 + z 0 ^ 2) from
        funext fun z => by rw [fnField_apply, ite_eq_left h]]
      fun_prop
    · rw [show (fun z => fnField z μ ν) = fun _ : Pt => flatMetric 0 μ ν from
        funext fun z => by rw [fnField_apply, ite_eq_right h]]
      exact contDiff_const
  · ext μ ν
    rw [fnField_apply]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; simp [flatMetric]
    · rfl
  · rw [pd_fnField, show (fun z => flatMetric z μ ν) = fun _ : Pt => flatMetric 0 μ ν from rfl, pd_const']
    simp
  · simp only [B43, h110, h100, h0, zero_mul, Finset.sum_const_zero, sub_zero, add_zero, pd_const']
    rw [pd_neg (fun z : Pt => z 0), pd_coord']
    simp

/-! ## `EqNoRelations`: a quadratic substitution -/


theorem pd_shift (y w : Pt) (σ ρ : Fin 4) : pd (fun z : Pt => z σ - y σ) ρ w = if σ = ρ then 1 else 0 := by
  rw [pd_sub (f := fun z : Pt => z σ) (h := fun _ : Pt => y σ) (differentiableAt_apply σ w)
    (differentiableAt_const _), pd_coord', pd_const', sub_zero]

theorem pd_linShift (y w : Pt) (a : Fin 4 → ℝ) (ρ : Fin 4) :
    pd (fun z : Pt => ∑ σ, a σ * (z σ - y σ)) ρ w = a ρ := by
  rw [pd_sum (F := fun σ z => a σ * (z σ - y σ))
    (fun σ => ((differentiableAt_apply σ w).sub (differentiableAt_const (y σ))).const_mul (a σ)) ρ]
  have h : ∀ σ, pd (fun z : Pt => a σ * (z σ - y σ)) ρ w = a σ * if σ = ρ then 1 else 0 := fun σ => by
    rw [pd_const_mul (f := fun z : Pt => z σ - y σ)
      ((differentiableAt_apply σ w).sub (differentiableAt_const (y σ))) (a σ) ρ, pd_shift]
  simp [h]

theorem pd_affine (y w : Pt) (m : ℝ) (a : Fin 4 → ℝ) (ρ : Fin 4) :
    pd (fun z : Pt => m + ∑ σ, a σ * (z σ - y σ)) ρ w = a ρ := by
  rw [pd_add (f := fun _ : Pt => m) (h := fun z : Pt => ∑ σ, a σ * (z σ - y σ)) (differentiableAt_const _)
    (by fun_prop), pd_const', pd_linShift, zero_add]

theorem pd_quad (y w : Pt) (A : Fin 4 → Fin 4 → ℝ) (ρ : Fin 4) :
    pd (fun z : Pt => ∑ σ, ∑ τ, A σ τ * (z σ - y σ) * (z τ - y τ)) ρ w
      = ∑ τ, (A ρ τ + A τ ρ) * (w τ - y τ) := by
  have hd : ∀ σ, DifferentiableAt ℝ (fun z : Pt => z σ - y σ) w := fun σ =>
    (differentiableAt_apply σ w).sub (differentiableAt_const (y σ))
  rw [Einstein1915.Nov4.pd_sum2 (F := fun σ τ z => A σ τ * (z σ - y σ) * (z τ - y τ))
    (fun σ τ => ((hd σ).const_mul (A σ τ)).mul (hd τ)) ρ]
  have h : ∀ σ τ, pd (fun z : Pt => A σ τ * (z σ - y σ) * (z τ - y τ)) ρ w
      = A σ τ * (w σ - y σ) * (if τ = ρ then 1 else 0) + (w τ - y τ) * (A σ τ * if σ = ρ then 1 else 0) := by
    intro σ τ
    rw [pd_mul (f := fun z : Pt => A σ τ * (z σ - y σ)) (h := fun z : Pt => z τ - y τ)
        ((hd σ).const_mul (A σ τ)) (hd τ) ρ,
      pd_const_mul (f := fun z : Pt => z σ - y σ) (hd σ) (A σ τ) ρ, pd_shift, pd_shift]
  simp only [h]
  fin_cases ρ <;> simp [Fin.sum_univ_four] <;> ring

/-- c_{μνρ} = ½(D_{μνρ} + D_{ρνμ} − D_{μρν}). -/
noncomputable def cNR (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (μ ν ρ : Fin 4) : ℝ := (D μ ν ρ + D ρ ν μ - D μ ρ ν) / 2

/-- Q_{κμρ} = Σ_l ε_κ (M⁻¹)_{lκ} c_{μlρ}. -/
noncomputable def QNR (M : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (κ μ ρ : Fin 4) : ℝ :=
  ∑ l, eta4 κ κ * M⁻¹ l κ * cNR D μ l ρ

/-- The substitution φ_κ(z) = y_κ + Σ_σ M_{κσ}(z_σ − y_σ) + ½ Σ_{στ} Q_{κστ}(z_σ − y_σ)(z_τ − y_τ). -/
noncomputable def phiNR (y : Pt) (M : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) : Pt → Pt :=
  fun z κ => y κ + (∑ σ, M κ σ * (z σ - y σ) + ∑ σ, ∑ τ, QNR M D κ σ τ / 2 * (z σ - y σ) * (z τ - y τ))

/-- Its Jacobian entry at z: M_{κμ} + Σ_τ Q_{κμτ}(z_τ − y_τ). -/
noncomputable def JNR (y : Pt) (M : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (κ μ : Fin 4)
    (z : Pt) : ℝ :=
  M κ μ + ∑ τ, QNR M D κ μ τ * (z τ - y τ)

section NoRelations

variable {D : Fin 4 → Fin 4 → Fin 4 → ℝ}

theorem cNR_symm (hD : ∀ μ ν σ, D μ ν σ = D ν μ σ) (μ ν ρ : Fin 4) : cNR D μ ν ρ = cNR D ρ ν μ := by
  simp only [cNR]; linear_combination hD ρ μ ν / 2

theorem cNR_add (hD : ∀ μ ν σ, D μ ν σ = D ν μ σ) (μ ν ρ : Fin 4) : cNR D μ ν ρ + cNR D ν μ ρ = D μ ν ρ := by
  simp only [cNR]; linear_combination (hD ν μ ρ + hD ρ ν μ + hD ρ μ ν) / 2

theorem QNR_symm (M : Matrix (Fin 4) (Fin 4) ℝ) (hD : ∀ μ ν σ, D μ ν σ = D ν μ σ) (κ μ ρ : Fin 4) :
    QNR M D κ μ ρ = QNR M D κ ρ μ := by
  simp only [QNR]; exact Finset.sum_congr rfl fun l _ => by rw [cNR_symm hD μ l ρ]

theorem eta4_sq (κ : Fin 4) : eta4 κ κ * eta4 κ κ = 1 := by
  fin_cases κ <;> simp [Einstein1915.Nov18.eta4]

theorem QNR_key {M : Matrix (Fin 4) (Fin 4) ℝ} (hdet : M.det ≠ 0) (μ ν ρ : Fin 4) :
    ∑ κ, eta4 κ κ * M κ ν * QNR M D κ μ ρ = cNR D μ ν ρ := by
  have hMM : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M (isUnit_iff_ne_zero.mpr hdet)
  have h1 : ∀ l, ∑ κ, M⁻¹ l κ * M κ ν = if l = ν then 1 else 0 := fun l => by
    have := congrFun (congrFun hMM l) ν
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    exact this
  calc ∑ κ, eta4 κ κ * M κ ν * QNR M D κ μ ρ = ∑ l, (∑ κ, M⁻¹ l κ * M κ ν) * cNR D μ l ρ := by
        simp only [QNR, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun κ _ => ?_
        linear_combination (M κ ν * M⁻¹ l κ * cNR D μ l ρ) * eta4_sq κ
    _ = cNR D μ ν ρ := by simp [h1]

theorem differentiable_JNR (y : Pt) (M : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ)
    (κ μ : Fin 4) : Differentiable ℝ (JNR y M D κ μ) := by
  unfold JNR; fun_prop

theorem pd_JNR (y w : Pt) (M : Matrix (Fin 4) (Fin 4) ℝ) (κ μ ρ : Fin 4) :
    pd (JNR y M D κ μ) ρ w = QNR M D κ μ ρ :=
  pd_affine y w (M κ μ) (QNR M D κ μ) ρ

theorem JNR_self (y : Pt) (M : Matrix (Fin 4) (Fin 4) ℝ) (κ μ : Fin 4) : JNR y M D κ μ y = M κ μ := by
  simp [JNR]

theorem jac_phiNR (y w : Pt) (M : Matrix (Fin 4) (Fin 4) ℝ) (hD : ∀ μ ν σ, D μ ν σ = D ν μ σ) (κ ρ : Fin 4) :
    jac (phiNR y M D) w κ ρ = JNR y M D κ ρ w := by
  simp only [jac, of_apply, phiNR]
  rw [pd_add (f := fun _ : Pt => y κ)
      (h := fun z : Pt => ∑ σ, M κ σ * (z σ - y σ) + ∑ σ, ∑ τ, QNR M D κ σ τ / 2 * (z σ - y σ) * (z τ - y τ))
      (differentiableAt_const _) (by fun_prop),
    pd_add (f := fun z : Pt => ∑ σ, M κ σ * (z σ - y σ))
      (h := fun z : Pt => ∑ σ, ∑ τ, QNR M D κ σ τ / 2 * (z σ - y σ) * (z τ - y τ)) (by fun_prop) (by fun_prop),
    pd_const', pd_linShift, pd_quad, zero_add, JNR]
  arith_congr
  refine Finset.sum_congr rfl fun τ _ => ?_
  rw [QNR_symm M hD κ τ ρ]; ring

end NoRelations

theorem eqNoRelations : EqNoRelations := by
  intro y M D hdet hD
  have hjy : jac (phiNR y M D) y = M := by ext κ ρ; rw [jac_phiNR y y M hD, JNR_self]
  refine ⟨phiNR y M D, ?_, hjy, by simp only [flatPull, hjy], fun μ ν σ => ?_⟩
  · rw [contDiff_pi]; intro κ; simp only [phiNR]; fun_prop
  · have hfun : (fun z => flatPull (phiNR y M D) z μ ν)
        = fun z => ∑ κ, eta4 κ κ * JNR y M D κ μ z * JNR y M D κ ν z := by
      funext z; simp only [flatPull, g3, of_apply, jac_phiNR y z M hD]
    have hterm : ∀ κ, pd (fun z => eta4 κ κ * JNR y M D κ μ z * JNR y M D κ ν z) σ y
        = eta4 κ κ * M κ μ * QNR M D κ ν σ + eta4 κ κ * M κ ν * QNR M D κ μ σ := fun κ => by
      rw [pd_mul (f := fun z => eta4 κ κ * JNR y M D κ μ z) (h := JNR y M D κ ν)
          (((differentiable_JNR y M D κ μ) y).const_mul _) ((differentiable_JNR y M D κ ν) y) σ,
        pd_const_mul (f := JNR y M D κ μ) ((differentiable_JNR y M D κ μ) y) _ σ, pd_JNR, pd_JNR,
        JNR_self, JNR_self]
      ring
    rw [hfun, pd_sum (F := fun κ z => eta4 κ κ * JNR y M D κ μ z * JNR y M D κ ν z)
      (fun κ => (((differentiable_JNR y M D κ μ) y).const_mul _).mul
      ((differentiable_JNR y M D κ ν) y)) σ]
    simp only [hterm, Finset.sum_add_distrib, QNR_key hdet]
    rw [add_comm]
    exact cNR_add hD μ ν σ

/-! ## Unprinted: (45), (46) and `flatPull` in the notation of 1915 and of (11) -/

/-- Γ^τ_{μν} of (45) is the Γ of 4 November (15), −Σ_α (g⁻¹)_{τα} [μν, α], where g is symmetric at the point. -/
theorem gam45_eq_nov4 {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {z : Pt} (hs : ∀ μ ν, g z μ ν = g z ν μ) (μ ν τ : Fin 4) :
    Gam45 g μ ν τ z = Einstein1915.Nov4.Γ g μ ν τ z := by
  simp only [Gam45, Einstein1915.Nov4.Γ, chr23_eq_chr hs]

/-- The right side of (46) is that of 18 November (7), Σ_στ Γ^ν_{στ} w_σ w_τ, where g is symmetric at the point. -/
theorem rhs46_eq_rhs7 {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt} (hs : ∀ μ ν, g y μ ν = g y ν μ) (u : Pt)
    (τ : Fin 4) : rhs46 g y u τ = Einstein1915.Nov18.rhs7 g y u τ := by
  simp only [rhs46, Einstein1915.Nov18.rhs7, gam45_eq_nov4 hs]

/-- leg 21's `g3` of A⁻¹ is the law (11) of the values (4) with J = A, for every array A. -/
theorem g3_inv (A : Matrix (Fin 4) (Fin 4) ℝ) (w : Pt) : g3 A⁻¹ = Matrix.of (cov2 A (flatMetric w)) := by
  ext σ τ
  simp [g3, cov2, flatMetric, Einstein1915.Nov18.eta4, diagonal_apply, Fin.sum_univ_four]

/-- `flatPull φ` at x′ is the law (11) of the values (4) at the K₀ point φ(x′), with J = ∂x′/∂x = (∂φ/∂x′)⁻¹, where
det ∂φ/∂x′ ≠ 0. -/
theorem flatPull_eq_cov2 (φ : Pt → Pt) (z : Pt) (hd : (jac φ z).det ≠ 0) :
    flatPull φ z = Matrix.of (cov2 (jac φ z)⁻¹ (flatMetric (φ z))) := by
  rw [← g3_inv, Matrix.nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd)]
  rfl

/-- The field g′ of `Eq46K1` (the law (11) of (4) under e) is `flatPull e⁻¹`: the values (4) of K₀ seen in K₁. -/
theorem eq46K1_field (e : Pt ≃ Pt) (he : ContDiff ℝ 2 e) (he' : ContDiff ℝ 2 e.symm) (z : Pt) :
    Matrix.of (cov2 (jac e z) (flatMetric z)) = flatPull e.symm (e z) := by
  rw [flatPull, jac_symm e he he' z, g3_inv _ z]

/-! ## Further lemmas -/

theorem dd_line (a b : Pt) (s : ℝ) : deriv (deriv (line a b)) s = 0 := by
  simp [deriv_line]

/-- The field g_{μν} = diag(e^{x₁}, 0, 0, 0): symmetric and C^∞, with g = 0 everywhere. -/
noncomputable def degG : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun z => Matrix.diagonal ![Real.exp (z 0), 0, 0, 0]

theorem chr23_degG (μ ν τ : Fin 4) (z : Pt) : chr23 degG μ ν τ z = 0 := by
  have h : (degG z).det = 0 := by simp [degG, det_diagonal, Fin.prod_univ_four]
  simp [chr23, gup_det_zero _ h]

/-- For `EqArcConserved`: det g ≠ 0 cannot be dropped. For g = diag(e^{x₁}, 0, 0, 0) (symmetric, C^∞) every g^{μν} is 0
(Lean's inverse of a singular array), so every {μν, τ} is 0 and the line x(s) = s e₁ satisfies (46); along it w² = e^s,
1 at s = 0 and e at s = 1. -/
theorem eqArcConserved_needs_det : ¬ ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (x : ℝ → Pt) (a b : ℝ),
    IsOpen U → (∀ μ ν, ContDiffOn ℝ 1 (fun z => g z μ ν) U) → (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) →
    (∀ s ∈ Set.Ioo a b, x s ∈ U ∧ DifferentiableAt ℝ x s ∧ DifferentiableAt ℝ (deriv x) s ∧ Motion46 g x s) →
    ∀ s₁ ∈ Set.Ioo a b, ∀ s₂ ∈ Set.Ioo a b, wsq g x s₁ = wsq g x s₂ := by
  intro h
  have hC : ∀ μ ν, ContDiffOn ℝ 1 (fun z => degG z μ ν) Set.univ := fun μ ν => by
    apply ContDiff.contDiffOn
    fin_cases μ <;> fin_cases ν <;> simp [degG] <;> fun_prop
  have hs : ∀ z ∈ (Set.univ : Set Pt), ∀ μ ν, degG z μ ν = degG z ν μ := fun z _ μ ν => by
    fin_cases μ <;> fin_cases ν <;> simp [degG]
  have hm : ∀ s ∈ Set.Ioo (-1 : ℝ) 2, line 0 ![1, 0, 0, 0] s ∈ Set.univ ∧
      DifferentiableAt ℝ (line 0 ![1, 0, 0, 0]) s ∧ DifferentiableAt ℝ (deriv (line 0 ![1, 0, 0, 0])) s ∧
      Motion46 degG (line 0 ![1, 0, 0, 0]) s := fun s _ => by
    refine ⟨trivial, (line_hasDerivAt _ _ s).differentiableAt, ?_, fun τ => ?_⟩
    · rw [deriv_line]; exact differentiableAt_const _
    · simp [dd_line, rhs46, Gam45, chr23_degG]
  have hw : ∀ s, wsq degG (line 0 ![1, 0, 0, 0]) s = Real.exp s := fun s => by
    simp [wsq, quad, deriv_line, degG, line, Fin.sum_univ_four, diagonal_apply]
  have := h degG Set.univ (line 0 ![1, 0, 0, 0]) (-1) 2 isOpen_univ hC hs hm 0 ⟨by norm_num, by norm_num⟩ 1
    ⟨by norm_num, by norm_num⟩
  rw [hw, hw, Real.exp_zero] at this
  have h1 := (Real.exp_eq_one_iff 1).mp this.symm
  norm_num at h1

/-- For `EqGammaZero`: its second part needs dx₄/ds(0) ≠ 0. The line x(s) = s e₁ in the field (4) satisfies (46) with
every Γ^τ_{μν} 0 and has dx₄/ds = 0; the affine formula for x₁ at s = 1 reads 1 = 0 + (1/0)·0 = 0 (Lean's division by
0). -/
theorem eqGammaZero_needs_time : ¬ ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : ℝ → Pt), ContDiff ℝ 2 x →
    (∀ s, Motion46 g x s) → (∀ s μ ν τ, Gam45 g μ ν τ (x s) = 0) →
    x = line (x 0) (deriv x 0) ∧ ∀ s i, x s i = x 0 i + deriv x 0 i / deriv x 0 3 * (x s 3 - x 0 3) := by
  intro h
  have := (h flatMetric (line 0 ![1, 0, 0, 0]) (contDiff_line _ _)
    (fun s τ => by simp [dd_line, rhs46, gam_flat]) (fun s μ ν τ => gam_flat μ ν τ _)).2 1 0
  simp [line, deriv_line] at this

/-- The field g_{μν} = diag(−(1 + x₁), −1, −1, −1): symmetric, with the values −1 at the origin. -/
noncomputable def negG : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun z => Matrix.diagonal ![-(1 + z 0), -1, -1, -1]

theorem pd_negG (μ ν c : Fin 4) (w : Pt) :
    pd (fun z => negG z μ ν) c w = if μ = 0 ∧ ν = 0 ∧ c = 0 then -1 else 0 := by
  by_cases h : μ = 0 ∧ ν = 0
  · obtain ⟨rfl, rfl⟩ := h
    have he : (fun z => negG z 0 0) = fun z : Pt => -1 + ∑ σ, ![-1, 0, 0, 0] σ * (z σ - (0 : Pt) σ) := by
      funext z; simp [negG, Fin.sum_univ_four]; ring
    rw [he, pd_affine]
    fin_cases c <;> simp
  · have he : (fun z => negG z μ ν) = fun _ : Pt => negG 0 μ ν := by
      funext z; fin_cases μ <;> fin_cases ν <;> simp_all [negG]
    rw [he, pd_const', ite_eq_right (fun h' => h ⟨h'.1, h'.2.1⟩)]

/-- For `EqDeviation`: the hypothesis of a direction of real ds cannot be dropped. For g = diag(−(1 + x₁), −1, −1, −1)
(symmetric) at the origin g_{μν} u_μ u_ν = −Σ_ν u_ν² is never 1, so the left side holds vacuously, while Γ¹_{11} = −½
there. (A simpler field than −e^{2x₁} times the unit array, with the same feature.) -/
theorem eqDeviation_needs_pos : ¬ ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt), IsOpen U → y ∈ U →
    (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) →
    ((∀ u, quad (g y) u = 1 → ∀ τ, rhs46 g y u τ = 0) ↔ ∀ μ ν τ, Gam45 g μ ν τ y = 0) := by
  intro h
  have hs : ∀ z ∈ (Set.univ : Set Pt), ∀ μ ν, negG z μ ν = negG z ν μ := fun z _ μ ν => by
    fin_cases μ <;> fin_cases ν <;> simp [negG]
  have hq : ∀ u, quad (negG 0) u ≠ 1 := fun u hu => by
    simp [quad, negG, Fin.sum_univ_four, diagonal_apply] at hu
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2), sq_nonneg (u 3)]
  have hinv : (negG 0)⁻¹ = negG 0 := by
    refine Matrix.inv_eq_right_inv ?_
    simp only [negG]
    rw [diagonal_mul_diagonal, ← diagonal_one]
    arith_congr; funext i; fin_cases i <;> simp
  have hΓ : Gam45 negG 0 0 0 0 = -1 / 2 := by
    simp only [Gam45, chr23, gup_apply, hinv, br, pd_negG]
    simp [negG, diagonal_apply]
    norm_num
  have := (h negG Set.univ 0 isOpen_univ (Set.mem_univ _) hs).1 (fun u hu => absurd hu (hq u)) 0 0 0
  rw [hΓ] at this
  norm_num at this

/-- (46) as printed, with dx_ν/ds in both factors, read as a sum over μ and ν (the reading, adding two sums the printed
index pattern does not license: ν occurs three times, μ once): for each τ, d²x_τ/ds² = Σ_μ Σ_ν Γ^τ_{μν} dx_ν/ds dx_ν/ds.
The control of `printed46_false`. -/
def Printed46Sum (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : ℝ → Pt) (s : ℝ) : Prop :=
  ∀ τ, deriv (deriv x) s τ = ∑ μ, ∑ ν, Gam45 g μ ν τ (x s) * deriv x s ν * deriv x s ν

/-- (46) as printed is false. The curve x(s) = (1 + s, 0, 0, √2 s) in `fnField` has w = 1 and satisfies (46) at every s
(dx₂/ds = 0 removes every nonzero Γ^τ_{μν}), while the printed form fails at s = 0: its row τ = 2 has the term Γ²_{21}
(dx₁/ds)² = −½ and no other. -/
theorem printed46_false :
    (∀ s, dsdl fnField (line ![1, 0, 0, 0] ![1, 0, 0, Real.sqrt 2]) s = 1 ∧
      Motion46 fnField (line ![1, 0, 0, 0] ![1, 0, 0, Real.sqrt 2]) s) ∧
    ¬ Printed46Sum fnField (line ![1, 0, 0, 0] ![1, 0, 0, Real.sqrt 2]) 0 := by
  have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  refine ⟨fun s => ⟨?_, fun τ => ?_⟩, fun h => ?_⟩
  · have hq : quad (fnField (line ![1, 0, 0, 0] ![1, 0, 0, Real.sqrt 2] s)) ![1, 0, 0, Real.sqrt 2] = 1 := by
      simp [quad, fnField, Fin.sum_univ_four, diagonal_apply, h2]
      norm_num
    simp only [dsdl, wsq, deriv_line]
    rw [hq, Real.sqrt_one]
  · rw [dd_line]
    simp [rhs46, Gam45, chr23_fnField, br, pd_fnField, deriv_line, Fin.sum_univ_four]
  · have := h 1
    rw [dd_line] at this
    simp [Gam45, chr23_fnField, br, pd_fnField, deriv_line, line, Fin.sum_univ_four] at this

/-- ε_{abc} on the indices 0, 1, 2 (Einstein's 1, 2, 3); 0 when an index is 3. -/
noncomputable def eps3 (a b c : Fin 4) : ℝ :=
  if (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 1 ∧ b = 2 ∧ c = 0) ∨ (a = 2 ∧ b = 0 ∧ c = 1) then 1
  else if (a = 1 ∧ b = 0 ∧ c = 2) ∨ (a = 2 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 2 ∧ c = 1) then -1 else 0

theorem eps3_cyc (a b c : Fin 4) : eps3 a c b + eps3 b c a = 0 := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [eps3]

theorem eps3_anti (a b c : Fin 4) : eps3 a b c = -eps3 b a c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [eps3]

/-- The field g_{ab} = (4) + Σ_c ε_{abc} x_c: in Einstein's indices g₁₂ = x₃, g₂₃ = x₁, g₃₁ = x₂ and the negatives in
the transposed places; symmetric at the origin only. -/
noncomputable def antiG : Pt → Matrix (Fin 4) (Fin 4) ℝ :=
  fun z => Matrix.of fun a b => flatMetric 0 a b + ∑ c, eps3 a b c * z c

theorem pd_antiG (a b c : Fin 4) (w : Pt) : pd (fun z => antiG z a b) c w = eps3 a b c := by
  have he : (fun z => antiG z a b) = fun z : Pt => flatMetric 0 a b + ∑ σ, eps3 a b σ * (z σ - (0 : Pt) σ) := by
    funext z; simp [antiG]
  rw [he, pd_affine]

theorem antiG_zero : antiG 0 = flatMetric 0 := by
  ext a b; simp [antiG]

theorem flat_inv0 : (flatMetric 0)⁻¹ = flatMetric 0 := by
  refine Matrix.inv_eq_right_inv ?_
  simp only [flatMetric]
  rw [diagonal_mul_diagonal, ← diagonal_one]
  arith_congr; funext i; fin_cases i <;> simp

theorem chr23_antiG (μ ν τ : Fin 4) :
    chr23 antiG μ ν τ 0 = -(1 / 2) * ∑ α, flatMetric 0 α τ * eps3 μ ν α := by
  simp only [chr23, gup_apply, antiG_zero, flat_inv0, br, pd_antiG]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  linear_combination (flatMetric 0 α τ / 2) * eps3_cyc μ ν α

/-- For `EqDeviation`: symmetry of g on an open set around y cannot be weakened to symmetry at y. For `antiG` (symmetric
at the origin, where it has the values (4)) every {μν, τ} at the origin is −½ ε_{μνα} g^{ατ}, so Γ^τ_{μν} is
antisymmetric in μ, ν there and every right side of (46) is 0, while Γ³_{12} = −½. -/
theorem eqDeviation_needs_local_symm : ¬ ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt), IsOpen U →
    y ∈ U → (∀ μ ν, g y μ ν = g y ν μ) → (∃ v₀, 0 < quad (g y) v₀) →
    ((∀ u, quad (g y) u = 1 → ∀ τ, rhs46 g y u τ = 0) ↔ ∀ μ ν τ, Gam45 g μ ν τ y = 0) := by
  intro h
  have hG : ∀ μ ν τ, Gam45 antiG μ ν τ 0 = 1 / 2 * ∑ α, flatMetric 0 α τ * eps3 μ ν α := fun μ ν τ => by
    rw [Gam45, chr23_antiG]; ring
  have hX : ∀ τ μ ν, Gam45 antiG μ ν τ 0 = -Gam45 antiG ν μ τ 0 := fun τ μ ν => by
    rw [hG, hG, ← mul_neg, ← Finset.sum_neg_distrib]
    arith_congr
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [eps3_anti ν μ α]; ring
  have hs : ∀ μ ν, antiG 0 μ ν = antiG 0 ν μ := fun μ ν => by rw [antiG_zero]; exact flat_symm 0 μ ν
  have hv : ∃ v₀, 0 < quad (antiG 0) v₀ := ⟨![0, 0, 0, 1], by
    rw [antiG_zero]; simp [quad, flatMetric, Fin.sum_univ_four, diagonal_apply]⟩
  have hl : ∀ u, quad (antiG 0) u = 1 → ∀ τ, rhs46 antiG 0 u τ = 0 := fun u _ τ =>
    quad_antisym (Matrix.of fun μ ν => Gam45 antiG μ ν τ 0) (hX τ) u
  have := (h antiG Set.univ 0 isOpen_univ (Set.mem_univ _) hs hv).1 hl 0 1 2
  rw [hG] at this
  simp [flatMetric, eps3, diagonal_apply] at this

/-- The field g_{μν} = diag(−1, −(1 + 2x₁), −1, 1): affine entries, the values (4) at the origin. -/
noncomputable def ffG : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun z => Matrix.diagonal ![-1, -(1 + 2 * z 0), -1, 1]

theorem pd_ffG (μ ν c : Fin 4) (w : Pt) :
    pd (fun z => ffG z μ ν) c w = if μ = 1 ∧ ν = 1 ∧ c = 0 then -2 else 0 := by
  by_cases h : μ = 1 ∧ ν = 1
  · obtain ⟨rfl, rfl⟩ := h
    have he : (fun z => ffG z 1 1) = fun z : Pt => -1 + ∑ σ, ![-2, 0, 0, 0] σ * (z σ - (0 : Pt) σ) := by
      funext z; simp [ffG, Fin.sum_univ_four]; ring
    rw [he, pd_affine]
    fin_cases c <;> simp
  · have he : (fun z => ffG z μ ν) = fun _ : Pt => ffG 0 μ ν := by
      funext z; fin_cases μ <;> fin_cases ν <;> simp_all [ffG]
    rw [he, pd_const', ite_eq_right (fun h' => h ⟨h'.1, h'.2.1⟩)]

theorem pd2_ffG (μ ν a b : Fin 4) (w : Pt) : pd2 (fun z => ffG z μ ν) a b w = 0 := by
  have h : pd (fun z => ffG z μ ν) a = fun _ => if μ = 1 ∧ ν = 1 ∧ a = 0 then -2 else 0 :=
    funext fun w => pd_ffG μ ν a w
  rw [pd2, h, pd_const']

theorem ffG_inv (z : Pt) (hz : 1 + 2 * z 0 ≠ 0) :
    (ffG z)⁻¹ = Matrix.diagonal ![-1, -(1 + 2 * z 0)⁻¹, -1, 1] := by
  refine Matrix.inv_eq_right_inv ?_
  simp only [ffG]
  rw [diagonal_mul_diagonal, ← diagonal_one]
  arith_congr; funext i
  fin_cases i <;> simp
  rw [show -(2 * z 0) + -1 = -(1 + 2 * z 0) by ring, neg_mul, neg_neg, mul_inv_cancel₀ hz]

theorem chr23_ffG (μ ν τ : Fin 4) (z : Pt) : chr23 ffG μ ν τ z = gup (ffG z) τ τ * br ffG μ ν τ z := by
  rw [chr23, Finset.sum_eq_single τ (fun α _ hα => by
    rw [gup_apply, ffG, inv_diagonal, diagonal_apply_ne _ hα, zero_mul]) (by simp)]

/-- The "(und ersten)" of the footnote. `ffG` = diag(−1, −(1 + 2x₁), −1, 1), C^∞, has at the origin the values of (4)
and, like (4), every second derivative 0 (its entries are affine), but B¹_{221} = −1 there, where (4) has 0: the first
derivatives enter the B^ϱ_{μστ} through the products of the {μν, τ} ({21, 2}{22, 1} = 1 · (−1)). With `EqFootnoteSecond`
(the same values and first derivatives as (4), B¹_{221} = 1), the values with the first derivatives do not fix the
B^ϱ_{μστ}, nor the values with the second derivatives. (A field, with 1 + c x₁, gives −c²/4.) -/
theorem footnote_first_derivatives :
    (∀ μ ν, ContDiff ℝ ∞ (fun z => ffG z μ ν)) ∧ ffG 0 = flatMetric 0 ∧
    (∀ μ ν a b, pd2 (fun z => ffG z μ ν) a b 0 = pd2 (fun z => flatMetric z μ ν) a b 0) ∧
    B43 flatMetric 0 0 1 1 0 = 0 ∧ B43 ffG 0 0 1 1 0 = -1 := by
  have h110 : chr23 ffG 1 1 0 =ᶠ[𝓝 0] fun _ => -1 := by
    have hU : IsOpen {z : Pt | 1 + 2 * z 0 ≠ 0} := isOpen_ne_fun (by fun_prop) continuous_const
    filter_upwards [hU.mem_nhds (by simp : (0 : Pt) ∈ {z : Pt | 1 + 2 * z 0 ≠ 0})] with z hz
    rw [chr23_ffG, gup_apply, ffG_inv z hz]
    simp [br, pd_ffG]
  have h100 : chr23 ffG 1 0 0 = fun _ => 0 := by
    funext z; rw [chr23_ffG]; simp [br, pd_ffG]
  have h0 : ∀ μ ν τ, chr23 ffG μ ν τ 0 = ![-1, -1, -1, 1] τ * br ffG μ ν τ 0 := fun μ ν τ => by
    rw [chr23_ffG, gup_apply, ffG_inv 0 (by simp)]
    fin_cases τ <;> simp
  refine ⟨fun μ ν => ?_, ?_, fun μ ν a b => ?_, B43_const _ 0 0 1 1 0, ?_⟩
  · fin_cases μ <;> fin_cases ν <;> simp [ffG] <;> fun_prop
  · ext μ ν; fin_cases μ <;> fin_cases ν <;> simp [ffG, flatMetric]
  · rw [pd2_ffG, pd2, show (fun z => flatMetric z μ ν) = fun _ : Pt => flatMetric 0 μ ν from rfl,
      show pd (fun _ : Pt => flatMetric 0 μ ν) a = fun _ => 0 from funext fun w => pd_const' _ a w, pd_const']
  · simp only [B43, pd_eq_of_eventuallyEq h110, h100, pd_const', h0, br, pd_ffG, Fin.sum_univ_four]
    norm_num

end Einstein1916.Grundlage
