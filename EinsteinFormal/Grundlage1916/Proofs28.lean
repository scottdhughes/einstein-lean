import EinsteinFormal.Core.ArithCongr
import EinsteinFormal.Grundlage1916.Proofs27
import EinsteinFormal.Grundlage1916.Statements28

/-!
# Proofs for *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 12, leg 28

The twelve Props of `Statements28.lean`.

* Regularity: {μν, τ} is differentiable at y where the g_{μν} are C² at y and g ≠ 0 at y (`differentiableAt_chr23`,
  through leg 27's `differentiableAt_inv4`); the entries of the Jacobian of a C³ map are C² (`jac_contDiff2`).
* The display of p. 800: ∂/∂x_τ of the field (26) (`pd_ext1`), then the algebra of the display with {μν, ϱ} written
  as a symmetrization (k_{μνϱ} + k_{νμϱ})/2, so that `ring` uses the symmetry (`amst_alg`, `eqAmst`). (42) and (43)
  follow from the display at (σ, τ) and (τ, σ) with ∂²A_μ symmetric (Schwarz, A C²) and {στ, ϱ} = {τσ, ϱ} (`eq42`).
* The Erweiterung of g vanishes by metric compatibility (leg 27's `metric_compat`), under its hypotheses: the g_{μν}
  symmetric on an open set containing y, g ≠ 0 at y (`eqExtG`).
* § 7 for B: tested on the rows of J, A_ϱ = J_{κϱ}, whose law (7) is the unit vector e_κ (`eqQuotientB`).
* The law of A_{μστ}: (27) of the field (26), whose law is (26)'s at every point (leg 26's `eq26`, `eq27`), and the
  difference by reindexing the triple sum (`eqAmstTensor`). The law of B by the print's route (`riem_vec_law`,
  `eqRiemTensor`): for a vector a at y, a′ = (7) of a, the field A_ϱ(z) = Σ_σ (∂x′_σ/∂x_ϱ)(z) a′_σ = (a′ J(z))_ϱ has the
  constant law a′ and A(y) = a (`cov1_vecMul`, `vecMul_cov1`); it is C² when e is C³, and g′ is symmetric, C² at e(y)
  and of nonzero determinant there; (42) in both systems and the law of A_{μστ} − A_{μτσ} give the law of the
  contraction with every a, and § 7 the law of B.
* Constant g: every {μν, τ} vanishes (`chr23_const`, `B43_const`); the field (4) under `bend` has g′₁₁ = −1 − 4x₁²
  at the image of x (`jac_symm`, leg 26's `jac_bend_symm`); under x′ = 2x the Jacobian is 2·1 (`jac_dil2`,
  `inv_two_smul`).
* (44): near y, ∂ lg√−g/∂x_α = {αϱ, ϱ} (`pdlog_chr`, through leg 27's (29a) at every point near y: the g_{μν} C²
  near y, g < 0 near y by continuity), so ∂² lg√−g/∂x_μ∂x_ν = ∂{μϱ, ϱ}/∂x_ν; then the algebra with the symmetrization
  (`eq44`). The law of B_{μν} contracts the law of B (`mixedN31`, `contract31`, `eq44Tensor`). √−g = 1 near y makes
  lg√−g = 0 near y and g = −1 at y (`eqCoordChoice`).
* Unprinted: (43) is minus the 4 November symbol {μϱ, στ} of (13) (`chr23_eq_chr`, `B43_eq_neg_curly`), so B_{μν} is
  the G_{μν} of 4 November (12) (`B44_eq_ricci`); B^ϱ_{μστ} is antisymmetric in σ, τ (`B43_antisymm`).
* Further lemmas, each a Prop with one hypothesis dropped or weakened, the others kept, refuted at one witness: `EqExtG`
  needs the symmetry of g near y, not at y only (`eqExtG_needs_local_symm`, leg 27's `tiltG`: ½ at (1, 2, 1)) and g ≠ 0
  (`eqExtG_needs_det`, diag(x₁, 1, 1, 1): 1 at (1, 1, 1)); `EqQuotientB` needs det J ≠ 0 (`eqQuotientB_needs_det`, J =
  0); `Eq44` needs g < 0, not only g ≠ 0 (`eq44_needs_sign`, `expG` = diag(e^{x₁}, 1, 1, 1), whose {μν, τ} are constant,
  `chr23_expG`: B_{11} = 0, R_{11} + S_{11} = ¼); `EqAmstTensor` needs g ≠ 0 (`eqAmstTensor_needs_det`, g = 0 and A =
  (0, x₁, 0, 0) under `bend`, `bend_cov_apply`: A′_{111} = −4 against 0).
-/

open Einstein1915.Nov4 (Pt pd pd2 br pd_add pd_sub pd_mul pd_sum pd_const pd_eq_of_eventuallyEq pd_neg
  pd_const_mul pd_log differentiableAt_pd pd2_comm)
open Matrix Finset Filter Topology
open scoped ContDiff

namespace Einstein1916.Grundlage

/-! ## Regularity -/

/-- {μν, τ} is differentiable at y where the g_{μν} are C² at y and g ≠ 0 at y. -/
theorem differentiableAt_chr23 {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt}
    (hg : ∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) y) (hd : (g y).det ≠ 0) (μ ν τ : Fin 4) :
    DifferentiableAt ℝ (chr23 g μ ν τ) y := by
  have hinv := differentiableAt_inv4 (fun i j => (hg i j).differentiableAt (by norm_num)) hd
  have h : chr23 g μ ν τ = fun z => ∑ α, (g z)⁻¹ α τ * br g μ ν α z := funext fun z => by
    simp only [chr23, gup_apply]
  rw [h]
  exact DifferentiableAt.fun_sum fun α _ => (hinv α τ).fun_mul (Einstein1915.Nov4.differentiableAt_br hg μ ν α)

/-- The entries of the Jacobian of a C³ map are C². -/
theorem jac_contDiff2 {φ : Pt → Pt} (hφ : ContDiff ℝ 3 φ) (μ α : Fin 4) :
    ContDiff ℝ 2 (fun w => jac φ w μ α) := by
  have hμ : ContDiff ℝ 3 (fun w => φ w μ) := contDiff_pi.mp hφ μ
  show ContDiff ℝ 2 (fun w => fderiv ℝ (fun w => φ w μ) w (Pi.single α 1))
  exact (hμ.fderiv_right (m := 2) (by norm_num)).clm_apply contDiff_const

/-! ## Vectors -/

theorem cov1_eq_vecMul (J : Matrix (Fin 4) (Fin 4) ℝ) (A : Fin 4 → ℝ) : cov1 J A = A ᵥ* J⁻¹ := by
  funext σ
  simp only [cov1, vecMul, dotProduct]
  exact sum_congr rfl fun ν _ => mul_comm _ _

theorem cov1_vecMul (J : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0) (b : Fin 4 → ℝ) : cov1 J (b ᵥ* J) = b := by
  rw [cov1_eq_vecMul, vecMul_vecMul, mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hJ), vecMul_one]

theorem vecMul_cov1 (J : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0) (a : Fin 4 → ℝ) : cov1 J a ᵥ* J = a := by
  rw [cov1_eq_vecMul, vecMul_vecMul, nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hJ), vecMul_one]

/-! ## The three-row display -/

/-- The algebra of the display of p. 800, for C symmetric in its first two indices. -/
theorem amst_alg (C : Fin 4 → Fin 4 → Fin 4 → ℝ) (hC : ∀ a b c, C a b c = C b a c) (P : ℝ)
    (dA : Fin 4 → Fin 4 → ℝ) (dC a : Fin 4 → ℝ) (μ σ τ : Fin 4) :
    P - ∑ ρ, (C μ σ ρ * dA ρ τ + a ρ * dC ρ) - ∑ ρ, C τ μ ρ * (dA ρ σ - ∑ α, C ρ σ α * a α)
      - ∑ ρ, C τ σ ρ * (dA μ ρ - ∑ α, C μ ρ α * a α)
    = P - ∑ ρ, C μ σ ρ * dA ρ τ - ∑ ρ, C μ τ ρ * dA ρ σ - ∑ ρ, C σ τ ρ * dA μ ρ
      + ∑ ρ, (-dC ρ + ∑ α, C μ τ α * C α σ ρ + ∑ α, C σ τ α * C α μ ρ) * a ρ := by
  obtain ⟨k, hk⟩ := sym_rep3 hC
  simp only [hk, Fin.sum_univ_four]
  ring

/-- ∂/∂x_τ of the field (26) at y. -/
theorem pd_ext1 {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {A : Pt → Fin 4 → ℝ} {y : Pt}
    (hg : ∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) y) (hd : (g y).det ≠ 0)
    (hA : ∀ μ, ContDiffAt ℝ 2 (fun z => A z μ) y) (μ σ τ : Fin 4) :
    pd (fun z => ext1 g A z μ σ) τ y = pd2 (fun z => A z μ) σ τ y
      - ∑ ρ, (chr23 g μ σ ρ y * pd (fun z => A z ρ) τ y + A y ρ * pd (chr23 g μ σ ρ) τ y) := by
  have hA1 : ∀ ρ, DifferentiableAt ℝ (fun z => A z ρ) y := fun ρ => (hA ρ).differentiableAt (by norm_num)
  have hC := differentiableAt_chr23 hg hd
  have hF : (fun z => ext1 g A z μ σ) = fun z => pd (fun z => A z μ) σ z - ∑ ρ, chr23 g μ σ ρ z * A z ρ := rfl
  rw [hF, pd_sub (differentiableAt_pd (hA μ) σ)
      (DifferentiableAt.fun_sum fun ρ _ => (hC μ σ ρ).fun_mul (hA1 ρ)),
    pd_sum (F := fun ρ z => chr23 g μ σ ρ z * A z ρ) (fun ρ => (hC μ σ ρ).fun_mul (hA1 ρ))]
  refine congrArg₂ (· - ·) rfl ?_
  exact sum_congr rfl fun ρ _ => pd_mul (hC μ σ ρ) (hA1 ρ) τ

theorem eqAmst : EqAmst := by
  intro g A U y hU hy hs hg hd hA μ σ τ
  simp only [Amst, ext2]
  rw [pd_ext1 hg hd hA μ σ τ]
  simp only [ext1, of_apply]
  exact amst_alg (fun a b c => chr23 g a b c y) (fun a b c => chr23_symm hU hy hs a b c) _
    (fun ρ c => pd (fun z => A z ρ) c y) (fun ρ => pd (chr23 g μ σ ρ) τ y) (A y) μ σ τ

theorem eq42 : Eq42 := by
  intro g A U y hU hy hs hg hd hA μ σ τ
  rw [eqAmst g A U y hU hy hs hg hd hA μ σ τ, eqAmst g A U y hU hy hs hg hd hA μ τ σ, pd2_comm (hA μ) τ σ]
  simp only [chr23_symm hU hy hs τ σ, B43, Fin.sum_univ_four]
  ring

theorem eqNoDerivatives : EqNoDerivatives := by
  intro g A A₂ U y hU hy hs hg hd hA hA₂ hAA μ σ τ
  rw [eq42 g A U y hU hy hs hg hd hA, eq42 g A₂ U y hU hy hs hg hd hA₂, hAA]

theorem eqSymTerms : EqSymTerms := by
  refine ⟨fun A y μ hA σ τ => pd2_comm hA σ τ, fun g A U y hU hy hs μ σ τ => ⟨?_, fun ρ => ?_⟩,
    fun g A y μ σ τ => add_comm _ _⟩
  · simp only [chr23_symm hU hy hs σ τ]
  · simp only [chr23_symm hU hy hs σ τ]

theorem eqExtG : EqExtG := by
  intro g U y hU hy hs hd μ ν σ
  rw [ext2, metric_compat hU hy hs hd μ ν σ]
  have h1 : ∑ τ, chr23 g σ μ τ y * g y τ ν = ∑ τ, g y ν τ * chr23 g σ μ τ y :=
    sum_congr rfl fun τ _ => by rw [hs y hy τ ν, mul_comm]
  have h2 : ∑ τ, chr23 g σ ν τ y * g y μ τ = ∑ τ, g y μ τ * chr23 g σ ν τ y :=
    sum_congr rfl fun τ _ => mul_comm _ _
  rw [h1, h2]; ring

/-! ## § 7: the law of B from the law of its contractions -/

theorem eqQuotientB : EqQuotientB := by
  intro J B B' hJ h
  funext i i'
  obtain ⟨κ, rfl⟩ : ∃ κ, i' = ![κ] := ⟨i' 0, by funext k; fin_cases k; rfl⟩
  have hrow : cov1 J (J κ) = fun ρ => if κ = ρ then 1 else 0 := by
    funext ρ
    rw [cov1, ← Matrix.one_apply, ← mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hJ), Matrix.mul_apply]
    exact sum_congr rfl fun ν _ => mul_comm _ _
  have hA := congrFun (h (J κ)) i
  simp only [hrow, sum_delta'] at hA
  rw [hA, covN, mixedN]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_tuple1, mul_sum]
  refine sum_congr rfl fun a _ => ?_
  simp only [Fin.prod_univ_one, Matrix.cons_val_zero]
  ring

/-! ## The laws -/

set_option maxHeartbeats 1000000 in
theorem eqAmstTensor : EqAmstTensor := by
  intro g g' e A A' y he he' hg' hA' hg hs hd hA μ σ τ
  have hg1 : ∀ z μ ν, DifferentiableAt ℝ (fun z => g z μ ν) z := fun z μ ν =>
    (hg μ ν).differentiable (by norm_num) z
  have hA1 : ∀ z μ, DifferentiableAt ℝ (fun z => A z μ) z := fun z μ => (hA μ).differentiable (by norm_num) z
  have hF' : ∀ z, ext1 g' A' (e z) = Matrix.of (cov2 (jac e z) (ext1 g A z)) := fun z => by
    ext a b
    rw [of_apply]
    exact (eq26 g g' e A A' z he he' hg' hA' (hA1 z) (hg1 z) (hs z) (hd z) a b).1
  have hC := differentiableAt_chr23 (fun μ ν => (hg μ ν).contDiffAt) (hd y)
  have hFd : ∀ a b, DifferentiableAt ℝ (fun z => ext1 g A z a b) y := fun a b =>
    (differentiableAt_pd (hA a).contDiffAt b).fun_sub
      (DifferentiableAt.fun_sum fun ρ _ => (hC a b ρ).fun_mul (hA1 y ρ))
  have h1 : ∀ a b c, Amst g' A' (e y) a b c
      = covN (jac e y) (fun i => Amst g A y (i 0) (i 1) (i 2)) ![a, b, c] := fun a b c =>
    eq27 g g' e (fun z => ext1 g A z) (fun z => ext1 g' A' z) y he he' hg' hF' hFd (hg1 y) (hs y) (hd y) a b c
  refine ⟨h1 μ σ τ, ?_⟩
  rw [h1, h1, covN3, covN3, covN3]
  clear h1 hFd hC hF' hA1 hg1
  generalize Amst g A y = T
  generalize (jac e y)⁻¹ = K
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, mul_sub, sum_sub_distrib]
  arith_congr
  sum3_ring

set_option maxHeartbeats 1000000 in
/-- The print's route to the law of B at one vector: the field A_ϱ = Σ_σ (∂x′_σ/∂x_ϱ) a′_σ, whose law is the constant
a′, has (42) in both systems, and A_{μστ} − A_{μτσ} is a tensor. -/
theorem riem_vec_law {g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ} {e : Pt ≃ Pt} (he : ContDiff ℝ 3 e)
    (he' : ContDiff ℝ 3 e.symm) (hg' : ∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z)))
    (hg : ∀ μ ν, ContDiff ℝ 2 (fun z => g z μ ν)) (hs : ∀ z μ ν, g z μ ν = g z ν μ) (hd : ∀ z, (g z).det ≠ 0)
    (y : Pt) (a : Fin 4 → ℝ) (μ σ τ : Fin 4) :
    ∑ ρ, B43 g' (e y) ρ μ σ τ * cov1 (jac e y) a ρ
      = covN (jac e y) (fun i => ∑ ρ, B43 g y ρ (i 0) (i 1) (i 2) * a ρ) ![μ, σ, τ] := by
  have he2 : ContDiff ℝ 2 e := he.of_le (by norm_num)
  have he2' : ContDiff ℝ 2 e.symm := he'.of_le (by norm_num)
  have hJ := det_jac_ne e he2 he2'
  set b := cov1 (jac e y) a with hb
  have hAC : ∀ ν, ContDiff ℝ 2 (fun z => (b ᵥ* jac e z) ν) := fun ν => by
    simp only [vecMul, dotProduct]
    exact ContDiff.sum fun κ _ => contDiff_const.mul (jac_contDiff2 he κ ν)
  have hAlaw : ∀ z, (fun _ : Pt => b) (e z) = cov1 (jac e z) (b ᵥ* jac e z) := fun z =>
    (cov1_vecMul _ (hJ z) b).symm
  have hAy : b ᵥ* jac e y = a := vecMul_cov1 _ (hJ y) a
  have hs' : ∀ w α β, g' w α β = g' w β α := fun w α β => by
    rw [g'_apply he2 he2' hg', g'_apply he2 he2' hg', sum_comm]
    exact sum_congr rfl fun ν _ => sum_congr rfl fun κ _ => by rw [hs (e.symm w) ν κ]; ring
  have hg'C : ∀ α β, ContDiffAt ℝ 2 (fun w => g' w α β) (e y) := fun α β => by
    have h : (fun w => g' w α β)
        = fun w => ∑ κ, ∑ ν, jac e.symm w κ α * jac e.symm w ν β * g (e.symm w) κ ν :=
      funext fun w => g'_apply he2 he2' hg' w α β
    rw [h]
    exact (ContDiff.sum fun κ _ => ContDiff.sum fun ν _ =>
      ((jac_contDiff2 he' κ α).mul (jac_contDiff2 he' ν β)).mul ((hg κ ν).comp he2')).contDiffAt
  have hd' : (g' (e y)).det ≠ 0 := by
    have hJi : (jac e y)⁻¹.det ≠ 0 := by
      rw [det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero (hJ y)
    rw [hg' y, det_cov2]
    exact mul_ne_zero (pow_ne_zero _ hJi) (hd y)
  have h42' : Amst g' (fun _ => b) (e y) μ σ τ - Amst g' (fun _ => b) (e y) μ τ σ
      = ∑ ρ, B43 g' (e y) ρ μ σ τ * b ρ :=
    eq42 g' (fun _ => b) Set.univ (e y) isOpen_univ (Set.mem_univ _) (fun w _ => hs' w) hg'C hd'
      (fun _ => contDiffAt_const) μ σ τ
  have h42 : ∀ j0 j1 j2, Amst g (fun z => b ᵥ* jac e z) y j0 j1 j2 - Amst g (fun z => b ᵥ* jac e z) y j0 j2 j1
      = ∑ ρ, B43 g y ρ j0 j1 j2 * a ρ := fun j0 j1 j2 => by
    rw [eq42 g (fun z => b ᵥ* jac e z) Set.univ y isOpen_univ (Set.mem_univ _) (fun z _ => hs z)
      (fun α β => (hg α β).contDiffAt) (hd y) (fun ν => (hAC ν).contDiffAt) j0 j1 j2]
    simp only [hAy]
  rw [← h42', (eqAmstTensor g g' e (fun z => b ᵥ* jac e z) (fun _ => b) y he2 he2' hg' hAlaw hg hs hd hAC
    μ σ τ).2]
  arith_congr
  funext i
  exact h42 (i 0) (i 1) (i 2)

theorem eqRiemTensor : EqRiemTensor := by
  intro g g' e y he he' hg' hg hs hd ρ μ σ τ
  have hJ : (jac e y).det ≠ 0 := det_jac_ne e (he.of_le (by norm_num)) (he'.of_le (by norm_num)) y
  have hB := eqQuotientB (jac e y) (fun i i' => B43 g y (i' 0) (i 0) (i 1) (i 2))
    (fun i i' => B43 g' (e y) (i' 0) (i 0) (i 1) (i 2)) hJ fun a => by
      funext i
      have h := riem_vec_law he he' hg' hg hs hd y a (i 0) (i 1) (i 2)
      rw [← eq_vec3 i] at h
      exact h
  exact congrFun (congrFun hB ![μ, σ, τ]) ![ρ]

/-! ## Constant g and the two substitutions -/

theorem chr23_const (G : Matrix (Fin 4) (Fin 4) ℝ) (μ ν τ : Fin 4) : chr23 (fun _ => G) μ ν τ = fun _ => 0 := by
  funext y; simp [chr23, br, pd_const']

theorem B43_const (G : Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (ρ μ σ τ : Fin 4) : B43 (fun _ => G) y ρ μ σ τ = 0 := by
  simp [B43, chr23_const, pd_const']

theorem jac_dil2 (z : Pt) : jac dil2 z = (2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext σ ν
  have hf : (fun x : Pt => dil2 x σ) = fun x => 2 * x σ := rfl
  simp only [jac, of_apply]
  rw [hf, pd_const_mul (differentiableAt_apply σ z), pd_coord']
  simp [Matrix.one_apply]

theorem inv_two_smul : ((2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ))⁻¹ = (2 : ℝ)⁻¹ • 1 :=
  Matrix.inv_eq_left_inv (by rw [smul_mul_smul_comm, Matrix.one_mul]; norm_num)

theorem eqFlatNecessary : EqFlatNecessary := by
  refine ⟨B43_const, fun G g' e he he' hG hGd hg' w ρ μ σ τ => ?_, fun g' hg' => ?_, fun G g' hg' w => ?_⟩
  · have h := eqRiemTensor (fun _ => G) g' e (e.symm w) he he' hg' (fun _ _ => contDiff_const) (fun _ => hG)
      (fun _ => hGd) ρ μ σ τ
    rw [e.apply_symm_apply] at h
    rw [h, mixedN]
    simp [B43_const]
  · obtain ⟨hb, hb', -⟩ := eqHessNotTensor
    have h00 : ∀ z : Pt, g' (bend z) 0 0 = -1 - 4 * z 0 ^ 2 := by
      intro z
      rw [hg' z, of_apply, cov2, ← jac_symm bend hb hb' z]
      simp [jac_bend_symm, flatMetric, Fin.sum_univ_four, bend_apply, diagonal_apply]
      ring
    have h0 : g' 0 0 0 = -1 := by
      have := h00 0
      rw [bend_zero] at this
      simpa using this
    have h1 : g' (bend ![1, 0, 0, 0]) 0 0 = -5 := by rw [h00]; norm_num
    refine ⟨bend ![1, 0, 0, 0], fun h => ?_⟩
    have := congrFun (congrFun h 0) 0
    rw [h1, h0] at this
    norm_num at this
  · rw [← dil2.apply_symm_apply w, hg', jac_dil2]
    ext σ τ
    simp only [of_apply, cov2, inv_two_smul, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    simp
    norm_num

/-! ## (44) -/

/-- ∂ lg√−g/∂x_α = {αϱ, ϱ} near y. -/
theorem pdlog_chr {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} {y : Pt} (hU : IsOpen U) (hy : y ∈ U)
    (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) (hg : ∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) y)
    (hneg : (g y).det < 0) :
    ∀ᶠ z in 𝓝 y, ∀ α, pd (fun z => Real.log (sqrtg g z)) α z = ∑ ρ, chr23 g α ρ ρ z := by
  have hcd : ∀ᶠ z in 𝓝 y, ∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) z :=
    eventually_all.2 fun μ => eventually_all.2 fun ν => (hg μ ν).eventually (by simp)
  have hdet : ∀ᶠ z in 𝓝 y, (g z).det < 0 :=
    (differentiableAt_det fun μ ν => (hg μ ν).differentiableAt (by norm_num)).continuousAt.eventually_lt
      continuousAt_const hneg
  filter_upwards [hU.mem_nhds hy, hcd, hdet] with z hz hcz hdz
  intro α
  have hgz : ∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) z := fun μ ν =>
    (hcz μ ν).differentiableAt (by norm_num)
  rw [pd_log (diff_sqrtg hgz hdz) (sqrtg_pos hdz).ne' α, eq29a g U z hU hz hs hgz hdz α]
  exact sum_congr rfl fun ρ _ => chr23_symm hU hz hs ρ α ρ

theorem eq44 : Eq44 := by
  intro g U y hU hy hs hg hneg μ ν
  have hC := differentiableAt_chr23 hg hneg.ne
  have hkey := pdlog_chr hU hy hs hg hneg
  have hL1 : ∀ α, pd (fun z => Real.log (sqrtg g z)) α y = ∑ ρ, chr23 g α ρ ρ y := hkey.self_of_nhds
  have hL2 : pd2 (fun z => Real.log (sqrtg g z)) μ ν y = ∑ ρ, pd (chr23 g μ ρ ρ) ν y := by
    rw [pd2, pd_eq_of_eventuallyEq (hkey.mono fun z hz => hz μ) ν,
      pd_sum (F := fun ρ => chr23 g μ ρ ρ) (fun ρ => hC μ ρ ρ)]
  simp only [B44, B43, R44, S44, hL1, hL2]
  obtain ⟨k, hk⟩ := sym_rep3 fun a b c => chr23_symm hU hy hs a b c
  simp only [hk, Fin.sum_univ_four]
  ring

/-- The contraction of the mixed law over its contravariant index and its third covariant one. -/
theorem contract31 (J : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0) (T : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (μ ν : Fin 4) :
    ∑ ρ, ∑ p, ∑ q, ∑ r, ∑ s, J⁻¹ p μ * J⁻¹ q ν * J⁻¹ r ρ * J ρ s * T s p q r
      = ∑ p, ∑ q, J⁻¹ p μ * J⁻¹ q ν * ∑ r, T r p q r := by
  have hδ : ∀ r s, ∑ ρ, J⁻¹ r ρ * J ρ s = if r = s then 1 else 0 := fun r s => by
    rw [← Matrix.mul_apply, nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hJ), Matrix.one_apply]
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun p _ => ?_
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun q _ => ?_
  rw [mul_sum]
  conv_lhs => rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  conv_lhs => rw [sum_comm]
  have h : ∀ s, ∑ ρ, J⁻¹ p μ * J⁻¹ q ν * J⁻¹ r ρ * J ρ s * T s p q r
      = J⁻¹ p μ * J⁻¹ q ν * T s p q r * ∑ ρ, J⁻¹ r ρ * J ρ s := fun s => by
    rw [mul_sum]; exact sum_congr rfl fun ρ _ => by ring
  simp only [h, hδ, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true]

theorem mixedN31 (J : Matrix (Fin 4) (Fin 4) ℝ) (T : MTensor 3 1) (a b c d : Fin 4) :
    mixedN J T ![a, b, c] ![d]
      = ∑ p, ∑ q, ∑ r, ∑ s, J⁻¹ p a * J⁻¹ q b * J⁻¹ r c * J d s * T ![p, q, r] ![s] := by
  rw [mixedN, sum_tuple3]
  refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => sum_congr rfl fun r _ => ?_
  rw [sum_tuple1]
  simp [Fin.prod_univ_three]

theorem eq44Tensor : Eq44Tensor := by
  intro g g' e y he he' hg' hg hs hd μ ν
  have hJ := det_jac_ne e (he.of_le (by norm_num)) (he'.of_le (by norm_num)) y
  have hL : B44 g' (e y) μ ν = ∑ ρ, ∑ p, ∑ q, ∑ r, ∑ s, (jac e y)⁻¹ p μ * (jac e y)⁻¹ q ν * (jac e y)⁻¹ r ρ
      * jac e y ρ s * B43 g y s p q r := by
    simp only [B44]
    refine sum_congr rfl fun ρ _ => ?_
    rw [eqRiemTensor g g' e y he he' hg' hg hs hd, mixedN31]
    rfl
  rw [hL]
  exact contract31 (jac e y) hJ (fun s p q r => B43 g y s p q r) μ ν

theorem eqCoordChoice : EqCoordChoice := by
  have hS : ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt), IsOpen U → y ∈ U →
      (∀ z ∈ U, sqrtg g z = 1) → ∀ μ ν, S44 g y μ ν = 0 := by
    intro g U y hU hy h1 μ ν
    have hL : ∀ z ∈ U, ∀ α, pd (fun z => Real.log (sqrtg g z)) α z = 0 := by
      intro z hz α
      have hev : (fun z => Real.log (sqrtg g z)) =ᶠ[𝓝 z] fun _ => 0 :=
        Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw => by simp [h1 w hw]
      rw [pd_eq_of_eventuallyEq hev, pd_const']
    have hev2 : pd (fun z => Real.log (sqrtg g z)) μ =ᶠ[𝓝 y] fun _ => 0 :=
      Filter.eventually_of_mem (hU.mem_nhds hy) fun w hw => hL w hw μ
    rw [S44, pd2, pd_eq_of_eventuallyEq hev2, pd_const']
    simp only [hL y hy, mul_zero, sum_const_zero, sub_zero]
  refine ⟨hS, fun g U y hU hy h1 hs hg μ ν => ?_⟩
  have hneg : (g y).det < 0 := by
    have := h1 y hy
    rw [sqrtg, Real.sqrt_eq_one] at this
    linarith
  rw [eq44 g U y hU hy hs hg hneg μ ν, hS g U y hU hy h1 μ ν, add_zero]

/-! ## Unprinted: the 4 November symbols -/

/-- {μν, τ} of (23) is the 4 November `chr` where g is symmetric at the point. -/
theorem chr23_eq_chr {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {z : Pt} (hs : ∀ μ ν, g z μ ν = g z ν μ)
    (μ ν τ : Fin 4) : chr23 g μ ν τ z = Einstein1915.Nov4.chr g μ ν τ z := by
  simp only [chr23, Einstein1915.Nov4.chr]
  refine sum_congr rfl fun α _ => ?_
  rw [gup_symm (g z) hs τ α, gup_apply]

/-- (43) is minus the symbol {μϱ, στ} of 4 November (13) (`curly g i k l m` = {ik, lm}), for the g_{μν} C² and
symmetric on an open set U containing y, with g ≠ 0 on U. -/
theorem B43_eq_neg_curly {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hU : IsOpen U)
    (hC2 : ∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ)
    (hd : ∀ y ∈ U, (g y).det ≠ 0) {y : Pt} (hy : y ∈ U) (ρ μ σ τ : Fin 4) :
    B43 g y ρ μ σ τ = -Einstein1915.Nov4.curly g μ ρ σ τ y := by
  have hpd : ∀ a b c d, pd (chr23 g a b c) d y = pd (Einstein1915.Nov4.chr g a b c) d y := fun a b c d =>
    pd_eq_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => chr23_eq_chr (hs z hz) a b c) d
  rw [Einstein1915.Nov4.eq13 U g hU hC2 hs hd y hy μ ρ σ τ]
  simp only [B43, hpd, chr23_eq_chr (hs y hy), sum_sub_distrib]
  ring

/-- B_{μν} of (44) is G_{μν} of 4 November (12), `ricci`, under the hypotheses of `B43_eq_neg_curly`. -/
theorem B44_eq_ricci {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hU : IsOpen U)
    (hC2 : ∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) (hs : ∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ)
    (hd : ∀ y ∈ U, (g y).det ≠ 0) {y : Pt} (hy : y ∈ U) (μ ν : Fin 4) :
    B44 g y μ ν = Einstein1915.Nov4.ricci g μ ν y := by
  rw [(Einstein1915.Nov4.eq12_13 U g hU hC2 hs hd y hy μ ν).1, B44]
  refine sum_congr rfl fun ρ _ => ?_
  rw [B43_eq_neg_curly hU hC2 hs hd hy, Einstein1915.Nov4.eq13 U g hU hC2 hs hd y hy μ ρ ν ρ,
    Einstein1915.Nov4.eq13 U g hU hC2 hs hd y hy μ ρ ρ ν]
  simp only [sum_sub_distrib]
  ring

/-- B^ϱ_{μστ} is antisymmetric in σ and τ. -/
theorem B43_antisymm (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (ρ μ σ τ : Fin 4) :
    B43 g y ρ μ σ τ = -B43 g y ρ μ τ σ := by
  simp only [B43]; ring

/-! ## Further lemmas -/

/-- For `EqExtG`: symmetry of g at y alone is not enough. For `tiltG` (leg 27; symmetric at the origin only, g = −1) the
Erweiterung (27) of g at the origin is ½ at (μ, ν, σ) = (1, 2, 1): ∂g₁₂/∂x₁ = 1, {11, 2} = −1, {12, 1} = ½. -/
theorem eqExtG_needs_local_symm : ¬ ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt), IsOpen U → y ∈ U →
    (∀ μ ν, g y μ ν = g y ν μ) → (g y).det ≠ 0 → ∀ μ ν σ, ext2 g g y μ ν σ = 0 := by
  intro h
  have := h tiltG Set.univ 0 isOpen_univ (Set.mem_univ _) tiltG_symm0 (by rw [tiltG_det]; norm_num) 0 1 0
  simp only [ext2, chr23, br, gup_tiltG0, pd_tiltG] at this
  simp [tiltG0, diagonal_apply] at this
  norm_num at this

/-- For `EqExtG`: g ≠ 0 cannot be dropped. For g = diag(x₁, 1, 1, 1) (symmetric everywhere) at the origin g = 0, so
g^{μν} = 0 (Lean's convention) and every {μν, τ} = 0 there, while ∂g₁₁/∂x₁ = 1: the Erweiterung (27) of g is 1 at (1, 1,
1). -/
theorem eqExtG_needs_det : ¬ ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt), IsOpen U → y ∈ U →
    (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → ∀ μ ν σ, ext2 g g y μ ν σ = 0 := by
  intro h
  set g : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun z => Matrix.diagonal ![z 0, 1, 1, 1] with hg
  have hs : ∀ z ∈ (Set.univ : Set Pt), ∀ μ ν, g z μ ν = g z ν μ := fun z _ μ ν => by
    by_cases hμν : μ = ν
    · rw [hμν]
    · simp [hg, hμν, Ne.symm hμν]
  have hgup : gup (g 0) = 0 := gup_det_zero _ (by simp [hg, Fin.prod_univ_four])
  have hpd : pd (fun z => g z 0 0) 0 0 = 1 := by
    have he : (fun z => g z 0 0) = fun z : Pt => z 0 := by funext z; simp [hg]
    rw [he, pd_coord']; simp
  have := h g Set.univ 0 isOpen_univ (Set.mem_univ _) hs 0 0 0
  simp only [ext2, chr23, hgup, Matrix.zero_apply, zero_mul, sum_const_zero, sub_zero, hpd] at this
  norm_num at this

/-- For `EqQuotientB`: the nonsingularity of J cannot be dropped. For J = 0 both sides of the test are 0 for every pair
B, B′ (the matrix inverse of 0 is 0), while the law of B = 0 is 0 and B′ = 1 is not. -/
theorem eqQuotientB_needs_det : ¬ ∀ (J : Matrix (Fin 4) (Fin 4) ℝ) (B B' : MTensor 3 1),
    (∀ A : Fin 4 → ℝ, (fun i => ∑ ρ, B' i ![ρ] * cov1 J A ρ) = covN J (fun i => ∑ ρ, B i ![ρ] * A ρ)) →
    B' = mixedN J B := by
  intro h
  have := h 0 (fun _ _ => 0) (fun _ _ => 1) fun A => by
    funext i; simp [cov1, covN, Matrix.inv_zero]
  have h1 := congrFun (congrFun this fun _ => 0) fun _ => 0
  simp [mixedN] at h1

/-- The field g_{μν} = diag(e^{x₁}, 1, 1, 1): symmetric, g = e^{x₁} > 0. -/
noncomputable def expG : Pt → Matrix (Fin 4) (Fin 4) ℝ := fun z => Matrix.diagonal ![Real.exp (z 0), 1, 1, 1]

theorem expG_inv (z : Pt) : (expG z)⁻¹ = Matrix.diagonal ![Real.exp (-z 0), 1, 1, 1] := by
  apply Matrix.inv_eq_left_inv
  rw [expG, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
  arith_congr
  funext i
  fin_cases i <;> simp [← Real.exp_add]

theorem gup_expG (z : Pt) (τ α : Fin 4) :
    gup (expG z) τ α = if α = τ then ![Real.exp (-z 0), 1, 1, 1] α else 0 := by
  rw [gup_apply, expG_inv, diagonal_apply]

theorem pd_expG (μ ν c : Fin 4) (x : Pt) :
    pd (fun z => expG z μ ν) c x = if μ = 0 ∧ ν = 0 ∧ c = 0 then Real.exp (x 0) else 0 := by
  by_cases h00 : μ = 0 ∧ ν = 0
  · obtain ⟨rfl, rfl⟩ := h00
    have he : (fun z => expG z 0 0) = fun z : Pt => Real.exp (z 0) := by funext z; simp [expG]
    have hF : HasFDerivAt (fun z : Pt => Real.exp (z 0)) (Real.exp (x 0) • ContinuousLinearMap.proj (0 : Fin 4)) x :=
      (hasFDerivAt_apply 0 x).exp
    rw [he]
    simp only [pd]
    rw [hF.fderiv]
    by_cases hc : c = 0
    · subst hc; simp
    · simp [hc, Ne.symm hc]
  · have he : (fun z => expG z μ ν) = fun _ => expG 0 μ ν := by
      funext z
      fin_cases μ <;> fin_cases ν <;> simp_all [expG]
    have h' : ¬(μ = 0 ∧ ν = 0 ∧ c = 0) := fun h' => h00 ⟨h'.1, h'.2.1⟩
    rw [he, pd_const']
    simp [h']

/-- Every Christoffel symbol of `expG` is constant: {11, 1} = ½, the others 0. -/
theorem chr23_expG (μ ν τ : Fin 4) :
    chr23 expG μ ν τ = fun _ => if μ = 0 ∧ ν = 0 ∧ τ = 0 then 1 / 2 else 0 := by
  funext z
  simp only [chr23, br, gup_expG, pd_expG]
  fin_cases μ <;> fin_cases ν <;> fin_cases τ <;> simp
  rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]

/-- For `Eq44`: g < 0 is needed, not only g ≠ 0. For `expG` (g = e^{x₁} > 0, so √−g = 0, lg√−g = 0 and S_{μν} = 0
everywhere) every {μν, τ} is constant, B_{11} = 0 and R_{11} = {11, 1}{11, 1} = ¼. -/
theorem eq44_needs_sign : ¬ ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt), IsOpen U → y ∈ U →
    (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) y) → (g y).det ≠ 0 →
    ∀ μ ν, B44 g y μ ν = R44 g y μ ν + S44 g y μ ν := by
  intro h
  have hs : ∀ z ∈ (Set.univ : Set Pt), ∀ μ ν, expG z μ ν = expG z ν μ := fun z _ μ ν => by
    by_cases hμν : μ = ν
    · rw [hμν]
    · simp [expG, hμν, Ne.symm hμν]
  have hC : ∀ μ ν, ContDiffAt ℝ 2 (fun z => expG z μ ν) 0 := by
    intro μ ν
    fin_cases μ <;> fin_cases ν <;> simp [expG] <;> fun_prop
  have hd : (expG 0).det ≠ 0 := by simp [expG, Fin.prod_univ_four]
  have hsq : (fun z => Real.log (sqrtg expG z)) = fun _ => 0 := by
    funext z
    have : sqrtg expG z = 0 := by
      rw [sqrtg, Real.sqrt_eq_zero']
      simp [expG, Fin.prod_univ_four, (Real.exp_pos _).le]
    rw [this, Real.log_zero]
  have hp0 : ∀ c, pd (fun _ : Pt => (0 : ℝ)) c = fun _ => 0 := fun c => funext (pd_const' 0 c)
  have := h expG Set.univ 0 isOpen_univ (Set.mem_univ _) hs hC hd 0 0
  simp only [B44, B43, R44, S44, chr23_expG, hsq, pd2, hp0, pd_const'] at this
  simp [Fin.sum_univ_four] at this

/-- The covariant field A = (0, x₁, 0, 0) read in K′ under `bend` (x′₂ = x₂ + x₁²): A′₁ = −2x′₁². -/
theorem bend_cov_apply (w : Pt) :
    cov1 (jac bend (bend.symm w)) ((fun z (i : Fin 4) => if i = 1 then z 0 else 0) (bend.symm w)) 0
      = -2 * w 0 * w 0 := by
  obtain ⟨hb, hb', -⟩ := eqHessNotTensor
  have hJ : (jac bend (bend.symm w))⁻¹ = jac bend.symm w := by
    rw [← jac_symm bend hb hb' (bend.symm w), bend.apply_symm_apply]
  simp only [cov1, hJ, jac_bend_symm, Fin.sum_univ_four]
  simp [bend_symm_apply]

/-- For `EqAmstTensor`: the nonzero determinant of g cannot be dropped. For g = 0 (so g′ = 0 and every {μν, τ} = 0 in
both systems) and the covariant A = (0, x₁, 0, 0) under `bend`, A_{μστ} = ∂²A_μ/∂x_σ∂x_τ = 0 in K, while A′₁ = −2x′₁²,
so A′_{111} = −4 at the origin. -/
theorem eqAmstTensor_needs_det : ¬ ∀ (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (e : Pt ≃ Pt) (A A' : Pt → Fin 4 → ℝ)
    (y : Pt), ContDiff ℝ 2 e → ContDiff ℝ 2 e.symm → (∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z))) →
    (∀ z, A' (e z) = cov1 (jac e z) (A z)) → (∀ μ ν, ContDiff ℝ 2 (fun z => g z μ ν)) →
    (∀ z μ ν, g z μ ν = g z ν μ) → (∀ μ, ContDiff ℝ 2 (fun z => A z μ)) → ∀ μ σ τ,
      Amst g' A' (e y) μ σ τ = covN (jac e y) (fun i => Amst g A y (i 0) (i 1) (i 2)) ![μ, σ, τ] ∧
      Amst g' A' (e y) μ σ τ - Amst g' A' (e y) μ τ σ
        = covN (jac e y) (fun i => Amst g A y (i 0) (i 1) (i 2) - Amst g A y (i 0) (i 2) (i 1)) ![μ, σ, τ] := by
  intro h
  obtain ⟨hb, hb', -⟩ := eqHessNotTensor
  set A : Pt → Fin 4 → ℝ := fun z i => if i = 1 then z 0 else 0 with hA
  set A' : Pt → Fin 4 → ℝ := fun w => cov1 (jac bend (bend.symm w)) (A (bend.symm w)) with hA'
  have hA'law : ∀ z, A' (bend z) = cov1 (jac bend z) (A z) := fun z => by
    simp only [hA', bend.symm_apply_apply]
  have hg'law : ∀ z, (fun _ : Pt => (0 : Matrix (Fin 4) (Fin 4) ℝ)) (bend z)
      = Matrix.of (cov2 (jac bend z) ((fun _ : Pt => (0 : Matrix (Fin 4) (Fin 4) ℝ)) z)) := fun z => by
    ext a b; simp [cov2]
  have hAC : ∀ μ, ContDiff ℝ 2 (fun z => A z μ) := fun μ => by
    by_cases h1 : μ = 1
    · subst h1; simp only [hA, ite_true]; fun_prop
    · simp only [hA, h1, ite_false]; exact contDiff_const
  have h0 := (h (fun _ => 0) (fun _ => 0) bend A A' 0 hb hb' hg'law hA'law (fun _ _ => contDiff_const)
    (fun _ _ _ => rfl) hAC 0 0 0).1
  have hc0 : ∀ a b c, chr23 (fun _ : Pt => (0 : Matrix (Fin 4) (Fin 4) ℝ)) a b c = fun _ => 0 := chr23_const 0
  -- K: A_μ is linear, so A_{μστ} = 0
  have hAd : ∀ a b, pd (fun z => A z a) b = fun _ => if a = 1 then (if (0 : Fin 4) = b then 1 else 0) else 0 :=
    fun a b => funext fun x => by
      by_cases h1 : a = 1
      · subst h1; simp only [hA, ite_true]; exact pd_coord' x 0 b
      · simp only [hA, h1, ite_false]; exact pd_const' 0 b x
  have hK : ∀ a b c, Amst (fun _ => 0) A 0 a b c = 0 := fun a b c => by
    simp only [Amst, ext2, ext1, of_apply, hc0, zero_mul, sum_const_zero, sub_zero, hAd, pd_const']
  -- K′: A′₁ = −2x′₁², so A′_{111} = −4
  have hA'0 : (fun w => A' w 0) = fun w => -2 * w 0 * w 0 := funext bend_cov_apply
  have hd1 : pd (fun w => A' w 0) 0 = fun w => -4 * w 0 := by
    funext x
    rw [hA'0, pd_mul (f := fun w : Pt => -2 * w 0) (h := fun w : Pt => w 0) (by fun_prop)
      (differentiableAt_apply 0 x), pd_const_mul (differentiableAt_apply 0 x), pd_coord']
    simp; ring
  have hK' : Amst (fun _ => 0) A' 0 0 0 0 = -4 := by
    simp only [Amst, ext2, ext1, of_apply, hc0, zero_mul, sum_const_zero, sub_zero, hd1]
    rw [pd_const_mul (differentiableAt_apply 0 0), pd_coord']
    simp
  rw [bend_zero, hK'] at h0
  simp [covN, hK] at h0

end Einstein1916.Grundlage
