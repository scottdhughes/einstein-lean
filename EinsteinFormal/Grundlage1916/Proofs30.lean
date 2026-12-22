import EinsteinFormal.Core.ArithCongr
import EinsteinFormal.Grundlage1916.Proofs29
import EinsteinFormal.Grundlage1916.Statements30
import EinsteinFormal.Nov1915.Proofs4

/-!
# Proofs for *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 14, leg 30

The eight Props of `Statements30.lean`.

* The first row of (47) is R_{μν} of (44) for every g (`row47_eq_R44`: Γ = −{ }, the two minus signs of the product
  cancel, the sums over α and β exchanged); with leg 28's `eqCoordChoice` it is B_{μν} where √−g = 1 on an open set
  (`eq47`).
* Constant fields: {μν, τ} is 0 at every point of an open set where g is constant (`chr23_locConst`, the derivatives
  of g vanish there), so (43) is 0 there (`B43_locConst`); the other systems by leg 28's `eqRiemTensor`
  (`eqVanishRegion`); the field (4) has √−g = 1 and every Γ 0 (`sqrtg_flat`, leg 29's `gam_flat`, `eqSpecial`).
* `ppG`: its inverse (`ppInv`, `ppG_inv`), det = −1 (`ppG_det`), only g₃₃ = x₁² − x₂² varies (`pd_ppG`, through leg
  29's `pd_quad`), so every {μν, τ} is affine in x₁, x₂ with the coefficients `ppK` (`chr23_ppG`): {13, 4} = {31, 4}
  = {33, 1} = x₁, {23, 4} = {32, 4} = {33, 2} = −x₂ (Einstein's indices), and their derivatives are constants
  (`pd_chr23_ppG`, leg 29's `pd_affine`); B_{μν} = 0 (`B44_ppG`) and B¹_{331} = −1 (`B43_ppG`) at every point. The
  last part of `EqTooStrong`: a point of U would carry B¹_{331} = 0 to e(y) by `eqVanishRegion`.
* `EqBSymm`: through leg 28's `eq44`, R_{μν} symmetric by the symmetry of {μν, τ} near y (leg 26's `chr23_symm`) and
  S_{μν} by the symmetry of second derivatives of the C² function lg√−g (`contDiffAt_logSqrtg`, the 1915 layer's
  `pd2_comm`); `eqTenEquations` by `le_total`.
* The footnote: g^{αβ} B_{αβ} is the trace of g⁻¹B (`sum_gup_trace`), unchanged under the law (11) for det J ≠ 0
  (`trace_law`, `trB_law`; leg 27's `cov2_mat`), so `Blam` obeys (11) for every λ; g^{αβ} g_{αβ} = 4
  (`sum_gup_self`), so the trace of `Blam` is (1 + 4λ) g^{αβ} B_{αβ}, and for λ ≠ −¼ `Blam` = 0 gives the trace 0 and
  then B_{μν} = 0.
* `dsG`: its inverse (`dsG_inv`), ∂e^{2x₄} = 2e^{2x₄} dx₄ (`hasFDerivAt_exp2`, `pd_exp2`, `pd_dsG`), {μν, τ} = g^{ττ}
  [μν, τ] for the diagonal field (`chr23_dsG_diag`): {aa, 4} = e^{2x₄}, {a4, a} = {4a, a} = 1 for a = 1, 2, 3 (`dsChr`,
  `chr23_dsG`, `pd_dsChr`); B_{μν} = 3 g_{μν} (`B44_dsG`), g < 0 (`dsG_det`), g^{αβ} B_{αβ} = 12 (`trB_dsG`), so
  B_{μν} − ¼ g_{μν} g^{αβ} B_{αβ} = 0 and B₄₄ = 3 (`eqFootnoteLam`), and B_{μν} − 3 g_{μν} = 0 (`eqCosmoTerm`).
* `EqCosmoTerm`'s last part: for the field (4), B_{μν} = 0 and g^{αβ} B_{αβ} = 0 (`B44_flat`), so a multiple of the
  footnote's tensor is 0, while B₄₄ + c g₄₄ = c ≠ 0.
* Further lemmas: in Lean the hypothesis g ≠ 0 of the footnote's implication is idle (`eqFootnoteLam_det_idle`: where g
  = 0, `gup` is 0 and the array is B_{μν}); the symmetry of B_{μν} holds for g ≠ 0 of either sign, at the price of C³
  and g ≠ 0 on an open set (`b44_symm_det_ne`, through leg 28's `B44_eq_ricci` and the 1915 layer's `ricci_symm`): g < 0
  is a need of the route, not of the truth; the symmetry of g near y cannot be weakened to symmetry at y
  (`eqBSymm_needs_local_symm`: the values (4) with g₁₂ = x₁², g₂₁ = 0, where B₁₂ = −1 and B₂₁ = 0 at the origin); and
  the footnote's exception λ = −¼ survives √−g = 1 (`footnote_unimodular`: `dsG` in the system x′₁ = e^{3x₄} x₁ (`eU`)
  is `uG`, with g = −1 and B_{μν} = 3 g_{μν} (`B44_uG`), the footnote's tensor at λ = −¼ is 0 and the first row of (47)
  is not, at every point).
-/

open Einstein1915.Nov4 (Pt pd pd2 br pd_add pd_sub pd_mul pd_sum pd_const pd_eq_of_eventuallyEq pd_neg
  pd_const_mul differentiableAt_pd pd2_comm)
open Matrix Finset Filter Topology
open scoped ContDiff

namespace Einstein1916.Grundlage

/-! ## The first row of (47) -/

theorem row47_eq_R44 (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (μ ν : Fin 4) :
    row47 g y μ ν = R44 g y μ ν := by
  simp only [row47, R44, Gam45, pd_neg, neg_mul_neg, Finset.sum_neg_distrib]
  arith_congr
  exact Finset.sum_comm

/-! ## Constant fields -/

theorem chr23_locConst {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {G : Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt}
    (hU : IsOpen U) (hg : ∀ z ∈ U, g z = G) {z : Pt} (hz : z ∈ U) (μ ν τ : Fin 4) : chr23 g μ ν τ z = 0 := by
  have hpd : ∀ a b c, pd (fun w => g w a b) c z = 0 := fun a b c => by
    rw [pd_eq_of_eventuallyEq (f := fun w => g w a b) (h := fun _ => G a b)
      (Filter.eventually_of_mem (hU.mem_nhds hz) fun w hw => by simp only [hg w hw]) c, pd_const']
  simp [chr23, br, hpd]

theorem B43_locConst {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {G : Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt}
    (hU : IsOpen U) (hg : ∀ z ∈ U, g z = G) {y : Pt} (hy : y ∈ U) (ρ μ σ τ : Fin 4) : B43 g y ρ μ σ τ = 0 := by
  have hev : ∀ a b c, chr23 g a b c =ᶠ[𝓝 y] fun _ => 0 := fun a b c =>
    Filter.eventually_of_mem (hU.mem_nhds hy) fun w hw => chr23_locConst hU hg hw a b c
  simp only [B43, pd_eq_of_eventuallyEq (hev _ _ _), pd_const', chr23_locConst hU hg hy]
  simp

theorem eqVanishRegion : EqVanishRegion := by
  refine ⟨fun g G U hU hg y hy ρ μ σ τ => B43_locConst hU hg hy ρ μ σ τ, ?_⟩
  intro g g' G U e hU hg he he' hg' hC hs hd y hy ρ μ σ τ
  rw [eqRiemTensor g g' e y he he' hg' hC hs hd ρ μ σ τ, mixedN]
  simp [B43_locConst hU hg hy]

theorem sqrtg_flat (y : Pt) : sqrtg flatMetric y = 1 := by
  simp [sqrtg, flatMetric, det_diagonal, Fin.prod_univ_four]

theorem eqSpecial : EqSpecial := by
  refine ⟨fun G y μ ν => by simp [B44, B43_const], fun G y μ ν => ?_, fun y => ⟨fun μ ν => ?_, sqrtg_flat y⟩⟩
  · simp [row47, Gam45, chr23_const, pd_const']
  · simp [row47, gam_flat, pd_const']

/-! ## (47) -/

theorem eq47 : Eq47 := by
  have h1 : ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt), IsOpen U → y ∈ U →
      (∀ z ∈ U, sqrtg g z = 1) → (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) →
      (∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) y) → ∀ μ ν, B44 g y μ ν = row47 g y μ ν :=
    fun g U y hU hy h1 hs hg μ ν => by
      rw [eqCoordChoice.2 g U y hU hy h1 hs hg μ ν, row47_eq_R44]
  refine ⟨h1, fun g U hU hs hg => ⟨fun h z hz => ?_, fun h z hz => ?_⟩⟩
  · have hsq : ∀ w ∈ U, sqrtg g w = 1 := fun w hw => (h w hw).2
    exact ⟨fun μ ν => by rw [h1 g U z hU hz hsq hs (hg z hz)]; exact (h z hz).1 μ ν, (h z hz).2⟩
  · have hsq : ∀ w ∈ U, sqrtg g w = 1 := fun w hw => (h w hw).2
    exact ⟨fun μ ν => by rw [← h1 g U z hU hz hsq hs (hg z hz)]; exact (h z hz).1 μ ν, (h z hz).2⟩

/-! ## The pp-wave -/

noncomputable def ppInv (z : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 0, 1; 0, 0, 1, -(z 0 ^ 2 - z 1 ^ 2)]

theorem ppG_inv (z : Pt) : (ppG z)⁻¹ = ppInv z := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ppG, ppInv, Matrix.mul_apply, Fin.sum_univ_four]

theorem ppG_det (z : Pt) : (ppG z).det = -1 := by
  simp [ppG, Matrix.det_succ_row_zero, Fin.sum_univ_succ]

theorem pd_ppG (μ ν c : Fin 4) (w : Pt) :
    pd (fun z => ppG z μ ν) c w = if μ = 2 ∧ ν = 2 then 2 * ![1, -1, 0, 0] c * w c else 0 := by
  by_cases h : μ = 2 ∧ ν = 2
  · obtain ⟨rfl, rfl⟩ := h
    have he : (fun z => ppG z 2 2) = fun z : Pt => ∑ σ, ∑ τ,
        (fun a b : Fin 4 => if a = b then ![(1 : ℝ), -1, 0, 0] a else 0) σ τ * (z σ - (0 : Pt) σ)
          * (z τ - (0 : Pt) τ) := by
      funext z; simp [ppG, Fin.sum_univ_four]; ring
    rw [he, pd_quad]
    fin_cases c <;> norm_num [Fin.sum_univ_four]
  · have he : (fun z => ppG z μ ν) = fun _ : Pt => ppG 0 μ ν := by
      funext z; fin_cases μ <;> fin_cases ν <;> simp_all [ppG]
    rw [he, pd_const']
    simp [h]

/-- The coefficients of x₀ and x₁ in {μν, τ} of `ppG`. -/
noncomputable def ppK (μ ν τ : Fin 4) : Fin 4 → ℝ :=
  ![if (μ = 0 ∧ ν = 2 ∧ τ = 3) ∨ (μ = 2 ∧ ν = 0 ∧ τ = 3) ∨ (μ = 2 ∧ ν = 2 ∧ τ = 0) then 1 else 0,
    if (μ = 1 ∧ ν = 2 ∧ τ = 3) ∨ (μ = 2 ∧ ν = 1 ∧ τ = 3) ∨ (μ = 2 ∧ ν = 2 ∧ τ = 1) then -1 else 0, 0, 0]

theorem chr23_ppG (μ ν τ : Fin 4) :
    chr23 ppG μ ν τ = fun z => 0 + ∑ σ, ppK μ ν τ σ * (z σ - (0 : Pt) σ) := by
  funext z
  simp only [chr23, gup_apply, ppG_inv, br, pd_ppG]
  fin_cases μ <;> fin_cases ν <;> fin_cases τ <;> simp [ppInv, ppK, Fin.sum_univ_four]

theorem chr23_ppG_apply (μ ν τ : Fin 4) (z : Pt) :
    chr23 ppG μ ν τ z = ppK μ ν τ 0 * z 0 + ppK μ ν τ 1 * z 1 := by
  rw [chr23_ppG]; simp [ppK, Fin.sum_univ_four]

theorem pd_chr23_ppG (μ ν τ c : Fin 4) (w : Pt) : pd (chr23 ppG μ ν τ) c w = ppK μ ν τ c := by
  rw [chr23_ppG, pd_affine]

theorem B44_ppG (y : Pt) (μ ν : Fin 4) : B44 ppG y μ ν = 0 := by
  simp only [B44, B43, pd_chr23_ppG, chr23_ppG_apply]
  fin_cases μ <;> fin_cases ν <;> simp [ppK, Fin.sum_univ_four]

theorem B43_ppG (y : Pt) : B43 ppG y 0 2 2 0 = -1 := by
  simp only [B43, pd_chr23_ppG, chr23_ppG_apply]
  simp [ppK]

theorem ppG_symm (z : Pt) (μ ν : Fin 4) : ppG z μ ν = ppG z ν μ := by
  fin_cases μ <;> fin_cases ν <;> simp [ppG]

theorem ppG_smooth (μ ν : Fin 4) : ContDiff ℝ ∞ (fun z => ppG z μ ν) := by
  fin_cases μ <;> fin_cases ν <;> simp [ppG] <;> fun_prop

theorem sqrtg_ppG (z : Pt) : sqrtg ppG z = 1 := by
  simp [sqrtg, ppG_det]

theorem eqTooStrong : EqTooStrong := by
  refine ⟨fun g y h μ ν => by simp [B44, h], ppG_smooth, ppG_symm, ppG_det,
    fun y => ⟨B44_ppG y, fun μ ν => ?_, sqrtg_ppG y⟩, B43_ppG, ?_⟩
  · rw [← eq47.1 ppG Set.univ y isOpen_univ (Set.mem_univ _) (fun z _ => sqrtg_ppG z)
      (fun z _ => ppG_symm z) (fun μ ν => ((ppG_smooth μ ν).of_le (by norm_num)).contDiffAt), B44_ppG]
  · intro g e G U he he' hg' hC hs hd hU hG
    by_contra hne
    obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hne
    have h0 := eqVanishRegion.2 g ppG G U e hU hG he he' hg' hC hs hd y hy 0 2 2 0
    rw [B43_ppG] at h0
    norm_num at h0

/-! ## Symmetry and the ten equations -/

theorem contDiffAt_logSqrtg {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {y : Pt}
    (hg : ∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) y) (hneg : (g y).det < 0) :
    ContDiffAt ℝ 2 (fun z => Real.log (sqrtg g z)) y := by
  have hdet := (contDiffAt_det4 hg).neg
  have hsq : ContDiffAt ℝ 2 (fun z => Real.sqrt (-(g z).det)) y := hdet.sqrt (by simp; linarith)
  exact hsq.log (by rw [Real.sqrt_ne_zero']; linarith)

theorem eqBSymm : EqBSymm := by
  intro g U y hU hy hs hg hneg μ ν
  rw [eq44 g U y hU hy hs hg hneg μ ν, eq44 g U y hU hy hs hg hneg ν μ]
  have hpd : ∀ α, pd (chr23 g μ ν α) α y = pd (chr23 g ν μ α) α y := fun α =>
    pd_eq_of_eventuallyEq (Filter.eventually_of_mem (hU.mem_nhds hy) fun z hz => chr23_symm hU hz hs μ ν α) α
  have hR : R44 g y μ ν = R44 g y ν μ := by
    simp only [R44, hpd]
    arith_congr
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => mul_comm _ _
  have hS : S44 g y μ ν = S44 g y ν μ := by
    simp only [S44, pd2_comm (contDiffAt_logSqrtg hg hneg) μ ν, chr23_symm hU hy hs μ ν]
  rw [hR, hS]

theorem eqTenEquations : EqTenEquations := by
  refine ⟨by decide, fun A B hA hB h => ?_, fun g U y hU hy hs hg hneg => ⟨fun h μ ν _ => h μ ν, fun h μ ν => ?_⟩⟩
  · ext μ ν
    rcases le_total μ ν with hμν | hνμ
    · exact h μ ν hμν
    · rw [hA, hB]; exact h ν μ hνμ
  · rcases le_total μ ν with hμν | hνμ
    · exact h μ ν hμν
    · rw [eqBSymm g U y hU hy hs hg hneg]; exact h ν μ hνμ

/-! ## The footnote -/

/-- g^{αβ} B_{αβ} as a trace. -/
theorem sum_gup_trace (G B : Matrix (Fin 4) (Fin 4) ℝ) :
    ∑ α, ∑ β, gup G α β * B α β = Matrix.trace (G⁻¹ * B) := by
  simp only [gup_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [Finset.sum_comm]

theorem sum_gup_self (G : Matrix (Fin 4) (Fin 4) ℝ) (hG : G.det ≠ 0) : ∑ α, ∑ β, gup G α β * G α β = 4 := by
  rw [sum_gup_trace, nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG)]
  simp

/-- The trace g^{αβ} B_{αβ} is the same for the laws (11) of g and B, for J nonsingular. -/
theorem trace_law (J G B : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0) :
    Matrix.trace (((J⁻¹)ᵀ * G * J⁻¹)⁻¹ * ((J⁻¹)ᵀ * B * J⁻¹)) = Matrix.trace (G⁻¹ * B) := by
  have hP : IsUnit (J⁻¹).det := by
    rw [Matrix.det_nonsing_inv]; exact (isUnit_iff_ne_zero.mpr hJ).ringInverse
  have hPT : IsUnit ((J⁻¹)ᵀ).det := by rw [Matrix.det_transpose]; exact hP
  rw [Matrix.mul_inv_rev, Matrix.mul_inv_rev]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc ((J⁻¹)ᵀ)⁻¹ (J⁻¹)ᵀ, nonsing_inv_mul _ hPT, Matrix.one_mul, Matrix.trace_mul_comm,
    Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hP, Matrix.mul_one]

theorem trB_law {g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ} {e : Pt ≃ Pt} {y : Pt} (hJ : (jac e y).det ≠ 0)
    (hg' : g' (e y) = Matrix.of (cov2 (jac e y) (g y)))
    (hB : ∀ μ ν, B44 g' (e y) μ ν = cov2 (jac e y) (Matrix.of (B44 g y)) μ ν) : trB g' (e y) = trB g y := by
  have hBm : Matrix.of (B44 g' (e y)) = Matrix.of (cov2 (jac e y) (Matrix.of (B44 g y))) := by
    ext μ ν; exact hB μ ν
  have h1 : trB g' (e y) = Matrix.trace ((g' (e y))⁻¹ * Matrix.of (B44 g' (e y))) := sum_gup_trace _ _
  have h2 : trB g y = Matrix.trace ((g y)⁻¹ * Matrix.of (B44 g y)) := sum_gup_trace _ _
  rw [h1, h2, hBm, hg', cov2_mat, cov2_mat, trace_law _ _ _ hJ]

/-! ## de Sitter -/

theorem dsG_inv (z : Pt) : (dsG z)⁻¹ =
    Matrix.diagonal ![-Real.exp (-(2 * z 3)), -Real.exp (-(2 * z 3)), -Real.exp (-(2 * z 3)), 1] := by
  refine Matrix.inv_eq_right_inv ?_
  simp only [dsG]
  rw [diagonal_mul_diagonal, ← diagonal_one]
  arith_congr; funext i
  fin_cases i <;> simp [← Real.exp_add]

theorem hasFDerivAt_exp2 (w : Pt) : HasFDerivAt (fun z : Pt => Real.exp (2 * z 3))
    (Real.exp (2 * w 3) • ((2 : ℝ) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3)) w :=
  ((hasFDerivAt_apply 3 w).const_mul (2 : ℝ)).exp

theorem pd_exp2 (c : Fin 4) (w : Pt) :
    pd (fun z : Pt => Real.exp (2 * z 3)) c w = if c = 3 then 2 * Real.exp (2 * w 3) else 0 := by
  simp only [pd]
  rw [(hasFDerivAt_exp2 w).fderiv]
  by_cases hc : c = 3
  · subst hc; simp; ring
  · simp [hc, Ne.symm hc]

theorem pd_dsG (μ ν c : Fin 4) (w : Pt) :
    pd (fun z => dsG z μ ν) c w = if μ = ν ∧ μ ≠ 3 ∧ c = 3 then -(2 * Real.exp (2 * w 3)) else 0 := by
  by_cases h : μ = ν ∧ μ ≠ 3
  · obtain ⟨rfl, h3⟩ := h
    have he : (fun z => dsG z μ μ) = fun z : Pt => -Real.exp (2 * z 3) := by
      funext z; fin_cases μ <;> simp_all [dsG]
    rw [he, pd_neg, pd_exp2]
    by_cases hc : c = 3 <;> simp [hc, h3]
  · have he : (fun z => dsG z μ ν) = fun _ => dsG 0 μ ν := by
      funext z; fin_cases μ <;> fin_cases ν <;> simp_all [dsG]
    rw [he, pd_const']
    have h' : ¬(μ = ν ∧ μ ≠ 3 ∧ c = 3) := fun h' => h ⟨h'.1, h'.2.1⟩
    simp [h']

theorem chr23_dsG_diag (μ ν τ : Fin 4) (z : Pt) : chr23 dsG μ ν τ z = gup (dsG z) τ τ * br dsG μ ν τ z := by
  rw [chr23, Finset.sum_eq_single τ (fun α _ hα => by
    rw [gup_apply, dsG, inv_diagonal, diagonal_apply_ne _ hα, zero_mul]) (by simp)]

/-- {μν, τ} of `dsG`: {aa, 4} = e^{2x₄}, {a4, a} = {4a, a} = 1 (a = 1, 2, 3), the others 0 (Einstein's indices). -/
noncomputable def dsChr (μ ν τ : Fin 4) (z : Pt) : ℝ :=
  if μ = ν ∧ μ ≠ 3 ∧ τ = 3 then Real.exp (2 * z 3)
  else if (μ = τ ∧ ν = 3 ∧ μ ≠ 3) ∨ (ν = τ ∧ μ = 3 ∧ ν ≠ 3) then 1 else 0

theorem chr23_dsG (μ ν τ : Fin 4) : chr23 dsG μ ν τ = dsChr μ ν τ := by
  funext z
  rw [chr23_dsG_diag, gup_apply, dsG_inv]
  simp only [br, pd_dsG]
  have he : Real.exp (-(2 * z 3)) * Real.exp (2 * z 3) = 1 := by rw [← Real.exp_add]; simp
  fin_cases μ <;> fin_cases ν <;> fin_cases τ <;> simp [dsChr] <;> linear_combination he

theorem pd_dsChr (μ ν τ c : Fin 4) (w : Pt) :
    pd (dsChr μ ν τ) c w = if μ = ν ∧ μ ≠ 3 ∧ τ = 3 ∧ c = 3 then 2 * Real.exp (2 * w 3) else 0 := by
  by_cases h1 : μ = ν ∧ μ ≠ 3 ∧ τ = 3
  · obtain ⟨rfl, h3, rfl⟩ := h1
    have he : dsChr μ μ 3 = fun z : Pt => Real.exp (2 * z 3) := funext fun z => by simp [dsChr, h3]
    rw [he, pd_exp2]
    by_cases hc : c = 3 <;> simp [hc, h3]
  · have he : dsChr μ ν τ = fun _ => dsChr μ ν τ 0 := funext fun z => by simp [dsChr, h1]
    rw [he, pd_const']
    have h' : ¬(μ = ν ∧ μ ≠ 3 ∧ τ = 3 ∧ c = 3) := fun h' => h1 ⟨h'.1, h'.2.1, h'.2.2.1⟩
    simp [h']

theorem B44_dsG (y : Pt) (μ ν : Fin 4) : B44 dsG y μ ν = 3 * dsG y μ ν := by
  simp only [B44, B43, chr23_dsG, pd_dsChr]
  fin_cases μ <;> fin_cases ν <;> simp [dsChr, dsG, Fin.sum_univ_four] <;> ring

theorem dsG_det (z : Pt) : (dsG z).det < 0 := by
  have := Real.exp_pos (2 * z 3)
  simp [dsG, det_diagonal, Fin.prod_univ_four]
  nlinarith [pow_pos this 3]

theorem trB_dsG (y : Pt) : trB dsG y = 12 := by
  have h : trB dsG y = 3 * ∑ α, ∑ β, gup (dsG y) α β * dsG y α β := by
    simp only [trB, B44_dsG, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [h, sum_gup_self _ (dsG_det y).ne]
  norm_num

theorem eqFootnoteLam : EqFootnoteLam := by
  refine ⟨fun g g' e y lam he he' hg' hC hs hd μ ν => ?_, fun g y lam hlam hd h μ ν => ?_, fun μ ν => ?_,
    fun z μ ν => ?_, fun z => ?_, fun y => ⟨fun μ ν => ?_, ?_⟩⟩
  · have hJ := det_jac_ne e (he.of_le (by norm_num)) (he'.of_le (by norm_num)) y
    have hB := eq44Tensor g g' e y he he' hg' hC hs hd
    simp only [Blam, trB_law hJ (hg' y) hB, hB, hg' y, of_apply, cov2]
    simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    arith_congr
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun b _ => by ring
  · have hT : (1 + 4 * lam) * trB g y = 0 := by
      have hsum : ∑ α, ∑ β, gup (g y) α β * Blam g lam y α β = 0 := by simp [h]
      simp only [Blam, mul_add, Finset.sum_add_distrib] at hsum
      have hg4 := sum_gup_self (g y) hd
      have hx : ∑ α, ∑ β, gup (g y) α β * (lam * g y α β * trB g y)
          = lam * trB g y * ∑ α, ∑ β, gup (g y) α β * g y α β := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ => by ring
      rw [hx, hg4] at hsum
      have : trB g y = ∑ α, ∑ β, gup (g y) α β * B44 g y α β := rfl
      rw [← this] at hsum
      linarith
    have h1 : 1 + 4 * lam ≠ 0 := fun h0 => hlam (by linarith)
    have hT0 : trB g y = 0 := (mul_eq_zero.mp hT).resolve_left h1
    have := h μ ν
    rw [Blam, hT0, mul_zero, add_zero] at this
    exact this
  · fin_cases μ <;> fin_cases ν <;> simp [dsG] <;> fun_prop
  · fin_cases μ <;> fin_cases ν <;> simp [dsG]
  · exact dsG_det z
  · rw [Blam, B44_dsG, trB_dsG]; ring
  · rw [B44_dsG]; simp [dsG]

theorem B44_flat (y : Pt) (μ ν : Fin 4) : B44 flatMetric y μ ν = 0 := eqSpecial.1 _ y μ ν

theorem eqCosmoTerm : EqCosmoTerm := by
  refine ⟨fun g g' e y c he he' hg' hC hs hd μ ν => ?_, fun y μ ν => by rw [B44_dsG]; ring,
    fun y => by rw [B44_dsG]; simp [dsG], B44_flat, fun c hc y => ⟨?_, fun a lam h => ?_⟩⟩
  · have hB := eq44Tensor g g' e y he he' hg' hC hs hd μ ν
    rw [hB, hg' y]
    simp only [of_apply, cov2, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    arith_congr
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  · rw [B44_flat]; simpa [flatMetric] using hc
  · have h33 := h 3 3
    have htr : trB flatMetric y = 0 := by simp [trB, B44_flat]
    rw [Blam, htr, B44_flat] at h33
    simp [flatMetric] at h33
    exact hc h33

/-! ## Further lemmas -/

/-- For `EqFootnoteLam`: in Lean's semantics its hypothesis g ≠ 0 at the point is idle. Where g = 0, `gup` is 0
(division by 0, leg 26's `gup_det_zero`), so g^{αβ} B_{αβ} = 0 and the footnote's array is B_{μν} itself. In the print g
≠ 0 is the meaning of g^{αβ}, not a premise of the argument. -/
theorem eqFootnoteLam_det_idle (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (lam : ℝ) (hlam : lam ≠ -1 / 4)
    (h : ∀ μ ν, Blam g lam y μ ν = 0) : ∀ μ ν, B44 g y μ ν = 0 := by
  by_cases hd : (g y).det = 0
  · have ht : trB g y = 0 := by simp [trB, gup_det_zero _ hd]
    intro μ ν
    have := h μ ν
    rwa [Blam, ht, mul_zero, add_zero] at this
  · exact eqFootnoteLam.2.1 g y lam hlam hd h

/-- For `EqBSymm`: g < 0 is a need of the route through (44), not of the symmetry. B_{μν} is symmetric at every point of
an open set U on which the g_{μν} are C³ and symmetric and g ≠ 0, of either sign: by leg 28's `B44_eq_ricci` B_{μν} is
the G_{μν} of 4 November (12), symmetric by the 1915 layer's `ricci_symm`. The price: C³ on U and g ≠ 0 on U, against
the stated C² at y and g < 0 at y. (Another route, C² at y and g ≠ 0 at y through lg|g|, is not proved here.) -/
theorem b44_symm_det_ne {g : Pt → Matrix (Fin 4) (Fin 4) ℝ} {U : Set Pt} (hU : IsOpen U)
    (hC3 : ∀ μ ν, ContDiffOn ℝ 3 (fun z => g z μ ν) U) (hs : ∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ)
    (hd : ∀ z ∈ U, (g z).det ≠ 0) {y : Pt} (hy : y ∈ U) (μ ν : Fin 4) : B44 g y μ ν = B44 g y ν μ := by
  have hC2 : ∀ μ ν, ContDiffOn ℝ 2 (fun z => g z μ ν) U := fun μ ν => (hC3 μ ν).of_le (by norm_num)
  rw [B44_eq_ricci hU hC2 hs hd hy, B44_eq_ricci hU hC2 hs hd hy,
    Einstein1915.Nov25.ricci_symm hU hC3 hs hd hy]

/-! ### The symmetry of g near y (`EqBSymm`) -/

/-- The values (4) with g₁₂ = x₁² and g₂₁ = 0 (Einstein's indices; Lean's g₀₁ = x₀²): C^∞, g = −1 everywhere,
symmetric at the origin only. -/
noncomputable def nsG : Pt → Matrix (Fin 4) (Fin 4) ℝ :=
  fun z => !![-1, z 0 ^ 2, 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1]

noncomputable def nsInv (z : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1, -(z 0 ^ 2), 0, 0; 0, -1, 0, 0; 0, 0, -1, 0; 0, 0, 0, 1]

theorem nsG_inv (z : Pt) : (nsG z)⁻¹ = nsInv z := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [nsG, nsInv, Matrix.mul_apply, Fin.sum_univ_four]

theorem nsG_det (z : Pt) : (nsG z).det = -1 := by
  simp [nsG, Matrix.det_succ_row_zero, Fin.sum_univ_succ]

theorem pd_nsG (μ ν c : Fin 4) (w : Pt) :
    pd (fun z => nsG z μ ν) c w = if μ = 0 ∧ ν = 1 ∧ c = 0 then 2 * w 0 else 0 := by
  by_cases h : μ = 0 ∧ ν = 1
  · obtain ⟨rfl, rfl⟩ := h
    have he : (fun z => nsG z 0 1) = fun z : Pt => ∑ σ, ∑ τ,
        (fun a b : Fin 4 => if a = 0 ∧ b = 0 then (1 : ℝ) else 0) σ τ * (z σ - (0 : Pt) σ) * (z τ - (0 : Pt) τ) := by
      funext z; simp [nsG, Fin.sum_univ_four]; ring
    rw [he, pd_quad]
    fin_cases c <;> norm_num [Fin.sum_univ_four]
  · have he : (fun z => nsG z μ ν) = fun _ : Pt => nsG 0 μ ν := by
      funext z; fin_cases μ <;> fin_cases ν <;> simp_all [nsG]
    rw [he, pd_const']
    have h' : ¬(μ = 0 ∧ ν = 1 ∧ c = 0) := fun h' => h ⟨h'.1, h'.2.1⟩
    simp [h']

/-- {μν, τ} of `nsG` (Lean's indices): {00, 1} = −2x₀, {01, 0} = x₀, {01, 1} = x₀³, the others 0. -/
noncomputable def nsChr (μ ν τ : Fin 4) (z : Pt) : ℝ :=
  if μ = 0 ∧ ν = 0 ∧ τ = 1 then -2 * z 0 else if μ = 0 ∧ ν = 1 ∧ τ = 0 then z 0
  else if μ = 0 ∧ ν = 1 ∧ τ = 1 then z 0 ^ 3 else 0

theorem chr23_nsG (μ ν τ : Fin 4) : chr23 nsG μ ν τ = nsChr μ ν τ := by
  funext z
  simp only [chr23, gup_apply, nsG_inv, br, pd_nsG]
  fin_cases μ <;> fin_cases ν <;> fin_cases τ <;> simp [nsInv, nsChr, Fin.sum_univ_four] <;> ring

theorem pd_cube0 (c : Fin 4) : pd (fun z : Pt => z 0 ^ 3) c 0 = 0 := by
  have he : (fun z : Pt => z 0 ^ 3) = fun z : Pt => z 0 * z 0 ^ 2 := by funext z; ring
  rw [he, pd_mul (differentiableAt_apply 0 _) (by fun_prop)]
  simp

theorem pd_nsChr0 (μ ν τ c : Fin 4) : pd (nsChr μ ν τ) c 0 =
    if μ = 0 ∧ ν = 0 ∧ τ = 1 ∧ c = 0 then -2 else if μ = 0 ∧ ν = 1 ∧ τ = 0 ∧ c = 0 then 1 else 0 := by
  by_cases h1 : μ = 0 ∧ ν = 0 ∧ τ = 1
  · obtain ⟨rfl, rfl, rfl⟩ := h1
    have he : nsChr 0 0 1 = fun z : Pt => -2 * z 0 := funext fun z => by simp [nsChr]
    rw [he, pd_const_mul (differentiableAt_apply 0 _), pd_coord']
    by_cases hc : c = 0 <;> simp [hc, eq_comm]
  · by_cases h2 : μ = 0 ∧ ν = 1 ∧ τ = 0
    · obtain ⟨rfl, rfl, rfl⟩ := h2
      have he : nsChr 0 1 0 = fun z : Pt => z 0 := funext fun z => by simp [nsChr]
      rw [he, pd_coord']
      by_cases hc : c = 0 <;> simp [hc, eq_comm]
    · by_cases h3 : μ = 0 ∧ ν = 1 ∧ τ = 1
      · obtain ⟨rfl, rfl, rfl⟩ := h3
        have he : nsChr 0 1 1 = fun z : Pt => z 0 ^ 3 := funext fun z => by simp [nsChr]
        rw [he, pd_cube0]
        simp
      · have he : nsChr μ ν τ = fun _ => 0 := funext fun z => by simp [nsChr, h1, h2, h3]
        rw [he, pd_const']
        have h1' : ¬(μ = 0 ∧ ν = 0 ∧ τ = 1 ∧ c = 0) := fun h => h1 ⟨h.1, h.2.1, h.2.2.1⟩
        have h2' : ¬(μ = 0 ∧ ν = 1 ∧ τ = 0 ∧ c = 0) := fun h => h2 ⟨h.1, h.2.1, h.2.2.1⟩
        simp [h1', h2']

theorem B44_nsG01 : B44 nsG 0 0 1 = -1 := by
  simp only [B44, B43, chr23_nsG, pd_nsChr0]
  simp [nsChr]

theorem B44_nsG10 : B44 nsG 0 1 0 = 0 := by
  simp only [B44, B43, chr23_nsG, pd_nsChr0]
  simp [nsChr]

/-- For `EqBSymm`: the symmetry of g on an open set around y cannot be weakened to symmetry at y. The field `nsG` (the
values (4) with g₁₂ = x₁², g₂₁ = 0; C^∞, g = −1) is symmetric at the origin, and there B₁₂ = −1, B₂₁ = 0 (the field). -/
theorem eqBSymm_needs_local_symm : ¬ ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt), IsOpen U → y ∈ U →
    (∀ μ ν, g y μ ν = g y ν μ) → (∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) y) → (g y).det < 0 →
    ∀ μ ν, B44 g y μ ν = B44 g y ν μ := by
  intro h
  have hs : ∀ μ ν, nsG 0 μ ν = nsG 0 ν μ := fun μ ν => by fin_cases μ <;> fin_cases ν <;> simp [nsG]
  have hC : ∀ μ ν, ContDiffAt ℝ 2 (fun z => nsG z μ ν) 0 := fun μ ν => by
    fin_cases μ <;> fin_cases ν <;> simp [nsG] <;> fun_prop
  have := h nsG Set.univ 0 isOpen_univ (Set.mem_univ _) hs hC (by rw [nsG_det]; norm_num) 0 1
  rw [B44_nsG01, B44_nsG10] at this
  norm_num at this

/-! ### λ = −¼ where √−g = 1 (`EqFootnoteLam`) -/

/-- The change of coordinates x′₁ = e^{3x₄} x₁, x′_ν = x_ν otherwise (Lean's x′₀ = e^{3x₃} x₀), with inverse
x₁ = e^{−3x′₄} x′₁. -/
noncomputable def eU : Pt ≃ Pt where
  toFun x := ![Real.exp (3 * x 3) * x 0, x 1, x 2, x 3]
  invFun x := ![Real.exp (-(3 * x 3)) * x 0, x 1, x 2, x 3]
  left_inv x := by
    funext i
    fin_cases i <;> simp [← mul_assoc, ← Real.exp_add]
  right_inv x := by
    funext i
    fin_cases i <;> simp [← mul_assoc, ← Real.exp_add]

/-- The field `dsG` in the system x′ = `eU` x (the law (11)), written in x′: g′₁₁ = −e^{−4x′₄}, g′₁₄ = g′₄₁ =
3x′₁e^{−4x′₄}, g′₂₂ = g′₃₃ = −e^{2x′₄}, g′₄₄ = 1 − 9x′₁²e^{−4x′₄} (Einstein's indices), the others 0; g′ = −1. -/
noncomputable def uG : Pt → Matrix (Fin 4) (Fin 4) ℝ :=
  fun z => !![-Real.exp (-(4 * z 3)), 0, 0, 3 * z 0 * Real.exp (-(4 * z 3));
    0, -Real.exp (2 * z 3), 0, 0; 0, 0, -Real.exp (2 * z 3), 0;
    3 * z 0 * Real.exp (-(4 * z 3)), 0, 0, 1 - 9 * z 0 ^ 2 * Real.exp (-(4 * z 3))]

theorem eU_apply (x : Pt) : eU x = ![Real.exp (3 * x 3) * x 0, x 1, x 2, x 3] := rfl

theorem eU_symm_apply (x : Pt) : eU.symm x = ![Real.exp (-(3 * x 3)) * x 0, x 1, x 2, x 3] := rfl

theorem eU_smooth : ContDiff ℝ ∞ eU := by
  refine contDiff_pi.2 fun i => ?_
  simp only [eU_apply]
  fin_cases i <;> simp <;> fun_prop

theorem eU_symm_smooth : ContDiff ℝ ∞ eU.symm := by
  refine contDiff_pi.2 fun i => ?_
  simp only [eU_symm_apply]
  fin_cases i <;> simp <;> fun_prop

theorem pd_expk (k : ℝ) (c : Fin 4) (w : Pt) :
    pd (fun z : Pt => Real.exp (k * z 3)) c w = if c = 3 then k * Real.exp (k * w 3) else 0 := by
  have h : HasFDerivAt (fun z : Pt => Real.exp (k * z 3))
      (Real.exp (k * w 3) • (k • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3)) w :=
    ((hasFDerivAt_apply 3 w).const_mul k).exp
  simp only [pd]
  rw [h.fderiv]
  by_cases hc : c = 3
  · subst hc; simp; ring
  · simp [hc, Ne.symm hc]

theorem jac_eU (z : Pt) : jac eU z =
    !![Real.exp (3 * z 3), 0, 0, 3 * Real.exp (3 * z 3) * z 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1] := by
  ext σ ν
  simp only [jac, of_apply, eU_apply]
  fin_cases σ
  · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
    rw [pd_mul (by fun_prop) (differentiableAt_apply 0 _), pd_expk, pd_coord']
    fin_cases ν <;> simp; ring
  all_goals fin_cases ν <;> simp [pd_coord']

noncomputable def eUinv (z : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![Real.exp (-(3 * z 3)), 0, 0, -3 * z 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

theorem jac_eU_inv (z : Pt) : (jac eU z)⁻¹ = eUinv z := by
  rw [jac_eU]
  refine Matrix.inv_eq_right_inv ?_
  have h : Real.exp (3 * z 3) * Real.exp (-(3 * z 3)) = 1 := by rw [← Real.exp_add]; simp
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eUinv, Matrix.mul_apply, Fin.sum_univ_four, h]
  ring

/-- e^{kx} as a power of e^x, for the algebra of `uG`. -/
theorem exp_nat (n : ℕ) (x : ℝ) : Real.exp (n * x) = Real.exp x ^ n := Real.exp_natCast_mul n x

theorem uG_law (z : Pt) : uG (eU z) = Matrix.of (cov2 (jac eU z) (dsG z)) := by
  rw [cov2_mat, jac_eU_inv]
  set E := Real.exp (z 3) with hE
  have hE0 : E ≠ 0 := (Real.exp_pos _).ne'
  have e2 : Real.exp (2 * z 3) = E ^ 2 := by rw [← exp_nat]; norm_num
  have e3 : Real.exp (3 * z 3) = E ^ 3 := by rw [← exp_nat]; norm_num
  have n3 : Real.exp (-(3 * z 3)) = (E ^ 3)⁻¹ := by rw [Real.exp_neg, e3]
  have n4 : Real.exp (-(4 * z 3)) = (E ^ 4)⁻¹ := by rw [Real.exp_neg, ← exp_nat]; norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [uG, eU_apply, dsG, eUinv, Matrix.mul_apply, Fin.sum_univ_four, e2, e3, n3, n4] <;>
    field_simp
  ring

theorem uG_smooth (μ ν : Fin 4) : ContDiff ℝ ∞ (fun z => uG z μ ν) := by
  fin_cases μ <;> fin_cases ν <;> simp [uG] <;> fun_prop

theorem uG_symm (z : Pt) (μ ν : Fin 4) : uG z μ ν = uG z ν μ := by
  fin_cases μ <;> fin_cases ν <;> simp [uG]

theorem uG_det (z : Pt) : (uG z).det = -1 := by
  set E := Real.exp (z 3) with hE
  have hE0 : E ≠ 0 := (Real.exp_pos _).ne'
  have e2 : Real.exp (2 * z 3) = E ^ 2 := by rw [← exp_nat]; norm_num
  have n4 : Real.exp (-(4 * z 3)) = (E ^ 4)⁻¹ := by rw [Real.exp_neg, ← exp_nat]; norm_num
  simp [uG, Matrix.det_succ_row_zero, Fin.sum_univ_succ, e2, n4]
  rw [show (Fin.succAbove 3 2 : Fin 4) = 2 from rfl]
  simp
  field_simp
  ring

theorem sqrtg_uG (z : Pt) : sqrtg uG z = 1 := by
  simp [sqrtg, uG_det]

theorem B44_uG (w : Pt) (μ ν : Fin 4) : B44 uG w μ ν = 3 * uG w μ ν := by
  obtain ⟨z, rfl⟩ := eU.surjective w
  have hC : ∀ μ ν, ContDiff ℝ 2 (fun z => dsG z μ ν) := fun μ ν => (eqFootnoteLam.2.2.1 μ ν).of_le (by norm_num)
  rw [eq44Tensor dsG uG eU z (eU_smooth.of_le (by norm_num)) (eU_symm_smooth.of_le (by norm_num)) uG_law hC
    eqFootnoteLam.2.2.2.1 (fun z => (dsG_det z).ne) μ ν]
  have h3 : Matrix.of (B44 dsG z) = (3 : ℝ) • dsG z := by ext a b; simp [B44_dsG]
  have hl : uG (eU z) μ ν = cov2 (jac eU z) (dsG z) μ ν := by rw [uG_law]; rfl
  rw [h3, hl]
  simp only [cov2, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

theorem trB_uG (y : Pt) : trB uG y = 12 := by
  have h : trB uG y = 3 * ∑ α, ∑ β, gup (uG y) α β * uG y α β := by
    simp only [trB, B44_uG, Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [h, sum_gup_self _ (by rw [uG_det]; norm_num)]
  norm_num

/-- The footnote's second sentence fails at λ = −¼ also in the paper's own coordinate choice. `uG` is the field `dsG` in
the system x′₁ = e^{3x₄} x₁ (`eU`, a C^∞ bijection of the whole space with C^∞ inverse, the law (11) at every point); it
is C^∞, symmetric, with g = −1, so √−g = 1 everywhere; in its coordinates B_{μν} − ¼ g_{μν} (g^{αβ} B_{αβ}) = 0 at every
point, while B₂₂ = −3e^{2x₄} ≠ 0, so the first row of (47) fails at every point (through `Eq47`). This is the field in a
global chart; the chart with time s = e^{3x₄}/3 (on s > 0 only) is not used. -/
theorem footnote_unimodular :
    ContDiff ℝ ∞ eU ∧ ContDiff ℝ ∞ eU.symm ∧ (∀ z, uG (eU z) = Matrix.of (cov2 (jac eU z) (dsG z))) ∧
    (∀ μ ν, ContDiff ℝ ∞ (fun z => uG z μ ν)) ∧ (∀ z μ ν, uG z μ ν = uG z ν μ) ∧ (∀ z, sqrtg uG z = 1) ∧
    ∀ y, (∀ μ ν, Blam uG (-1 / 4) y μ ν = 0) ∧ B44 uG y 1 1 = -3 * Real.exp (2 * y 3) ∧ row47 uG y 1 1 ≠ 0 := by
  refine ⟨eU_smooth, eU_symm_smooth, uG_law, uG_smooth, uG_symm, sqrtg_uG, fun y => ⟨fun μ ν => ?_, ?_, ?_⟩⟩
  · rw [Blam, B44_uG, trB_uG]; ring
  · rw [B44_uG]; simp [uG]
  · rw [← eq47.1 uG Set.univ y isOpen_univ (Set.mem_univ _) (fun z _ => sqrtg_uG z) (fun z _ => uG_symm z)
      (fun μ ν => ((uG_smooth μ ν).of_le (by norm_num)).contDiffAt), B44_uG]
    simp [uG, (Real.exp_pos _).ne']

end Einstein1916.Grundlage
