import EinsteinFormal.Grundlage1916.Statements21

/-!
# Proofs for *Die Grundlage der allgemeinen Relativitätstheorie* (1916), §§ 4–5, leg 21

The ten Props of `Statements21.lean`. Everything here is pointwise linear algebra over `Fin 4`:

* (3) from (1) and (2): expand the four squares of `mink` at `a.mulVec dx` and regroup (`Fin.sum_univ_four` on
  every sum, then `ring`).
* The symmetrization and the uniqueness of symmetric coefficients: the uniqueness is polarization, the value of
  `quad g` at `Pi.single σ 1 + Pi.single τ 1` minus its values at the two singles is g_στ + g_τσ.
* (5): the differential of a `Pt`-valued map is the `pi` of the differentials of its components (`fderiv_pi`), and a
  linear map applied to dx = Σ_ν dx_ν e_ν is the sum of its values on the e_ν (`pi_eq_sum_univ`, `map_sum`).
* The inverse Jacobian: `Matrix.nonsing_inv_mul` and `mul_nonsing_inv` give J⁻¹ J = J J⁻¹ = 1 from `J.det ≠ 0`;
  the two sums in (6) and the derivation of (7) are matrix–vector products, `Matrix.mulVec`/`vecMul`.
-/

namespace Einstein1916.Grundlage

open Einstein1915.Nov4 (Pt pd)
open Einstein1915.Nov18 (eta4)
open Matrix Finset

/-! ## § 4 -/

theorem eq3 : Eq3 := by
  intro a dx
  refine ⟨?_, fun σ τ => ?_⟩
  · simp only [mink, quad, g3, eta4, Matrix.mulVec, dotProduct, Matrix.of_apply, Matrix.diagonal_apply_eq,
      Fin.sum_univ_four]
    simp [Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  · simp only [g3, Matrix.of_apply]
    exact Finset.sum_congr rfl fun ν _ => by ring

theorem eq3Sym : Eq3Sym := by
  intro g
  refine ⟨fun dx => ?_, fun g' hg hg' h => ?_⟩
  · simp only [quad, Matrix.of_apply, Fin.sum_univ_four]
    ring
  · ext σ τ
    -- polarization at e_σ + e_τ, e_σ and e_τ
    have key : ∀ (m : Matrix (Fin 4) (Fin 4) ℝ), (∀ σ τ, m σ τ = m τ σ) →
        quad m (Pi.single σ 1 + Pi.single τ 1) - quad m (Pi.single σ 1) - quad m (Pi.single τ 1) = 2 * m σ τ := by
      intro m hm
      simp only [quad, Pi.add_apply, Pi.single_apply]
      -- expand the sums; the only surviving terms are at the indices σ and τ
      rw [show (∑ x, ∑ y, m x y * ((if x = σ then (1:ℝ) else 0) + if x = τ then 1 else 0) *
            ((if y = σ then (1:ℝ) else 0) + if y = τ then 1 else 0)) =
          ∑ x, ∑ y, m x y * (if x = σ then (1:ℝ) else 0) * (if y = σ then (1:ℝ) else 0)
          + ∑ x, ∑ y, m x y * (if x = τ then (1:ℝ) else 0) * (if y = τ then (1:ℝ) else 0)
          + ∑ x, ∑ y, m x y * (if x = σ then (1:ℝ) else 0) * (if y = τ then (1:ℝ) else 0)
          + ∑ x, ∑ y, m x y * (if x = τ then (1:ℝ) else 0) * (if y = σ then (1:ℝ) else 0) from by
            simp only [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring]
      simp [Finset.sum_ite_eq', hm σ τ]
      ring
    have := key g hg
    have h' := key g' hg'
    rw [h, h, h] at this
    linarith

theorem eq3Pairs : Eq3Pairs := by
  intro g hg dx
  refine ⟨fun σ τ => by rw [hg σ τ]; ring, by decide, ?_⟩
  simp only [quad, Fin.sum_univ_four, Finset.sum_filter]
  simp [hg 1 0, hg 2 0, hg 3 0, hg 2 1, hg 3 1, hg 3 2]
  ring

theorem eq4 : Eq4 := by
  intro dx
  simp only [quad, mink, eta4, Matrix.diagonal_apply, Fin.sum_univ_four]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-! ## § 5 -/

theorem eq5 : Eq5 := by
  intro φ x hφ dx
  have hc : ∀ σ, DifferentiableAt ℝ (fun y => φ y σ) x := fun σ => (differentiableAt_pi.1 hφ) σ
  ext σ
  have hpi : fderiv ℝ φ x = ContinuousLinearMap.pi fun σ => fderiv ℝ (fun y => φ y σ) x :=
    fderiv_pi hc
  rw [hpi, ContinuousLinearMap.pi_apply]
  -- the linear map on dx = Σ_ν dx_ν • e_ν
  have hdx : dx = ∑ ν, dx ν • (Pi.single ν (1 : ℝ) : Fin 4 → ℝ) := by
    ext μ; simp [Pi.single_apply]
  conv_lhs => rw [hdx]
  rw [map_sum]
  simp only [map_smul, Matrix.mulVec, dotProduct, jac, Matrix.of_apply, pd, smul_eq_mul]
  exact Finset.sum_congr rfl fun ν _ => by ring

theorem eq5aSum : Eq5aSum := by
  intro J A B
  refine ⟨?_, ?_⟩ <;> ext σ <;> simp only [contra1, Pi.add_apply, Pi.sub_apply] <;>
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]

/-- (5a) and (7) as matrix–vector products. -/
theorem contra1_eq (J : Matrix (Fin 4) (Fin 4) ℝ) (A : Fin 4 → ℝ) : contra1 J A = J.mulVec A := by
  ext σ; simp [contra1, Matrix.mulVec, dotProduct]

theorem cov1_eq (J : Matrix (Fin 4) (Fin 4) ℝ) (A : Fin 4 → ℝ) : cov1 J A = Matrix.vecMul A J⁻¹ := by
  ext σ; simp [cov1, Matrix.vecMul, dotProduct, mul_comm]

theorem eq5aInv : Eq5aInv := by
  intro J hJ B ν
  have hu : IsUnit J.det := isUnit_iff_ne_zero.2 hJ
  have : J⁻¹.mulVec (J.mulVec B) = B := by
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J hu, Matrix.one_mulVec]
  have h := congrFun this ν
  rw [contra1_eq]
  simpa [Matrix.mulVec, dotProduct] using h.symm

theorem eq7To6 : Eq7To6 := by
  intro J hJ A B
  have hu : IsUnit J.det := isUnit_iff_ne_zero.2 hJ
  -- Σ_σ (A J⁻¹)_σ (J B)_σ = A ⬝ (J⁻¹ (J B)) = A ⬝ B
  have : ∑ σ, cov1 J A σ * contra1 J B σ = dotProduct (Matrix.vecMul A J⁻¹) (J.mulVec B) := by
    simp [cov1_eq, contra1_eq, dotProduct]
  rw [this, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul J hu, Matrix.vecMul_one]
  rfl

theorem eq6To7 : Eq6To7 := by
  intro J hJ A A' h
  have hu : IsUnit J.det := isUnit_iff_ne_zero.2 hJ
  -- the hypothesis says (A' J) ⬝ B = A ⬝ B for every B, so A' J = A, so A' = A J⁻¹
  have hAJ : Matrix.vecMul A' J = A := by
    ext ν
    have := h (Pi.single ν 1)
    rw [contra1_eq] at this
    have e1 : ∑ σ, A' σ * J.mulVec (Pi.single ν 1) σ = Matrix.vecMul A' J ν := by
      simp [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.single_apply, Finset.sum_ite_eq', mul_comm]
    have e2 : ∑ μ, A μ * (Pi.single ν (1 : ℝ) : Fin 4 → ℝ) μ = A ν := by
      simp [Pi.single_apply, Finset.sum_ite_eq']
    rw [e1, e2] at this
    exact this
  rw [cov1_eq, ← hAJ, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv J hu, Matrix.vecMul_one]

theorem eqZeroCovariant : EqZeroCovariant := by
  intro J c A
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext σ; simp [contra1, Finset.mul_sum, mul_left_comm]
  · ext σ; simp [cov1, Finset.mul_sum, mul_left_comm]
  · ext σ; simp [contra1]
  · ext σ; simp [cov1]

/-! ## Beyond the statements -/

/-- The converse half of the covariance remark, which the print does not state but "allgemein kovariant" needs:
with an invertible Jacobian, components that vanish in the new system vanish in the original one, for both laws. -/
theorem zero_of_contra1_zero (J : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0) (A : Fin 4 → ℝ)
    (h : contra1 J A = 0) : A = 0 := by
  have hu : IsUnit J.det := isUnit_iff_ne_zero.2 hJ
  rw [contra1_eq] at h
  have := congrArg (fun v => J⁻¹.mulVec v) h
  simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J hu] using this

theorem zero_of_cov1_zero (J : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0) (A : Fin 4 → ℝ)
    (h : cov1 J A = 0) : A = 0 := by
  have hu : IsUnit J.det := isUnit_iff_ne_zero.2 hJ
  rw [cov1_eq] at h
  have := congrArg (fun v => Matrix.vecMul v J) h
  simpa [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul J hu] using this

/-- Without `J.det ≠ 0` the law (7) is the zero map (Lean's inverse of a singular matrix is 0): the hypothesis
of `Eq6To7`, `Eq7To6` and `Eq5aInv` is not decorative. -/
theorem cov1_singular (J : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det = 0) (A : Fin 4 → ℝ) : cov1 J A = 0 := by
  ext σ
  simp [cov1, Matrix.nonsing_inv_apply_not_isUnit J (by simp [hJ])]

/-- The coefficients of (3) are not unique: `g3 a` plus any antisymmetric matrix gives the same sums. -/
theorem quad_add_antisymm (g k : Matrix (Fin 4) (Fin 4) ℝ) (hk : ∀ σ τ, k σ τ = -k τ σ) (dx : Fin 4 → ℝ) :
    quad (g + k) dx = quad g dx := by
  have h0 : k 0 0 = 0 := by linarith [hk 0 0]
  have h1 : k 1 1 = 0 := by linarith [hk 1 1]
  have h2 : k 2 2 = 0 := by linarith [hk 2 2]
  have h3 : k 3 3 = 0 := by linarith [hk 3 3]
  simp only [quad, Matrix.add_apply, Fin.sum_univ_four]
  simp [hk 1 0, hk 2 0, hk 3 0, hk 2 1, hk 3 1, hk 3 2, h0, h1, h2, h3]
  ring

/-! ## Further lemmas -/

/-- `g3 a` is the matrix product aᵀ η a. -/
theorem g3_eq (a : Matrix (Fin 4) (Fin 4) ℝ) : g3 a = aᵀ * eta4 * a := by
  ext σ τ
  rw [Matrix.mul_apply]
  simp only [g3, Matrix.of_apply, eta4, Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.diagonal_apply_eq]
  exact Finset.sum_congr rfl fun ν _ => by ring

/-- "Unabhängig von der Orientierung des lokalen Koordinatensystems" (p. 777), its algebraic part: a change of the local
coordinates dX ↦ L dX with Lᵀ η L = η (a Lorentz transformation of the local system) leaves the coefficients (3)
unchanged. -/
theorem g3_lorentz_invariant (L a : Matrix (Fin 4) (Fin 4) ℝ) (hL : Lᵀ * eta4 * L = eta4) :
    g3 (L * a) = g3 a := by
  rw [g3_eq, g3_eq, Matrix.transpose_mul]
  calc aᵀ * Lᵀ * eta4 * (L * a) = aᵀ * (Lᵀ * eta4 * L) * a := by simp only [Matrix.mul_assoc]
    _ = aᵀ * eta4 * a := by rw [hL]

/-- det (g3 a) = −(det a)²: the coefficients (3) are nondegenerate exactly when the α of (2) is (`Eq3` admits a singular
α, which no pair of coordinate systems gives). -/
theorem g3_det (a : Matrix (Fin 4) (Fin 4) ℝ) : (g3 a).det = -(a.det) ^ 2 := by
  have h : eta4.det = -1 := by
    simp [eta4, Matrix.det_diagonal, Fin.prod_univ_four]
  rw [g3_eq, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, h]
  ring

/-- The symmetrized coefficients of `Eq3Sym` are symmetric (the Prop uses them without saying so). -/
theorem symmetrized_symm (g : Matrix (Fin 4) (Fin 4) ℝ) (σ τ : Fin 4) :
    (Matrix.of fun σ τ => (g σ τ + g τ σ) / 2) σ τ = (Matrix.of fun σ τ => (g σ τ + g τ σ) / 2) τ σ := by
  simp only [Matrix.of_apply]; ring

/-- The law (7) carries sums to sums: "linear und homogen" (p. 780) includes additivity, which `EqZeroCovariant` states
for neither law and `Eq5aSum` only for (5a). -/
theorem cov1_add (J : Matrix (Fin 4) (Fin 4) ℝ) (A B : Fin 4 → ℝ) :
    cov1 J (A + B) = cov1 J A + cov1 J B := by
  ext σ
  simp only [cov1, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- The third unnumbered display of p. 781, Σ_σ B^{σ'} Σ_ν (∂x_ν/∂x'_σ) A_ν = Σ_σ B^{σ'} A'_σ, for the A' of the
invariance hypothesis (the row has no Prop of its own; it is the step between the hypothesis and the conclusion of
`Eq6To7`). -/
theorem eq781_third_display (J : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0) (A A' : Fin 4 → ℝ)
    (h : ∀ B : Fin 4 → ℝ, ∑ σ, A' σ * contra1 J B σ = ∑ ν, A ν * B ν) (B : Fin 4 → ℝ) :
    ∑ σ, contra1 J B σ * ∑ ν, J⁻¹ ν σ * A ν = ∑ σ, contra1 J B σ * A' σ := by
  rw [eq6To7 J hJ A A' h]
  rfl

/-- Without `J.det ≠ 0` the converse `zero_of_contra1_zero` fails: the singular J = diag(1, 1, 1, 0) sends e₄ ≠ 0
to 0. -/
theorem contra1_singular_kernel :
    ∃ A : Fin 4 → ℝ, A ≠ 0 ∧ contra1 (Matrix.diagonal ![1, 1, 1, 0]) A = 0 := by
  refine ⟨Pi.single 3 1, ?_, ?_⟩
  · intro h
    have := congrFun h 3
    simp at this
  · ext σ
    simp [contra1, Matrix.diagonal_apply, Pi.single_apply]
    fin_cases σ <;> simp

end Einstein1916.Grundlage
