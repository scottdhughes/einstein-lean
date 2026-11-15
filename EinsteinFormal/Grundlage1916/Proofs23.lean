import EinsteinFormal.Grundlage1916.Statements23
import EinsteinFormal.Grundlage1916.Proofs21
import EinsteinFormal.Grundlage1916.Proofs22

/-!
# Proofs for *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 7, leg 23

The fifteen Props of `Statements23.lean`.

* Outer products: a sum over the tuples `Fin (p + q) → Fin 4` splits by `Fin.appendEquiv` into a double sum over the
  two parts (`sum_append`), the product over the positions by `Fin.prod_univ_add` (`prod_append`), and the product of
  two sums is a double sum (`Finset.sum_mul_sum`); no hypothesis on J.
* Contraction: a sum over `Fin (p + 1) → Fin 4` splits by `Fin.insertNthEquiv` at the contracted position
  (`sum_ins`), the product by `Fin.prod_univ_succAbove` (`prod_ins`), so the transformed array at the inserted index
  is a sum of J⁻¹ β α · J α γ times transformed slices (`mixedN_ins`); Σ_α J⁻¹ β α J α γ = δ_βγ for det J ≠ 0
  (`inv_mul_sum`).
* The rank-2 laws as matrices: (9) is J A Jᵀ (`contra2_eq`, leg 22), (11) is J⁻¹ᵀ A J⁻¹ (`cov2_apply_eq`), (13) is
  J⁻¹ᵀ A Jᵀ (`mixed2_eq'`), A_{μν} B^{μν} is trace (Aᵀ B) (`inner2_trace`), and Σ X_{στ} b^σ c^τ is b ⬝ᵥ X c
  (`bil_eq`). The theorem of p. 785: (9) is onto for det J ≠ 0 (`contra2_contra2_inv`) and the pairing is
  nondegenerate (`inner2_nondeg`, tested on the matrix units).
* Every rank: `kron J n` (the matrix ∏_k J (i k) (j k) on the index tuples) with `kron_mul`, `kron_one`; the mixed law
  is (kron J⁻¹ p)ᵀ T (kron J q)ᵀ (`mixedN_eq`), the pairing a trace (`pairM_eq`); hence successive substitutions
  compose (`mixedN_mul`, `mixedN_one`, no hypothesis on J), the pairing is invariant for det J ≠ 0
  (`pairM_invariant`) and nondegenerate (`pairM_nondegenerate`).
* The vector forms of p. 786: test vectors J⁻¹ e_σ (`contra1_inv`) and the evaluation of a double sum on unit
  vectors (`eval_single`, `quad_pair`); the fourth form by the print's own route, through the second form and (7) ⟹ (6)
  of leg 21 (`eq7To6`).
* Controls: without det J ≠ 0 the contraction law and the theorem fail at J = 0 (`contract_needs_det`,
  `theorem_needs_det`); with the symmetry of A alone the symmetric form fails (`symmetric_form_needs_both`).
* Fifteen further lemmas (and four helpers): (9) and the mixed law are onto for det J ≠ 0 (`contra2_surjective`,
  `mixedN_surjective`; the bracket's quantification over every primed B′ rests on them); every mixed array is a sum of
  products of unit four-vectors (`sum_of_unit_products`), and one product does not suffice (`not_single_product`); the
  singular case of the contraction law made exact: with a covariant index left (p ≥ 1) both sides vanish
  (`mixedN_singular_cov`, `contract_singular_pos`), with none left it fails at P = diag(1, 0, 0, 0) at every input rank
  q + 2 (`contract_singular_fails`); the vector and mixed conjuncts of `Eq785InnerMixedTensor` hold for every J
  (`innerMixed_vector_every_J`, `innerMixed_mixed_every_J`); with the symmetry of A alone the quadratic test fixes (A′ +
  A′ᵀ)/2 (`symmetric_A_only`); the repeated-vector test fails at rank 3 without full symmetry (`repeated_vector_rank3`);
  the second form at every covariant rank, an independent vector in each slot (`covN_pair`, `secondForm_rankN`);
  `Eq786General` at rank (0, 0) for every J (`general_rank0`); `mouter` orders the indices within each variance block
  (`mouter_blocks`).
-/

namespace Einstein1916.Grundlage

open Matrix Finset

/-! ## Index tuples: splitting at a block boundary, inserting one index -/

theorem sum_append {p q : ℕ} (f : (Fin (p + q) → Fin 4) → ℝ) :
    ∑ j, f j = ∑ j₁ : Fin p → Fin 4, ∑ j₂ : Fin q → Fin 4, f (Fin.append j₁ j₂) := by
  rw [← (Fin.appendEquiv p q).sum_comp, Fintype.sum_prod_type]
  rfl

theorem prod_append {p q : ℕ} (g : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin (p + q) → Fin 4) (j₁ : Fin p → Fin 4)
    (j₂ : Fin q → Fin 4) :
    ∏ k, g (i k) (Fin.append j₁ j₂ k) =
      (∏ k, g (i (Fin.castAdd q k)) (j₁ k)) * ∏ k, g (i (Fin.natAdd p k)) (j₂ k) := by
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem prod_append' {p q : ℕ} (g : Matrix (Fin 4) (Fin 4) ℝ) (i : Fin (p + q) → Fin 4) (j₁ : Fin p → Fin 4)
    (j₂ : Fin q → Fin 4) :
    ∏ k, g (Fin.append j₁ j₂ k) (i k) =
      (∏ k, g (j₁ k) (i (Fin.castAdd q k))) * ∏ k, g (j₂ k) (i (Fin.natAdd p k)) := by
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right]

theorem sum_ins {p : ℕ} (a : Fin (p + 1)) (f : (Fin (p + 1) → Fin 4) → ℝ) :
    ∑ j, f j = ∑ x : Fin 4, ∑ j₀ : Fin p → Fin 4, f (ins a x j₀) := by
  rw [← (Fin.insertNthEquiv (fun _ => Fin 4) a).sum_comp, Fintype.sum_prod_type]
  rfl

theorem prod_ins {p : ℕ} (g : Matrix (Fin 4) (Fin 4) ℝ) (a : Fin (p + 1)) (α β : Fin 4) (i j : Fin p → Fin 4) :
    ∏ k, g (ins a α i k) (ins a β j k) = g α β * ∏ k, g (i k) (j k) := by
  rw [Fin.prod_univ_succAbove _ a]
  simp [ins, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]

/-! ## Outer products (p. 784) -/

theorem contraN_outer {p q : ℕ} (J : Matrix (Fin 4) (Fin 4) ℝ) (A : Tensor p) (B : Tensor q) :
    contraN J (outer A B) = outer (contraN J A) (contraN J B) := by
  funext i
  simp only [contraN, outer, sum_append, prod_append, Fin.append_left, Fin.append_right, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => by ring

theorem covN_outer {p q : ℕ} (J : Matrix (Fin 4) (Fin 4) ℝ) (A : Tensor p) (B : Tensor q) :
    covN J (outer A B) = outer (covN J A) (covN J B) := by
  funext i
  simp only [covN, outer, sum_append, prod_append', Fin.append_left, Fin.append_right, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => by ring

theorem mixedN_mouter {p q p' q' : ℕ} (J : Matrix (Fin 4) (Fin 4) ℝ) (A : MTensor p q) (B : MTensor p' q') :
    mixedN J (mouter A B) = mouter (mixedN J A) (mixedN J B) := by
  funext i i'
  simp only [mixedN, mouter, sum_append, prod_append, prod_append', Fin.append_left, Fin.append_right,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun j₁' _ =>
    Finset.sum_congr rfl fun j₂' _ => by ring

theorem eq784OuterT : Eq784OuterT := by
  refine ⟨fun A B μ ν σ => ?_, fun A B α β γ δ => ?_, fun A B α β γ δ => ?_,
    fun J => ⟨fun A B => covN_outer J A B, fun A B => contraN_outer J A B, fun A B => mixedN_mouter J A B⟩⟩
  · simp only [outer]
    congr 1 <;> congr 1 <;> funext k <;> fin_cases k <;> rfl
  · simp only [outer]
    congr 1 <;> congr 1 <;> funext k <;> fin_cases k <;> rfl
  · simp only [mouter]
    congr 1 <;> congr 1 <;> funext k <;> first | exact k.elim0 | (fin_cases k <;> rfl)

theorem eqOuterGeneral : EqOuterGeneral :=
  ⟨fun p q => by simp [pow_add], fun _ _ J A B => ⟨contraN_outer J A B, covN_outer J A B⟩,
    fun _ _ _ _ J A B => mixedN_mouter J A B, fun _ _ _ _ => rfl⟩

/-! ## Contraction (pp. 784–785) -/

theorem eq785ContractDisplays : Eq785ContractDisplays := by
  refine ⟨fun A β δ => Finset.sum_congr rfl fun α _ => ?_, fun A => Finset.sum_congr rfl fun β _ =>
    Finset.sum_congr rfl fun α _ => ?_⟩
  · congr 1 <;> (ext k; fin_cases k <;> rfl)
  · congr 1 <;> (ext k; fin_cases k <;> rfl)

/-- The transformed array at an inserted index pair, as a sum over the inserted old indices. -/
theorem mixedN_ins {p q : ℕ} (J : Matrix (Fin 4) (Fin 4) ℝ) (A : MTensor (p + 1) (q + 1)) (a : Fin (p + 1))
    (b : Fin (q + 1)) (α α' : Fin 4) (i : Fin p → Fin 4) (i' : Fin q → Fin 4) :
    mixedN J A (ins a α i) (ins b α' i') =
      ∑ β, ∑ γ, J⁻¹ β α * J α' γ * mixedN J (fun j j' => A (ins a β j) (ins b γ j')) i i' := by
  simp only [mixedN]
  rw [sum_ins a]
  simp only [sum_ins b, prod_ins, Finset.mul_sum]
  refine Finset.sum_congr rfl fun β _ => ?_
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring

theorem mixedN_sum {p q : ℕ} (J : Matrix (Fin 4) (Fin 4) ℝ) (f : Fin 4 → MTensor p q) (i : Fin p → Fin 4)
    (i' : Fin q → Fin 4) : mixedN J (fun j j' => ∑ β, f β j j') i i' = ∑ β, mixedN J (f β) i i' := by
  simp only [mixedN, Finset.mul_sum]
  conv_lhs => arg 2; ext j; rw [Finset.sum_comm]
  exact Finset.sum_comm

theorem inv_mul_sum (J : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0) (β γ : Fin 4) :
    ∑ α, J⁻¹ β α * J α γ = if β = γ then 1 else 0 := by
  have h := congrFun (congrFun (Matrix.nonsing_inv_mul J (isUnit_iff_ne_zero.mpr hJ)) β) γ
  rwa [Matrix.mul_apply, Matrix.one_apply] at h

theorem eq785ContractTensor : Eq785ContractTensor := by
  intro p q J hJ a b A
  funext i i'
  show ∑ α, mixedN J A (ins a α i) (ins b α i') = mixedN J (fun j j' => ∑ β, A (ins a β j) (ins b β j')) i i'
  rw [mixedN_sum]
  simp only [mixedN_ins]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul, inv_mul_sum J hJ, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ite_true]

/-! ## Inner and mixed multiplication (p. 785) -/

theorem eq785InnerMixedExamples : Eq785InnerMixedExamples := by
  refine ⟨fun A B μ ν σ => rfl, fun A B μ => Finset.sum_congr rfl fun ν _ => rfl, fun A B => ?_,
    fun A B μ τ => Finset.sum_congr rfl fun ν _ => rfl⟩
  show ∑ β, ∑ α, A α β * B α β = ∑ μ, ∑ ν, A μ ν * B μ ν
  exact Finset.sum_comm

/-! ## The rank-2 laws as matrices -/

theorem contra1_apply_eq (J : Matrix (Fin 4) (Fin 4) ℝ) (A : Fin 4 → ℝ) (σ : Fin 4) :
    contra1 J A σ = (J *ᵥ A) σ := rfl

theorem contra1_mulVec (J : Matrix (Fin 4) (Fin 4) ℝ) (A : Fin 4 → ℝ) : contra1 J A = J *ᵥ A := rfl

theorem cov1_mulVec (J : Matrix (Fin 4) (Fin 4) ℝ) (A : Fin 4 → ℝ) : cov1 J A = J⁻¹ᵀ *ᵥ A := rfl

theorem cov2_apply_eq (J A : Matrix (Fin 4) (Fin 4) ℝ) (σ τ : Fin 4) : cov2 J A σ τ = (J⁻¹ᵀ * A * J⁻¹) σ τ := by
  simp only [cov2, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring

theorem cov2_eq' (J A : Matrix (Fin 4) (Fin 4) ℝ) : cov2 J A = J⁻¹ᵀ * A * J⁻¹ :=
  funext fun σ => funext fun τ => cov2_apply_eq J A σ τ

theorem contra2_eq' (J A : Matrix (Fin 4) (Fin 4) ℝ) : contra2 J A = J * A * Jᵀ :=
  funext fun σ => funext fun τ => contra2_eq J A σ τ

theorem mixed2_eq' (J A : Matrix (Fin 4) (Fin 4) ℝ) : mixed2 J A = J⁻¹ᵀ * A * Jᵀ := by
  funext σ τ
  simp only [mixed2, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring

theorem inner2_trace (X Y : Matrix (Fin 4) (Fin 4) ℝ) : inner2 X Y = Matrix.trace (Xᵀ * Y) := by
  simp only [inner2, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply]
  exact Finset.sum_comm

theorem contra1_inv (J : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0) (v : Fin 4 → ℝ) :
    contra1 J (J⁻¹ *ᵥ v) = v := by
  rw [contra1_mulVec, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hJ), Matrix.one_mulVec]

theorem inner2_cov2_contra2 (J : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0) (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    inner2 (cov2 J A) (contra2 J B) = inner2 A B := by
  have hu : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
  have hT : Jᵀ * J⁻¹ᵀ = 1 := by rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul J hu, Matrix.transpose_one]
  rw [cov2_eq', contra2_eq', inner2_trace, inner2_trace]
  simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
    Matrix.nonsing_inv_mul_cancel_left _ _ hu]
  conv_lhs => rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc, hT, Matrix.mul_one]

theorem contra2_contra2_inv (J : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0) (C : Matrix (Fin 4) (Fin 4) ℝ) :
    contra2 J (contra2 J⁻¹ C) = C := by
  have hu : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
  have hT : J⁻¹ᵀ * Jᵀ = 1 := by rw [← Matrix.transpose_mul, Matrix.mul_nonsing_inv J hu, Matrix.transpose_one]
  rw [contra2_eq', contra2_eq']
  simp only [Matrix.mul_assoc, Matrix.mul_nonsing_inv_cancel_left _ _ hu, hT, Matrix.mul_one]
  rfl

theorem contra2_inv_contra2 (J : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0) (B : Matrix (Fin 4) (Fin 4) ℝ) :
    contra2 J⁻¹ (contra2 J B) = B := by
  have hu : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
  have hT : Jᵀ * J⁻¹ᵀ = 1 := by rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul J hu, Matrix.transpose_one]
  rw [contra2_eq', contra2_eq']
  simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hu, hT, Matrix.mul_one]
  rfl

theorem inner2_sub (X Y C : Matrix (Fin 4) (Fin 4) ℝ) : inner2 (X - Y) C = inner2 X C - inner2 Y C := by
  simp only [inner2, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem eval_single (X : Matrix (Fin 4) (Fin 4) ℝ) (a b : Fin 4) :
    ∑ σ, ∑ τ, X σ τ * (Pi.single a 1 : Fin 4 → ℝ) σ * (Pi.single b 1 : Fin 4 → ℝ) τ = X a b := by
  simp [Pi.single_apply]

theorem inner2_nondeg (X : Matrix (Fin 4) (Fin 4) ℝ) (h : ∀ C : Matrix (Fin 4) (Fin 4) ℝ, inner2 X C = 0) :
    X = 0 := by
  ext a b
  have h1 := h (Matrix.of fun σ τ => (Pi.single a 1 : Fin 4 → ℝ) σ * (Pi.single b 1 : Fin 4 → ℝ) τ)
  simp only [inner2, Matrix.of_apply, ← mul_assoc] at h1
  rw [eval_single X a b] at h1
  simpa using h1

theorem eq785InnerMixedTensor : Eq785InnerMixedTensor := by
  intro J hJ
  have hu : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
  refine ⟨fun A B => ?_, fun A B => inner2_cov2_contra2 J hJ A B, fun A B => ?_⟩
  · funext σ
    show ((J⁻¹ᵀ) *ᵥ (A *ᵥ B)) σ = ∑ τ, cov2 J A σ τ * contra1 J B τ
    simp only [cov2_apply_eq, contra1_apply_eq]
    show ((J⁻¹ᵀ) *ᵥ (A *ᵥ B)) σ = ((J⁻¹ᵀ * A * J⁻¹) *ᵥ (J *ᵥ B)) σ
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc (J⁻¹ᵀ * A), Matrix.nonsing_inv_mul J hu,
      Matrix.mul_one]
  · funext σ τ'
    have e : mixed2 J (fun μ τ => ∑ ν, A μ ν * B ν τ) = mixed2 J (A * B) := rfl
    rw [e, mixed2_eq']
    simp only [cov2_apply_eq, contra2_eq]
    rw [← Matrix.mul_apply]
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hu]

/-! ## The theorem of pp. 785–786 and its proof -/

/-- Under the theorem's hypothesis, the difference of A′ and (11) of A pairs to zero with every 16-array. -/
theorem theorem_key (J : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0) (A A' : Matrix (Fin 4) (Fin 4) ℝ)
    (h : ∀ B, inner2 A' (contra2 J B) = inner2 A B) (C : Matrix (Fin 4) (Fin 4) ℝ) :
    inner2 (A' - J⁻¹ᵀ * A * J⁻¹) C = 0 := by
  have h1 := h (contra2 J⁻¹ C)
  rw [contra2_contra2_inv J hJ, ← inner2_cov2_contra2 J hJ A (contra2 J⁻¹ C), contra2_contra2_inv J hJ,
    cov2_eq'] at h1
  rw [inner2_sub, h1, sub_self]

theorem eq785Theorem : Eq785Theorem := by
  intro J hJ A A' h σ τ
  have h0 := inner2_nondeg _ (theorem_key J hJ A A' h)
  have h1 : (A' - J⁻¹ᵀ * A * J⁻¹) σ τ = 0 := by rw [h0]; rfl
  rw [Matrix.sub_apply, sub_eq_zero] at h1
  rw [h1, cov2_apply_eq]

theorem eq786InvOf9 : Eq786InvOf9 := by
  intro J hJ B μ ν
  exact (congrFun (congrFun (contra2_inv_contra2 J hJ B) μ) ν).symm

theorem eq786Bracket : Eq786Bracket := by
  intro J hJ A A' h B'
  have h1 := theorem_key J hJ A A' h B'
  rw [inner2_sub] at h1
  have e : ∀ σ τ, (∑ μ, ∑ ν, J⁻¹ μ σ * J⁻¹ ν τ * A μ ν) = (J⁻¹ᵀ * A * J⁻¹) σ τ :=
    fun σ τ => cov2_apply_eq J A σ τ
  simp only [e, sub_mul, Finset.sum_sub_distrib]
  exact h1

theorem eq786BracketVanishes : Eq786BracketVanishes :=
  ⟨fun C h => inner2_nondeg C h, fun _ _ _ _ => rfl⟩

/-! ## Every rank and character (p. 786) -/

/-- The n-fold product of a 4 × 4 matrix with itself, as a matrix on the index tuples. -/
def kron (J : Matrix (Fin 4) (Fin 4) ℝ) (n : ℕ) : Matrix (Fin n → Fin 4) (Fin n → Fin 4) ℝ :=
  Matrix.of fun i j => ∏ k, J (i k) (j k)

theorem kron_mul (J K : Matrix (Fin 4) (Fin 4) ℝ) (n : ℕ) : kron J n * kron K n = kron (J * K) n := by
  ext i l
  simp only [kron, Matrix.mul_apply, Matrix.of_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun k x => J (i k) x * K x (l k))).symm

theorem kron_one (n : ℕ) : kron 1 n = 1 := by
  ext i j
  simp only [kron, Matrix.of_apply, Matrix.one_apply, Finset.prod_boole, Finset.mem_univ, true_implies, funext_iff]

theorem mixedN_eq {p q : ℕ} (J : Matrix (Fin 4) (Fin 4) ℝ) (T : MTensor p q) :
    Matrix.of (mixedN J T) = (kron J⁻¹ p)ᵀ * Matrix.of T * (kron J q)ᵀ := by
  ext i i'
  simp only [Matrix.of_apply, mixedN, Matrix.mul_apply, Matrix.transpose_apply, kron, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun j' _ => by ring

theorem pairM_eq {p q : ℕ} (A : MTensor p q) (B : MTensor q p) :
    pairM A B = Matrix.trace (Matrix.of A * Matrix.of B) := by
  simp only [pairM, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]

/-- The identity substitution leaves every array unchanged. -/
theorem mixedN_one {p q : ℕ} (A : MTensor p q) : mixedN 1 A = A := by
  apply Matrix.of.injective
  simp only [mixedN_eq, inv_one, kron_one, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- Successive substitutions compose (for every J and K: `Matrix.mul_inv_rev` holds without hypotheses). -/
theorem mixedN_mul {p q : ℕ} (J K : Matrix (Fin 4) (Fin 4) ℝ) (A : MTensor p q) :
    mixedN J (mixedN K A) = mixedN (J * K) A := by
  apply Matrix.of.injective
  simp only [mixedN_eq, Matrix.mul_inv_rev, ← kron_mul, Matrix.transpose_mul, Matrix.mul_assoc]

theorem pairM_invariant {p q : ℕ} (J : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0) (A : MTensor p q)
    (B : MTensor q p) : pairM (mixedN J A) (mixedN J B) = pairM A B := by
  have hu : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
  have hK : ∀ n, (kron J n)ᵀ * (kron J⁻¹ n)ᵀ = 1 := fun n => by
    rw [← Matrix.transpose_mul, kron_mul, Matrix.nonsing_inv_mul J hu, kron_one, Matrix.transpose_one]
  rw [pairM_eq, pairM_eq, mixedN_eq, mixedN_eq]
  have e : (kron J⁻¹ p)ᵀ * Matrix.of A * (kron J q)ᵀ * ((kron J⁻¹ q)ᵀ * Matrix.of B * (kron J p)ᵀ) =
      (kron J⁻¹ p)ᵀ * (Matrix.of A * Matrix.of B * (kron J p)ᵀ) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (kron J q)ᵀ, hK q, Matrix.one_mul]
  rw [e]
  conv_lhs => rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc, hK p, Matrix.mul_one]

theorem pairM_sub {p q : ℕ} (X Y : MTensor p q) (C : MTensor q p) :
    pairM (X - Y) C = pairM X C - pairM Y C := by
  simp only [pairM, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]

theorem pairM_nondegenerate {p q : ℕ} (X : MTensor p q) (h : ∀ C : MTensor q p, pairM X C = 0) : X = 0 := by
  funext i i'
  have h1 := h fun a b => if a = i' then (if b = i then 1 else 0) else 0
  simp only [pairM, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true] at h1
  simpa using h1

theorem eq786General : Eq786General := by
  intro p q J hJ
  have hu : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
  refine ⟨fun A B => pairM_invariant J hJ A B, fun A A' h => ?_⟩
  have key : ∀ C : MTensor q p, pairM (A' - mixedN J A) C = 0 := by
    intro C
    have h1 := h (mixedN J⁻¹ C)
    rw [← pairM_invariant J hJ A (mixedN J⁻¹ C), mixedN_mul, Matrix.mul_nonsing_inv J hu, mixedN_one] at h1
    rw [pairM_sub, h1, sub_self]
  exact sub_eq_zero.mp (pairM_nondegenerate _ key)

/-! ## The vector forms of p. 786 -/

theorem bil_eq (X : Matrix (Fin 4) (Fin 4) ℝ) (b c : Fin 4 → ℝ) :
    ∑ σ, ∑ τ, X σ τ * b σ * c τ = b ⬝ᵥ (X *ᵥ c) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
  exact Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by ring

/-- A_{μν} b^μ c^ν with b, c given by their new components: the double sum of (11) of A. -/
theorem bil_cov2 (J A : Matrix (Fin 4) (Fin 4) ℝ) (b c : Fin 4 → ℝ) :
    ∑ μ, ∑ ν, A μ ν * (J⁻¹ *ᵥ b) μ * (J⁻¹ *ᵥ c) ν = ∑ σ, ∑ τ, (J⁻¹ᵀ * A * J⁻¹) σ τ * b σ * c τ := by
  rw [bil_eq, bil_eq]
  conv_rhs => rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec b,
    Matrix.vecMul_transpose]

theorem quad_pair (X : Matrix (Fin 4) (Fin 4) ℝ) (a b : Fin 4) :
    ∑ σ, ∑ τ, X σ τ * (Pi.single a 1 + Pi.single b 1 : Fin 4 → ℝ) σ * (Pi.single a 1 + Pi.single b 1 : Fin 4 → ℝ) τ =
      X a a + X a b + X b a + X b b := by
  simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib, eval_single]
  ring

theorem eq786SecondForm : Eq786SecondForm := by
  intro J hJ A A' h σ τ
  have h1 := h (J⁻¹ *ᵥ Pi.single σ 1) (J⁻¹ *ᵥ Pi.single τ 1)
  rw [contra1_inv J hJ, contra1_inv J hJ, bil_cov2, eval_single A' σ τ, eval_single (J⁻¹ᵀ * A * J⁻¹) σ τ] at h1
  rw [h1, cov2_apply_eq]

theorem eq786SymmetrizedStep : Eq786SymmetrizedStep := by
  intro J hJ A A' h σ τ
  have hq : ∀ v : Fin 4 → ℝ,
      ∑ σ', ∑ τ', A' σ' τ' * v σ' * v τ' = ∑ σ', ∑ τ', (J⁻¹ᵀ * A * J⁻¹) σ' τ' * v σ' * v τ' := by
    intro v
    have h1 := h (J⁻¹ *ᵥ v)
    rw [contra1_inv J hJ] at h1
    rw [h1, bil_cov2]
  have e1 := hq (Pi.single σ 1 + Pi.single τ 1)
  have e2 := hq (Pi.single σ 1)
  have e3 := hq (Pi.single τ 1)
  rw [quad_pair A' σ τ, quad_pair (J⁻¹ᵀ * A * J⁻¹) σ τ] at e1
  rw [eval_single A' σ σ, eval_single (J⁻¹ᵀ * A * J⁻¹) σ σ] at e2
  rw [eval_single A' τ τ, eval_single (J⁻¹ᵀ * A * J⁻¹) τ τ] at e3
  rw [cov2_apply_eq, cov2_apply_eq]
  linarith

theorem eq786SymmetricForm : Eq786SymmetricForm := by
  intro J hJ A A' hA hA' h σ τ
  have h1 := eq786SymmetrizedStep J hJ A A' h σ τ
  have h2 := (eq14Invariant.1 J A hA σ τ).2
  rw [hA' τ σ] at h1
  linarith

/-- The fourth form by the print's route: with C arbitrary, A_{μν} C^μ B^ν is a scalar by (7) ⟹ (6) (leg 21),
so the second form applies. -/
theorem eq786FourthForm : Eq786FourthForm := by
  intro J hJ A A' h
  refine eq786SecondForm J hJ A A' fun B C => ?_
  have h1 := eq7To6 J hJ (fun μ => ∑ ν, A μ ν * C ν) B
  rw [← h C] at h1
  simp only [Finset.sum_mul] at h1
  calc ∑ σ, ∑ τ, A' σ τ * contra1 J B σ * contra1 J C τ
      = ∑ σ, ∑ τ, A' σ τ * contra1 J C τ * contra1 J B σ :=
        Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => by ring
    _ = ∑ μ, ∑ ν, A μ ν * C ν * B μ := h1
    _ = ∑ μ, ∑ ν, A μ ν * B μ * C ν :=
        Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring

/-! ## Controls -/

/-- Without det J ≠ 0 the contraction law fails: J = 0, rank (1, 1) contracted to a scalar, 0 against 4. -/
theorem contract_needs_det : ∃ A : MTensor 1 1,
    contract 0 0 (mixedN (0 : Matrix (Fin 4) (Fin 4) ℝ) A) Fin.elim0 Fin.elim0 ≠
      mixedN (0 : Matrix (Fin 4) (Fin 4) ℝ) (contract 0 0 A) Fin.elim0 Fin.elim0 := by
  refine ⟨fun _ _ => 1, ?_⟩
  norm_num [contract, mixedN, Matrix.inv_zero]

/-- Without det J ≠ 0 the theorem fails: J = 0, A = 0, A′ = 1 meet the hypothesis. -/
theorem theorem_needs_det : ∃ A A' : Matrix (Fin 4) (Fin 4) ℝ,
    (∀ B, inner2 A' (contra2 0 B) = inner2 A B) ∧ ¬ ∀ σ τ, A' σ τ = cov2 0 A σ τ := by
  refine ⟨0, 1, fun B => by simp [inner2, contra2], fun h => ?_⟩
  have h1 := h 0 0
  simp [cov2] at h1

theorem quad_antisym (X : Matrix (Fin 4) (Fin 4) ℝ) (hX : ∀ μ ν, X μ ν = -X ν μ) (b : Fin 4 → ℝ) :
    ∑ σ, ∑ τ, X σ τ * b σ * b τ = 0 := by
  have h : ∑ σ, ∑ τ, X σ τ * b σ * b τ = -∑ σ, ∑ τ, X σ τ * b σ * b τ := by
    conv_rhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun τ _ => ?_
    rw [hX]
    ring
  linarith

/-- With the symmetry of A alone the symmetric form fails: J = 1, A = 0, A′ antisymmetric and nonzero. -/
theorem symmetric_form_needs_both : ∃ A A' : Matrix (Fin 4) (Fin 4) ℝ, (∀ μ ν, A μ ν = A ν μ) ∧
    (∀ B : Fin 4 → ℝ, ∑ σ, ∑ τ, A' σ τ * contra1 1 B σ * contra1 1 B τ = ∑ μ, ∑ ν, A μ ν * B μ * B ν) ∧
    ¬ ∀ σ τ, A' σ τ = cov2 1 A σ τ := by
  refine ⟨0, Matrix.of fun μ ν => ((μ : ℕ) : ℝ) - ((ν : ℕ) : ℝ), fun _ _ => rfl, fun B => ?_, fun h => ?_⟩
  · rw [quad_antisym _ (fun μ ν => by simp only [Matrix.of_apply]; ring) (contra1 1 B)]
    simp
  · have h1 := h 1 0
    simp [cov2] at h1

/-! ## Further lemmas -/

/-- The inverse of a singular J is the zero matrix (Lean's `Matrix.inv`). -/
theorem inv_singular (J : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det = 0) : J⁻¹ = 0 :=
  Matrix.nonsing_inv_apply_not_isUnit J (by rw [hJ]; exact not_isUnit_zero)

/-- (9) is onto for det J ≠ 0 (`Eq786Bracket` quantifies over every primed B′, which rests on it). -/
theorem contra2_surjective (J : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0) (C : Matrix (Fin 4) (Fin 4) ℝ) :
    ∃ B : Matrix (Fin 4) (Fin 4) ℝ, contra2 J B = C :=
  ⟨contra2 J⁻¹ C, contra2_contra2_inv J hJ C⟩

/-- The mixed law is onto at every rank for det J ≠ 0. -/
theorem mixedN_surjective {p q : ℕ} (J : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0) (C : MTensor p q) :
    ∃ B : MTensor p q, mixedN J B = C :=
  ⟨mixedN J⁻¹ C, by rw [mixedN_mul, Matrix.mul_nonsing_inv J (isUnit_iff_ne_zero.mpr hJ), mixedN_one]⟩

theorem prod_units {n : ℕ} (u i : Fin n → Fin 4) :
    ∏ k, (Pi.single (u k) 1 : Fin 4 → ℝ) (i k) = if i = u then 1 else 0 := by
  simp only [Pi.single_apply, Finset.prod_boole, Finset.mem_univ, true_implies, funext_iff]

/-- Every mixed array is a sum of 4^(p+q) products of unit four-vectors, one factor per index (the print's second route
to the contraction law, through products of four-vectors, needs sums of them). -/
theorem sum_of_unit_products {p q : ℕ} (A : MTensor p q) (i : Fin p → Fin 4) (i' : Fin q → Fin 4) :
    A i i' = ∑ u : Fin p → Fin 4, ∑ v : Fin q → Fin 4,
      A u v * ((∏ r, (Pi.single (u r) 1 : Fin 4 → ℝ) (i r)) * ∏ s, (Pi.single (v s) 1 : Fin 4 → ℝ) (i' s)) := by
  simp [prod_units]

/-- One product does not suffice: the rank-(1, 1) unit array δ is no product a_μ b^ν. -/
theorem not_single_product : ∃ A : MTensor 1 1,
    ¬ ∃ a b : Fin 4 → ℝ, ∀ i i', A i i' = a (i 0) * b (i' 0) := by
  refine ⟨fun i i' => if i 0 = i' 0 then 1 else 0, fun ⟨a, b, h⟩ => ?_⟩
  have h00 : (1 : ℝ) = a 0 * b 0 := by simpa using h ![0] ![0]
  have h11 : (1 : ℝ) = a 1 * b 1 := by simpa using h ![1] ![1]
  have h01 : (0 : ℝ) = a 0 * b 1 := by simpa using h ![0] ![1]
  have e : (a 0 * b 0) * (a 1 * b 1) = (a 0 * b 1) * (a 1 * b 0) := by ring
  rw [← h00, ← h11, ← h01] at e
  norm_num at e

/-- For singular J the mixed law with at least one covariant index is the zero map. -/
theorem mixedN_singular_cov {p q : ℕ} (J : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det = 0) (T : MTensor (p + 1) q) :
    mixedN J T = 0 := by
  funext i i'
  simp [mixedN, inv_singular J hJ]

/-- For singular J and an output with a covariant index (p ≥ 1) the contraction law holds: both sides vanish. -/
theorem contract_singular_pos {p q : ℕ} (J : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det = 0) (a : Fin (p + 1 + 1))
    (b : Fin (q + 1)) (A : MTensor (p + 1 + 1) (q + 1)) :
    contract a b (mixedN J A) = mixedN J (contract a b A) := by
  rw [mixedN_singular_cov J hJ A, mixedN_singular_cov J hJ (contract a b A)]
  funext i i'
  simp [contract]

theorem prod_ins1 {q : ℕ} (g : Fin 4 → ℝ) (α : Fin 4) (j : Fin q → Fin 4) :
    ∏ s, g (ins 0 α j s) = g α * ∏ s, g (j s) := by
  rw [Fin.prod_univ_succAbove _ 0]
  simp [ins, Fin.insertNth_apply_same]

/-- At the singular P = diag(1, 0, 0, 0) the contraction law fails with no covariant index left (p = 0), at every q,
input rank q + 2. -/
theorem contract_singular_fails (q : ℕ) : ∃ A : MTensor 1 (q + 1),
    contract 0 0 (mixedN (Matrix.diagonal ![1, 0, 0, 0]) A) Fin.elim0 0 ≠
      mixedN (Matrix.diagonal ![1, 0, 0, 0]) (contract 0 0 A) Fin.elim0 0 := by
  have hP : (Matrix.diagonal ![(1 : ℝ), 0, 0, 0]).det = 0 := by
    simp [Matrix.det_diagonal, Fin.prod_univ_four]
  let g : Fin 4 → ℝ := fun x => if x = 0 then 1 else 0
  refine ⟨fun u v => g (u 0) * ∏ s, g (v s), ?_⟩
  have hC : ∀ (j : Fin 0 → Fin 4) (j' : Fin q → Fin 4),
      contract 0 0 (fun u v => g (u 0) * ∏ s, g (v s) : MTensor 1 (q + 1)) j j' = ∏ s, g (j' s) := by
    intro j j'
    simp only [contract, prod_ins1]
    have h0 : ∀ α : Fin 4, ins (0 : Fin 1) α j 0 = α := fun α => by simp [ins]
    simp only [h0]
    rw [Finset.sum_eq_single (0 : Fin 4)]
    · simp [g]
    · intro α _ hα
      simp [g, hα]
    · simp
  have hR : mixedN (Matrix.diagonal ![(1 : ℝ), 0, 0, 0])
      (contract 0 0 (fun u v => g (u 0) * ∏ s, g (v s) : MTensor 1 (q + 1))) Fin.elim0 0 = 1 := by
    simp only [mixedN, hC, Fin.prod_univ_zero, one_mul, Fintype.sum_unique]
    rw [Finset.sum_eq_single (0 : Fin q → Fin 4)]
    · simp [g]
    · intro j' _ hj'
      obtain ⟨k, hk⟩ : ∃ k, j' k ≠ 0 := by
        by_contra hcon
        exact hj' (funext fun k => not_not.mp fun hk => hcon ⟨k, hk⟩)
      rw [Finset.prod_eq_zero (Finset.mem_univ k) (by simp [Ne.symm hk]), zero_mul]
    · simp
  rw [mixedN_singular_cov _ hP, hR]
  simp [contract]

/-- The vector conjunct of `Eq785InnerMixedTensor` holds for every J: at singular J both sides vanish. -/
theorem innerMixed_vector_every_J (J A : Matrix (Fin 4) (Fin 4) ℝ) (B : Fin 4 → ℝ) :
    cov1 J (fun μ => ∑ ν, A μ ν * B ν) = fun σ => ∑ τ, cov2 J A σ τ * contra1 J B τ := by
  by_cases hJ : J.det = 0
  · funext σ
    simp [cov1, cov2, inv_singular J hJ]
  · exact (eq785InnerMixedTensor J hJ).1 A B

/-- The mixed conjunct of `Eq785InnerMixedTensor` holds for every J. -/
theorem innerMixed_mixed_every_J (J A B : Matrix (Fin 4) (Fin 4) ℝ) :
    mixed2 J (fun μ τ => ∑ ν, A μ ν * B ν τ) = fun σ τ' => ∑ ν, cov2 J A σ ν * contra2 J B ν τ' := by
  by_cases hJ : J.det = 0
  · funext σ τ'
    simp [mixed2, cov2, inv_singular J hJ]
  · exact (eq785InnerMixedTensor J hJ).2.2 A B

/-- With the symmetry of A alone the quadratic test fixes the symmetric part of A′. -/
theorem symmetric_A_only (J : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0) (A A' : Matrix (Fin 4) (Fin 4) ℝ)
    (hA : ∀ μ ν, A μ ν = A ν μ)
    (h : ∀ B, ∑ σ, ∑ τ, A' σ τ * contra1 J B σ * contra1 J B τ = ∑ μ, ∑ ν, A μ ν * B μ * B ν) (σ τ : Fin 4) :
    (A' σ τ + A' τ σ) / 2 = cov2 J A σ τ := by
  have h1 := eq786SymmetrizedStep J hJ A A' h σ τ
  have h2 := (eq14Invariant.1 J A hA σ τ).2
  rw [h1]
  linarith

/-- The repeated-vector test sees only the fully symmetric part at rank 3: a nonzero T with Σ T_{ijk} B^i B^j B^k = 0
for every B. -/
theorem repeated_vector_rank3 : ∃ T : Tensor 3, T ≠ 0 ∧ ∀ B : Fin 4 → ℝ, ∑ i, T i * ∏ k, B (i k) = 0 := by
  have hab : (![0, 0, 1] : Fin 3 → Fin 4) ≠ ![0, 1, 0] := by decide
  refine ⟨fun i => if i = ![0, 0, 1] then 1 else if i = ![0, 1, 0] then -1 else 0, fun h => ?_, fun B => ?_⟩
  · have := congrFun h ![0, 0, 1]
    simp at this
  · rw [Fintype.sum_eq_add ![0, 0, 1] ![0, 1, 0] hab]
    · simp [Fin.prod_univ_three, hab.symm]
      ring
    · intro c ⟨h1, h2⟩
      simp [h1, h2]

theorem eval_units {n : ℕ} (X : Tensor n) (u : Fin n → Fin 4) :
    ∑ i, X i * ∏ k, (Pi.single (u k) 1 : Fin 4 → ℝ) (i k) = X u := by
  simp [prod_units]

/-- The covariant law against products of transformed four-vectors, at every rank (det J ≠ 0). -/
theorem covN_pair {n : ℕ} (J : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0) (T : Tensor n)
    (b : Fin n → Fin 4 → ℝ) :
    ∑ i, covN J T i * ∏ k, contra1 J (b k) (i k) = ∑ j, T j * ∏ k, b k (j k) := by
  have hu : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
  have hv : ∀ (m : Fin 4) (v : Fin 4 → ℝ), ∑ x, J⁻¹ m x * contra1 J v x = v m := by
    intro m v
    have h := congrFun (show J⁻¹ *ᵥ (J *ᵥ v) = v by
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J hu, Matrix.one_mulVec]) m
    simp only [Matrix.mulVec, dotProduct] at h
    simp only [contra1]
    exact h
  simp only [covN, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have e1 : ∀ i : Fin n → Fin 4, (∏ k, J⁻¹ (j k) (i k)) * T j * ∏ k, contra1 J (b k) (i k) =
      T j * ∏ k, (J⁻¹ (j k) (i k) * contra1 J (b k) (i k)) := fun i => by rw [Finset.prod_mul_distrib]; ring
  have e2 : ∑ i : Fin n → Fin 4, ∏ k, (J⁻¹ (j k) (i k) * contra1 J (b k) (i k)) =
      ∏ k, ∑ x, J⁻¹ (j k) x * contra1 J (b k) x :=
    (Fintype.prod_sum fun k x => J⁻¹ (j k) x * contra1 J (b k) x).symm
  simp only [e1, ← Finset.mul_sum]
  rw [e2]
  simp only [hv]

/-- The second form of p. 786 at every covariant rank, with an independent vector in each slot (not printed: the
print announces higher-rank versions of the third and fourth forms; this one needs no symmetry, cf.
`repeated_vector_rank3`): Σ T′_i Π_k b′_k^{i_k} = Σ T_i Π_k b_k^{i_k} for all n-tuples of four-vectors gives
T′ = (11) of T. -/
theorem secondForm_rankN {n : ℕ} (J : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0) (T T' : Tensor n)
    (h : ∀ b : Fin n → Fin 4 → ℝ, ∑ i, T' i * ∏ k, contra1 J (b k) (i k) = ∑ i, T i * ∏ k, b k (i k)) :
    T' = covN J T := by
  funext u
  have h1 := h fun k => J⁻¹ *ᵥ Pi.single (u k) 1
  have h2 := covN_pair J hJ T fun k => J⁻¹ *ᵥ Pi.single (u k) 1
  simp only [contra1_inv J hJ] at h1 h2
  rw [eval_units] at h1 h2
  rw [h1, h2]

/-- At rank (0, 0) both conjuncts of `Eq786General` hold for every J: the law is the identity. -/
theorem general_rank0 (J : Matrix (Fin 4) (Fin 4) ℝ) :
    (∀ A B : MTensor 0 0, pairM (mixedN J A) (mixedN J B) = pairM A B) ∧
      ∀ A A' : MTensor 0 0, (∀ B, pairM A' (mixedN J B) = pairM A B) → A' = mixedN J A := by
  have h0 : ∀ A : MTensor 0 0, mixedN J A = A := fun A => by
    funext i i'
    simp only [mixedN, Fin.prod_univ_zero, one_mul, Fintype.sum_unique]
    exact congrArg₂ A (Subsingleton.elim _ _) (Subsingleton.elim _ _)
  refine ⟨fun A B => by rw [h0, h0], fun A A' h => ?_⟩
  have key : ∀ C : MTensor 0 0, pairM (A' - A) C = 0 := fun C => by
    rw [pairM_sub, ← h0 C, h C, h0 C, sub_self]
  rw [h0]
  exact sub_eq_zero.mp (pairM_nondegenerate _ key)

/-- `mouter` orders the indices within each variance block: at (1, 1) × (1, 1) the covariant pair is (A's, B's) and so
is the contravariant pair. -/
theorem mouter_blocks (A B : MTensor 1 1) (a b c d : Fin 4) :
    mouter A B ![a, b] ![c, d] = A ![a] ![c] * B ![b] ![d] := by
  simp only [mouter]
  congr 1 <;> congr 1 <;> funext k <;> fin_cases k <;> rfl

end Einstein1916.Grundlage
