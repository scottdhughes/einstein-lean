import EinsteinFormal.Grundlage1916.Statements22

/-!
# Proofs for *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 6, leg 22

The fifteen Props of `Statements22.lean`.

* The rank-2 laws from the products ((8) + (5a) ⟹ (9), (10) + (7) ⟹ (11), (12) + (7), (5a) ⟹ (13)): expand the
  product of two sums (`Finset.sum_mul_sum`) and match term by term.
* The general laws at ranks 0, 1, 2: a sum over the tuples `Fin 0 → Fin 4` has one term (`Fintype.sum_unique`), over
  `Fin 1 → Fin 4` is reindexed by `Equiv.funUnique`, over `Fin 2 → Fin 4` by `piFinTwoEquiv` and
  `Fintype.sum_prod_type`.
* Symmetry under the laws: the index tuple composed with a transposition reindexes the sum over the tuples by
  `Equiv.arrowCongr (Equiv.swap a b) (Equiv.refl _)` and the product over the positions by `Equiv.prod_comp`.
* Antisymmetric arrays: `antisym_perm` (T (i ∘ π) = sign π · T i, by `Equiv.Perm.swap_induction_on`),
  `antisym_zero_of_not_injective` (a repeated index gives T i = −T i), `antisym_ext_of_strictMono` (an injective tuple
  is a strictly increasing one composed with `Tuple.sort`), the antisymmetrization `alt` (Σ_π sign π · f (i ∘ π)) with
  `alt_antisym` and `alt_apply_strictMono` (on a strictly increasing g the only permutation with g ∘ π strictly
  increasing is the identity, `StrictMono.eq_id`); at rank 4 the free component by the determinant of the selection
  matrix (`Matrix.det_permute`); at rank ≥ 5 no tuple is injective (`Fin.le_of_injective`).
* Fourteen further lemmas: the singular case made exact (`covN_singular`: the covariant law of positive rank is the zero
  map for det J = 0; at rank 0 it is the identity), the pure laws as the mixed law at every rank (`mixedN_cov`,
  `mixedN_contra`), the product law at every rank (`contraN_prod`, `covN_prod`), homogeneity of (9) and (11)
  (`contra2_smul`, `cov2_smul`), the reduction of p. 782 carried out for (9) (`eq8Sum4_transfer`), (9) as J A Jᵀ
  (`contra2_eq`), the converse of the symmetry statement for det J ≠ 0 (`eq14_converse`) and its failure at J = 0
  (`eq14_converse_needs_det`), the three equalities of the chain of p. 783 one by one (`eq783_chain`), `Sym` and
  `Antisym` at ranks 0 and 1 (`sym_antisym_rank_le_one`), and the printed form of the last sentence of p. 784 as a
  statement about all ranks ≥ 5, false (`printed_form_false`).
-/

namespace Einstein1916.Grundlage

open Matrix Finset

/-! ## The rank-2 laws from the products -/

theorem eq8To9 : Eq8To9 := by
  intro J A B σ τ
  simp only [contra1, contra2, prod2, Matrix.of_apply, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring

theorem eq10To11 : Eq10To11 := by
  intro J A B σ τ
  simp only [cov1, cov2, prod2, Matrix.of_apply, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring

theorem eq12To13 : Eq12To13 := by
  intro J A B σ τ
  simp only [cov1, contra1, mixed2, prod2, Matrix.of_apply, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => by ring

/-! ## Counts, the product form, the four pairs -/

theorem eq9Count : Eq9Count := by
  refine ⟨fun n => ?_, ?_, ?_⟩ <;> simp

theorem eq8NotAll : Eq8NotAll := by
  refine ⟨1, fun a b h => ?_⟩
  have h00 : (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 0 = a 0 * b 0 := by rw [h]; rfl
  have h11 : (1 : Matrix (Fin 4) (Fin 4) ℝ) 1 1 = a 1 * b 1 := by rw [h]; rfl
  have h01 : (1 : Matrix (Fin 4) (Fin 4) ℝ) 0 1 = a 0 * b 1 := by rw [h]; rfl
  have h10 : (1 : Matrix (Fin 4) (Fin 4) ℝ) 1 0 = a 1 * b 0 := by rw [h]; rfl
  simp only [Matrix.one_apply_eq, Matrix.one_apply_ne (show (0 : Fin 4) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 4) ≠ 0 by decide)] at h00 h11 h01 h10
  have : (a 0 * b 0) * (a 1 * b 1) = (a 0 * b 1) * (a 1 * b 0) := by ring
  rw [← h00, ← h11, ← h01, ← h10] at this
  norm_num at this

theorem eq8Sum4 : Eq8Sum4 := by
  intro A
  refine ⟨fun k μ => if μ = k then 1 else 0, fun k ν => A k ν, fun μ ν => ?_⟩
  simp

/-! ## The general laws at ranks 0, 1, 2 -/

theorem eqRank0 : EqRank0 := by
  intro J T
  constructor
  · funext i
    simp only [contraN, Fin.prod_univ_zero, one_mul]
    rw [Fintype.sum_unique]
    congr 1
    exact Subsingleton.elim _ _
  · funext i
    simp only [covN, Fin.prod_univ_zero, one_mul]
    rw [Fintype.sum_unique]
    congr 1
    exact Subsingleton.elim _ _

theorem eq9Rank1 : Eq9Rank1 := by
  intro J
  refine ⟨fun A σ => ⟨?_, ?_⟩, fun A σ τ => ⟨?_, ?_⟩⟩
  · simp only [contraN, contra1, Fin.prod_univ_one]
    rw [← (Equiv.funUnique (Fin 1) (Fin 4)).symm.sum_comp]
    simp
  · simp only [covN, cov1, Fin.prod_univ_one]
    rw [← (Equiv.funUnique (Fin 1) (Fin 4)).symm.sum_comp]
    simp
  · simp only [contraN, contra2, Fin.prod_univ_two]
    rw [← (piFinTwoEquiv fun _ => Fin 4).symm.sum_comp, Fintype.sum_prod_type]
    simp [piFinTwoEquiv, mul_assoc]
  · simp only [covN, cov2, Fin.prod_univ_two]
    rw [← (piFinTwoEquiv fun _ => Fin 4).symm.sum_comp, Fintype.sum_prod_type]
    simp [piFinTwoEquiv, mul_assoc]

/-! ## The mixed law's special cases -/

theorem eqMixedSpecial : EqMixedSpecial := by
  intro J A σ τ
  refine ⟨?_, ?_, ?_⟩
  · simp only [mixedN, cov2, Fin.prod_univ_two, Fin.prod_univ_zero, mul_one, Fintype.sum_unique]
    rw [← (piFinTwoEquiv fun _ => Fin 4).symm.sum_comp, Fintype.sum_prod_type]
    simp [piFinTwoEquiv, mul_assoc]
  · simp only [mixedN, contra2, Fin.prod_univ_two, Fin.prod_univ_zero, one_mul]
    rw [Fintype.sum_unique, ← (piFinTwoEquiv fun _ => Fin 4).symm.sum_comp, Fintype.sum_prod_type]
    simp [piFinTwoEquiv, mul_assoc]
  · simp only [mixedN, mixed2, Fin.prod_univ_one]
    rw [← (Equiv.funUnique (Fin 1) (Fin 4)).symm.sum_comp]
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [← (Equiv.funUnique (Fin 1) (Fin 4)).symm.sum_comp]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [Equiv.funUnique_symm_apply, Matrix.cons_val_zero, uniqueElim_const]
    ring

/-! ## Symmetry and antisymmetry at rank 2 -/

theorem comp_swap01 (i : Fin 2 → Fin 4) : i ∘ Equiv.swap (0 : Fin 2) 1 = ![i 1, i 0] := by
  funext k; fin_cases k <;> simp

theorem eq_vec2 (i : Fin 2 → Fin 4) : i = ![i 0, i 1] := by
  funext k; fin_cases k <;> rfl

theorem fin2_cases : ∀ a b : Fin 2,
    (a = 0 ∧ b = 0) ∨ (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 1) := by decide

theorem eq14Eq15Def : Eq14Eq15Def := by
  intro T
  constructor
  · constructor
    · intro h μ ν
      have := h 0 1 ![μ, ν]
      rw [comp_swap01] at this
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
      exact this.symm
    · intro h a b i
      rcases fin2_cases a b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp
      · rw [comp_swap01]; conv_rhs => rw [eq_vec2 i]
        exact (h (i 0) (i 1)).symm
      · rw [Equiv.swap_comm, comp_swap01]; conv_rhs => rw [eq_vec2 i]
        exact (h (i 0) (i 1)).symm
      · simp
  · constructor
    · intro h μ ν
      have := h 0 1 (by decide) ![μ, ν]
      rw [comp_swap01] at this
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at this
      linarith
    · intro h a b hab i
      rcases fin2_cases a b with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact absurd rfl hab
      · rw [comp_swap01]; conv_rhs => rw [eq_vec2 i]
        have := h (i 0) (i 1); linarith
      · rw [Equiv.swap_comm, comp_swap01]; conv_rhs => rw [eq_vec2 i]
        have := h (i 0) (i 1); linarith
      · exact absurd rfl hab

/-! ## Symmetry is independent of the reference system -/

theorem contraN_comp_swap {n : ℕ} (J : Matrix (Fin 4) (Fin 4) ℝ) (T : Tensor n) (a b : Fin n) (i : Fin n → Fin 4) :
    contraN J T (i ∘ Equiv.swap a b) = contraN J (fun j => T (j ∘ Equiv.swap a b)) i := by
  simp only [contraN]
  rw [← (Equiv.arrowCongr (Equiv.swap a b) (Equiv.refl (Fin 4))).sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : (Equiv.arrowCongr (Equiv.swap a b) (Equiv.refl (Fin 4))) j = j ∘ Equiv.swap a b := by
    funext k; simp [Equiv.arrowCongr_apply, Equiv.symm_swap]
  rw [he]
  congr 1
  exact Equiv.prod_comp (Equiv.swap a b) fun k => J (i k) (j k)

theorem covN_comp_swap {n : ℕ} (J : Matrix (Fin 4) (Fin 4) ℝ) (T : Tensor n) (a b : Fin n) (i : Fin n → Fin 4) :
    covN J T (i ∘ Equiv.swap a b) = covN J (fun j => T (j ∘ Equiv.swap a b)) i := by
  simp only [covN]
  rw [← (Equiv.arrowCongr (Equiv.swap a b) (Equiv.refl (Fin 4))).sum_comp]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : (Equiv.arrowCongr (Equiv.swap a b) (Equiv.refl (Fin 4))) j = j ∘ Equiv.swap a b := by
    funext k; simp [Equiv.arrowCongr_apply, Equiv.symm_swap]
  rw [he]
  congr 1
  exact Equiv.prod_comp (Equiv.swap a b) fun k => J⁻¹ (j k) (i k)

theorem eq14Invariant : Eq14Invariant := by
  refine ⟨fun J A hA σ τ => ⟨?_, ?_⟩, fun n J T hT => ⟨fun a b i => ?_, fun a b i => ?_⟩⟩
  · simp only [contra2]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by rw [hA ν μ]; ring
  · simp only [cov2]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by rw [hA ν μ]; ring
  · rw [contraN_comp_swap]
    congr 1
    funext j
    exact hT a b j
  · rw [covN_comp_swap]
    congr 1
    funext j
    exact hT a b j

/-! ## The six components of an antisymmetric 16-array -/

theorem eq15Count2 : Eq15Count2 := by
  refine ⟨fun A hA μ => ?_, by decide, fun A A' hA hA' h => ?_, fun f => ?_⟩
  · have := hA μ μ; linarith
  · ext μ ν
    rcases lt_trichotomy μ ν with hlt | heq | hgt
    · exact h μ ν hlt
    · subst heq; have h1 := hA μ μ; have h2 := hA' μ μ; linarith
    · rw [hA μ ν, hA' μ ν, h ν μ hgt]
  · refine ⟨Matrix.of fun μ ν => if μ < ν then f μ ν else if ν < μ then -f ν μ else 0, fun μ ν => ?_,
      fun μ ν h => ?_⟩
    · simp only [Matrix.of_apply]
      rcases lt_trichotomy μ ν with hlt | heq | hgt
      · simp [hlt, lt_asymm hlt]
      · subst heq; simp
      · simp [hgt, lt_asymm hgt]
    · simp [h]

/-! ## Antisymmetric arrays: permutations, repeated indices, the sorted tuple -/

/-- T (i ∘ π) = sign π · T i for an antisymmetric T and every permutation π of the positions. -/
theorem antisym_perm {n : ℕ} {T : Tensor n} (hT : Antisym T) (π : Equiv.Perm (Fin n)) (i : Fin n → Fin 4) :
    T (i ∘ π) = ((Equiv.Perm.sign π : ℤ) : ℝ) * T i := by
  induction π using Equiv.Perm.swap_induction_on generalizing i with
  | one => simp
  | swap_mul f x y hxy ih =>
    have hc : i ∘ ⇑(Equiv.swap x y * f) = (i ∘ Equiv.swap x y) ∘ ⇑f := rfl
    rw [hc, ih, hT x y hxy i, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hxy]
    push_cast
    ring

/-- A component with two equal indices vanishes. -/
theorem antisym_zero_of_not_injective {n : ℕ} {T : Tensor n} (hT : Antisym T) (i : Fin n → Fin 4)
    (hi : ¬ Function.Injective i) : T i = 0 := by
  simp only [Function.Injective, not_forall] at hi
  obtain ⟨a, b, hab, hne⟩ := hi
  have hfix : i ∘ Equiv.swap a b = i := by
    funext k
    simp only [Function.comp]
    rcases eq_or_ne k a with rfl | hka
    · simp [hab]
    · rcases eq_or_ne k b with rfl | hkb
      · simp [hab]
      · rw [Equiv.swap_apply_of_ne_of_ne hka hkb]
  have := hT a b hne i
  rw [hfix] at this
  linarith

/-- Two antisymmetric arrays that agree on the strictly increasing tuples agree everywhere. -/
theorem antisym_ext_of_strictMono {n : ℕ} {T T' : Tensor n} (hT : Antisym T) (hT' : Antisym T')
    (h : ∀ g : Fin n → Fin 4, StrictMono g → T g = T' g) : T = T' := by
  funext i
  by_cases hi : Function.Injective i
  · have hmono : StrictMono (i ∘ Tuple.sort i) :=
      (Tuple.monotone_sort i).strictMono_of_injective (hi.comp (Tuple.sort i).injective)
    have e : i = (i ∘ Tuple.sort i) ∘ (Tuple.sort i).symm := by
      funext k; simp
    rw [e, antisym_perm hT, antisym_perm hT', h _ hmono]
  · rw [antisym_zero_of_not_injective hT i hi, antisym_zero_of_not_injective hT' i hi]

/-- Antisymmetrization: Σ_π sign π · f (i ∘ π). -/
noncomputable def alt {n : ℕ} (f : Tensor n) : Tensor n :=
  fun i => ∑ π : Equiv.Perm (Fin n), ((Equiv.Perm.sign π : ℤ) : ℝ) * f (i ∘ π)

theorem alt_antisym {n : ℕ} (f : Tensor n) : Antisym (alt f) := by
  intro a b hab i
  simp only [alt]
  rw [← Equiv.sum_comp (Equiv.mulLeft (Equiv.swap a b)), ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun π _ => ?_
  simp only [Equiv.coe_mulLeft]
  have hc : (i ∘ Equiv.swap a b) ∘ ⇑(Equiv.swap a b * π) = i ∘ ⇑π := by
    funext k; simp
  rw [hc, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hab]
  push_cast
  ring

/-- On a strictly increasing tuple the antisymmetrization of an f supported on such tuples is f itself. -/
theorem alt_apply_strictMono {n : ℕ} (f : Tensor n) (hf : ∀ g, ¬ StrictMono g → f g = 0)
    (g : Fin n → Fin 4) (hg : StrictMono g) : alt f g = f g := by
  simp only [alt]
  rw [Finset.sum_eq_single 1]
  · simp
  · intro π _ hπ
    have : ¬ StrictMono (g ∘ π) := by
      intro hsm
      apply hπ
      have hπm : StrictMono (⇑π) := fun a b hab => (hg.lt_iff_lt).mp (hsm hab)
      exact Equiv.ext fun k => congrFun hπm.eq_id k
    rw [hf _ this, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem eq15Count3 : Eq15Count3 := by
  refine ⟨by decide, fun T T' hT hT' h => antisym_ext_of_strictMono hT hT' fun g hg => h g fun a b hab => hg hab,
    fun f => ?_⟩
  refine ⟨alt fun g => if (∀ a b, a < b → g a < g b) then f g else 0, alt_antisym _, fun g hg => ?_⟩
  rw [alt_apply_strictMono _ (fun g' hg' => ?_) g fun a b hab => hg a b hab]
  · exact ite_eq_left_iff.mpr fun h => absurd hg h
  · exact ite_eq_right_iff.mpr fun h => absurd (fun a b hab => h a b hab) hg'

theorem eq15Count4 : Eq15Count4 := by
  refine ⟨fun T hT i => ?_, fun T T' hT hT' h => ?_, fun c => ?_⟩
  · by_cases hi : Function.Injective i
    · have hb : Function.Bijective i := Finite.injective_iff_bijective.mp hi
      have e : i = id ∘ ⇑(Equiv.ofBijective i hb) := by funext k; simp
      rw [e, antisym_perm hT]
      rcases Int.units_eq_one_or (Equiv.Perm.sign (Equiv.ofBijective i hb)) with h | h <;> simp [h]
    · exact Or.inl (antisym_zero_of_not_injective hT i hi)
  · funext i
    by_cases hi : Function.Injective i
    · have hb : Function.Bijective i := Finite.injective_iff_bijective.mp hi
      have e : i = id ∘ ⇑(Equiv.ofBijective i hb) := by funext k; simp
      rw [e, antisym_perm hT, antisym_perm hT', h]
    · rw [antisym_zero_of_not_injective hT i hi, antisym_zero_of_not_injective hT' i hi]
  · refine ⟨fun i => c * (Matrix.of fun k l => if i k = l then (1 : ℝ) else 0).det, fun a b hab i => ?_, ?_⟩
    · have hs : (Matrix.of fun k l => if (i ∘ Equiv.swap a b) k = l then (1 : ℝ) else 0) =
          (Matrix.of fun k l => if i k = l then (1 : ℝ) else 0).submatrix (Equiv.swap a b) id := by
        ext k l; simp [Matrix.submatrix_apply]
      show c * (Matrix.of fun k l => if (i ∘ Equiv.swap a b) k = l then (1 : ℝ) else 0).det =
        -(c * (Matrix.of fun k l => if i k = l then (1 : ℝ) else 0).det)
      rw [hs, Matrix.det_permute, Equiv.Perm.sign_swap hab]
      push_cast
      ring
    · have h1 : (Matrix.of fun k l : Fin 4 => if k = l then (1 : ℝ) else 0) = 1 := by
        ext k l; simp [Matrix.one_apply]
      show c * (Matrix.of fun k l : Fin 4 => if k = l then (1 : ℝ) else 0).det = c
      rw [h1, Matrix.det_one, mul_one]

theorem eq15HigherRank : Eq15HigherRank := by
  intro n hn T hT
  funext i
  apply antisym_zero_of_not_injective hT
  intro hinj
  have := Fin.le_of_injective i hinj
  omega

/-! ## Further results -/

/-- The last sentence of p. 784 read literally ("Symmetrische Tensoren höheren als vierten Ranges gibt es … nicht")
is false: the constant array of rank 5 is symmetric and not zero. -/
theorem printed_symmetric_rank5_false : ∃ T : Tensor 5, Sym T ∧ T ≠ 0 := by
  refine ⟨fun _ => 1, fun _ _ _ => rfl, fun h => ?_⟩
  have := congrFun h (fun _ => 0)
  simp at this

theorem contraN_neg {n : ℕ} (J : Matrix (Fin 4) (Fin 4) ℝ) (T : Tensor n) : contraN J (-T) = -contraN J T := by
  funext i; simp [contraN, Finset.sum_neg_distrib]

theorem covN_neg {n : ℕ} (J : Matrix (Fin 4) (Fin 4) ℝ) (T : Tensor n) : covN J (-T) = -covN J T := by
  funext i; simp [covN, Finset.sum_neg_distrib]

/-- Antisymmetry, like symmetry, is independent of the reference system (not stated in the print). -/
theorem eq15_invariant {n : ℕ} (J : Matrix (Fin 4) (Fin 4) ℝ) (T : Tensor n) (hT : Antisym T) :
    Antisym (contraN J T) ∧ Antisym (covN J T) := by
  constructor
  · intro a b hab i
    rw [contraN_comp_swap]
    have : (fun j => T (j ∘ Equiv.swap a b)) = -T := funext fun j => hT a b hab j
    rw [this, contraN_neg]; rfl
  · intro a b hab i
    rw [covN_comp_swap]
    have : (fun j => T (j ∘ Equiv.swap a b)) = -T := funext fun j => hT a b hab j
    rw [this, covN_neg]; rfl

/-- The laws (9) and (11) are additive: the formal kernel of "beinahe alle Sätze … für spezielle Tensoren vom Typus
(8)" (p. 782). -/
theorem contra2_add (J A B : Matrix (Fin 4) (Fin 4) ℝ) (σ τ : Fin 4) :
    contra2 J (A + B) σ τ = contra2 J A σ τ + contra2 J B σ τ := by
  simp [contra2, mul_add, Finset.sum_add_distrib]

theorem cov2_add (J A B : Matrix (Fin 4) (Fin 4) ℝ) (σ τ : Fin 4) :
    cov2 J (A + B) σ τ = cov2 J A σ τ + cov2 J B σ τ := by
  simp [cov2, mul_add, Finset.sum_add_distrib]

/-! ## Further lemmas -/

/-- For a singular J the covariant law of positive rank is the zero map (at rank 0 `EqRank0` makes `covN J` the identity
for every J). -/
theorem covN_singular {n : ℕ} (hn : 1 ≤ n) (J : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det = 0) (T : Tensor n) :
    covN J T = 0 := by
  have hinv : J⁻¹ = 0 := Matrix.nonsing_inv_apply_not_isUnit J (by rw [hJ]; exact not_isUnit_zero)
  funext i
  simp only [covN, hinv, Matrix.zero_apply, Pi.zero_apply, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  simp [zero_pow (show n ≠ 0 by omega)]

/-- The pure laws as the mixed law with no index of the other kind, at every rank (`EqMixedSpecial` states ranks 2 and
(1, 1) only). -/
theorem mixedN_cov {n : ℕ} (J : Matrix (Fin 4) (Fin 4) ℝ) (T : Tensor n) (i : Fin n → Fin 4) :
    mixedN J (p := n) (q := 0) (fun j _ => T j) i Fin.elim0 = covN J T i := by
  simp only [mixedN, covN, Fin.prod_univ_zero, mul_one, Fintype.sum_unique]

theorem mixedN_contra {n : ℕ} (J : Matrix (Fin 4) (Fin 4) ℝ) (T : Tensor n) (i : Fin n → Fin 4) :
    mixedN J (p := 0) (q := n) (fun _ j => T j) Fin.elim0 i = contraN J T i := by
  simp only [mixedN, contraN, Fin.prod_univ_zero, one_mul, Fintype.sum_unique]

/-- The product law at every rank: the law of rank n applied to the products Π_k a_k^{j_k} of n four-vectors is the
product of the transformed four-vectors. -/
theorem contraN_prod {n : ℕ} (J : Matrix (Fin 4) (Fin 4) ℝ) (a : Fin n → Fin 4 → ℝ) (i : Fin n → Fin 4) :
    contraN J (fun j => ∏ k, a k (j k)) i = ∏ k, contra1 J (a k) (i k) := by
  simp only [contraN, contra1, Fintype.prod_sum]
  exact Finset.sum_congr rfl fun j _ => (Finset.prod_mul_distrib).symm

theorem covN_prod {n : ℕ} (J : Matrix (Fin 4) (Fin 4) ℝ) (a : Fin n → Fin 4 → ℝ) (i : Fin n → Fin 4) :
    covN J (fun j => ∏ k, a k (j k)) i = ∏ k, cov1 J (a k) (i k) := by
  simp only [covN, cov1, Fintype.prod_sum]
  exact Finset.sum_congr rfl fun j _ => (Finset.prod_mul_distrib).symm

/-- Homogeneity of (9) and (11); with `contra2_add`, `cov2_add` the linearity the reduction remark of p. 782 relies
on. -/
theorem contra2_smul (J A : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ) (σ τ : Fin 4) :
    contra2 J (c • A) σ τ = c * contra2 J A σ τ := by
  simp only [contra2, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring

theorem cov2_smul (J A : Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ) (σ τ : Fin 4) :
    cov2 J (c • A) σ τ = c * cov2 J A σ τ := by
  simp only [cov2, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring

/-- The reduction of p. 782 carried out for the law (9): the four pairs of `Eq8Sum4` transform by (5a) and their
products sum to the transform of A ("daß man sie für spezielle Tensoren vom Typus (8) dartut"). -/
theorem eq8Sum4_transfer (J A : Matrix (Fin 4) (Fin 4) ℝ) : ∃ a b : Fin 4 → Fin 4 → ℝ,
    (∀ μ ν, A μ ν = ∑ k, a k μ * b k ν) ∧
    ∀ σ τ, contra2 J A σ τ = ∑ k, contra1 J (a k) σ * contra1 J (b k) τ := by
  obtain ⟨a, b, h⟩ := eq8Sum4 A
  refine ⟨a, b, h, fun σ τ => ?_⟩
  have e : ∀ (J : Matrix (Fin 4) (Fin 4) ℝ) (A B : Fin 4 → ℝ) (σ τ : Fin 4),
      contra1 J A σ * contra1 J B τ = contra2 J (prod2 A B) σ τ := eq8To9
  simp only [e, contra2, prod2, Matrix.of_apply]
  simp only [h, Finset.mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_comm

/-- The law (9) as the matrix product J A Jᵀ. -/
theorem contra2_eq (J A : Matrix (Fin 4) (Fin 4) ℝ) (σ τ : Fin 4) : contra2 J A σ τ = (J * A * Jᵀ) σ τ := by
  simp only [contra2, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring

/-- The converse of `Eq14Invariant` for an invertible J: a symmetric image under (9) comes from a symmetric array. -/
theorem eq14_converse (J A : Matrix (Fin 4) (Fin 4) ℝ) (hJ : J.det ≠ 0)
    (h : ∀ σ τ, contra2 J A σ τ = contra2 J A τ σ) : ∀ μ ν, A μ ν = A ν μ := by
  have hU : IsUnit J.det := isUnit_iff_ne_zero.mpr hJ
  have hUT : IsUnit Jᵀ.det := by rwa [Matrix.det_transpose]
  have hM : J * A * Jᵀ = (J * A * Jᵀ)ᵀ := by
    ext σ τ
    have := h σ τ
    rw [contra2_eq, contra2_eq] at this
    simpa [Matrix.transpose_apply] using this
  have hT : J * Aᵀ * Jᵀ = J * A * Jᵀ := by
    rw [hM]; simp [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
  have h1 : Aᵀ * Jᵀ = A * Jᵀ := by
    have := congrArg (fun M => J⁻¹ * M) hT
    simp only [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ hU] at this
    exact this
  have h2 : Aᵀ = A := by
    have := congrArg (fun M => M * Jᵀ⁻¹) h1
    simp only [Matrix.mul_nonsing_inv_cancel_right _ _ hUT] at this
    exact this
  intro μ ν
  have := congrFun (congrFun h2 μ) ν
  simp only [Matrix.transpose_apply] at this
  exact this.symm

/-- Without det J ≠ 0 the converse fails: J = 0 sends every array to the (symmetric) zero array. -/
theorem eq14_converse_needs_det : ∃ A : Matrix (Fin 4) (Fin 4) ℝ,
    ¬ (∀ μ ν, A μ ν = A ν μ) ∧ ∀ σ τ, contra2 0 A σ τ = contra2 0 A τ σ := by
  refine ⟨Matrix.of fun μ ν => if μ = 0 ∧ ν = 1 then (1 : ℝ) else 0, fun h => ?_, fun σ τ => ?_⟩
  · have := h 0 1
    simp at this
  · simp [contra2]

/-- The three equalities of the chain of p. 783, one by one: (14) in the summand, the renaming of the summation
indices μ, ν, and the definition of (9) at (τ, σ). -/
theorem eq783_chain (J A : Matrix (Fin 4) (Fin 4) ℝ) (hA : ∀ μ ν, A μ ν = A ν μ) (σ τ : Fin 4) :
    contra2 J A σ τ = ∑ μ, ∑ ν, J σ μ * J τ ν * A ν μ ∧
    (∑ μ, ∑ ν, J σ μ * J τ ν * A ν μ) = ∑ μ, ∑ ν, J τ μ * J σ ν * A μ ν ∧
    (∑ μ, ∑ ν, J τ μ * J σ ν * A μ ν) = contra2 J A τ σ := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [contra2]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by rw [hA μ ν]
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => by ring
  · simp only [contra2]

/-- At ranks 0 and 1 both definitions are empty. -/
theorem sym_antisym_rank_le_one (T₀ : Tensor 0) (T₁ : Tensor 1) :
    Sym T₀ ∧ Sym T₁ ∧ Antisym T₀ ∧ Antisym T₁ := by
  refine ⟨fun a _ _ => a.elim0, fun a b i => ?_, fun a => a.elim0,
    fun a b hab => absurd (Subsingleton.elim a b) hab⟩
  have : a = b := Subsingleton.elim a b
  subst this
  simp

/-- The last sentence of p. 784 as printed, as a statement about all ranks ≥ 5, is false. -/
theorem printed_form_false : ¬ ∀ n : ℕ, 5 ≤ n → ∀ T : Tensor n, Sym T → T = 0 := by
  intro h
  obtain ⟨T, hS, hne⟩ := printed_symmetric_rank5_false
  exact hne (h 5 le_rfl T hS)

end Einstein1916.Grundlage
