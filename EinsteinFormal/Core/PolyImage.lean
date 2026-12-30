import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Topology.MetricSpace.HausdorffDimension
import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Finsupp.Weight

/-!
# A set whose coordinates are polynomials in fewer functions has measure zero

`volume_zero_of_adjoin`; and the numbers of exponents of a given degree that are used with it.
-/

namespace EinsteinCore.Wave
open MeasureTheory Set

/-- If every coordinate on `T ⊆ ℝ^ι` is a polynomial in the functions `dat k : T → ℝ`, `k : κ`, and `κ` has fewer elements than `ι`, then
`T` has Lebesgue measure zero. -/
theorem volume_zero_of_adjoin {ι κ : Type*} [Fintype ι] [Fintype κ] (hc : Fintype.card κ < Fintype.card ι) (T : Set (ι → ℝ))
    (dat : κ → T → ℝ) (h : ∀ i, (fun t : T => t.1 i) ∈ Algebra.adjoin ℝ (range dat)) : volume T = 0 := by
  have h1 : ∀ i, ∃ p : MvPolynomial κ ℝ, MvPolynomial.aeval dat p = fun t : T => t.1 i := fun i => by
    have := h i; rw [Algebra.adjoin_range_eq_range_aeval] at this; exact this
  choose p hp using h1
  let F : (κ → ℝ) → ι → ℝ := fun z i => MvPolynomial.eval z (p i)
  have hF : Differentiable ℝ F := differentiable_pi.2 fun i => by
    show Differentiable ℝ fun z => MvPolynomial.eval z (p i)
    induction p i using MvPolynomial.induction_on with
    | C a => simp
    | add q r hq hr => simpa using hq.fun_add hr
    | mul_X q j hq => simpa using hq.fun_mul (differentiable_apply j)
  have hT : T ⊆ range F := fun t ht => ⟨fun k => dat k ⟨t, ht⟩, funext fun i => by
    have h2 := congrFun (hp i) ⟨t, ht⟩
    rw [← show (Pi.evalAlgHom ℝ (fun _ : T => ℝ) ⟨t, ht⟩) (MvPolynomial.aeval dat (p i)) = t i from h2, ← AlgHom.comp_apply,
      MvPolynomial.comp_aeval]
    show MvPolynomial.eval _ _ = _
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]; simp⟩
  have hd : dimH (range F) < ((Fintype.card ι : NNReal) : ENNReal) := by
    refine hF.dimH_range_le.trans_lt ?_
    rw [Module.finrank_fintype_fun_eq_card]
    exact_mod_cast hc
  have hz := hausdorffMeasure_of_dimH_lt hd
  refine measure_mono_null hT ?_
  rw [← hausdorffMeasure_pi_real]
  exact_mod_cast hz

/-! ## Counting -/

/-- The exponents (k₁, …, k₄) with 4 ≤ k₁ + … + k₄ ≤ 23. -/
def expo : Finset (Fin 4 →₀ ℕ) := (Finset.Icc 4 23).biUnion fun d => Finset.finsuppAntidiag Finset.univ d

theorem degree_eq_sum4 (k : Fin 4 →₀ ℕ) : k.degree = ∑ i, k i := Finsupp.degree_eq_sum k

theorem mem_expo {k : Fin 4 →₀ ℕ} : k ∈ expo ↔ 4 ≤ k.degree ∧ k.degree ≤ 23 := by
  simp [expo, Finset.mem_finsuppAntidiag, degree_eq_sum4]

theorem card_expo : expo.card = 17515 := by
  rw [expo, Finset.card_biUnion]
  · simp only [Finset.card_finsuppAntidiag_nat_eq_choose, Finset.card_univ, Fintype.card_fin]
    decide +kernel
  · intro a _ b _ hab
    refine Finset.disjoint_left.2 fun k h1 h2 => hab ?_
    rw [Finset.mem_finsuppAntidiag] at h1 h2
    exact h1.1.symm.trans h2.1

attribute [irreducible] expo

/-- For `e ≤ d`: the exponents of degree `d` with the last entry `e`, by their first three entries. -/
abbrev Lay (d e : ℕ) := (Finset.finsuppAntidiag (Finset.univ : Finset (Fin 3)) (d - e) : Finset (Fin 3 →₀ ℕ))

/-- The exponent (m₁, m₂, m₃, e). -/
noncomputable def ext4 (m : Fin 3 →₀ ℕ) (e : ℕ) : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm (Fin.snoc (α := fun _ => ℕ) m e)

theorem exists_lay (k : Fin 4 →₀ ℕ) : ∃ m : Lay k.degree (k 3), ext4 m.1 (k 3) = k := by
  refine ⟨⟨Finsupp.equivFunOnFinite.symm fun i => k i.castSucc, ?_⟩, ?_⟩
  · rw [Finset.mem_finsuppAntidiag]
    refine ⟨?_, fun _ _ => Finset.mem_univ _⟩
    rw [degree_eq_sum4, Fin.sum_univ_castSucc (n := 3)]
    exact (Nat.add_sub_cancel (n := ∑ i : Fin 3, k i.castSucc) (m := k 3)).symm
  · ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [ext4]; rfl
    · simp [ext4]

/-- Indices for the coefficients that remain free: four polynomials, degrees 3 to 19, last entry 0 or 1; one polynomial, degrees 19 to 23,
last entry less than 2(d − 18). -/
abbrev Dat := (Fin 4 × Σ (d : Fin 17) (e : Fin 2), Lay (d + 3) e) ⊕ Σ (d : Fin 5) (e : Fin (2 * (d + 1))), Lay (d + 19) e

theorem card_dat : Fintype.card Dat = 17494 := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_sigma, Fintype.card_coe, Finset.card_finsuppAntidiag_nat_eq_choose,
    Finset.card_univ, Fintype.card_fin]
  decide +kernel

end EinsteinCore.Wave
