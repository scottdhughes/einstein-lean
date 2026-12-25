import Mathlib
import EinsteinFormal.Kosmologie1917.Statements59f

/-!
# Proof for leg 59f

The neighbourhood of `p` is the open half of the sphere on which the scalar product with `p` is positive.
-/

namespace Einstein1917.Kosmologie

open Set

theorem eqEllipticLocal : EqEllipticLocal := by
  intro R hR
  have hval : Continuous (fun x : S3 R => x.1) := continuous_subtypeVal
  have hanti : Continuous (antipodal R) := hval.neg.subtype_mk _
  have hinv : ∀ p : S3 R, antipodal R (antipodal R p) = p := fun p => Subtype.ext (neg_neg p.1)
  have hproj : Continuous (projRP3 R) := continuous_quotient_mk'
  have heq : ∀ x y : S3 R, projRP3 R x = projRP3 R y ↔ (x = y ∨ x = antipodal R y) :=
    fun x y => Quotient.eq (r := antipodalSetoid R)
  have hopen : IsOpenMap (projRP3 R) := by
    intro s hs
    have hpre : projRP3 R ⁻¹' (projRP3 R '' s) = s ∪ antipodal R ⁻¹' s := by
      ext x
      constructor
      · rintro ⟨y, hy, hyx⟩
        rcases (heq y x).1 hyx with h | h
        · exact Or.inl (h ▸ hy)
        · exact Or.inr (show antipodal R x ∈ s from h ▸ hy)
      · rintro (h | h)
        · exact ⟨x, h, rfl⟩
        · exact ⟨antipodal R x, h, (heq _ _).2 (Or.inr rfl)⟩
    have : IsOpen (projRP3 R ⁻¹' (projRP3 R '' s)) := hpre ▸ hs.union (hs.preimage hanti)
    exact this
  have key : ∀ p : S3 R, ∃ V : Set (S3 R), IsOpen V ∧ p ∈ V ∧ Disjoint V (antipodal R '' V) ∧
      Topology.IsOpenEmbedding (V.domRestrict (projRP3 R)) := by
    intro p
    let d : S3 R → ℝ := fun x => p.1 0 * x.1 0 + p.1 1 * x.1 1 + p.1 2 * x.1 2 + p.1 3 * x.1 3
    have hc : ∀ i : Fin 4, Continuous (fun x : S3 R => x.1 i) := fun i => (continuous_apply i).comp hval
    have hd : Continuous d :=
      (((continuous_const.mul (hc 0)).add (continuous_const.mul (hc 1))).add (continuous_const.mul (hc 2))).add
        (continuous_const.mul (hc 3))
    have hneg : ∀ x, d (antipodal R x) = -d x := by
      intro x
      simp only [d, antipodal, Pi.neg_apply]
      ring
    have hV : IsOpen {x : S3 R | 0 < d x} := isOpen_lt continuous_const hd
    refine ⟨{x | 0 < d x}, hV, ?_, ?_, ?_⟩
    · have hp := p.2
      simp only [sumSq] at hp
      have : 0 < R ^ 2 := by positivity
      simp only [Set.mem_ofPred_eq, d]
      nlinarith
    · rw [Set.disjoint_left]
      rintro x hx ⟨y, hy, rfl⟩
      simp only [Set.mem_ofPred_eq] at hx hy
      rw [hneg] at hx
      linarith
    · refine Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap (hproj.comp continuous_subtypeVal) ?_
        (hopen.comp hV.isOpenMap_subtypeVal)
      rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
      rcases (heq x y).1 hxy with h | h
      · exact Subtype.ext h
      · exfalso
        simp only [Set.mem_ofPred_eq] at hx hy
        rw [h, hneg] at hx
        linarith
  refine ⟨key, isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun p => ?_⟩
  obtain ⟨V, hV, hp, -, he⟩ := key p
  exact ⟨V, hV.mem_nhds hp, he⟩

end Einstein1917.Kosmologie
