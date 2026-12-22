import EinsteinFormal.Kosmologie1917.Statements59d
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Proofs: Global topology (`S³` vs. `ℝP³`) and elliptic volume for 1917 S5, leg 59d

Proves `EqEllipticQuotient149` and `EqEllipticVolume152` of `EinsteinFormal.Kosmologie1917.Statements59d`.

Proof outline:
1. `eqEllipticQuotient149`:
   * Antipodal involution properties, compactness of `S3 R` and `RP3 R`, 2-element fibers, and antipodal
     invariance of Einstein's metric `(11)`.
   * Open hemispheres `U_hemi R p` with continuous local sections `secHemi R p : RP3 R → S3 R`.
   * Connected lift uniqueness (`lift_eq_of_connected`) via sign constancy of the Euclidean dot product.
   * For any candidate null-homotopy `H : [0,1] × [0,1] → RP3 R`, Lebesgue's number lemma on `[0,1] × [0,1]`
     yields an `N × N` grid on which `H` lifts continuously; gluing lifts inductively across rows and columns
     produces a global lift `L : [0,1] × [0,1] → S3 R` whose bottom edge forces `L(1,0) = -L(0,0)` while the
     left, top, and right edges force `L(1,0) = L(0,0)`, contradiction.
2. `eqEllipticVolume152`:
   * Exact 3×3 determinant `det (Matrix.of (gam11 R ξ)) = R² / (R² − ρ²)` and square root `volElem11 R ξ`.
   * Exact 3D Lebesgue volume `∫ ξ in openBall3 R, volElem11 R ξ = π² R³` via Tonelli's theorem in cylindrical
     coordinates (`e3` + `polarCoord`), monotone exhaustion on `[0, a)` and `(-R, R)`, and the elementary
     antiderivatives `-√(a² - ρ²)` and `(z √(R² - z²) + R² arcsin(z / R)) / 2`.
-/

set_option autoImplicit false

namespace Einstein1917.Kosmologie

open Matrix Filter Topology MeasureTheory Set

/-! ## 1. Global topology: `S³` vs. `ℝP³` (`EqEllipticQuotient149`) -/

section Topology

private def dot4 (x y : Fin 4 → ℝ) : ℝ :=
  x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3

private lemma dot4_self (x : Fin 4 → ℝ) : dot4 x x = sumSq x := by
  simp only [dot4, sumSq]; ring

private lemma dot4_neg_left (x y : Fin 4 → ℝ) : dot4 (-x) y = -dot4 x y := by
  simp only [dot4, Pi.neg_apply]; ring

private lemma dot4_neg_right (x y : Fin 4 → ℝ) : dot4 x (-y) = -dot4 x y := by
  simp only [dot4, Pi.neg_apply]; ring

private lemma continuous_dot4_left (y : Fin 4 → ℝ) : Continuous (fun x : Fin 4 → ℝ => dot4 x y) := by
  unfold dot4; fun_prop

private lemma continuous_dot4_pair : Continuous (fun p : (Fin 4 → ℝ) × (Fin 4 → ℝ) => dot4 p.1 p.2) := by
  unfold dot4; fun_prop

private lemma antipodal_continuous (R : ℝ) : Continuous (antipodal R) :=
  Continuous.subtype_mk (continuous_neg.comp continuous_subtype_val) _

private lemma antipodal_invol (R : ℝ) (p : S3 R) : antipodal R (antipodal R p) = p := by
  apply Subtype.ext; simp [antipodal]

private lemma antipodal_ne {R : ℝ} (hR : 0 < R) (p : S3 R) : antipodal R p ≠ p := by
  intro h
  have h1 : -p.1 = p.1 := congrArg Subtype.val h
  have h0 : ∀ i : Fin 4, p.1 i = 0 := fun i => by
    have hi := congrFun h1 i
    simp only [Pi.neg_apply] at hi
    linarith
  have hs := p.2
  simp only [sumSq, h0] at hs
  nlinarith

private lemma compactSpace_S3 {R : ℝ} (hR : 0 < R) : CompactSpace (S3 R) := by
  rw [← isCompact_univ_iff]
  change IsCompact (Set.univ : Set {p : Fin 4 → ℝ // sumSq p = R ^ 2})
  rw [← isCompact_iff_isCompact_univ (s := {p : Fin 4 → ℝ | sumSq p = R ^ 2})]
  have hcl : IsClosed {p : Fin 4 → ℝ | sumSq p = R ^ 2} :=
    isClosed_eq (by unfold sumSq; fun_prop) continuous_const
  have hsub : {p : Fin 4 → ℝ | sumSq p = R ^ 2} ⊆ Metric.closedBall (0 : Fin 4 → ℝ) R := by
    intro p hp
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg hR.le]
    intro i
    rw [Real.norm_eq_abs]
    simp only [mem_ofPred_eq, sumSq] at hp
    have hsq : p i ^ 2 ≤ R ^ 2 := by
      fin_cases i <;> dsimp <;>
        nlinarith [sq_nonneg (p 0), sq_nonneg (p 1), sq_nonneg (p 2), sq_nonneg (p 3)]
    nlinarith [sq_abs (p i), abs_nonneg (p i), hR]
  exact (isCompact_closedBall (0 : Fin 4 → ℝ) R).of_isClosed_subset hcl hsub

private lemma compactSpace_RP3 {R : ℝ} (hR : 0 < R) : CompactSpace (RP3 R) := by
  have : CompactSpace (S3 R) := compactSpace_S3 hR
  rw [← isCompact_univ_iff]
  have hsurj : (projRP3 R) '' Set.univ = Set.univ := by
    ext q; simp only [mem_image, mem_univ, true_and, iff_true]
    exact Quotient.mk_surjective q
  rw [← hsurj]
  exact isCompact_univ.image continuous_quot_mk

/-- Open hemisphere in `RP3 R` centered at `p ∈ S3 R`. -/
private def uHemi (R : ℝ) (p : S3 R) : Set (RP3 R) :=
  projRP3 R '' {x : S3 R | 0 < dot4 x.1 p.1}

private lemma mem_uHemi_self {R : ℝ} (hR : 0 < R) (p : S3 R) : projRP3 R p ∈ uHemi R p :=
  ⟨p, by rw [mem_ofPred_eq, dot4_self, p.2]; positivity, rfl⟩

private lemma preimage_uHemi {R : ℝ} (p : S3 R) :
    (projRP3 R) ⁻¹' (uHemi R p) = {x : S3 R | dot4 x.1 p.1 ≠ 0} := by
  ext x
  simp only [mem_preimage, uHemi, mem_image, mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, hxy⟩
    have hrel : (antipodalSetoid R).r y x := Quotient.exact hxy
    rcases hrel with rfl | h
    · exact hy.ne'
    · have : x = antipodal R y := by
        rw [h, antipodal_invol]
      rw [this, antipodal, dot4_neg_left]
      linarith
  · intro hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨antipodal R x, ?_, ?_⟩
      · change 0 < dot4 (-x.1) p.1; rw [dot4_neg_left]; linarith
      · exact Quotient.sound (Or.inr rfl)
    · exact ⟨x, hgt, rfl⟩

private lemma isOpen_RP3_iff {R : ℝ} {s : Set (RP3 R)} :
    IsOpen s ↔ IsOpen ((projRP3 R) ⁻¹' s) :=
  Iff.rfl

private lemma isOpen_uHemi {R : ℝ} (p : S3 R) : IsOpen (uHemi R p) := by
  rw [isOpen_RP3_iff, preimage_uHemi]
  exact isOpen_ne.preimage ((continuous_dot4_left p.1).comp continuous_subtype_val)

/-- Continuous local section of `projRP3 R` on `uHemi R p`, extended globally on `RP3 R`. -/
private noncomputable def secHemi (R : ℝ) (p : S3 R) : RP3 R → S3 R :=
  Quotient.lift
    (fun x : S3 R =>
      if 0 < dot4 x.1 p.1 then x
      else if dot4 x.1 p.1 < 0 then antipodal R x
      else p)
    (by
      intro a b hab
      rcases hab with rfl | h
      · rfl
      · subst h
        simp only [antipodal, dot4_neg_left]
        by_cases hpos : 0 < dot4 b.1 p.1
        · have h1 : ¬ (0 < -dot4 b.1 p.1) := by linarith
          have h2 : -dot4 b.1 p.1 < 0 := by linarith
          simp only [hpos, h1, h2, ↓reduceIte]
          apply Subtype.ext; simp
        · by_cases hneg : dot4 b.1 p.1 < 0
          · have h1 : 0 < -dot4 b.1 p.1 := by linarith
            simp only [hpos, hneg, h1, ↓reduceIte]
            apply Subtype.ext; rfl
          · have h0 : dot4 b.1 p.1 = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
            simp [h0])

private lemma projRP3_secHemi {R : ℝ} (p : S3 R) {q : RP3 R} (hq : q ∈ uHemi R p) :
    projRP3 R (secHemi R p q) = q := by
  rcases hq with ⟨y, hy, rfl⟩
  have hy' : 0 < dot4 y.1 p.1 := hy
  change projRP3 R (if 0 < dot4 y.1 p.1 then y else if dot4 y.1 p.1 < 0 then antipodal R y else p) = projRP3 R y
  simp only [hy', ↓reduceIte]

private lemma continuousOn_secHemi {R : ℝ} (p : S3 R) :
    ContinuousOn (secHemi R p) (uHemi R p) := by
  intro q hq
  refine ContinuousAt.continuousWithinAt ?_
  rw [continuousAt_def]
  intro s hs
  obtain ⟨V, hVs, hVopen, hqV⟩ := mem_nhds_iff.mp hs
  have hW_open : IsOpen (uHemi R p ∩ (secHemi R p) ⁻¹' V) := by
    rw [isOpen_RP3_iff, preimage_inter, preimage_uHemi]
    have heq : {x : S3 R | dot4 x.1 p.1 ≠ 0} ∩ (projRP3 R) ⁻¹' ((secHemi R p) ⁻¹' V) =
        ({x : S3 R | 0 < dot4 x.1 p.1} ∩ V) ∪
        ({x : S3 R | dot4 x.1 p.1 < 0} ∩ (antipodal R) ⁻¹' V) := by
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, mem_preimage, mem_union]
      change (dot4 x.1 p.1 ≠ 0 ∧
          (if 0 < dot4 x.1 p.1 then x else if dot4 x.1 p.1 < 0 then antipodal R x else p) ∈ V) ↔ _
      by_cases hpos : 0 < dot4 x.1 p.1
      · have hne : dot4 x.1 p.1 ≠ 0 := hpos.ne'
        have hnot : ¬ dot4 x.1 p.1 < 0 := not_lt.mpr hpos.le
        simp [hpos, hne, hnot]
      · by_cases hneg : dot4 x.1 p.1 < 0
        · have hne : dot4 x.1 p.1 ≠ 0 := hneg.ne
          simp [hpos, hneg, hne]
        · have h0 : dot4 x.1 p.1 = 0 := le_antisymm (not_lt.mp hpos) (not_lt.mp hneg)
          simp [h0]
    rw [heq]
    have hdot : Continuous (fun x : S3 R => dot4 x.1 p.1) :=
      (continuous_dot4_left p.1).comp continuous_subtype_val
    exact ((isOpen_lt continuous_const hdot).inter hVopen).union
      ((isOpen_lt hdot continuous_const).inter (hVopen.preimage (antipodal_continuous R)))
  exact mem_nhds_iff.mpr ⟨uHemi R p ∩ (secHemi R p) ⁻¹' V,
    fun z hz => hVs hz.2, hW_open, ⟨hq, hqV⟩⟩

private lemma continuous_S3_val {R : ℝ} : Continuous (fun x : S3 R => x.1) := continuous_subtype_val

/-- Connected lift uniqueness for the 2-sheeted covering `S3 R → RP3 R`. -/
private lemma lift_eq_of_preconnected {α : Type*} [TopologicalSpace α] {R : ℝ} (hR : 0 < R)
    {A : Set α} (hA : IsPreconnected A) {L₁ L₂ : α → S3 R}
    (hL₁ : ContinuousOn L₁ A) (hL₂ : ContinuousOn L₂ A)
    (hproj : ∀ x ∈ A, projRP3 R (L₁ x) = projRP3 R (L₂ x))
    {x₀ : α} (hx₀ : x₀ ∈ A) (heq₀ : L₁ x₀ = L₂ x₀) :
    ∀ x ∈ A, L₁ x = L₂ x := by
  let g : α → ℝ := fun x => dot4 (L₁ x).1 (L₂ x).1
  have h1 : ContinuousOn (fun x => (L₁ x).1) A := continuous_S3_val.comp_continuousOn hL₁
  have h2 : ContinuousOn (fun x => (L₂ x).1) A := continuous_S3_val.comp_continuousOn hL₂
  have hg_cont : ContinuousOn g A := by
    have h3 := continuous_dot4_pair.comp_continuousOn (h1.prodMk h2)
    exact h3
  have hg_vals : ∀ x ∈ A, (L₁ x = L₂ x ∧ g x = R ^ 2) ∨ (L₁ x = antipodal R (L₂ x) ∧ g x = -(R ^ 2)) := by
    intro x hx
    rcases Quotient.exact (hproj x hx) with h | h
    · left; refine ⟨h, ?_⟩; simp only [g, h, dot4_self, (L₂ x).2]
    · right; refine ⟨h, ?_⟩; simp only [g, h, antipodal, dot4_neg_left, dot4_self, (L₂ x).2]
  have hconn : IsPreconnected (g '' A) := hA.image g hg_cont
  have hsub : g '' A ⊆ Ioi (0 : ℝ) ∪ Iio (0 : ℝ) := by
    rintro _ ⟨x, hx, rfl⟩
    rcases hg_vals x hx with ⟨_, hpos⟩ | ⟨_, hneg⟩
    · left; rw [mem_Ioi, hpos]; positivity
    · right; rw [mem_Iio, hneg]; nlinarith
  have hdisj : Disjoint (Ioi (0 : ℝ)) (Iio (0 : ℝ)) :=
    Set.disjoint_left.mpr fun t ht1 ht2 => by simp only [mem_Ioi, mem_Iio] at ht1 ht2; linarith
  have hx₀_pos : g x₀ ∈ Ioi (0 : ℝ) := by
    simp only [g, heq₀, dot4_self, (L₂ x₀).2, mem_Ioi]; positivity
  have hpos_all : g '' A ⊆ Ioi (0 : ℝ) := by
    rcases hconn.subset_or_subset isOpen_Ioi isOpen_Iio hdisj hsub with h | h
    · exact h
    · exfalso
      have hneg := h ⟨x₀, hx₀, rfl⟩
      exact hdisj.le_bot ⟨hx₀_pos, hneg⟩
  intro x hx
  rcases hg_vals x hx with ⟨h, _⟩ | ⟨_, hneg⟩
  · exact h
  · exfalso
    have hpos : 0 < g x := hpos_all ⟨x, hx, rfl⟩
    nlinarith

/-- Elementary gluing of `ContinuousOn` across two closed sets. -/
private lemma continuousOn_union_closed {α β : Type*} [TopologicalSpace α] [TopologicalSpace β]
    {A B : Set α} {f : α → β} (hA : IsClosed A) (hB : IsClosed B)
    (hfA : ContinuousOn f A) (hfB : ContinuousOn f B) :
    ContinuousOn f (A ∪ B) := by
  intro x _
  rw [ContinuousWithinAt, nhdsWithin_union]
  refine Filter.tendsto_sup.mpr ⟨?_, ?_⟩
  · by_cases hxA : x ∈ A
    · exact hfA x hxA
    · have hbot : 𝓝[A] x = ⊥ := notMem_closure_iff_nhdsWithin_eq_bot.mp (by rwa [hA.closure_eq])
      rw [hbot]; exact tendsto_bot
  · by_cases hxB : x ∈ B
    · exact hfB x hxB
    · have hbot : 𝓝[B] x = ⊥ := notMem_closure_iff_nhdsWithin_eq_bot.mp (by rwa [hB.closure_eq])
      rw [hbot]; exact tendsto_bot

/-- Gluing two continuous lifts along an adjacent closed rectangle sharing a connected edge. -/
private lemma glue_lifts_rect_x {R : ℝ} (hR : 0 < R) {H : ℝ × ℝ → RP3 R}
    {a b c d e : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (hde : d ≤ e)
    {f g : ℝ × ℝ → S3 R}
    (hf_cont : ContinuousOn f (Icc a b ×ˢ Icc d e))
    (hg_cont : ContinuousOn g (Icc b c ×ˢ Icc d e))
    (hf_lift : ∀ x ∈ Icc a b ×ˢ Icc d e, projRP3 R (f x) = H x)
    (hg_lift : ∀ x ∈ Icc b c ×ˢ Icc d e, projRP3 R (g x) = H x) :
    ∃ h : ℝ × ℝ → S3 R,
      ContinuousOn h (Icc a c ×ˢ Icc d e) ∧
      (∀ x ∈ Icc a c ×ˢ Icc d e, projRP3 R (h x) = H x) := by
  classical
  let g' : ℝ × ℝ → S3 R :=
    if f (b, d) = g (b, d) then g else antipodal R ∘ g
  have hg'_cont : ContinuousOn g' (Icc b c ×ˢ Icc d e) := by
    dsimp only [g']
    split_ifs
    · exact hg_cont
    · exact (antipodal_continuous R).comp_continuousOn hg_cont
  have hg'_lift : ∀ x ∈ Icc b c ×ˢ Icc d e, projRP3 R (g' x) = H x := by
    intro x hx
    dsimp only [g']
    split_ifs
    · exact hg_lift x hx
    · change projRP3 R (antipodal R (g x)) = H x
      rw [← hg_lift x hx]
      exact Quotient.sound (Or.inr rfl)
  have hg'_match : f (b, d) = g' (b, d) := by
    dsimp only [g']
    split_ifs with heq
    · exact heq
    · have hrel := Quotient.exact ((hf_lift (b, d) ⟨⟨hab, le_rfl⟩, ⟨le_rfl, hde⟩⟩).trans
        (hg_lift (b, d) ⟨⟨le_rfl, hbc⟩, ⟨le_rfl, hde⟩⟩).symm)
      rcases hrel with h | h
      · exact absurd h heq
      · exact h
  have hedge : ∀ x ∈ ({b} : Set ℝ) ×ˢ Icc d e, f x = g' x := by
    have hsub1 : ({b} : Set ℝ) ×ˢ Icc d e ⊆ Icc a b ×ˢ Icc d e :=
      prod_mono (by intro t ht; rw [mem_singleton_iff] at ht; subst ht; exact ⟨hab, le_rfl⟩) Subset.rfl
    have hsub2 : ({b} : Set ℝ) ×ˢ Icc d e ⊆ Icc b c ×ˢ Icc d e :=
      prod_mono (by intro t ht; rw [mem_singleton_iff] at ht; subst ht; exact ⟨le_rfl, hbc⟩) Subset.rfl
    exact lift_eq_of_preconnected hR
      (isPreconnected_singleton.prod isPreconnected_Icc)
      (hf_cont.mono hsub1) (hg'_cont.mono hsub2)
      (fun x hx => (hf_lift x (hsub1 hx)).trans (hg'_lift x (hsub2 hx)).symm)
      (x₀ := (b, d)) ⟨rfl, ⟨le_rfl, hde⟩⟩ hg'_match
  let h : ℝ × ℝ → S3 R := fun x => if x.1 ≤ b then f x else g' x
  have hh_eq_f : ∀ x ∈ Icc a b ×ˢ Icc d e, h x = f x := fun x hx => by
    simp only [h, hx.1.2, ↓reduceIte]
  have hh_eq_g' : ∀ x ∈ Icc b c ×ˢ Icc d e, h x = g' x := fun x hx => by
    dsimp only [h]
    split_ifs with hle
    · have hxb : x.1 = b := le_antisymm hle hx.1.1
      exact hedge x ⟨hxb, hx.2⟩
    · rfl
  have hunion : Icc a c ×ˢ Icc d e = (Icc a b ×ˢ Icc d e) ∪ (Icc b c ×ˢ Icc d e) := by
    ext ⟨t, s⟩
    simp only [mem_prod, mem_Icc, mem_union]
    constructor
    · rintro ⟨⟨hat, htc⟩, hs⟩
      rcases le_total t b with htb | hbt
      · exact Or.inl ⟨⟨hat, htb⟩, hs⟩
      · exact Or.inr ⟨⟨hbt, htc⟩, hs⟩
    · rintro (⟨⟨hat, htb⟩, hs⟩ | ⟨⟨hbt, htc⟩, hs⟩)
      · exact ⟨⟨hat, htb.trans hbc⟩, hs⟩
      · exact ⟨⟨hab.trans hbt, htc⟩, hs⟩
  refine ⟨h, ?_, ?_⟩
  · rw [hunion]
    exact continuousOn_union_closed (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
      (hf_cont.congr hh_eq_f) (hg'_cont.congr hh_eq_g')
  · intro x hx
    rw [hunion] at hx
    rcases hx with hx1 | hx2
    · rw [hh_eq_f x hx1]; exact hf_lift x hx1
    · rw [hh_eq_g' x hx2]; exact hg'_lift x hx2

private lemma glue_lifts_rect_y {R : ℝ} (hR : 0 < R) {H : ℝ × ℝ → RP3 R}
    {a b c d e : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hde : d ≤ e)
    {f g : ℝ × ℝ → S3 R}
    (hf_cont : ContinuousOn f (Icc a b ×ˢ Icc c d))
    (hg_cont : ContinuousOn g (Icc a b ×ˢ Icc d e))
    (hf_lift : ∀ x ∈ Icc a b ×ˢ Icc c d, projRP3 R (f x) = H x)
    (hg_lift : ∀ x ∈ Icc a b ×ˢ Icc d e, projRP3 R (g x) = H x) :
    ∃ h : ℝ × ℝ → S3 R,
      ContinuousOn h (Icc a b ×ˢ Icc c e) ∧
      (∀ x ∈ Icc a b ×ˢ Icc c e, projRP3 R (h x) = H x) := by
  classical
  let g' : ℝ × ℝ → S3 R :=
    if f (a, d) = g (a, d) then g else antipodal R ∘ g
  have hg'_cont : ContinuousOn g' (Icc a b ×ˢ Icc d e) := by
    dsimp only [g']
    split_ifs
    · exact hg_cont
    · exact (antipodal_continuous R).comp_continuousOn hg_cont
  have hg'_lift : ∀ x ∈ Icc a b ×ˢ Icc d e, projRP3 R (g' x) = H x := by
    intro x hx
    dsimp only [g']
    split_ifs
    · exact hg_lift x hx
    · change projRP3 R (antipodal R (g x)) = H x
      rw [← hg_lift x hx]
      exact Quotient.sound (Or.inr rfl)
  have hg'_match : f (a, d) = g' (a, d) := by
    dsimp only [g']
    split_ifs with heq
    · exact heq
    · have hrel := Quotient.exact ((hf_lift (a, d) ⟨⟨le_rfl, hab⟩, ⟨hcd, le_rfl⟩⟩).trans
        (hg_lift (a, d) ⟨⟨le_rfl, hab⟩, ⟨le_rfl, hde⟩⟩).symm)
      rcases hrel with h | h
      · exact absurd h heq
      · exact h
  have hedge : ∀ x ∈ Icc a b ×ˢ ({d} : Set ℝ), f x = g' x := by
    have hsub1 : Icc a b ×ˢ ({d} : Set ℝ) ⊆ Icc a b ×ˢ Icc c d :=
      prod_mono Subset.rfl (by intro s hs; rw [mem_singleton_iff] at hs; subst hs; exact ⟨hcd, le_rfl⟩)
    have hsub2 : Icc a b ×ˢ ({d} : Set ℝ) ⊆ Icc a b ×ˢ Icc d e :=
      prod_mono Subset.rfl (by intro s hs; rw [mem_singleton_iff] at hs; subst hs; exact ⟨le_rfl, hde⟩)
    exact lift_eq_of_preconnected hR
      (isPreconnected_Icc.prod isPreconnected_singleton)
      (hf_cont.mono hsub1) (hg'_cont.mono hsub2)
      (fun x hx => (hf_lift x (hsub1 hx)).trans (hg'_lift x (hsub2 hx)).symm)
      (x₀ := (a, d)) ⟨⟨le_rfl, hab⟩, rfl⟩ hg'_match
  let h : ℝ × ℝ → S3 R := fun x => if x.2 ≤ d then f x else g' x
  have hh_eq_f : ∀ x ∈ Icc a b ×ˢ Icc c d, h x = f x := fun x hx => by
    simp only [h, hx.2.2, ↓reduceIte]
  have hh_eq_g' : ∀ x ∈ Icc a b ×ˢ Icc d e, h x = g' x := fun x hx => by
    dsimp only [h]
    split_ifs with hle
    · have hxd : x.2 = d := le_antisymm hle hx.2.1
      exact hedge x ⟨hx.1, hxd⟩
    · rfl
  have hunion : Icc a b ×ˢ Icc c e = (Icc a b ×ˢ Icc c d) ∪ (Icc a b ×ˢ Icc d e) := by
    ext ⟨t, s⟩
    simp only [mem_prod, mem_Icc, mem_union]
    constructor
    · rintro ⟨ht, ⟨hcs, hse⟩⟩
      rcases le_total s d with hsd | hds
      · exact Or.inl ⟨ht, ⟨hcs, hsd⟩⟩
      · exact Or.inr ⟨ht, ⟨hds, hse⟩⟩
    · rintro (⟨ht, ⟨hcs, hsd⟩⟩ | ⟨ht, ⟨hds, hse⟩⟩)
      · exact ⟨ht, ⟨hcs, hsd.trans hde⟩⟩
      · exact ⟨ht, ⟨hcd.trans hds, hse⟩⟩
  refine ⟨h, ?_, ?_⟩
  · rw [hunion]
    exact continuousOn_union_closed (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc)
      (hf_cont.congr hh_eq_f) (hg'_cont.congr hh_eq_g')
  · intro x hx
    rw [hunion] at hx
    rcases hx with hx1 | hx2
    · rw [hh_eq_f x hx1]; exact hf_lift x hx1
    · rw [hh_eq_g' x hx2]; exact hg'_lift x hx2

/-- Existence of a global continuous lift on `[0, 1] × [0, 1]` for any continuous map into `RP3 R`. -/
private lemma exists_square_lift {R : ℝ} (hR : 0 < R) {H : ℝ × ℝ → RP3 R}
    (hH : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1)) :
    ∃ L : ℝ × ℝ → S3 R,
      ContinuousOn L (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
      ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, projRP3 R (L x) = H x := by
  set S : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1
  have hS_compact : IsCompact S := isCompact_Icc.prod isCompact_Icc
  have hloc : ∀ x : S, ∃ (p : S3 R) (r : ℝ), 0 < r ∧
      ∀ y ∈ S, dist y x.1 < r → H y ∈ uHemi R p := by
    intro x
    obtain ⟨p, hp⟩ := Quotient.mk_surjective (H x.1)
    have hmem : H x.1 ∈ uHemi R p := by rw [← hp]; exact mem_uHemi_self hR p
    have hnhds : H ⁻¹' uHemi R p ∈ 𝓝[S] x.1 :=
      (hH x.1 x.2) ((isOpen_uHemi p).mem_nhds hmem)
    rw [Metric.mem_nhdsWithin_iff] at hnhds
    obtain ⟨r, hr, hsub⟩ := hnhds
    exact ⟨p, r, hr, fun y hy hdy => hsub ⟨hdy, hy⟩⟩
  choose p_loc r_loc hr_pos hr_sub using hloc
  have hcover : S ⊆ ⋃ x : S, Metric.ball x.1 (r_loc x) := fun y hy =>
    mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hr_pos ⟨y, hy⟩)⟩
  obtain ⟨δ, hδ_pos, hleb⟩ := lebesgue_number_lemma_of_metric hS_compact
    (fun x => Metric.isOpen_ball) hcover
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ_pos
  set N : ℕ := M + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hinv_lt : (1 : ℝ) / (N : ℝ) < δ := by
    simpa only [N, Nat.cast_add, Nat.cast_one] using hM
  -- Lift on every individual grid cell C(i, j) for i < N, j < N
  have hcell : ∀ (i j : ℕ), i < N → j < N →
      ∃ L : ℝ × ℝ → S3 R,
        ContinuousOn L (Icc ((i : ℝ) / N) (((i + 1 : ℕ) : ℝ) / N) ×ˢ
          Icc ((j : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N)) ∧
        ∀ x ∈ Icc ((i : ℝ) / N) (((i + 1 : ℕ) : ℝ) / N) ×ˢ
          Icc ((j : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N), projRP3 R (L x) = H x := by
    intro i j hi hj
    set x₀ : ℝ × ℝ := ((i : ℝ) / N, (j : ℝ) / N)
    have hx₀_S : x₀ ∈ S := by
      refine ⟨⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩⟩
      · exact (div_le_one hN_pos).mpr (by exact_mod_cast hi.le)
      · exact (div_le_one hN_pos).mpr (by exact_mod_cast hj.le)
    obtain ⟨z, hz⟩ := hleb x₀ hx₀_S
    have hcell_sub_S : Icc ((i : ℝ) / N) (((i + 1 : ℕ) : ℝ) / N) ×ˢ
        Icc ((j : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N) ⊆ S := by
      rintro ⟨t, s⟩ ⟨⟨ht1, ht2⟩, ⟨hs1, hs2⟩⟩
      refine ⟨⟨le_trans (by positivity) ht1, ht2.trans ((div_le_one hN_pos).mpr (by exact_mod_cast hi))⟩,
        ⟨le_trans (by positivity) hs1, hs2.trans ((div_le_one hN_pos).mpr (by exact_mod_cast hj))⟩⟩
    have hcell_maps : MapsTo H (Icc ((i : ℝ) / N) (((i + 1 : ℕ) : ℝ) / N) ×ˢ
        Icc ((j : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N)) (uHemi R (p_loc z)) := by
      intro y hy
      have hdy : y ∈ Metric.ball x₀ δ := by
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
        have hi1 : (((i + 1 : ℕ) : ℝ) / N) - (i : ℝ) / N = 1 / N := by push_cast; ring
        have hj1 : (((j + 1 : ℕ) : ℝ) / N) - (j : ℝ) / N = 1 / N := by push_cast; ring
        constructor
        · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.1.1)]
          linarith [hy.1.2, hi1, hinv_lt]
        · rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hy.2.1)]
          linarith [hy.2.2, hj1, hinv_lt]
      exact hr_sub z y (hcell_sub_S hy) (hz hdy)
    refine ⟨secHemi R (p_loc z) ∘ H,
      (continuousOn_secHemi (p_loc z)).comp (hH.mono hcell_sub_S) hcell_maps,
      fun y hy => projRP3_secHemi (p_loc z) (hcell_maps hy)⟩
  -- Horizontal induction for each row j < N
  have hrow : ∀ (j : ℕ), j < N → ∀ (k : ℕ), k < N →
      ∃ L : ℝ × ℝ → S3 R,
        ContinuousOn L (Icc (0 : ℝ) (((k + 1 : ℕ) : ℝ) / N) ×ˢ
          Icc ((j : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N)) ∧
        ∀ x ∈ Icc (0 : ℝ) (((k + 1 : ℕ) : ℝ) / N) ×ˢ
          Icc ((j : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N), projRP3 R (L x) = H x := by
    intro j hj k
    induction k with
    | zero =>
      intro hk
      simpa only [Nat.cast_zero, zero_div] using hcell 0 j hk hj
    | succ k ih =>
      intro hk
      obtain ⟨f, hf_cont, hf_lift⟩ := ih (Nat.lt_of_succ_lt hk)
      obtain ⟨g, hg_cont, hg_lift⟩ := hcell (k + 1) j hk hj
      refine glue_lifts_rect_x hR (a := 0) (b := ((k + 1 : ℕ) : ℝ) / N)
        (c := ((k + 2 : ℕ) : ℝ) / N) (d := (j : ℝ) / N) (e := ((j + 1 : ℕ) : ℝ) / N)
        (by positivity) ?_ ?_ hf_cont hg_cont hf_lift hg_lift
      · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (k + 1)) hN_pos.le
      · exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ j) hN_pos.le
  have hstrip : ∀ (j : ℕ), j < N →
      ∃ L : ℝ × ℝ → S3 R,
        ContinuousOn L (Icc (0 : ℝ) 1 ×ˢ Icc ((j : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N)) ∧
        ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc ((j : ℝ) / N) (((j + 1 : ℕ) : ℝ) / N), projRP3 R (L x) = H x := by
    intro j hj
    have hM_lt : M < N := Nat.lt_succ_self M
    have hdiv1 : (((M + 1 : ℕ) : ℝ) / (N : ℝ)) = 1 := div_self hN_pos.ne'
    simpa only [hdiv1] using hrow j hj M hM_lt
  -- Vertical induction across rows
  have hvert : ∀ (m : ℕ), m < N →
      ∃ L : ℝ × ℝ → S3 R,
        ContinuousOn L (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (((m + 1 : ℕ) : ℝ) / N)) ∧
        ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (((m + 1 : ℕ) : ℝ) / N), projRP3 R (L x) = H x := by
    intro m
    induction m with
    | zero =>
      intro hm
      simpa only [Nat.cast_zero, zero_div] using hstrip 0 hm
    | succ m ih =>
      intro hm
      obtain ⟨f, hf_cont, hf_lift⟩ := ih (Nat.lt_of_succ_lt hm)
      obtain ⟨g, hg_cont, hg_lift⟩ := hstrip (m + 1) hm
      refine glue_lifts_rect_y hR (a := 0) (b := 1) (c := 0) (d := ((m + 1 : ℕ) : ℝ) / N)
        (e := ((m + 2 : ℕ) : ℝ) / N) zero_le_one (by positivity) ?_ hf_cont hg_cont hf_lift hg_lift
      exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ (m + 1)) hN_pos.le
  have hdiv1 : (((M + 1 : ℕ) : ℝ) / (N : ℝ)) = 1 := div_self hN_pos.ne'
  simpa only [hdiv1] using hvert M (Nat.lt_succ_self M)

private lemma continuous_halfMeridian (R : ℝ) : Continuous (halfMeridian R) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_pi fun i => ?_
  fin_cases i
  · change Continuous (fun t : ℝ => R * Real.sin (Real.pi * t)); fun_prop
  · change Continuous (fun _ : ℝ => (0 : ℝ)); fun_prop
  · change Continuous (fun _ : ℝ => (0 : ℝ)); fun_prop
  · change Continuous (fun t : ℝ => R * Real.cos (Real.pi * t)); fun_prop

private lemma halfMeridian_one_eq_antipodal (R : ℝ) :
    halfMeridian R 1 = antipodal R (halfMeridian R 0) := by
  apply Subtype.ext
  ext i
  fin_cases i <;>
    simp [halfMeridian, antipodal, Real.sin_pi, Real.cos_pi, Real.sin_zero, Real.cos_zero]

theorem eqEllipticQuotient149 : EqEllipticQuotient149 := by
  intro R hR
  refine ⟨⟨antipodal_continuous R, antipodal_invol R, antipodal_ne hR⟩,
    ⟨continuous_quot_mk, Quotient.mk_surjective, ?_, compactSpace_RP3 hR⟩,
    ?_, ⟨continuous_quot_mk.comp (continuous_halfMeridian R), ?_, ?_⟩⟩
  · -- Exact 2-element fibers
    refine Quotient.ind fun p => ⟨p, (antipodal_ne hR p).symm, ?_⟩
    ext x
    simp only [mem_ofPred_eq, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
  · -- Antipodal invariance of Einstein's local metric (11)
    intro ξ μ ν
    simp [gam11, rho2, Pi.neg_apply]
  · -- Closed loop in RP3
    change projRP3 R (halfMeridian R 0) = projRP3 R (halfMeridian R 1)
    rw [halfMeridian_one_eq_antipodal]
    exact Quotient.sound (Or.inr (antipodal_invol R _).symm)
  · -- Non-null-homotopy of rp3Loop R
    rintro ⟨H, hH_cont, hH_bot, hH_top, hH_sides⟩
    obtain ⟨L₀, hL₀_cont, hL₀_lift⟩ := exists_square_lift hR hH_cont
    have h00_rel : (antipodalSetoid R).r (L₀ (0, 0)) (halfMeridian R 0) :=
      Quotient.exact ((hL₀_lift (0, 0) ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, zero_le_one⟩⟩).trans
        (hH_bot 0 ⟨le_rfl, zero_le_one⟩))
    obtain ⟨L, hL_cont, hL_lift, hL_00⟩ : ∃ L : ℝ × ℝ → S3 R,
        ContinuousOn L (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∧
        (∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, projRP3 R (L x) = H x) ∧
        L (0, 0) = halfMeridian R 0 := by
      rcases h00_rel with h | h
      · exact ⟨L₀, hL₀_cont, hL₀_lift, h⟩
      · refine ⟨antipodal R ∘ L₀, (antipodal_continuous R).comp_continuousOn hL₀_cont, ?_, ?_⟩
        · intro x hx
          change projRP3 R (antipodal R (L₀ x)) = H x
          rw [← hL₀_lift x hx]
          exact Quotient.sound (Or.inr rfl)
        · change antipodal R (L₀ (0, 0)) = halfMeridian R 0
          rw [h, antipodal_invol]
    -- Bottom edge: L(t, 0) = halfMeridian R t for all t ∈ [0, 1]
    have hbot : ∀ t ∈ Icc (0 : ℝ) 1, L (t, 0) = halfMeridian R t :=
      lift_eq_of_preconnected hR isPreconnected_Icc
        (hL_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun t ht => ⟨ht, ⟨le_rfl, zero_le_one⟩⟩)
        (continuous_halfMeridian R).continuousOn
        (fun t ht => (hL_lift (t, 0) ⟨ht, ⟨le_rfl, zero_le_one⟩⟩).trans (hH_bot t ht))
        (x₀ := 0) ⟨le_rfl, zero_le_one⟩ hL_00
    have hL10_neg : L (1, 0) = antipodal R (halfMeridian R 0) := by
      rw [hbot 1 ⟨zero_le_one, le_rfl⟩, halfMeridian_one_eq_antipodal]
    -- Left edge: L(0, s) = halfMeridian R 0
    have hleft : ∀ s ∈ Icc (0 : ℝ) 1, L (0, s) = halfMeridian R 0 :=
      lift_eq_of_preconnected hR isPreconnected_Icc
        (hL_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun s hs => ⟨⟨le_rfl, zero_le_one⟩, hs⟩)
        continuousOn_const
        (fun s hs => (hL_lift (0, s) ⟨⟨le_rfl, zero_le_one⟩, hs⟩).trans (hH_sides s hs).1)
        (x₀ := 0) ⟨le_rfl, zero_le_one⟩ hL_00
    -- Top edge: L(t, 1) = halfMeridian R 0
    have htop : ∀ t ∈ Icc (0 : ℝ) 1, L (t, 1) = halfMeridian R 0 :=
      lift_eq_of_preconnected hR isPreconnected_Icc
        (hL_cont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun t ht => ⟨ht, ⟨zero_le_one, le_rfl⟩⟩)
        continuousOn_const
        (fun t ht => (hL_lift (t, 1) ⟨ht, ⟨zero_le_one, le_rfl⟩⟩).trans (hH_top t ht))
        (x₀ := 0) ⟨le_rfl, zero_le_one⟩ (hleft 1 ⟨zero_le_one, le_rfl⟩)
    -- Right edge: L(1, s) = halfMeridian R 0
    have hright : ∀ s ∈ Icc (0 : ℝ) 1, L (1, s) = halfMeridian R 0 :=
      lift_eq_of_preconnected hR isPreconnected_Icc
        (hL_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun s hs => ⟨⟨zero_le_one, le_rfl⟩, hs⟩)
        continuousOn_const
        (fun s hs => (hL_lift (1, s) ⟨⟨zero_le_one, le_rfl⟩, hs⟩).trans (hH_sides s hs).2)
        (x₀ := 1) ⟨zero_le_one, le_rfl⟩ (htop 1 ⟨zero_le_one, le_rfl⟩)
    have hL10_pos : L (1, 0) = halfMeridian R 0 := hright 0 ⟨le_rfl, zero_le_one⟩
    exact antipodal_ne hR (halfMeridian R 0) (hL10_neg.symm.trans hL10_pos)

end Topology

/-! ## 2. Exact determinant and 3D elliptic volume `π² R³` (`EqEllipticVolume152`) -/

section EllipticVolume

private lemma det_gam11 {R : ℝ} (ξ : Fin 3 → ℝ) (hξ : ξ ∈ openBall3 R) :
    (Matrix.of (gam11 R ξ)).det = R ^ 2 / (R ^ 2 - rho2 ξ) := by
  have hpos : 0 < R ^ 2 - rho2 ξ := sub_pos.mpr hξ
  have hne : R ^ 2 - (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) ≠ 0 := by
    simpa only [rho2] using hpos.ne'
  rw [Matrix.det_fin_three]
  simp only [Matrix.of_apply, gam11, rho2, Fin.isValue]
  norm_num
  field_simp [hne]
  ring

private noncomputable def e3 : (Fin 3 → ℝ) ≃ᵐ ℝ × (ℝ × ℝ) :=
  (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) 2).trans
    ((MeasurableEquiv.refl ℝ).prodCongr MeasurableEquiv.finTwoArrow)

private lemma e3_symm_apply (z u v : ℝ) :
    e3.symm (z, (u, v)) 0 = u ∧ e3.symm (z, (u, v)) 1 = v ∧ e3.symm (z, (u, v)) 2 = z := by
  refine ⟨?_, ?_, ?_⟩ <;> rfl

private lemma measurePreserving_e3 : MeasurePreserving e3 volume volume := by
  unfold e3
  exact ((MeasurePreserving.id volume).prod (volume_preserving_finTwoArrow ℝ)).comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 2)

private lemma measurableSet_openBall3 (R : ℝ) : MeasurableSet (openBall3 R) := by
  unfold openBall3 rho2
  exact (isOpen_lt (by fun_prop) continuous_const).measurableSet

/-- Exact 1D improper lintegral `∫⁻_{0}^{a} ρ / √(a² - ρ²) dρ = a` for `a > 0`. -/
private lemma lintegral_radial_sqrt {a : ℝ} (ha : 0 < a) :
    ∫⁻ ρ in Ioo (0 : ℝ) a, ENNReal.ofReal (ρ / Real.sqrt (a ^ 2 - ρ ^ 2)) = ENNReal.ofReal a := by
  let b : ℕ → ℝ := fun n => a * (1 - 1 / ((n : ℝ) + 2))
  have hb_pos : ∀ n, 0 < b n := fun n => by
    have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv : 1 / ((n : ℝ) + 2) < 1 := (div_lt_one (by positivity)).mpr h2
    exact mul_pos ha (sub_pos.mpr hdiv)
  have hb_lt : ∀ n, b n < a := fun n => by
    have hdiv : 0 < 1 / ((n : ℝ) + 2) := by positivity
    nlinarith
  have hb_mono : Monotone b := fun m n hmn => by
    dsimp only [b]
    have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    nlinarith
  have hb_tendsto : Tendsto b atTop (𝓝 a) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => by
        dsimp; push_cast; ring_nf
    have h1 := ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul a
    simpa only [sub_zero, mul_one] using h1
  let f : ℝ → ℝ := fun ρ => ρ / Real.sqrt (a ^ 2 - ρ ^ 2)
  have hf_meas : Measurable (fun ρ => ENNReal.ofReal (f ρ)) := by
    unfold f; fun_prop
  have hstep : ∀ n, ∫⁻ ρ in Ioo (0 : ℝ) (b n), ENNReal.ofReal (f ρ) =
      ENNReal.ofReal (a - Real.sqrt (a ^ 2 - b n ^ 2)) := by
    intro n
    have hbn0 : 0 ≤ b n := (hb_pos n).le
    have hbn_lt : b n < a := hb_lt n
    have hf_cont : ContinuousOn f (Icc 0 (b n)) := by
      refine continuousOn_id.div (ContinuousOn.sqrt (continuousOn_const.sub (continuousOn_id.pow 2))) ?_
      intro ρ hρ
      have hpos : 0 < a ^ 2 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2, hbn_lt, ha]
      exact (Real.sqrt_pos.mpr hpos).ne'
    have hderiv : ∀ ρ ∈ Icc (0 : ℝ) (b n),
        HasDerivAt (fun s => -Real.sqrt (a ^ 2 - s ^ 2)) (f ρ) ρ := by
      intro ρ hρ
      have hpos : 0 < a ^ 2 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2, hbn_lt, ha]
      have hsq' : HasDerivAt (fun s : ℝ => s ^ 2) (2 * ρ) ρ := by
        simpa using hasDerivAt_pow 2 ρ
      have h1 : HasDerivAt (fun s : ℝ => a ^ 2 - s ^ 2) (-2 * ρ) ρ := by
        simpa only [neg_mul] using hsq'.const_sub (a ^ 2)
      have h2 := (h1.sqrt hpos.ne').neg
      convert h2 using 1
      dsimp only [f]
      have hsq_ne : Real.sqrt (a ^ 2 - ρ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      field_simp [hsq_ne]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun ρ hρ => by rw [Set.uIcc_of_le hbn0] at hρ; exact hderiv ρ hρ)
      (hf_cont.intervalIntegrable_of_Icc hbn0)
    have hval : ∫ ρ in (0 : ℝ)..(b n), f ρ = a - Real.sqrt (a ^ 2 - b n ^ 2) := by
      rw [hftc]
      simp only [zero_pow (by norm_num : 2 ≠ 0), sub_zero, Real.sqrt_sq ha.le]
      ring
    have hint : IntegrableOn f (Ioc 0 (b n)) volume :=
      hf_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioc fun ρ hρ => by
        dsimp only [f]; exact div_nonneg hρ.1.le (Real.sqrt_nonneg _))]
    rw [← intervalIntegral.integral_of_le hbn0, hval]
  have hiSup_eq : (fun ρ => (Ioo (0 : ℝ) a).indicator (fun ρ => ENNReal.ofReal (f ρ)) ρ) =
      fun ρ => ⨆ n, (Ioo (0 : ℝ) (b n)).indicator (fun ρ => ENNReal.ofReal (f ρ)) ρ := by
    funext ρ
    by_cases hρ : ρ ∈ Ioo (0 : ℝ) a
    · rw [indicator_of_mem hρ]
      have hex : ∃ n, ρ < b n := by
        have hlt : ∀ᶠ n in atTop, ρ < b n := hb_tendsto.eventually (Ioi_mem_nhds hρ.2)
        exact hlt.exists
      apply le_antisymm
      · obtain ⟨n, hn⟩ := hex
        have hmem_n : ρ ∈ Ioo (0 : ℝ) (b n) := ⟨hρ.1, hn⟩
        calc ENNReal.ofReal (f ρ)
            = (Ioo (0 : ℝ) (b n)).indicator (fun ρ => ENNReal.ofReal (f ρ)) ρ :=
              (indicator_of_mem hmem_n (fun ρ => ENNReal.ofReal (f ρ))).symm
          _ ≤ ⨆ m, (Ioo (0 : ℝ) (b m)).indicator (fun ρ => ENNReal.ofReal (f ρ)) ρ :=
              le_iSup (fun m => (Ioo (0 : ℝ) (b m)).indicator (fun ρ => ENNReal.ofReal (f ρ)) ρ) n
      · refine iSup_le fun n => ?_
        by_cases hn : ρ ∈ Ioo (0 : ℝ) (b n)
        · rw [indicator_of_mem hn]
        · rw [indicator_of_notMem hn]; exact bot_le
    · rw [indicator_of_notMem hρ]
      symm
      refine le_antisymm (iSup_le fun n => ?_) bot_le
      have hnot : ρ ∉ Ioo (0 : ℝ) (b n) := fun h => hρ ⟨h.1, h.2.trans (hb_lt n)⟩
      rw [indicator_of_notMem hnot]
  have hmono_ind : Monotone (fun n ρ => (Ioo (0 : ℝ) (b n)).indicator (fun ρ => ENNReal.ofReal (f ρ)) ρ) := by
    intro m n hmn ρ
    dsimp only
    by_cases hm : ρ ∈ Ioo (0 : ℝ) (b m)
    · have hn : ρ ∈ Ioo (0 : ℝ) (b n) := ⟨hm.1, hm.2.trans_le (hb_mono hmn)⟩
      rw [indicator_of_mem hm, indicator_of_mem hn]
    · rw [indicator_of_notMem hm]; exact bot_le
  rw [← lintegral_indicator measurableSet_Ioo, hiSup_eq,
    lintegral_iSup (fun n => hf_meas.indicator measurableSet_Ioo) hmono_ind]
  simp_rw [lintegral_indicator measurableSet_Ioo, hstep]
  have hlim : Tendsto (fun n => ENNReal.ofReal (a - Real.sqrt (a ^ 2 - b n ^ 2))) atTop
      (𝓝 (ENNReal.ofReal a)) := by
    have hsq : Tendsto (fun n => a ^ 2 - b n ^ 2) atTop (𝓝 0) := by
      have := (tendsto_const_nhds (x := a ^ 2)).sub (hb_tendsto.pow 2)
      simpa only [sub_self] using this
    have hsqrt : Tendsto (fun n => Real.sqrt (a ^ 2 - b n ^ 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    have hsub : Tendsto (fun n => a - Real.sqrt (a ^ 2 - b n ^ 2)) atTop (𝓝 a) := by
      simpa only [sub_zero] using (tendsto_const_nhds (x := a)).sub hsqrt
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsub
  have hmono_val : Monotone (fun n => ENNReal.ofReal (a - Real.sqrt (a ^ 2 - b n ^ 2))) := by
    intro m n hmn
    dsimp only
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : b m ^ 2 ≤ b n ^ 2 := by nlinarith [hb_pos m, hb_mono hmn]
    have h2 : Real.sqrt (a ^ 2 - b n ^ 2) ≤ Real.sqrt (a ^ 2 - b m ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    linarith
  exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_val) hlim

/-- Exact 1D integral `∫⁻_{-R}^{R} √(R² - z²) dz = π R² / 2` for `R > 0`. -/
private lemma lintegral_semicircle {R : ℝ} (hR : 0 < R) :
    ∫⁻ z in Ioo (-R) R, ENNReal.ofReal (Real.sqrt (R ^ 2 - z ^ 2)) =
      ENNReal.ofReal (Real.pi * R ^ 2 / 2) := by
  let c : ℕ → ℝ := fun n => R * (1 - 1 / ((n : ℝ) + 2))
  have hc_pos : ∀ n, 0 < c n := fun n => by
    have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact mul_pos hR (sub_pos.mpr ((div_lt_one (by positivity)).mpr h2))
  have hc_lt : ∀ n, c n < R := fun n => by
    have hdiv : 0 < 1 / ((n : ℝ) + 2) := by positivity
    nlinarith
  have hc_mono : Monotone c := fun m n hmn => by
    dsimp only [c]
    have hle : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) :=
      one_div_le_one_div_of_le (by positivity) (by gcongr)
    nlinarith
  have hc_tendsto : Tendsto c atTop (𝓝 R) := by
    have h0 : Tendsto (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr fun n => by
        dsimp; push_cast; ring_nf
    simpa only [sub_zero, mul_one] using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul R
  let g : ℝ → ℝ := fun z => Real.sqrt (R ^ 2 - z ^ 2)
  have hg_meas : Measurable (fun z => ENNReal.ofReal (g z)) := by unfold g; fun_prop
  have hstep : ∀ n, ∫⁻ z in Ioo (-c n) (c n), ENNReal.ofReal (g z) =
      ENNReal.ofReal (c n * Real.sqrt (R ^ 2 - c n ^ 2) + R ^ 2 * Real.arcsin (c n / R)) := by
    intro n
    have hcn_pos := hc_pos n
    have hcn_lt := hc_lt n
    have hle_cn : -c n ≤ c n := by linarith
    have hg_cont : ContinuousOn g (Icc (-c n) (c n)) :=
      (Continuous.sqrt (continuous_const.sub (continuous_id.pow 2))).continuousOn
    let G : ℝ → ℝ := fun z => (1 / 2 : ℝ) * (z * Real.sqrt (R ^ 2 - z ^ 2) + R ^ 2 * Real.arcsin (z / R))
    have hderiv : ∀ z ∈ Icc (-c n) (c n), HasDerivAt G (g z) z := by
      intro z hz
      have hpos : 0 < R ^ 2 - z ^ 2 := by nlinarith [hz.1, hz.2, hcn_lt, hR]
      have hz_div_lt : |z / R| < 1 := by
        rw [abs_div, abs_of_pos hR, div_lt_one hR, abs_lt]
        exact ⟨by linarith [hz.1, hcn_lt], by linarith [hz.2, hcn_lt]⟩
      have hsub1 : z / R ≠ -1 := by linarith [(abs_lt.mp hz_div_lt).1]
      have hsub2 : z / R ≠ 1 := by linarith [(abs_lt.mp hz_div_lt).2]
      have hsq_deriv : HasDerivAt (fun s : ℝ => Real.sqrt (R ^ 2 - s ^ 2))
          ((-2 * z) / (2 * Real.sqrt (R ^ 2 - z ^ 2))) z := by
        have hsq' : HasDerivAt (fun s : ℝ => s ^ 2) (2 * z) z := by simpa using hasDerivAt_pow 2 z
        have h1 : HasDerivAt (fun s : ℝ => R ^ 2 - s ^ 2) (-2 * z) z := by
          simpa only [neg_mul] using hsq'.const_sub (R ^ 2)
        exact h1.sqrt hpos.ne'
      have hterm1 : HasDerivAt (fun s : ℝ => s * Real.sqrt (R ^ 2 - s ^ 2))
          (1 * Real.sqrt (R ^ 2 - z ^ 2) + z * ((-2 * z) / (2 * Real.sqrt (R ^ 2 - z ^ 2)))) z :=
        (hasDerivAt_id z).mul hsq_deriv
      have hdiv_deriv : HasDerivAt (fun s : ℝ => s / R) (1 / R) z := (hasDerivAt_id z).div_const R
      have harcsin_deriv : HasDerivAt (fun s : ℝ => Real.arcsin (s / R))
          ((1 / Real.sqrt (1 - (z / R) ^ 2)) * (1 / R)) z := by
        simpa only [Function.comp_def] using (Real.hasDerivAt_arcsin hsub1 hsub2).comp z hdiv_deriv
      have hterm2 := harcsin_deriv.const_mul (R ^ 2)
      have hsum := (hterm1.add hterm2).const_mul (1 / 2 : ℝ)
      convert hsum using 1
      dsimp only [g]
      have hsqrt_div : Real.sqrt (1 - (z / R) ^ 2) = Real.sqrt (R ^ 2 - z ^ 2) / R := by
        have hrew : 1 - (z / R) ^ 2 = (R ^ 2 - z ^ 2) / R ^ 2 := by field_simp [hR.ne']
        rw [hrew, Real.sqrt_div hpos.le, Real.sqrt_sq hR.le]
      rw [hsqrt_div]
      have hsne : Real.sqrt (R ^ 2 - z ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      have hsq_id : Real.sqrt (R ^ 2 - z ^ 2) ^ 2 = R ^ 2 - z ^ 2 := Real.sq_sqrt hpos.le
      field_simp [hsne, hR.ne']
      nlinarith [hsq_id]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun z hz => by rw [Set.uIcc_of_le hle_cn] at hz; exact hderiv z hz)
      (hg_cont.intervalIntegrable_of_Icc hle_cn)
    have hval : ∫ z in (-c n)..(c n), g z =
        c n * Real.sqrt (R ^ 2 - c n ^ 2) + R ^ 2 * Real.arcsin (c n / R) := by
      rw [hftc]
      dsimp only [G]
      rw [neg_sq, neg_div, Real.arcsin_neg]
      ring
    have hint : IntegrableOn g (Ioc (-c n) (c n)) volume :=
      hg_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self
    rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (ae_restrict_of_forall_mem measurableSet_Ioc fun z _ => Real.sqrt_nonneg _)]
    rw [← intervalIntegral.integral_of_le hle_cn, hval]
  have hiSup_eq : (fun z => (Ioo (-R) R).indicator (fun z => ENNReal.ofReal (g z)) z) =
      fun z => ⨆ n, (Ioo (-c n) (c n)).indicator (fun z => ENNReal.ofReal (g z)) z := by
    funext z
    by_cases hz : z ∈ Ioo (-R) R
    · rw [indicator_of_mem hz]
      have hex : ∃ n, |z| < c n := by
        have habs : |z| < R := abs_lt.mpr hz
        exact (hc_tendsto.eventually (Ioi_mem_nhds habs)).exists
      apply le_antisymm
      · obtain ⟨n, hn⟩ := hex
        have hmem : z ∈ Ioo (-c n) (c n) := abs_lt.mp hn
        calc ENNReal.ofReal (g z)
            = (Ioo (-c n) (c n)).indicator (fun z => ENNReal.ofReal (g z)) z :=
              (indicator_of_mem hmem (fun z => ENNReal.ofReal (g z))).symm
          _ ≤ ⨆ m, (Ioo (-c m) (c m)).indicator (fun z => ENNReal.ofReal (g z)) z :=
              le_iSup (fun m => (Ioo (-c m) (c m)).indicator (fun z => ENNReal.ofReal (g z)) z) n
      · refine iSup_le fun n => ?_
        by_cases hn : z ∈ Ioo (-c n) (c n)
        · rw [indicator_of_mem hn]
        · rw [indicator_of_notMem hn]; exact bot_le
    · rw [indicator_of_notMem hz]
      symm
      refine le_antisymm (iSup_le fun n => ?_) bot_le
      have hnot : z ∉ Ioo (-c n) (c n) := fun h =>
        hz ⟨by linarith [h.1, hc_lt n], h.2.trans (hc_lt n)⟩
      rw [indicator_of_notMem hnot]
  have hmono_ind : Monotone (fun n z => (Ioo (-c n) (c n)).indicator (fun z => ENNReal.ofReal (g z)) z) := by
    intro m n hmn z
    dsimp only
    by_cases hm : z ∈ Ioo (-c m) (c m)
    · have hn : z ∈ Ioo (-c n) (c n) := ⟨by linarith [hm.1, hc_mono hmn], hm.2.trans_le (hc_mono hmn)⟩
      rw [indicator_of_mem hm, indicator_of_mem hn]
    · rw [indicator_of_notMem hm]; exact bot_le
  rw [← lintegral_indicator measurableSet_Ioo, hiSup_eq,
    lintegral_iSup (fun n => hg_meas.indicator measurableSet_Ioo) hmono_ind]
  simp_rw [lintegral_indicator measurableSet_Ioo, hstep]
  have hlim : Tendsto (fun n => ENNReal.ofReal
      (c n * Real.sqrt (R ^ 2 - c n ^ 2) + R ^ 2 * Real.arcsin (c n / R))) atTop
      (𝓝 (ENNReal.ofReal (Real.pi * R ^ 2 / 2))) := by
    have hsq : Tendsto (fun n => R ^ 2 - c n ^ 2) atTop (𝓝 0) := by
      have h := (tendsto_const_nhds (x := R ^ 2)).sub (hc_tendsto.pow 2)
      rwa [sub_self] at h
    have hsqrt : Tendsto (fun n => Real.sqrt (R ^ 2 - c n ^ 2)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    have ht1 : Tendsto (fun n => c n * Real.sqrt (R ^ 2 - c n ^ 2)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hc_tendsto.mul hsqrt
    have hdiv : Tendsto (fun n => c n / R) atTop (𝓝 1) := by
      simpa only [div_self hR.ne'] using hc_tendsto.div_const R
    have ht2 : Tendsto (fun n => R ^ 2 * Real.arcsin (c n / R)) atTop (𝓝 (R ^ 2 * (Real.pi / 2))) := by
      simpa only [Function.comp_def, Real.arcsin_one] using
        (Real.continuous_arcsin.continuousAt.tendsto.comp hdiv).const_mul (R ^ 2)
    have hsum := ht1.add ht2
    rw [zero_add, show R ^ 2 * (Real.pi / 2) = Real.pi * R ^ 2 / 2 by ring] at hsum
    exact ENNReal.continuous_ofReal.continuousAt.tendsto.comp hsum
  have hmono_val : Monotone (fun n => ENNReal.ofReal
      (c n * Real.sqrt (R ^ 2 - c n ^ 2) + R ^ 2 * Real.arcsin (c n / R))) := by
    intro m n hmn
    dsimp only
    rw [← hstep m, ← hstep n]
    refine lintegral_mono_set (fun z hz => ⟨by linarith [hz.1, hc_mono hmn], hz.2.trans_le (hc_mono hmn)⟩)
  exact tendsto_nhds_unique (tendsto_atTop_iSup hmono_val) hlim

/-- Exact 3D lintegral `∫⁻_{openBall3 R} R / √(R² - ρ²) = π² R³`. -/
private lemma lintegral_volElem11 {R : ℝ} (hR : 0 < R) :
    ∫⁻ ξ in openBall3 R, ENNReal.ofReal (volElem11 R ξ) = ENNReal.ofReal (Real.pi ^ 2 * R ^ 3) := by
  have hmp := measurePreserving_e3.symm
  have hmeas_v : Measurable (fun ξ : Fin 3 → ℝ => ENNReal.ofReal (volElem11 R ξ)) := by
    unfold volElem11 rho2; fun_prop
  rw [← lintegral_indicator (measurableSet_openBall3 R)]
  rw [← hmp.lintegral_comp (hmeas_v.indicator (measurableSet_openBall3 R))]
  rw [Measure.volume_eq_prod, lintegral_prod]
  · have hinner : ∀ z : ℝ,
        ∫⁻ p : ℝ × ℝ, (openBall3 R).indicator (fun ξ => ENNReal.ofReal (volElem11 R ξ)) (e3.symm (z, p)) =
        (Ioo (-R) R).indicator (fun z => ENNReal.ofReal (2 * Real.pi * R * Real.sqrt (R ^ 2 - z ^ 2))) z := by
      intro z
      by_cases hz : z ∈ Ioo (-R) R
      · rw [indicator_of_mem hz]
        have hz2 : 0 < R ^ 2 - z ^ 2 := by nlinarith [hz.1, hz.2, hR]
        set a := Real.sqrt (R ^ 2 - z ^ 2)
        have ha_pos : 0 < a := Real.sqrt_pos.mpr hz2
        have ha_sq : a ^ 2 = R ^ 2 - z ^ 2 := Real.sq_sqrt hz2.le
        rw [← lintegral_comp_polarCoord_symm]
        have hbox : ∀ q : ℝ × ℝ,
            polarCoord.target.indicator
              (fun q => ENNReal.ofReal q.1 •
                (openBall3 R).indicator (fun ξ => ENNReal.ofReal (volElem11 R ξ))
                  (e3.symm (z, polarCoord.symm q))) q =
            (Ioo (0 : ℝ) a ×ˢ Ioo (-Real.pi) Real.pi).indicator
              (fun q => ENNReal.ofReal R * ENNReal.ofReal (q.1 / Real.sqrt (a ^ 2 - q.1 ^ 2))) q := by
          intro ⟨ρ, θ⟩
          by_cases ht : (ρ, θ) ∈ polarCoord.target
          · rw [indicator_of_mem ht]
            have hρ_pos : 0 < ρ := ht.1
            have hθ_mem : θ ∈ Ioo (-Real.pi) Real.pi := ht.2
            have hxy_sq : (polarCoord.symm (ρ, θ)).1 ^ 2 + (polarCoord.symm (ρ, θ)).2 ^ 2 = ρ ^ 2 := by
              simp only [polarCoord_symm_apply]
              nlinarith [Real.cos_sq_add_sin_sq θ]
            have hrho : rho2 (e3.symm (z, polarCoord.symm (ρ, θ))) = ρ ^ 2 + z ^ 2 := by
              simp only [rho2, (e3_symm_apply z _ _).1, (e3_symm_apply z _ _).2.1, (e3_symm_apply z _ _).2.2]
              linarith
            by_cases hρa : ρ < a
            · have hball : e3.symm (z, polarCoord.symm (ρ, θ)) ∈ openBall3 R := by
                simp only [openBall3, mem_ofPred_eq, hrho]
                have hρ2 : ρ ^ 2 < a ^ 2 := by nlinarith [hρ_pos, ha_pos, hρa]
                linarith
              have hbox_mem : (ρ, θ) ∈ Ioo (0 : ℝ) a ×ˢ Ioo (-Real.pi) Real.pi := ⟨⟨hρ_pos, hρa⟩, hθ_mem⟩
              rw [indicator_of_mem hball, indicator_of_mem hbox_mem]
              simp only [volElem11, hrho, smul_eq_mul]
              rw [show R ^ 2 - (ρ ^ 2 + z ^ 2) = a ^ 2 - ρ ^ 2 by linarith]
              rw [← ENNReal.ofReal_mul hρ_pos.le, ← ENNReal.ofReal_mul hR.le]
              congr 1; ring
            · have hnotball : e3.symm (z, polarCoord.symm (ρ, θ)) ∉ openBall3 R := by
                simp only [openBall3, mem_ofPred_eq, hrho, not_lt]
                have hρ2 : a ^ 2 ≤ ρ ^ 2 := by nlinarith [hρ_pos, ha_pos, not_lt.mp hρa]
                linarith
              have hnotbox : (ρ, θ) ∉ Ioo (0 : ℝ) a ×ˢ Ioo (-Real.pi) Real.pi := fun h => hρa h.1.2
              rw [indicator_of_notMem hnotball, smul_zero, indicator_of_notMem hnotbox]
          · have hnotbox : (ρ, θ) ∉ Ioo (0 : ℝ) a ×ˢ Ioo (-Real.pi) Real.pi := fun h =>
              ht ⟨h.1.1, h.2⟩
            rw [indicator_of_notMem ht, indicator_of_notMem hnotbox]
        rw [← lintegral_indicator polarCoord.open_target.measurableSet]
        simp_rw [hbox]
        rw [lintegral_indicator (measurableSet_Ioo.prod measurableSet_Ioo)]
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
        · simp_rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo]
          rw [lintegral_mul_const _ (by fun_prop), lintegral_const_mul _ (by fun_prop)]
          rw [lintegral_radial_sqrt ha_pos]
          rw [sub_neg_eq_add, ← two_mul, ← ENNReal.ofReal_mul hR.le,
            ← ENNReal.ofReal_mul (mul_nonneg hR.le ha_pos.le)]
          congr 1; ring
        · exact (show Measurable (fun q : ℝ × ℝ =>
            ENNReal.ofReal R * ENNReal.ofReal (q.1 / Real.sqrt (a ^ 2 - q.1 ^ 2))) by fun_prop).aemeasurable
      · rw [indicator_of_notMem hz]
        have hzero : ∀ p : ℝ × ℝ,
            (openBall3 R).indicator (fun ξ => ENNReal.ofReal (volElem11 R ξ)) (e3.symm (z, p)) = 0 := by
          intro ⟨u, v⟩
          have hnot : e3.symm (z, (u, v)) ∉ openBall3 R := by
            simp only [openBall3, mem_ofPred_eq, rho2, (e3_symm_apply z u v).1,
              (e3_symm_apply z u v).2.1, (e3_symm_apply z u v).2.2, not_lt]
            have hz2 : R ^ 2 ≤ z ^ 2 := by
              have : ¬ (|z| < R) := fun h => hz (abs_lt.mp h)
              nlinarith [sq_abs z, abs_nonneg z, hR, not_lt.mp this]
            nlinarith [sq_nonneg u, sq_nonneg v]
          exact indicator_of_notMem hnot _
        simp_rw [hzero, lintegral_zero]
    simp_rw [hinner]
    rw [lintegral_indicator measurableSet_Ioo]
    have hfactor : ∀ z : ℝ,
        ENNReal.ofReal (2 * Real.pi * R * Real.sqrt (R ^ 2 - z ^ 2)) =
        ENNReal.ofReal (2 * Real.pi * R) * ENNReal.ofReal (Real.sqrt (R ^ 2 - z ^ 2)) := fun z =>
      ENNReal.ofReal_mul (by positivity)
    simp_rw [hfactor]
    have hmeas_sc : Measurable (fun z : ℝ => ENNReal.ofReal (Real.sqrt (R ^ 2 - z ^ 2))) := by fun_prop
    rw [lintegral_const_mul (ENNReal.ofReal (2 * Real.pi * R)) hmeas_sc, lintegral_semicircle hR]
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  · exact ((hmeas_v.indicator (measurableSet_openBall3 R)).comp e3.symm.measurable).aemeasurable

theorem eqEllipticVolume152 : EqEllipticVolume152 := by
  intro R hR
  have hvol : (∫ ξ in openBall3 R, volElem11 R ξ) = Real.pi ^ 2 * R ^ 3 := by
    have hmeas : AEStronglyMeasurable (volElem11 R) (volume.restrict (openBall3 R)) := by
      have : Measurable (volElem11 R) := by unfold volElem11 rho2; fun_prop
      exact this.aestronglyMeasurable
    have hnn : 0 ≤ᵐ[volume.restrict (openBall3 R)] volElem11 R :=
      ae_of_all _ fun ξ => div_nonneg hR.le (Real.sqrt_nonneg _)
    rw [integral_eq_lintegral_of_nonneg_ae hnn hmeas, lintegral_volElem11 hR]
    exact ENNReal.toReal_ofReal (by positivity)
  refine ⟨fun ξ hξ => ?_, hvol, by rw [hvol]; ring⟩
  have hdet := det_gam11 ξ hξ
  refine ⟨hdet, ?_⟩
  rw [hdet, Real.sqrt_div (sq_nonneg R), Real.sqrt_sq hR.le]
  rfl

end EllipticVolume

end Einstein1917.Kosmologie
