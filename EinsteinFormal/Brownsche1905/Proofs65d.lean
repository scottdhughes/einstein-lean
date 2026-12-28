import EinsteinFormal.Brownsche1905.Statements65d
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Proofs of leg 65d: equal cells, the free energy and the osmotic pressure (1905, pp. 551–553)

* `eqEqualCells1905`: for independent, uniformly distributed positions the probability of a system of cells is the product of the
  ratios of their volumes to that of `V*`. Conversely, the integral `dB` is a multiple of the product of the volumes (`stateIntegral_eq_prod_mul`), so
  the law of the positions is the product of the uniform laws.
* `eqOsmotic1905`: the first part is algebra. The second is `eqOsmoticWall1905` with `G` and `E` fixed: a system of cells in two of the
  volumes then has the same integral for both, so `J` is constant.
* `eqOsmoticWall1905`: `stateIntegral_eq_prod_mul` for each position of the wall; two of the volumes share a cell, the smaller being
  open and not empty; the derivative of `lg (J(w) wⁿ)`; a function with derivative zero on an interval is constant.
* `wall_energy`: the coordinates of the centres of gravity as state variables, a box as `V*` and an energy `c·w`, the same for all states.

`stateIntegral_eq_prod_mul` rests on `restrict_eq_smul_volume`: a finite measure `m` on `n` positions that gives equal mass to equal
systems of small cells in the open set `V` is a multiple of the volume on `Vⁿ`. By Fubini, `m(A) · vol(B)` is the integral over `y` of
`m {x ∈ A | x + y ∈ B}`. For two systems `A`, `B` of small cells in `V` the sets `{x ∈ A | x + y ∈ B}` and `{x ∈ B | x − y ∈ A}` are
equal systems of cells, one moved by `y`, so `m(A) · vol(B) = m(B) · vol(A)`. The cells generate the Borel sets and are closed under
intersection, and `Vⁿ` is a countable union of systems of small cells.
-/

namespace Einstein1905.Brownsche

open MeasureTheory ProbabilityTheory Set Topology

/-- The volume of a box in space is the product of the lengths. -/
private lemma volume_box (t : Fin 3 → Set ℝ) (ht : ∀ j, MeasurableSet (t j)) :
    volume {x : EuclideanSpace ℝ (Fin 3) | ∀ j, x j ∈ t j} = ∏ j, volume (t j) := by
  have h : {x : EuclideanSpace ℝ (Fin 3) | ∀ j, x j ∈ t j} = WithLp.ofLp ⁻¹' univ.pi t := by ext x; simp
  rw [h, (PiLp.volume_preserving_ofLp (Fin 3)).measure_preimage (MeasurableSet.univ_pi ht).nullMeasurableSet, volume_pi_pi]

/-- The volume of a cell is the product of its edges, and 0 if one of them is negative. -/
private lemma volume_cell (a d : Fin 3 → ℝ) : volume (cell a d) = ∏ j, ENNReal.ofReal (d j) :=
  (volume_box (fun j => Ico (a j) (a j + d j)) fun _ => measurableSet_Ico).trans (by simp)

/-- The same in real numbers, for edges that are not negative. -/
private lemma volume_real_cell (a : Fin 3 → ℝ) {d : Fin 3 → ℝ} (hd : ∀ j, 0 ≤ d j) : volume.real (cell a d) = ∏ j, d j := by
  rw [measureReal_def, volume_cell, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun j _ => ENNReal.toReal_ofReal (hd j)

/-- A cell is a measurable set. -/
private lemma measurableSet_cell (a d : Fin 3 → ℝ) : MeasurableSet (cell a d) := by
  have h : cell a d = WithLp.ofLp ⁻¹' univ.pi fun j => Ico (a j) (a j + d j) := by ext x; simp [cell]
  rw [h]
  exact (MeasurableSet.univ_pi fun _ => measurableSet_Ico).preimage (WithLp.measurable_ofLp 2 _)

/-- The intersection of two cells is a cell. -/
private lemma cell_inter (a d a' d' : Fin 3 → ℝ) : cell a d ∩ cell a' d' =
    cell (fun j => max (a j) (a' j)) fun j => min (a j + d j) (a' j + d' j) - max (a j) (a' j) := by
  ext x
  simp only [cell, mem_inter_iff, mem_ofPred_eq, add_sub_cancel, max_le_iff, lt_min_iff, ← forall_and]
  exact forall_congr' fun j => by tauto

/-- The intersection of two cells is a cell with edges no longer than those of the first. -/
private lemma cell_inter' (a d a' d' : Fin 3 → ℝ) :
    ∃ a'' d'' : Fin 3 → ℝ, cell a d ∩ cell a' d' = cell a'' d'' ∧ ∀ j, d'' j ≤ d j :=
  ⟨_, _, cell_inter a d a' d', fun j => by linarith [min_le_left (a j + d j) (a' j + d' j), le_max_left (a j) (a' j)]⟩

/-- A cell with an edge that is not positive is empty. -/
private lemma cell_eq_empty {a d : Fin 3 → ℝ} {j : Fin 3} (h : d j ≤ 0) : cell a d = ∅ := by
  ext x
  simp only [cell, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_forall]
  exact ⟨j, fun hx => by linarith [hx.1, hx.2]⟩

/-- A cell moved by `y`. -/
private lemma add_mem_cell (x y : EuclideanSpace ℝ (Fin 3)) (a d : Fin 3 → ℝ) :
    x + y ∈ cell a d ↔ x ∈ cell (fun j => a j - y j) d := by
  refine forall_congr' fun j => ?_
  rw [PiLp.add_apply]
  constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]

/-- Each point of an open set has a neighbourhood that is a cell in the set, with edges less than `δ`. -/
private lemma exists_cell_nhds {V : Set (EuclideanSpace ℝ (Fin 3))} (hV : IsOpen V) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ V) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a d : Fin 3 → ℝ, (∀ j, 0 < d j ∧ d j < δ) ∧ cell a d ⊆ V ∧ cell a d ∈ 𝓝 x := by
  have hV' : IsOpen (WithLp.toLp 2 ⁻¹' V : Set (Fin 3 → ℝ)) := hV.preimage (PiLp.continuous_toLp 2 _)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hV' x.ofLp hx
  have hr0 : 0 < min ε δ / 3 := by positivity
  have hrε : min ε δ / 3 < ε := by have := min_le_left ε δ; linarith
  have hrδ : 2 * (min ε δ / 3) < δ := by have := min_le_right ε δ; linarith
  refine ⟨fun j => x j - min ε δ / 3, fun _ => 2 * (min ε δ / 3), fun _ => ⟨by positivity, hrδ⟩, fun z hz => ?_, ?_⟩
  · refine hball (a := z.ofLp) (Metric.mem_ball.2 ((dist_pi_lt_iff hε).2 fun j => ?_))
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [(hz j).1, (hz j).2]
  · refine Filter.mem_of_superset ((PiLp.continuous_ofLp 2 _).continuousAt.preimage_mem_nhds
      (Metric.ball_mem_nhds x.ofLp hr0)) fun z hz j => ?_
    have := (dist_pi_lt_iff hr0).1 hz j
    rw [Real.dist_eq, abs_lt] at this
    constructor <;> linarith [this.1, this.2]

/-- The cells, with the whole space, generate the Borel sets. -/
private lemma generateFrom_cells : (inferInstance : MeasurableSpace (EuclideanSpace ℝ (Fin 3))) =
    MeasurableSpace.generateFrom (insert univ (range fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => cell p.1 p.2)) := by
  refine le_antisymm ?_ (MeasurableSpace.generateFrom_le ?_)
  · rw [BorelSpace.measurable_eq (α := EuclideanSpace ℝ (Fin 3)), borel]
    refine MeasurableSpace.generateFrom_le fun U hU => ?_
    choose! a d _ hsub hnhds using fun x (hx : x ∈ U) => exists_cell_nhds hU hx one_pos
    obtain ⟨t, htU, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := fun x => cell (a x) (d x))
      fun x hx => mem_nhdsWithin_of_mem_nhds (hnhds x hx)
    rw [hcov.antisymm (iUnion₂_subset fun x hx => hsub x (htU hx))]
    exact MeasurableSet.biUnion htc fun x _ => MeasurableSpace.measurableSet_generateFrom (Or.inr ⟨(a x, d x), rfl⟩)
  · rintro s (rfl | ⟨p, rfl⟩)
    exacts [MeasurableSet.univ, measurableSet_cell _ _]

/-- Fubini with a translation: `m A · vol B` is the integral over `y` of `m {x ∈ A | x + y ∈ B}`. -/
private lemma measure_mul_volume {n : ℕ} (m : Measure (Fin n → EuclideanSpace ℝ (Fin 3))) [SFinite m]
    {A B : Set (Fin n → EuclideanSpace ℝ (Fin 3))} (hA : MeasurableSet A) (hB : MeasurableSet B) :
    m A * volume B = ∫⁻ y, m {x | x ∈ A ∧ x + y ∈ B} := by
  rw [← Measure.prod_prod, ← (measurePreserving_prod_add m volume).measure_preimage (hA.prod hB).nullMeasurableSet,
    Measure.prod_apply_symm ((measurePreserving_prod_add m volume).measurable (hA.prod hB))]
  rfl

/-- If `m` gives equal mass to equal systems of small cells in `V`, the masses of two such systems are as their volumes. -/
private lemma measure_cells_mul_volume {n : ℕ} (m : Measure (Fin n → EuclideanSpace ℝ (Fin 3))) [SFinite m]
    {V : Set (EuclideanSpace ℝ (Fin 3))} {δ : ℝ}
    (hm : ∀ a a' d : Fin n → Fin 3 → ℝ, (∀ i j, 0 < d i j ∧ d i j < δ) → (∀ i, cell (a i) (d i) ⊆ V ∧ cell (a' i) (d i) ⊆ V) →
      m (univ.pi fun i => cell (a i) (d i)) = m (univ.pi fun i => cell (a' i) (d i)))
    (a d b e : Fin n → Fin 3 → ℝ) (hd : ∀ i j, d i j < δ) (ha : ∀ i, cell (a i) (d i) ⊆ V) (hb : ∀ i, cell (b i) (e i) ⊆ V) :
    m (univ.pi fun i => cell (a i) (d i)) * volume (univ.pi fun i => cell (b i) (e i)) =
      m (univ.pi fun i => cell (b i) (e i)) * volume (univ.pi fun i => cell (a i) (d i)) := by
  have hmeas : ∀ a d : Fin n → Fin 3 → ℝ, MeasurableSet (univ.pi fun i => cell (a i) (d i)) := fun a d =>
    MeasurableSet.univ_pi fun i => measurableSet_cell _ _
  -- edges that are not positive give the empty set
  have hm' : ∀ a a' d : Fin n → Fin 3 → ℝ, (∀ i j, d i j < δ) → (∀ i, cell (a i) (d i) ⊆ V ∧ cell (a' i) (d i) ⊆ V) →
      m (univ.pi fun i => cell (a i) (d i)) = m (univ.pi fun i => cell (a' i) (d i)) := by
    intro a a' d hd hsub
    by_cases h : ∀ i j, 0 < d i j
    · exact hm a a' d (fun i j => ⟨h i j, hd i j⟩) hsub
    · push Not at h
      obtain ⟨i, j, hij⟩ := h
      rw [univ_pi_eq_empty (i := i) (cell_eq_empty hij), univ_pi_eq_empty (i := i) (cell_eq_empty hij)]
  have : (volume : Measure (Fin n → EuclideanSpace ℝ (Fin 3))).IsNegInvariant := Pi.isNegInvariant_volume
  rw [measure_mul_volume m (hmeas a d) (hmeas b e), measure_mul_volume m (hmeas b e) (hmeas a d),
    ← lintegral_neg_eq_self (μ := volume) fun y =>
      m {x | x ∈ univ.pi (fun i => cell (b i) (e i)) ∧ x + y ∈ univ.pi fun i => cell (a i) (d i)}]
  refine lintegral_congr fun y => ?_
  -- both sets are the system of cells `a₁`, `D`, the second moved by `y`
  choose a₁ D hcell hD using fun i => cell_inter' (a i) (d i) (fun j => b i j - y i j) (e i)
  have h1 : {x | x ∈ univ.pi (fun i => cell (a i) (d i)) ∧ x + y ∈ univ.pi fun i => cell (b i) (e i)} =
      univ.pi fun i => cell (a₁ i) (D i) := by
    ext x
    simp only [mem_ofPred_eq, mem_univ_pi, Pi.add_apply, add_mem_cell, ← hcell, mem_inter_iff, forall_and]
  have h2 : {x | x ∈ univ.pi (fun i => cell (b i) (e i)) ∧ x + -y ∈ univ.pi fun i => cell (a i) (d i)} =
      univ.pi fun i => cell (fun j => a₁ i j - (-y i) j) (D i) := by
    ext x
    simp only [mem_ofPred_eq, mem_univ_pi, ← add_mem_cell, ← hcell, mem_inter_iff, forall_and, Pi.add_apply, Pi.neg_apply,
      neg_add_cancel_right]
    exact and_comm
  rw [h1, h2]
  refine hm' _ _ D (fun i j => (hD i j).trans_lt (hd i j)) fun i => ⟨?_, fun z hz => hb i ?_⟩
  · rw [← hcell]
    exact inter_subset_left.trans (ha i)
  · rw [← add_mem_cell, ← hcell] at hz
    simpa using (add_mem_cell _ _ _ _).2 hz.2

/-- A finite measure that gives equal mass to equal systems of small cells in the open set `V` is a multiple of the volume on `Vⁿ`. -/
private lemma restrict_eq_smul_volume {n : ℕ} (m : Measure (Fin n → EuclideanSpace ℝ (Fin 3))) [IsFiniteMeasure m]
    {V : Set (EuclideanSpace ℝ (Fin 3))} (hV : IsOpen V) {δ : ℝ} (hδ : 0 < δ)
    (hm : ∀ a a' d : Fin n → Fin 3 → ℝ, (∀ i j, 0 < d i j ∧ d i j < δ) → (∀ i, cell (a i) (d i) ⊆ V ∧ cell (a' i) (d i) ⊆ V) →
      m (univ.pi fun i => cell (a i) (d i)) = m (univ.pi fun i => cell (a' i) (d i))) :
    ∃ J : ENNReal, m.restrict (univ.pi fun _ => V) = J • volume.restrict (univ.pi fun _ => V) := by
  by_cases hne : (univ.pi fun _ : Fin n => V).Nonempty
  swap
  · exact ⟨0, by rw [not_nonempty_iff_eq_empty.1 hne]; simp⟩
  -- a cell `α x`, `β x` about each point `x` of `V`, and the system of cells about a point `x₀` of `Vⁿ`
  choose! α β hβ hsub hnhds using fun x (hx : x ∈ V) => exists_cell_nhds hV hx hδ
  obtain ⟨x₀, hx₀⟩ := hne
  have hx₀ : ∀ i, x₀ i ∈ V := fun i => hx₀ i (mem_univ i)
  have hv0 : volume (univ.pi fun i => cell (α (x₀ i)) (β (x₀ i))) ≠ 0 := by
    simp only [volume_pi_pi, volume_cell]
    exact Finset.prod_ne_zero_iff.2 fun i _ => Finset.prod_ne_zero_iff.2 fun j _ => by simpa using (hβ _ (hx₀ i) j).1
  have hvt : volume (univ.pi fun i => cell (α (x₀ i)) (β (x₀ i))) ≠ ⊤ := by
    simp only [volume_pi_pi, volume_cell]
    exact ENNReal.prod_ne_top fun i _ => ENNReal.prod_ne_top fun j _ => ENNReal.ofReal_ne_top
  refine ⟨m (univ.pi fun i => cell (α (x₀ i)) (β (x₀ i))) * (volume (univ.pi fun i => cell (α (x₀ i)) (β (x₀ i))))⁻¹, ?_⟩
  set J := m (univ.pi fun i => cell (α (x₀ i)) (β (x₀ i))) * (volume (univ.pi fun i => cell (α (x₀ i)) (β (x₀ i))))⁻¹ with hJ
  have hbox : ∀ a d : Fin n → Fin 3 → ℝ, (∀ i j, d i j < δ) → (∀ i, cell (a i) (d i) ⊆ V) →
      m (univ.pi fun i => cell (a i) (d i)) = J * volume (univ.pi fun i => cell (a i) (d i)) := by
    intro a d hd ha
    rw [hJ, mul_right_comm, ← measure_cells_mul_volume m hm a d _ _ hd ha fun i => hsub _ (hx₀ i),
      ENNReal.mul_inv_cancel_right hv0 hvt]
  -- the two measures agree on each system of small cells in `V`
  have hQ : ∀ a d : Fin n → Fin 3 → ℝ, (∀ i j, d i j < δ) → (∀ i, cell (a i) (d i) ⊆ V) →
      m.restrict (univ.pi fun i => cell (a i) (d i)) = J • volume.restrict (univ.pi fun i => cell (a i) (d i)) := by
    intro a d hd ha
    refine ext_of_generate_finite _
      ((congrArg (fun m' => @MeasurableSpace.pi (Fin n) (fun _ => EuclideanSpace ℝ (Fin 3)) fun _ => m') generateFrom_cells).trans
        (generateFrom_pi_eq fun _ => ⟨fun _ => univ, fun _ => mem_insert _ _, iUnion_const _⟩))
      (IsPiSystem.pi fun _ => IsPiSystem.insert_univ ?_) ?_ ?_
    · rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩ -
      exact ⟨(_, _), (cell_inter p.1 p.2 q.1 q.2).symm⟩
    · rintro _ ⟨t, ht, rfl⟩
      have ht' : ∀ i, ∃ a' d' : Fin 3 → ℝ, cell (a i) (d i) ∩ t i = cell a' d' ∧ ∀ j, d' j ≤ d i j := by
        intro i
        rcases ht i (mem_univ i) with h | ⟨p, hp⟩
        · exact ⟨a i, d i, by rw [h, inter_univ], fun j => le_rfl⟩
        · rw [← hp]
          exact cell_inter' _ _ _ _
      choose a' d' hcell hd' using ht'
      have hmt : MeasurableSet (univ.pi t) := MeasurableSet.univ_pi fun i => by
        rcases ht i (mem_univ i) with h | ⟨p, hp⟩
        · rw [h]
          exact MeasurableSet.univ
        · rw [← hp]
          exact measurableSet_cell _ _
      rw [Measure.restrict_apply hmt, smul_apply, Measure.restrict_apply hmt, inter_comm, ← pi_inter_distrib, smul_eq_mul]
      simp only [hcell]
      refine hbox a' d' (fun i j => (hd' i j).trans_lt (hd i j)) fun i => ?_
      rw [← hcell]
      exact inter_subset_left.trans (ha i)
    · rw [Measure.restrict_apply_univ, smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
      exact hbox a d hd ha
  -- `Vⁿ` is a countable union of such systems
  obtain ⟨t, htV, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin
    (f := fun x : Fin n → EuclideanSpace ℝ (Fin 3) => univ.pi fun i => cell (α (x i)) (β (x i))) (s := univ.pi fun _ => V)
    fun x hx => mem_nhdsWithin_of_mem_nhds (set_pi_mem_nhds finite_univ fun i _ => hnhds _ (hx i (mem_univ i)))
  rw [hcov.antisymm (iUnion₂_subset fun x hx => pi_mono fun i _ => hsub _ (htV hx i (mem_univ i))), ← Measure.restrict_smul,
    Measure.restrict_biUnion_congr htc]
  intro x hx
  rw [Measure.restrict_smul]
  exact hQ _ _ (fun i j => (hβ _ (htV hx i (mem_univ i)) j).2) fun i => hsub _ (htV hx i (mem_univ i))

/-- For one position of the wall the integral over measurable regions in `V` is the product of their volumes, times one number. -/
private lemma stateIntegral_eq_prod_mul {l n : ℕ} {R T N : ℝ} {G : Set (Fin l → ℝ)} {E : (Fin l → ℝ) → ℝ}
    {X : Fin n → (Fin l → ℝ) → EuclideanSpace ℝ (Fin 3)} {V : Set (EuclideanSpace ℝ (Fin 3))} (h : WallPosition R T N G E X V) :
    ∃ J : ℝ, ∀ C : Fin n → Set (EuclideanSpace ℝ (Fin 3)), (∀ i, MeasurableSet (C i) ∧ C i ⊆ V) →
      stateIntegral R T N G E X C = (∏ i, volume.real (C i)) * J := by
  obtain ⟨hV, -, -, hX, hint, hB, δ, hδ, hcells⟩ := h
  have hXm : Measurable fun q i => X i q := measurable_pi_iff.2 hX
  have : IsFiniteMeasure ((volume.restrict {q | q ∈ G ∧ ∀ i, X i q ∈ V}).withDensity fun q =>
      ENNReal.ofReal (Real.exp (-(E q * N / (R * T))))) := isFiniteMeasure_withDensity_ofReal hint.2
  -- the measure `m` of a set of positions is the integral over the states in `G` with these positions, all in `V`
  set m := ((volume.restrict {q | q ∈ G ∧ ∀ i, X i q ∈ V}).withDensity fun q =>
    ENNReal.ofReal (Real.exp (-(E q * N / (R * T))))).map fun q i => X i q with hm
  have key : ∀ C : Fin n → Set (EuclideanSpace ℝ (Fin 3)), (∀ i, MeasurableSet (C i) ∧ C i ⊆ V) →
      m (univ.pi C) = ENNReal.ofReal (stateIntegral R T N G E X C) := by
    intro C hC
    have hCm : MeasurableSet (univ.pi C) := MeasurableSet.univ_pi fun i => (hC i).1
    have hset : (fun q i => X i q) ⁻¹' univ.pi C ∩ {q | q ∈ G ∧ ∀ i, X i q ∈ V} = {q | q ∈ G ∧ ∀ i, X i q ∈ C i} := by
      ext q
      simp only [mem_inter_iff, mem_preimage, mem_univ_pi, mem_ofPred_eq]
      exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, fun i => (hC i).2 (h.2 i)⟩⟩
    have hsub : {q | q ∈ G ∧ ∀ i, X i q ∈ C i} ⊆ {q | q ∈ G ∧ ∀ i, X i q ∈ V} := fun q hq => ⟨hq.1, fun i => (hC i).2 (hq.2 i)⟩
    rw [hm, Measure.map_apply hXm hCm, withDensity_apply _ (hXm hCm), Measure.restrict_restrict (hXm hCm), hset, stateIntegral,
      ofReal_integral_eq_lintegral_ofReal (hint.mono_set hsub) (ae_of_all _ fun q => (Real.exp_pos _).le)]
  obtain ⟨J, hJ⟩ := restrict_eq_smul_volume m hV hδ fun a a' d hd hsub => by
    rw [key _ fun i => ⟨measurableSet_cell _ _, (hsub i).1⟩, key _ fun i => ⟨measurableSet_cell _ _, (hsub i).2⟩,
      (div_left_inj₀ hB.ne').1 (hcells a a' d hd hsub)]
  refine ⟨J.toReal, fun C hC => ?_⟩
  have hCm : MeasurableSet (univ.pi C) := MeasurableSet.univ_pi fun i => (hC i).1
  have h1 : m (univ.pi C) = J * ∏ i, volume (C i) := by
    rw [← volume_pi_pi, ← inter_eq_self_of_subset_left (pi_mono fun i _ => (hC i).2), ← Measure.restrict_apply hCm, hJ, smul_apply,
      Measure.restrict_apply hCm, smul_eq_mul]
  have h0 : 0 ≤ stateIntegral R T N G E X C := integral_nonneg fun q => (Real.exp_pos _).le
  rw [← ENNReal.toReal_ofReal h0, ← key C hC, h1, ENNReal.toReal_mul, ENNReal.toReal_prod, mul_comm]
  rfl

theorem eqOsmoticWall1905 : EqOsmoticWall1905 := by
  intro l n R T N v₁ v₂ G E X V J hR hT hN hv₁ _ hW hmono hBJ
  have hpos : ∀ w ∈ Ioo v₁ v₂, 0 < w := fun w hw => hv₁.trans_lt hw.1
  have hJpos : ∀ w ∈ Ioo v₁ v₂, 0 < J w := fun w hw =>
    (mul_pos_iff_of_pos_right (pow_pos (hpos w hw) n)).1 (hBJ w hw ▸ (hW w hw).2.2.2.2.2.2.1)
  have hk : R * T / N ≠ 0 := by positivity
  -- for each position of the wall `J` is the same for all regions
  have h1 : ∀ w ∈ Ioo v₁ v₂, ∀ C : Fin n → Set (EuclideanSpace ℝ (Fin 3)), (∀ i, MeasurableSet (C i) ∧ C i ⊆ V w) →
      stateIntegral R T N (G w) (E w) X C = (∏ i, volume.real (C i)) * J w := by
    intro w hw C hC
    obtain ⟨J', hJ'⟩ := stateIntegral_eq_prod_mul (hW w hw).2
    have hV := hJ' (fun _ => V w) fun _ => ⟨(hW w hw).2.1.measurableSet, subset_rfl⟩
    rw [hBJ w hw, Finset.prod_const, Finset.card_univ, Fintype.card_fin, measureReal_def, (hW w hw).1,
      ENNReal.toReal_ofReal (hpos w hw).le, mul_comm] at hV
    rw [hJ' C hC, mul_left_cancel₀ (pow_ne_zero n (hpos w hw).ne') hV]
  -- the derivative of the free energy
  have h2 : ∀ w ∈ Ioo v₁ v₂, DifferentiableAt ℝ J w →
      -deriv (fun u => freeEnergy R T N (stateIntegral R T N (G u) (E u) X (fun _ => V u))) w =
        R * T / N * (n / w + deriv J w / J w) ∧
      (-deriv (fun u => freeEnergy R T N (stateIntegral R T N (G u) (E u) X (fun _ => V u))) w =
        osmoticPressure R T N (n / w) ↔ deriv J w = 0) := by
    intro w hw hd
    have hF : HasDerivAt (fun u => freeEnergy R T N (stateIntegral R T N (G u) (E u) X (fun _ => V u)))
        (-(R * T / N) * (deriv J w / J w + n * w⁻¹)) w := by
      have h : HasDerivAt (fun u => -(R * T / N) * (Real.log (J u) + n * Real.log u))
          (-(R * T / N) * (deriv J w / J w + n * w⁻¹)) w :=
        ((hd.hasDerivAt.log (hJpos w hw).ne').add ((Real.hasDerivAt_log (hpos w hw).ne').const_mul (n : ℝ))).const_mul _
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [Ioo_mem_nhds hw.1 hw.2] with u hu
      rw [hBJ u hu, freeEnergy, Real.log_mul (hJpos u hu).ne' (pow_ne_zero n (hpos u hu).ne'), Real.log_pow]
    have e : -(-(R * T / N) * (deriv J w / J w + n * w⁻¹)) = R * T / N * (n / w + deriv J w / J w) := by ring
    rw [hF.deriv, e, osmoticPressure]
    refine ⟨rfl, fun h => ?_, fun h => by rw [h, zero_div, add_zero]⟩
    have := mul_left_cancel₀ hk h
    exact (div_eq_zero_iff.1 (by linarith)).resolve_right (hJpos w hw).ne'
  refine ⟨h1, h2, ⟨fun hc w hw w' hw' => ?_, fun hJ w hw w' hw' a d _ hsub => ?_⟩, fun hJ w hw => ?_, fun h w hw w' hw' => ?_⟩
  · -- a cell in the smaller of the two volumes
    have hu : min w w' ∈ Ioo v₁ v₂ := by rcases min_choice w w' with h | h <;> rw [h] <;> assumption
    obtain ⟨x, hx⟩ : (V (min w w')).Nonempty := nonempty_of_measure_ne_zero (μ := volume) (by
      rw [(hW _ hu).1]
      exact (ENNReal.ofReal_pos.2 (hpos _ hu)).ne')
    obtain ⟨a, d, hd, hsub, -⟩ := exists_cell_nhds (hW _ hu).2.1 hx one_pos
    have h := hc w hw w' hw' (fun _ => a) (fun _ => d) (fun _ j => (hd j).1) fun _ =>
      hsub.trans (subset_inter (hmono _ hu w hw (min_le_left _ _)) (hmono _ hu w' hw' (min_le_right _ _)))
    rw [h1 w hw _ fun _ => ⟨measurableSet_cell _ _, hsub.trans (hmono _ hu w hw (min_le_left _ _))⟩,
      h1 w' hw' _ fun _ => ⟨measurableSet_cell _ _, hsub.trans (hmono _ hu w' hw' (min_le_right _ _))⟩] at h
    refine mul_left_cancel₀ (Finset.prod_ne_zero_iff.2 fun _ _ => ?_) h
    rw [volume_real_cell a fun j => (hd j).1.le]
    exact Finset.prod_ne_zero_iff.2 fun j _ => (hd j).1.ne'
  · rw [h1 w hw _ fun i => ⟨measurableSet_cell _ _, (hsub i).trans inter_subset_left⟩,
      h1 w' hw' _ fun i => ⟨measurableSet_cell _ _, (hsub i).trans inter_subset_right⟩, hJ w hw w' hw']
  · have hd : HasDerivAt J 0 w := (hasDerivAt_const w (J w)).congr_of_eventuallyEq (by
      filter_upwards [Ioo_mem_nhds hw.1 hw.2] with u hu using hJ u hu w hw)
    exact ⟨hd.differentiableAt, (h2 w hw hd.differentiableAt).2.2 hd.deriv⟩
  · exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo (fun u hu => (h u hu).1.differentiableWithinAt)
      (fun u hu => (h2 u hu (h u hu).1).2.1 (h u hu).2) hw hw'

theorem eqOsmotic1905 : EqOsmotic1905 := by
  refine ⟨fun l D E R T N κ U S hR hT hN hκ hS => ?_, fun l n R T N v₁ v₂ G E X V hR hT hN hv₁ hv hW hmono => ?_⟩
  · have h2 : 2 * κ = R / N := eq_div_of_mul_eq hN.ne' hκ
    have he : (fun q => Real.exp (-(E q / (2 * κ * T)))) = fun q => Real.exp (-(E q * N / (R * T))) := by
      funext q
      rw [h2]
      congr 2
      field_simp
    rw [hS, he, h2, freeEnergy]
    constructor <;> field_simp <;> ring
  · have hpos : ∀ w ∈ Ioo v₁ v₂, 0 < w := fun w hw => hv₁.trans_lt hw.1
    obtain ⟨h1, -, h3, h4⟩ := eqOsmoticWall1905 l n R T N v₁ v₂ (fun _ => G) (fun _ => E) X V
      (fun w => stateIntegral R T N G E X (fun _ => V w) / w ^ n) hR hT hN hv₁ hv hW hmono
      fun w hw => (div_mul_cancel₀ _ (pow_ne_zero n (hpos w hw).ne')).symm
    -- `G` and `E` do not depend on the wall, so `J` is constant: its value in the middle of the interval
    have hJ := h3.1 fun _ _ _ _ _ _ _ _ => rfl
    have hm : (v₁ + v₂) / 2 ∈ Ioo v₁ v₂ := ⟨by linarith, by linarith⟩
    have hJ0 := div_pos (hW _ hm).2.2.2.2.2.2.1 (pow_pos (hpos _ hm) n)
    refine ⟨_, hJ0, fun w hw => ?_⟩
    have hB : stateIntegral R T N G E X (fun _ => V w) =
        stateIntegral R T N G E X (fun _ => V ((v₁ + v₂) / 2)) / ((v₁ + v₂) / 2) ^ n * w ^ n := by
      rw [← hJ w hw _ hm, div_mul_cancel₀ _ (pow_ne_zero n (hpos w hw).ne')]
    refine ⟨fun C hC => by rw [h1 w hw C hC, hJ w hw _ hm], hB, ?_, ?_, by rw [osmoticPressure]; ring⟩
    · rw [hB, freeEnergy, Real.log_mul hJ0.ne' (pow_ne_zero n (hpos w hw).ne'), Real.log_pow]
    · rw [((h4.1 hJ) w hw).2, osmoticPressure]
      ring

theorem eqEqualCells1905 : EqEqualCells1905 := by
  intro l n R T N G E X V P _ _ _ _ hV hVt hG hE hX hint hB hP
  have hXm : Measurable fun q i => X i q := measurable_pi_iff.2 hX
  constructor
  · intro hcells
    obtain ⟨J, hJ⟩ := stateIntegral_eq_prod_mul ⟨hV, hG, hE, hX, hint, hB, hcells⟩
    have hBJ := hJ (fun _ => V) fun _ => ⟨hV.measurableSet, subset_rfl⟩
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hBJ
    have hne := hBJ ▸ hB.ne'
    -- the law of the positions is the product of the uniform laws
    have hlaw : P.map (fun q i => X i q) = Measure.pi fun _ => volume[|V] := by
      refine (Measure.pi_eq fun s hs => ?_).symm
      have hsm : MeasurableSet (univ.pi s) := MeasurableSet.univ_pi hs
      have hset : (fun q i => X i q) ⁻¹' univ.pi s ∩ {q | q ∈ G ∧ ∀ i, X i q ∈ V} = {q | q ∈ G ∧ ∀ i, X i q ∈ V ∩ s i} := by
        ext q
        simp only [mem_inter_iff, mem_preimage, mem_univ_pi, mem_ofPred_eq]
        exact ⟨fun h => ⟨h.2.1, fun i => ⟨h.2.2 i, h.1 i⟩⟩, fun h => ⟨fun i => (h.2 i).2, h.1, fun i => (h.2 i).1⟩⟩
      have hreal : P.real ((fun q i => X i q) ⁻¹' univ.pi s) = ∏ i, (volume[|V] (s i)).toReal := by
        rw [hP _ (hXm hsm), hset]
        change stateIntegral R T N G E X (fun i => V ∩ s i) / _ = _
        rw [hJ _ fun i => ⟨hV.measurableSet.inter (hs i), inter_subset_left⟩, hBJ]
        simp only [cond_apply hV.measurableSet, ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, inv_pow]
        have := (mul_ne_zero_iff.1 hne).1
        have := (mul_ne_zero_iff.1 hne).2
        field_simp
      rw [Measure.map_apply hXm hsm, ← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def, hreal, ← ENNReal.toReal_prod,
        ENNReal.ofReal_toReal]
      exact ENNReal.prod_ne_top fun i _ => measure_ne_top _ _
    have hmarg : ∀ i, P.map (X i) = volume[|V] := by
      intro i
      have h0 : volume V ≠ 0 := by
        intro h
        refine hne ?_
        rw [measureReal_def, h, ENNReal.toReal_zero, zero_pow i.pos.ne', zero_mul]
      have : IsProbabilityMeasure (volume[|V]) := cond_isProbabilityMeasure_of_finite h0 hVt
      have e : P.map (X i) = (P.map fun q i => X i q).map fun x => x i := by
        rw [Measure.map_map (measurable_pi_apply i) hXm]
        rfl
      rw [e, hlaw]
      exact (measurePreserving_eval (fun _ => volume[|V]) i).map_eq
    refine ⟨(iIndepFun_iff_map_fun_eq_pi_map fun i => (hX i).aemeasurable).2 ?_, hmarg⟩
    rw [hlaw]
    exact congrArg Measure.pi (funext fun i => (hmarg i).symm)
  · rintro ⟨hind, hlaw⟩
    refine ⟨1, one_pos, fun a a' d _ hsub => ?_⟩
    -- the probability of a system of cells in `V` is the product of the ratios of their volumes to that of `V`
    have key : ∀ a : Fin n → Fin 3 → ℝ, (∀ i, cell (a i) (d i) ⊆ V) →
        stateIntegral R T N G E X (fun i => cell (a i) (d i)) / stateIntegral R T N G E X (fun _ => V) =
          ∏ i, ((volume V)⁻¹ * ∏ j, ENNReal.ofReal (d i j)).toReal := by
      intro a ha
      have hA : {q | ∀ i, X i q ∈ cell (a i) (d i)} = ⋂ i ∈ (Finset.univ : Finset (Fin n)), X i ⁻¹' cell (a i) (d i) := by
        ext q
        simp
      have hAm : MeasurableSet {q | ∀ i, X i q ∈ cell (a i) (d i)} := by
        rw [hA]
        exact MeasurableSet.biInter (Finset.univ : Finset (Fin n)).countable_toSet fun i _ => hX i (measurableSet_cell _ _)
      have hset : {q | ∀ i, X i q ∈ cell (a i) (d i)} ∩ {q | q ∈ G ∧ ∀ i, X i q ∈ V} =
          {q | q ∈ G ∧ ∀ i, X i q ∈ cell (a i) (d i)} := by
        ext q
        simp only [mem_inter_iff, mem_ofPred_eq]
        exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, fun i => ha i (h.2 i)⟩⟩
      have h := hP _ hAm
      rw [hset] at h
      rw [stateIntegral, ← h, measureReal_def, hA, hind.measure_inter_preimage_eq_mul Finset.univ fun i _ => measurableSet_cell _ _,
        ENNReal.toReal_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      rw [← Measure.map_apply (hX i) (measurableSet_cell _ _), hlaw i, cond_apply hV.measurableSet,
        inter_eq_self_of_subset_right (ha i), volume_cell]
    rw [key a fun i => (hsub i).1, key a' fun i => (hsub i).2]

/-- The centres of gravity as the state variables: the `i`-th centre has the coordinates `(i, 0)`, `(i, 1)`, `(i, 2)` of the state. -/
def wallCentres (n : ℕ) (i : Fin n) (q : Fin (n * 3) → ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun j => q (finProdFinEquiv (i, j))

/-- The open box `0 < x < 1`, `0 < y < 1`, `0 < z < w`, for `w > 0` of volume `w`. -/
def wallBox (w : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) := {x | 0 < x 0 ∧ x 0 < 1 ∧ 0 < x 1 ∧ x 1 < 1 ∧ 0 < x 2 ∧ x 2 < w}

/-- `wallBox w` as a product of intervals. -/
private lemma wallBox_eq (w : ℝ) : wallBox w = {x | ∀ j, x j ∈ (![Ioo 0 1, Ioo 0 1, Ioo 0 w] : Fin 3 → Set ℝ) j} := by
  ext x
  simp [wallBox, Fin.forall_fin_succ, and_assoc]

/-- In the example the volume of the states with the centres of gravity in given boxes is the product of the lengths. -/
private lemma volume_wallStates (n : ℕ) (t : Fin n → Fin 3 → Set ℝ) :
    volume {q : Fin (n * 3) → ℝ | q ∈ univ ∧ ∀ i, wallCentres n i q ∈ {x : EuclideanSpace ℝ (Fin 3) | ∀ j, x j ∈ t i j}} =
      ∏ i, ∏ j, volume (t i j) := by
  have h : {q : Fin (n * 3) → ℝ | q ∈ univ ∧ ∀ i, wallCentres n i q ∈ {x : EuclideanSpace ℝ (Fin 3) | ∀ j, x j ∈ t i j}} =
      univ.pi fun k => t (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
    ext q
    simp only [mem_ofPred_eq, mem_univ, true_and, mem_univ_pi, wallCentres]
    refine ⟨fun h k => ?_, fun h i j => by simpa using h (finProdFinEquiv (i, j))⟩
    have := h (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
    rwa [Prod.mk.eta, Equiv.apply_symm_apply] at this
  rw [h, volume_pi_pi, Equiv.prod_comp finProdFinEquiv.symm fun p : Fin n × Fin 3 => volume (t p.1 p.2), Fintype.prod_prod_type]

/-- In the example the integral over boxes is the constant `e^{−EN/(RT)}` times the product of the lengths. -/
private lemma stateIntegral_wall (n : ℕ) (R T N κ : ℝ) (t : Fin n → Fin 3 → Set ℝ) :
    stateIntegral R T N univ (fun _ => κ) (wallCentres n) (fun i => {x | ∀ j, x j ∈ t i j}) =
      Real.exp (-(κ * N / (R * T))) * ∏ i, ∏ j, volume.real (t i j) := by
  rw [stateIntegral, setIntegral_const, measureReal_def, volume_wallStates, smul_eq_mul, mul_comm]
  simp only [ENNReal.toReal_prod, measureReal_def]

/-- An energy that depends on the position of the wall. The state variables are the coordinates of the `n` centres of gravity
(`wallCentres`), there are no further conditions, `V*` is the box `0 < x < 1`, `0 < y < 1`, `0 < z < w` (`wallBox`), and when its size
is `w` the energy is `c·w` for every state. The conditions of `EqOsmoticWall1905` hold for all `w > 0`, with `J(w) = e^{−cwN/(RT)}`, and
`−∂F/∂V*` is the osmotic pressure of § 1 less `c`: the equal probabilities at each position of the wall do not fix the pressure. For
`c = 0` the energy does not depend on the wall, so the hypotheses of `EqOsmotic1905` can be met. -/
theorem wall_energy (n : ℕ) {R T N : ℝ} (c : ℝ) (hR : 0 < R) (hT : 0 < T) (hN : 0 < N) :
    (∀ w > 0, volume (wallBox w) = ENNReal.ofReal w ∧ WallPosition R T N univ (fun _ => c * w) (wallCentres n) (wallBox w)) ∧
    (∀ w w' : ℝ, 0 < w → w ≤ w' → wallBox w ⊆ wallBox w') ∧
    ∀ w > 0,
      stateIntegral R T N univ (fun _ => c * w) (wallCentres n) (fun _ => wallBox w) = Real.exp (-(c * w * N / (R * T))) * w ^ n ∧
      -deriv (fun u => freeEnergy R T N (stateIntegral R T N univ (fun _ => c * u) (wallCentres n) fun _ => wallBox u)) w =
        osmoticPressure R T N (n / w) - c := by
  have hB : ∀ w > 0, stateIntegral R T N univ (fun _ => c * w) (wallCentres n) (fun _ => wallBox w) =
      Real.exp (-(c * w * N / (R * T))) * w ^ n := by
    intro w hw
    rw [wallBox_eq, stateIntegral_wall]
    simp [Fin.prod_univ_three, measureReal_def, hw.le]
  refine ⟨fun w hw => ⟨?_, ?_, MeasurableSet.univ, measurable_const, fun i => ?_, ?_, by rw [hB w hw]; positivity, 1, one_pos,
    fun a a' d hd _ => ?_⟩, fun w w' _ hww x hx => ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1, hx.2.2.2.2.2.trans_le hww⟩,
    fun w hw => ⟨hB w hw, ?_⟩⟩
  · rw [wallBox_eq, volume_box _ fun j => by fin_cases j <;> exact measurableSet_Ioo]
    simp [Fin.prod_univ_three]
  · have hc : ∀ j : Fin 3, Continuous fun x : EuclideanSpace ℝ (Fin 3) => x j := fun j =>
      (continuous_apply j).comp (PiLp.continuous_ofLp 2 _)
    exact (isOpen_lt continuous_const (hc 0)).and <| (isOpen_lt (hc 0) continuous_const).and <|
      (isOpen_lt continuous_const (hc 1)).and <| (isOpen_lt (hc 1) continuous_const).and <|
      (isOpen_lt continuous_const (hc 2)).and (isOpen_lt (hc 2) continuous_const)
  · exact (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun j => measurable_pi_apply _)
  · refine integrableOn_const ?_
    rw [wallBox_eq, volume_wallStates]
    simp [Fin.prod_univ_three]
  · -- the integral over a system of cells does not depend on its position
    have h : ∀ a : Fin n → Fin 3 → ℝ, stateIntegral R T N univ (fun _ => c * w) (wallCentres n) (fun i => cell (a i) (d i)) =
        Real.exp (-(c * w * N / (R * T))) * ∏ i, ∏ j, d i j := by
      intro a
      rw [show (fun i => cell (a i) (d i)) = fun i => {x | ∀ j, x j ∈ Ico (a i j) (a i j + d i j)} from rfl, stateIntegral_wall]
      simp [measureReal_def, (hd _ _).1.le]
    rw [h a, h a']
  · have hF : HasDerivAt (fun u => freeEnergy R T N (stateIntegral R T N univ (fun _ => c * u) (wallCentres n) fun _ => wallBox u))
        (-(R * T / N) * (-(c * 1 * N / (R * T)) + n * w⁻¹)) w := by
      have h : HasDerivAt (fun u => -(R * T / N) * (-(c * u * N / (R * T)) + n * Real.log u))
          (-(R * T / N) * (-(c * 1 * N / (R * T)) + n * w⁻¹)) w :=
        (((((hasDerivAt_id w).const_mul c).mul_const N).div_const (R * T)).neg.add
          ((Real.hasDerivAt_log hw.ne').const_mul (n : ℝ))).const_mul _
      refine h.congr_of_eventuallyEq ?_
      filter_upwards [lt_mem_nhds hw] with u hu
      rw [hB u hu, freeEnergy, Real.log_mul (Real.exp_pos _).ne' (pow_ne_zero n hu.ne'), Real.log_exp, Real.log_pow]
    rw [hF.deriv, osmoticPressure]
    field_simp
    ring

end Einstein1905.Brownsche
