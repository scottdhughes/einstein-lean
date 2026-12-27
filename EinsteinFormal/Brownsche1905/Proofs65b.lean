import EinsteinFormal.Brownsche1905.Statements65b
import EinsteinFormal.Brownsche1905.Proofs65

/-!
# Proof of leg 65b: the total displacement of the suspended particles (1905, p. 559)

Each mean square is the second moment of leg 65 (`eqMeanSqDisplacement1905`), carried over by the law of the displacement; the mean of
the sum is the sum of the means. `three_displacements_exist`: the product of three copies of the law on `ℝ³`, with the coordinates as
the displacements, meets the hypotheses.
-/

namespace Einstein1905.Brownsche

open MeasureTheory

private lemma brownianDensity_nonneg (D x t : ℝ) : 0 ≤ brownianDensity 1 D x t := by
  unfold brownianDensity
  positivity

private lemma measurable_ofReal_brownianDensity (D t : ℝ) :
    Measurable fun x : ℝ => ENNReal.ofReal (brownianDensity 1 D x t) := by
  unfold brownianDensity
  fun_prop

/-- The density with `n = 1` is integrable with integral 1 (a non-integrable function has integral 0). -/
private lemma integrable_brownianDensity {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    Integrable (fun x : ℝ => brownianDensity 1 D x t) ∧ ∫ x : ℝ, brownianDensity 1 D x t = 1 := by
  have h := (eqMeanSqDisplacement1905.1 1 D t hD ht).1
  refine ⟨?_, h⟩
  by_contra hn
  rw [integral_undef hn] at h
  exact zero_ne_one h

/-- The second moment of the law with density `brownianDensity 1 D · t`: `x²` is integrable, with integral `2Dt`. -/
private lemma sq_withDensity {D t : ℝ} (hD : 0 < D) (ht : 0 < t) :
    Integrable (fun x : ℝ => x ^ 2) (volume.withDensity fun x => ENNReal.ofReal (brownianDensity 1 D x t))
      ∧ ∫ x : ℝ, x ^ 2 ∂(volume.withDensity fun x => ENNReal.ofReal (brownianDensity 1 D x t)) = 2 * D * t := by
  have h := (eqMeanSqDisplacement1905.1 1 D t hD ht).2.1
  rw [mul_one] at h
  have hpos : 0 < 2 * D * t := by positivity
  have hfin : ∀ᵐ x : ℝ, ENNReal.ofReal (brownianDensity 1 D x t) < ⊤ :=
    Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  have hfn : (fun x : ℝ => (ENNReal.ofReal (brownianDensity 1 D x t)).toReal • x ^ 2)
      = fun x : ℝ => x ^ 2 * brownianDensity 1 D x t := by
    funext x
    rw [ENNReal.toReal_ofReal (brownianDensity_nonneg D x t), smul_eq_mul, mul_comm]
  constructor
  · rw [integrable_withDensity_iff_integrable_smul' (measurable_ofReal_brownianDensity D t) hfin, hfn]
    by_contra hn
    rw [integral_undef hn] at h
    exact hpos.ne h
  · rw [integral_withDensity_eq_integral_toReal_smul (measurable_ofReal_brownianDensity D t) hfin, hfn, h]

theorem eqTotalDisplacement1905 : EqTotalDisplacement1905 := by
  intro S _ μ X D t hD ht hX hlaw
  obtain ⟨hint, hval⟩ := sq_withDensity hD ht
  have hasm (i : Fin 3) : AEStronglyMeasurable (fun x : ℝ => x ^ 2) (μ.map (X i)) :=
    (measurable_id.pow_const 2).aestronglyMeasurable
  have hi (i : Fin 3) : Integrable (fun s => X i s ^ 2) μ := by
    have h : Integrable (fun x : ℝ => x ^ 2) (μ.map (X i)) := by
      rw [hlaw i]
      exact hint
    exact (integrable_map_measure (hasm i) (hX i)).mp h
  have hv (i : Fin 3) : ∫ s, X i s ^ 2 ∂μ = 2 * D * t := by
    rw [← integral_map (hX i) (hasm i) (f := fun x : ℝ => x ^ 2), hlaw i, hval]
  refine ⟨fun i => ⟨hi i, by rw [hv i]⟩, ?_⟩
  have h01 : Integrable (fun s => X 0 s ^ 2 + X 1 s ^ 2) μ := (hi 0).add (hi 1)
  have hsum : ∫ s, (X 0 s ^ 2 + X 1 s ^ 2 + X 2 s ^ 2) ∂μ = 2 * D * t * 3 := by
    rw [integral_add h01 (hi 2), integral_add (hi 0) (hi 1), hv 0, hv 1, hv 2]
    ring
  rw [hsum, Real.sqrt_mul (by positivity)]

/-- Control: the hypotheses of `EqTotalDisplacement1905` can be met, with a probability measure. -/
theorem three_displacements_exist (D t : ℝ) (hD : 0 < D) (ht : 0 < t) :
    ∃ (μ : Measure (Fin 3 → ℝ)), IsProbabilityMeasure μ ∧ ∀ i, AEMeasurable (fun s : Fin 3 → ℝ => s i) μ ∧
      μ.map (fun s => s i) = volume.withDensity (fun x => ENNReal.ofReal (brownianDensity 1 D x t)) := by
  obtain ⟨hint, h1⟩ := integrable_brownianDensity hD ht
  have : IsProbabilityMeasure (volume.withDensity fun x : ℝ => ENNReal.ofReal (brownianDensity 1 D x t)) :=
    ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall fun x => brownianDensity_nonneg D x t),
        h1, ENNReal.ofReal_one]⟩
  exact ⟨Measure.pi fun _ : Fin 3 => volume.withDensity fun x : ℝ => ENNReal.ofReal (brownianDensity 1 D x t),
    inferInstance, fun i => ⟨(measurable_pi_apply i).aemeasurable, (measurePreserving_eval _ i).map_eq⟩⟩

end Einstein1905.Brownsche
