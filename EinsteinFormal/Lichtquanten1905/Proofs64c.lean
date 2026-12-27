import EinsteinFormal.Lichtquanten1905.Statements64c
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Proofs of leg 64c: N from the constants of Planck's formula, and the gas law (1905, pp. 136–137, 141–142)

* `eqAvogadroPlanck1905`: with `u = βν/T` the ratio of Planck's formula to its limit is `u/(e^u − 1)`, which differs from 1 by at most `u`
  for `0 < u ≤ 1`.
* `avogadro_printed_alpha`: with the printed exponent `−56` the formula of p. 137 gives `6,17·10²²` for the `R` and `L` used, and not the
  printed `N` for any `R` up to `8,4·10⁷` and `L` from `2,9·10¹⁰`.
* `eqGasLaw1905`: the product rule for independent events, and the derivative of the logarithm.
* `gas_footnote_printed`: the last member of the first display of the footnote on p. 142, `R (n/N) dv/v`, is `T dS` only for `T = 1`,
  if `R`, `n`, `N` are positive.
* `independent_positions_exist`: for every such `B` and `n` there are positions as in `EqGasLaw1905`.
-/

namespace Einstein1905.Lichtquanten

open MeasureTheory ProbabilityTheory

/-- `u/(e^u − 1)` differs from 1 by at most `u`, for `0 < u ≤ 1`. -/
private lemma ratio_bound {u : ℝ} (h0 : 0 < u) (h1 : u ≤ 1) : |u / (Real.exp u - 1) - 1| ≤ u := by
  have hlow : u + 1 < Real.exp u := Real.add_one_lt_exp h0.ne'
  have hup : Real.exp u - 1 - u ≤ u ^ 2 :=
    (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le (by rwa [abs_of_pos h0]))
  have hp : 0 < Real.exp u - 1 := by linarith
  rw [abs_le]
  constructor
  · rw [neg_le_sub_iff_le_add, ← sub_le_iff_le_add, le_div_iff₀ hp]; nlinarith
  · have : u / (Real.exp u - 1) ≤ 1 := by rw [div_le_one hp]; linarith
    linarith

private lemma planck_ratio {α β T ν : ℝ} (hα : 0 < α) (hβ : 0 < β) (hT : 0 < T) (hν : 0 < ν) :
    planckDensity α β T ν / (α / β * ν ^ 2 * T) = β * ν / T / (Real.exp (β * ν / T) - 1) := by
  have hp : Real.exp (β * ν / T) - 1 ≠ 0 := by
    have := Real.add_one_lt_exp (x := β * ν / T) (by positivity)
    have h' : 0 < β * ν / T := by positivity
    linarith
  unfold planckDensity
  field_simp

private lemma planck_limit {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℝ, ∀ T ν : ℝ, 0 < T → 0 < ν → M < T / ν → |planckDensity α β T ν / (α / β * ν ^ 2 * T) - 1| < ε := by
  have hm : 0 < min ε 1 := lt_min hε one_pos
  refine ⟨β / min ε 1, fun T ν hT hν h => ?_⟩
  have hu : β * ν / T < min ε 1 := by
    rw [div_lt_div_iff₀ hm hν] at h
    rw [div_lt_iff₀ hT]; linarith
  rw [planck_ratio hα hβ hT hν]
  exact (ratio_bound (by positivity) (hu.le.trans (min_le_right _ _))).trans_lt (hu.trans_le (min_le_left _ _))

theorem eqAvogadroPlanck1905 : EqAvogadroPlanck1905 := by
  refine ⟨fun α β hα hβ ε hε => planck_limit hα hβ hε, ?_, ?_⟩
  · intro R N L α β hR hN hL hα hβ
    have hc : 0 < R / N * (8 * Real.pi / L ^ 3) := by positivity
    have hr : ∀ T ν : ℝ, 0 < T → 0 < ν → planckDensity α β T ν / rayleighJeansDensity R N L T ν
        = planckDensity α β T ν / (α / β * ν ^ 2 * T) * (α / β / (R / N * (8 * Real.pi / L ^ 3))) := by
      intro T ν hT hν
      unfold rayleighJeansDensity
      field_simp
    refine ⟨⟨fun h => ?_, fun h ε hε => ?_⟩, ?_⟩
    · set κ := α / β / (R / N * (8 * Real.pi / L ^ 3)) with hκ
      have hκ0 : 0 < κ := by positivity
      have key : ∀ ε > 0, |κ - 1| ≤ ε * (1 + κ) := by
        intro ε hε
        obtain ⟨M₁, h₁⟩ := h ε hε
        obtain ⟨M₂, h₂⟩ := planck_limit hα hβ hε
        have hT : 0 < max (max M₁ M₂) 0 + 1 := by positivity
        have a₁ := h₁ _ 1 hT one_pos (by rw [div_one]; linarith [le_max_left (max M₁ M₂) 0, le_max_left M₁ M₂])
        have a₂ := h₂ _ 1 hT one_pos (by rw [div_one]; linarith [le_max_left (max M₁ M₂) 0, le_max_right M₁ M₂])
        rw [hr _ _ hT one_pos] at a₁
        rw [abs_lt] at a₁ a₂
        rw [abs_le]
        constructor <;> nlinarith
      have h1 : κ = 1 := by
        by_contra hne
        have hpos : 0 < |κ - 1| := abs_pos.2 (sub_ne_zero.2 hne)
        have := key (|κ - 1| / (2 * (1 + κ))) (by positivity)
        rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (by positivity)] at this
        linarith
      rw [hκ, div_eq_one_iff_eq hc.ne'] at h1
      exact h1.symm
    · obtain ⟨M, hM⟩ := planck_limit hα hβ hε
      refine ⟨M, fun T ν hT hν hlt => ?_⟩
      rw [hr T ν hT hν, h, div_self (by positivity), mul_one]
      exact hM T ν hT hν hlt
    · constructor
      · intro h
        field_simp at h ⊢
        linarith
      · intro h
        rw [h]; field_simp
  · intro N hN
    have h1 := Real.pi_gt_d4
    have h2 := Real.pi_lt_d4
    have hN' : N = Real.pi * (4.866e-11 / 6.10e-57 * (8 * 8.31e7 / 3e10 ^ 3)) := by rw [hN]; ring
    have b1 : (6.169e23 : ℝ) < N := by rw [hN']; norm_num at h1 ⊢; linarith
    have b2 : N < (6.172e23 : ℝ) := by rw [hN']; norm_num at h2 ⊢; linarith
    have hp : 0 < N := lt_trans (by norm_num) b1
    refine ⟨by rw [abs_lt]; constructor <;> norm_num at b1 b2 ⊢ <;> linarith, ?_⟩
    rw [abs_lt]
    constructor
    · rw [lt_sub_iff_add_lt, lt_div_iff₀ hp]; norm_num at b2 ⊢; linarith
    · rw [sub_lt_iff_lt_add, div_lt_iff₀ hp]; norm_num at b1 ⊢; linarith

/-- With `α = 6,10·10⁻⁵⁶`, as printed on p. 136, and `β = 4,866·10⁻¹¹`, the formula of p. 137 gives `6,17·10²²` for `R = 8,31·10⁷`,
`L = 3·10¹⁰`, and less than `7·10²²` for every `R` up to `8,4·10⁷` and `L` from `2,9·10¹⁰`: not the printed `6,17·10²³`. -/
theorem avogadro_printed_alpha :
    |4.866e-11 / 6.10e-56 * (8 * Real.pi * 8.31e7 / 3e10 ^ 3) - 6.17e22| < 0.005e22 ∧
    ∀ R L : ℝ, 0 < R → R ≤ 8.4e7 → 2.9e10 ≤ L → 4.866e-11 / 6.10e-56 * (8 * Real.pi * R / L ^ 3) < 7e22 := by
  have h1 := Real.pi_gt_d4
  have h2 := Real.pi_lt_d4
  constructor
  · rw [show 4.866e-11 / 6.10e-56 * (8 * Real.pi * 8.31e7 / 3e10 ^ 3)
      = Real.pi * (4.866e-11 / 6.10e-56 * (8 * 8.31e7 / 3e10 ^ 3)) by ring, abs_lt]
    constructor <;> norm_num at h1 h2 ⊢ <;> linarith
  · intro R L hR0 hR hL
    have hL3 : (2.9e10 : ℝ) ^ 3 ≤ L ^ 3 := pow_le_pow_left₀ (by norm_num) hL 3
    have hle : 8 * Real.pi * R / L ^ 3 ≤ 8 * 3.1416 * 8.4e7 / 2.9e10 ^ 3 := by
      refine div_le_div₀ (by norm_num) ?_ (by norm_num) hL3
      have : Real.pi * R ≤ 3.1416 * 8.4e7 := mul_le_mul h2.le hR hR0.le (by norm_num)
      linarith
    calc 4.866e-11 / 6.10e-56 * (8 * Real.pi * R / L ^ 3)
        ≤ 4.866e-11 / 6.10e-56 * (8 * 3.1416 * 8.4e7 / 2.9e10 ^ 3) := mul_le_mul_of_nonneg_left hle (by norm_num)
      _ < 7e22 := by norm_num

/-- The derivative of the entropy of § 5 with respect to the volume. -/
private lemma entropy_deriv {R N n S₀ v₀ v : ℝ} {S : ℝ → ℝ} (hv₀ : 0 < v₀) (hv : 0 < v)
    (hS : ∀ w > 0, S w - S₀ = boltzmannGasEntropyDiff R N n w v₀) : HasDerivAt S (R / N * n / v) v := by
  have h : HasDerivAt (fun w => S₀ + R / N * n * Real.log (w / v₀)) (R / N * n * (1 / v₀ / (v / v₀))) v :=
    ((((hasDerivAt_id v).div_const v₀).log (by simp only [id]; positivity)).const_mul _).const_add _
  have e : R / N * n * (1 / v₀ / (v / v₀)) = R / N * n / v := by
    rw [show 1 / v₀ / (v / v₀) = 1 / v by field_simp]; ring
  rw [e] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hv] with w hw
  have := hS w hw
  unfold boltzmannGasEntropyDiff at this
  linarith

theorem eqGasLaw1905 : EqGasLaw1905 := by
  refine ⟨?_, ?_⟩
  · intro Ω _ P _ n X A B R N hA hB hAB hB0 hBt hX hind hlaw
    have hset : {ω | ∀ i, X i ω ∈ A} = ⋂ i ∈ (Finset.univ : Finset (Fin n)), X i ⁻¹' A := by
      ext ω; simp
    have hone : ∀ i, P (X i ⁻¹' A) = (volume B)⁻¹ * volume A := fun i => by
      rw [← Measure.map_apply (hX i) hA, hlaw i, cond_apply hB, Set.inter_eq_self_of_subset_right hAB]
    have hW : P.real {ω | ∀ i, X i ω ∈ A} = (volume.real A / volume.real B) ^ n := by
      rw [measureReal_def, hset, hind.measure_inter_preimage_eq_mul Finset.univ fun _ _ => hA,
        Finset.prod_congr rfl fun i _ => hone i, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow,
        ENNReal.toReal_mul, ENNReal.toReal_inv, measureReal_def, measureReal_def, div_eq_inv_mul]
    refine ⟨hW, fun _ => ?_⟩
    unfold boltzmannGasEntropyDiff
    rw [hW, Real.log_pow]; ring
  · intro R N n T E S₀ v₀ p v S hv₀ hv hS hp
    have hd := entropy_deriv hv₀ hv hS
    have hF : HasDerivAt (fun w => E - T * S w) (-(T * (R / N * n / v))) v := (hd.const_mul T).const_sub E
    rw [hF.deriv, neg_neg] at hp
    have e : T * (R / N * n / v) = R * (n / N) * T / v := by ring
    refine ⟨by rw [hd.deriv]; exact hp, by rw [hd.deriv]; exact e, ?_⟩
    rw [hp, e, div_mul_cancel₀ _ hv.ne']

/-- The footnote on p. 142 has `T dS = R (n/N) dv/v`. With the entropy of § 5 and `R`, `n`, `N` positive, that holds only for `T = 1`. -/
theorem gas_footnote_printed {R N n T S₀ v₀ v : ℝ} {S : ℝ → ℝ} (hR : 0 < R) (hN : 0 < N) (hn : 0 < n) (hv₀ : 0 < v₀)
    (hv : 0 < v) (hS : ∀ w > 0, S w - S₀ = boltzmannGasEntropyDiff R N n w v₀) :
    T * deriv S v = R * (n / N) / v ↔ T = 1 := by
  rw [(entropy_deriv hv₀ hv hS).deriv]
  constructor
  · intro h
    field_simp at h
    exact h
  · rintro rfl
    ring

/-- The hypotheses of the first part of `EqGasLaw1905` can be met: the coordinates on the product of `n` copies of the uniform law. -/
theorem independent_positions_exist (n : ℕ) (B : Set (EuclideanSpace ℝ (Fin 3))) (hB0 : volume B ≠ 0)
    (hBt : volume B ≠ ⊤) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X : Fin n → Ω → EuclideanSpace ℝ (Fin 3)),
      IsProbabilityMeasure P ∧ (∀ i, Measurable (X i)) ∧ iIndepFun X P ∧ ∀ i, P.map (X i) = volume[|B] := by
  have : IsProbabilityMeasure (volume[|B]) := cond_isProbabilityMeasure_of_finite hB0 hBt
  refine ⟨Fin n → EuclideanSpace ℝ (Fin 3), inferInstance, Measure.pi fun _ => volume[|B], fun i ω => ω i, inferInstance,
    fun i => measurable_pi_apply i, ?_, fun i => (measurePreserving_eval (fun _ => volume[|B]) i).map_eq⟩
  exact iIndepFun_pi (μ := fun _ => volume[|B]) (X := fun _ => id) fun _ => aemeasurable_id

end Einstein1905.Lichtquanten
