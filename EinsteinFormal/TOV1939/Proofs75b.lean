import EinsteinFormal.TOV1939.Statements75b
import EinsteinFormal.TOV1939.Proofs75

/-!
# Proofs for Buchdahl (1959) Quantitative Central-Lapse Margin, leg 75b

Proves `eqBuchdahlQuantitativeMargin` of `Einstein1939.TOV.Statements75b`.
-/

set_option autoImplicit false

namespace Einstein1939.TOV

open Set Filter Topology
open Einstein1916.Schwarzschild (schwIntS schwIntB)

/-- Algebraic equivalence between the Buchdahl lapse inequality `ζ₀ ≤ (3/2)√(1−x) − 1/2` (for `x < 1, ζ₀ ≥ 0`)
and the quadratic compactness bound `x ≤ 8/9 − (4/9) ζ₀ (1 + ζ₀)`. -/
private lemma buchdahl_algebraic_equiv {x ζ₀ : ℝ} (hx : x < 1) (hζ₀ : 0 ≤ ζ₀) :
    (ζ₀ ≤ (3 / 2 : ℝ) * Real.sqrt (1 - x) - 1 / 2 → x ≤ buchdahlMaxCompactness ζ₀) ∧
    (ζ₀ = (3 / 2 : ℝ) * Real.sqrt (1 - x) - 1 / 2 ↔ x = buchdahlMaxCompactness ζ₀) := by
  have hsub : 0 ≤ 1 - x := by linarith
  have hsq : Real.sqrt (1 - x) ^ 2 = 1 - x := Real.sq_sqrt hsub
  have hs_nn : 0 ≤ Real.sqrt (1 - x) := Real.sqrt_nonneg _
  have h_diff : (1 + 2 * ζ₀) ^ 2 - 9 * (1 - x) = 9 * (x - buchdahlMaxCompactness ζ₀) := by
    unfold buchdahlMaxCompactness; ring
  have h12_nn : 0 ≤ 1 + 2 * ζ₀ := by linarith
  have h3s_nn : 0 ≤ 3 * Real.sqrt (1 - x) := by positivity
  constructor
  · intro hle
    have hlin : 1 + 2 * ζ₀ ≤ 3 * Real.sqrt (1 - x) := by linarith
    have hsq_le : (1 + 2 * ζ₀) ^ 2 ≤ (3 * Real.sqrt (1 - x)) ^ 2 :=
      pow_le_pow_left₀ h12_nn hlin 2
    have h9 : (3 * Real.sqrt (1 - x)) ^ 2 = 9 * (1 - x) := by rw [mul_pow, hsq]; ring
    rw [h9] at hsq_le
    linarith [h_diff]
  · constructor
    · intro heq
      have hlin : 1 + 2 * ζ₀ = 3 * Real.sqrt (1 - x) := by linarith
      have hsq_eq : (1 + 2 * ζ₀) ^ 2 = 9 * (1 - x) := by
        calc (1 + 2 * ζ₀) ^ 2 = (3 * Real.sqrt (1 - x)) ^ 2 := by rw [hlin]
          _ = 9 * Real.sqrt (1 - x) ^ 2 := by ring
          _ = 9 * (1 - x) := by rw [hsq]
      linarith [h_diff]
    · intro hxeq
      have hsq_eq : (1 + 2 * ζ₀) ^ 2 = (3 * Real.sqrt (1 - x)) ^ 2 := by
        have h1 : (1 + 2 * ζ₀) ^ 2 = 9 * (1 - x) := by linarith [h_diff]
        rw [h1, mul_pow, hsq]; norm_num
      have hdiff_mul : (1 + 2 * ζ₀ - 3 * Real.sqrt (1 - x)) *
          (1 + 2 * ζ₀ + 3 * Real.sqrt (1 - x)) = 0 := by linarith
      have hsum_pos : 0 < 1 + 2 * ζ₀ + 3 * Real.sqrt (1 - x) := by linarith
      have hdiff_zero : 1 + 2 * ζ₀ - 3 * Real.sqrt (1 - x) = 0 :=
        (mul_eq_zero.mp hdiff_mul).resolve_right hsum_pos.ne'
      linarith

theorem eqBuchdahlQuantitativeMargin : EqBuchdahlQuantitativeMargin := by
  refine ⟨?_, ?_, ?_⟩
  · -- 1. Algebraic margin, equality characterization, and ε monotonicity
    intro M R ζ₀ hR h2M hζ₀
    have hx : 2 * M / R < 1 := (div_lt_one hR).mpr h2M
    obtain ⟨himpl, heqv⟩ := buchdahl_algebraic_equiv hx hζ₀
    refine ⟨himpl, heqv, ?_⟩
    intro ε hε hεζ
    have hm : buchdahlMaxCompactness ζ₀ ≤ buchdahlMaxCompactness ε := by
      unfold buchdahlMaxCompactness
      have hlin : ε * (1 + ε) ≤ ζ₀ * (1 + ζ₀) := by nlinarith
      linarith
    have hlt : buchdahlMaxCompactness ε < 8 / 9 := by
      unfold buchdahlMaxCompactness
      have : 0 < ε * (1 + ε) := by nlinarith
      linarith
    exact ⟨hm, hlt⟩
  · -- 2. Full star-level quantitative margin via leg 75's eqBuchdahlCompactnessBound
    intro m ζ R hR hmR h2mR hζ_cont h2m hζ_reg hm_reg hbuch hζR hζ'R
    have hmain := eqBuchdahlCompactnessBound.2 m ζ R hR hmR h2mR hζ_cont h2m hζ_reg hm_reg
      hbuch hζR hζ'R
    have hζ0_nn : 0 ≤ ζ 0 := by
      -- Since ζ is continuous on [0, R] and positive on (0, R], taking r_n = R / (n + 2) → 0 yields ζ 0 ≥ 0
      have hseq : Tendsto (fun n : ℕ => R / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have hmem : ∀ n : ℕ, R / ((n : ℝ) + 2) ∈ Icc 0 R := fun n => by
        have hd : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        exact ⟨by positivity, div_le_self hR.le hd⟩
      have hlim : Tendsto (fun n : ℕ => ζ (R / ((n : ℝ) + 2))) atTop (𝓝 (ζ 0)) :=
        (hζ_cont.continuousWithinAt (left_mem_Icc.mpr hR.le)).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
            (Filter.Eventually.of_forall hmem))
      refine ge_of_tendsto hlim (Filter.Eventually.of_forall fun n => ?_)
      have hpos_r : 0 < R / ((n : ℝ) + 2) := by positivity
      exact (hζ_reg (R / ((n : ℝ) + 2)) ⟨hpos_r, (hmem n).2⟩).2.le
    have hx : 2 * m R / R < 1 := (div_lt_one hR).mpr h2mR
    refine ⟨hζ0_nn, (buchdahl_algebraic_equiv hx hζ0_nn).1 hmain.1⟩
  · -- 3. Exact saturation by Schwarzschild's 1916 constant-density interior star
    intro Rc Ra hRc hRa hRaRc h98 M ζ₀
    have hM : 2 * M / Ra = Ra ^ 2 / Rc ^ 2 := by
      dsimp only [M]
      field_simp [hRa.ne', hRc.ne']
    have hlt1 : Ra ^ 2 / Rc ^ 2 < 8 / 9 := by
      have h1 : Ra * (Ra ^ 2 / Rc ^ 2) < Ra * (8 / 9) := by
        calc Ra * (Ra ^ 2 / Rc ^ 2) = Ra ^ 3 / Rc ^ 2 := by ring
          _ < (8 / 9) * Ra := by linarith
          _ = Ra * (8 / 9) := by ring
      exact lt_of_mul_lt_mul_left h1 hRa.le
    have hlt2 : 2 * M / Ra < 1 := by linarith
    have hζ0_eq : ζ₀ = (3 / 2 : ℝ) * Real.sqrt (1 - Ra ^ 2 / Rc ^ 2) - 1 / 2 := by
      dsimp only [ζ₀, schwIntB, schwIntS]
      have hzero : (1 - (0 : ℝ) ^ 2 / Rc ^ 2) = 1 := by ring
      rw [hzero, Real.sqrt_one]
      ring
    have hζ0_pos : 0 < ζ₀ := by
      have harg : (1 / 9 : ℝ) < 1 - Ra ^ 2 / Rc ^ 2 := by linarith
      have hsq : (1 / 3 : ℝ) < Real.sqrt (1 - Ra ^ 2 / Rc ^ 2) := by
        have h19 : (1 / 3 : ℝ) = Real.sqrt (1 / 9) := by
          rw [show (1 / 9 : ℝ) = (1 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [h19]
        exact Real.sqrt_lt_sqrt (by norm_num) harg
      linarith [hζ0_eq]
    have heqv := (buchdahl_algebraic_equiv hlt2 hζ0_pos.le).2
    have hsat : ζ₀ = (3 / 2 : ℝ) * Real.sqrt (1 - 2 * M / Ra) - 1 / 2 := by
      rw [hM]; exact hζ0_eq
    exact ⟨hζ0_pos, heqv.mp hsat⟩

end Einstein1939.TOV
