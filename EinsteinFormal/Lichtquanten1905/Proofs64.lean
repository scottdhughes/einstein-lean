import EinsteinFormal.Lichtquanten1905.Statements64
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Proofs for Einstein (1905), *Über einen die Erzeugung und Verwandlung des Lichtes betreffenden heuristischen Gesichtspunkt*, leg 64

Proves all four statements of `EinsteinFormal.Lichtquanten1905.Statements64`:
* `eqRayleighJeansDiverge`
* `eqWienEntropyVolume`
* `eqStokesRule1905`
* `eqPhotoelectric1905`
-/

set_option autoImplicit false

namespace Einstein1905.Lichtquanten

open Filter Topology MeasureTheory

/-! ## 1. § 1: Rayleigh–Jeans integral and ultraviolet divergence -/

theorem eqRayleighJeansDiverge : EqRayleighJeansDiverge := by
  intro R N c T hR hN hc hT
  have hint : ∀ M : ℝ, ∫ ν in (0 : ℝ)..M, rayleighJeansDensity R N c T ν =
      (8 * Real.pi * R * T / (3 * N * c ^ 3)) * M ^ 3 := by
    intro M
    have hfun : (fun ν : ℝ => rayleighJeansDensity R N c T ν) =
        fun ν : ℝ => ((R / N) * (8 * Real.pi / c ^ 3) * T) * ν ^ 2 := by
      funext ν
      unfold rayleighJeansDensity
      ring
    have hpow : ∫ ν in (0 : ℝ)..M, ν ^ 2 = M ^ 3 / 3 := by
      have hd : ∀ ν ∈ Set.uIcc (0 : ℝ) M, HasDerivAt (fun u : ℝ => u ^ 3 / 3) (ν ^ 2) ν :=
        fun ν _ => by convert ((hasDerivAt_id' ν).pow 3).div_const (3 : ℝ) using 1; ring
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((continuous_pow 2).intervalIntegrable (μ := volume) 0 M)
      simpa using h
    rw [hfun, intervalIntegral.integral_const_mul, hpow]
    field_simp [hN.ne', hc.ne']
  refine ⟨hint, ?_⟩
  simp_rw [hint]
  have hK : 0 < 8 * Real.pi * R * T / (3 * N * c ^ 3) := by positivity
  exact (tendsto_pow_atTop (by norm_num : (3 : ℕ) ≠ 0)).const_mul_atTop hK

/-! ## 2. §§ 3–6: Wien radiation entropy, volume law, and light-quantum equivalence -/

set_option maxHeartbeats 1000000 in
theorem eqWienEntropyVolume : EqWienEntropyVolume := by
  have hvol : ∀ α β ν E v v₀ : ℝ, 0 < α → 0 < β → 0 < ν → 0 < E → 0 < v → 0 < v₀ →
      wienTotalEntropy α β ν E v - wienTotalEntropy α β ν E v₀ =
        (E / (β * ν)) * Real.log (v / v₀) := by
    intro α β ν E v v₀ hα hβ hν hE hv hv₀
    have hαν3 : 0 < α * ν ^ 3 := by positivity
    unfold wienTotalEntropy wienEntropyDensity
    have h1 : v * (-(E / v / (β * ν)) * (Real.log (E / v / (α * ν ^ 3)) - 1)) =
        -(E / (β * ν)) * (Real.log (E / (v * (α * ν ^ 3))) - 1) := by
      have harg : E / v / (α * ν ^ 3) = E / (v * (α * ν ^ 3)) := div_div E v (α * ν ^ 3)
      rw [harg]
      field_simp [hv.ne', hβ.ne', hν.ne']
    have h2 : v₀ * (-(E / v₀ / (β * ν)) * (Real.log (E / v₀ / (α * ν ^ 3)) - 1)) =
        -(E / (β * ν)) * (Real.log (E / (v₀ * (α * ν ^ 3))) - 1) := by
      have harg : E / v₀ / (α * ν ^ 3) = E / (v₀ * (α * ν ^ 3)) := div_div E v₀ (α * ν ^ 3)
      rw [harg]
      field_simp [hv₀.ne', hβ.ne', hν.ne']
    rw [h1, h2]
    rw [Real.log_div hE.ne' (mul_pos hv hαν3).ne',
      Real.log_div hE.ne' (mul_pos hv₀ hαν3).ne',
      Real.log_mul hv.ne' hαν3.ne',
      Real.log_mul hv₀.ne' hαν3.ne',
      Real.log_div hv.ne' hv₀.ne']
    ring
  refine ⟨?_, hvol, ?_⟩
  · intro α β T ν hα hβ hT hν
    set ρ := wienDensity α β T ν
    have hαν3 : 0 < α * ν ^ 3 := by positivity
    have hρpos : 0 < ρ := by
      dsimp only [ρ]
      unfold wienDensity
      positivity
    have hdiv_ne : ρ / (α * ν ^ 3) ≠ 0 := (div_pos hρpos hαν3).ne'
    have hlog : HasDerivAt (fun r : ℝ => Real.log (r / (α * ν ^ 3)) - 1) (1 / ρ) ρ := by
      have h1 : HasDerivAt (fun r : ℝ => r / (α * ν ^ 3)) (1 / (α * ν ^ 3)) ρ :=
        (hasDerivAt_id' ρ).div_const (α * ν ^ 3)
      have h2 : HasDerivAt (fun r : ℝ => Real.log (r / (α * ν ^ 3)))
          ((ρ / (α * ν ^ 3))⁻¹ * (1 / (α * ν ^ 3))) ρ := by
        simpa only [Function.comp_def] using (Real.hasDerivAt_log hdiv_ne).comp ρ h1
      convert h2.sub (hasDerivAt_const ρ (1 : ℝ)) using 1
      field_simp [hρpos.ne', hαν3.ne']
      ring
    have hpref : HasDerivAt (fun r : ℝ => -(r / (β * ν))) (-(1 / (β * ν))) ρ := by
      convert ((hasDerivAt_id' ρ).div_const (β * ν)).neg using 1
    have hprod : HasDerivAt (wienEntropyDensity α β ν)
        (-(1 / (β * ν)) * (Real.log (ρ / (α * ν ^ 3)) - 1) + -(ρ / (β * ν)) * (1 / ρ)) ρ := by
      have hfn : wienEntropyDensity α β ν =
          fun r : ℝ => -(r / (β * ν)) * (Real.log (r / (α * ν ^ 3)) - 1) := rfl
      rw [hfn]
      exact hpref.mul hlog
    rw [hprod.deriv]
    have hlog_val : Real.log (ρ / (α * ν ^ 3)) = -(β * ν / T) := by
      have hratio : ρ / (α * ν ^ 3) = Real.exp (-(β * ν / T)) := by
        dsimp only [ρ]
        unfold wienDensity
        field_simp [hαν3.ne']
      rw [hratio, Real.log_exp]
    rw [hlog_val]
    field_simp [hβ.ne', hν.ne', hT.ne', hρpos.ne']
    ring
  · intro R N α β ν E n v v₀ hR hN hα hβ hν hE hv hv₀ hne
    rw [hvol α β ν E v v₀ hα hβ hν hE hv hv₀]
    unfold boltzmannGasEntropyDiff
    have hlog_ne : Real.log (v / v₀) ≠ 0 := by
      intro h0
      rcases Real.log_eq_zero.mp h0 with h | h | h
      · exact (div_pos hv hv₀).ne' h
      · exact hne ((div_eq_one_iff_eq hv₀.ne').mp h)
      · linarith [div_pos hv hv₀]
    constructor
    · intro heq
      have hcoeff : E / (β * ν) = (R / N) * n := mul_right_cancel₀ hlog_ne heq
      have hRNβν : (R / N) * β * ν ≠ 0 := by positivity
      rw [eq_div_iff hRNβν]
      have h1 : E = (R / N) * n * (β * ν) := by
        rw [← hcoeff]; field_simp [hβ.ne', hν.ne']
      linarith
    · intro hn
      rw [hn]
      field_simp [hR.ne', hN.ne', hβ.ne', hν.ne']

/-! ## 3. § 7: Stokes's rule of photoluminescence -/

theorem eqStokesRule1905 : EqStokesRule1905 := by
  intro R N β c ν₁ ν₂ Q hR hN hβ hQ hcons
  have hfac : 0 < (R / N) * β := by positivity
  have hle : ν₂ ≤ ν₁ := by
    have hmul : (R / N) * β * ν₂ ≤ (R / N) * β * ν₁ := by linarith
    exact le_of_mul_le_mul_left hmul hfac
  refine ⟨hle, ?_⟩
  intro hc hν₁ hν₂
  exact div_le_div_of_nonneg_left hc.le hν₂ hle

/-! ## 4. § 8: Photoelectric stopping potential, threshold, and universal slope -/

theorem eqPhotoelectric1905 : EqPhotoelectric1905 := by
  intro R N β ε P ν hR hN hβ hε
  have hfac : 0 < (R / N) * β := by positivity
  refine ⟨?_, ?_, ?_⟩
  · unfold stoppingPotential
    field_simp [hε.ne']
  · unfold stoppingPotential
    rw [div_pos_iff_of_pos_right hε, sub_pos, div_lt_iff₀' hfac]
  · have hfn : stoppingPotential R N β ε P = fun f : ℝ => ((R / N) * β * f - P) / ε := rfl
    rw [hfn]
    have hd : HasDerivAt (fun f : ℝ => ((R / N) * β * f - P) / ε) ((R / N) * β / ε) ν := by
      have h1 : HasDerivAt (fun f : ℝ => (R / N) * β * f) ((R / N) * β) ν := by
        convert (hasDerivAt_id' ν).const_mul ((R / N) * β) using 1; ring
      convert (h1.sub (hasDerivAt_const ν P)).div_const ε using 1; ring
    exact hd.deriv

end Einstein1905.Lichtquanten
