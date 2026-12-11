import EinsteinFormal.Lemaitre1927.Statements63
import EinsteinFormal.Friedmann1922.Proofs60
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Proofs for Lemaître (1927): expanding universe, cosmological redshift, and Hubble–Lemaître law, leg 63

Proves all five statements of `EinsteinFormal.Lemaitre1927.Statements63`:
* `eqLemaitreFieldEqs`
* `eqLemaitreEnergyCons`
* `eqLemaitreRedshift`
* `eqEinsteinStaticUnstable`
* `eqHubbleLemaitreLaw`
-/

set_option autoImplicit false

namespace Einstein1927.Lemaitre

open Matrix Finset Set Filter Topology MeasureTheory
open EinsteinFormal.Core
open Einstein1917.Kosmologie (T6 lowM)
open Einstein1922.Friedmann (gFLRW flrwChart FriedmannEq4 FriedmannEq5 flrwFieldEq eqFriedmannFieldEquations)

/-! ## 1. Auxiliary calculus & tensor helpers -/

private lemma differentiableAt_deriv_of_contDiffAt2 {R : ℝ → ℝ} {t : ℝ} (hR2 : ContDiffAt ℝ 2 R t) :
    DifferentiableAt ℝ (deriv R) t := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ R) t :=
    (hR2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hclm : DifferentiableAt ℝ (fun s => fderiv ℝ R s 1) t :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp t hfd
  refine hclm.congr_of_eventuallyEq ?_
  filter_upwards [hR2.eventually (by simp)] with s hs
  exact (hs.differentiableAt (by norm_num)).hasFDerivAt.hasDerivAt.deriv

private lemma lowM_gFLRW_T6 (R : ℝ → ℝ) (c : ℝ) (x : Point 4) (μ ν : Fin 4) :
    lowM (gFLRW R x) (T6 c) μ ν = if μ = 3 ∧ ν = 3 then c else 0 := by
  unfold lowM
  obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
  all_goals
    simp [gFLRW, T6, Fin.sum_univ_four]

private lemma einsteinWithLambda_gFLRW_eval (lam : ℝ) (R : ℝ → ℝ) (x : Point 4)
    (hR2 : ContDiffAt ℝ 2 R (x 3)) (hRt : R (x 3) ≠ 0) (hch : flrwChart x) (μ ν : Fin 4) :
    einsteinWithLambda lam (gFLRW R) x μ ν =
      if μ = 0 ∧ ν = 0 then
        R (x 3) ^ 2 * (2 * deriv (deriv R) (x 3) / R (x 3) +
          ((deriv R (x 3)) ^ 2 + 1) / R (x 3) ^ 2 - lam)
      else if μ = 1 ∧ ν = 1 then
        R (x 3) ^ 2 * Real.sin (x 0) ^ 2 * (2 * deriv (deriv R) (x 3) / R (x 3) +
          ((deriv R (x 3)) ^ 2 + 1) / R (x 3) ^ 2 - lam)
      else if μ = 2 ∧ ν = 2 then
        R (x 3) ^ 2 * Real.sin (x 0) ^ 2 * Real.sin (x 1) ^ 2 *
          (2 * deriv (deriv R) (x 3) / R (x 3) +
            ((deriv R (x 3)) ^ 2 + 1) / R (x 3) ^ 2 - lam)
      else if μ = 3 ∧ ν = 3 then
        -(3 * ((deriv R (x 3)) ^ 2 + 1) / R (x 3) ^ 2 - lam)
      else 0 := by
  let t := x 3
  have hRt' : R t ≠ 0 := hRt
  let lam' : ℝ := (2 * R t * deriv (deriv R) t + (deriv R t) ^ 2 + 1) / R t ^ 2
  let ρ' : ℝ → ℝ := fun _ => (3 * (deriv R t) ^ 2 + 3 - lam' * R t ^ 2) / R t ^ 2
  have hF4 : FriedmannEq4 lam' R t := by
    unfold FriedmannEq4
    dsimp only [lam']
    field_simp [hRt']
    ring
  have hF5 : FriedmannEq5 1 lam' R ρ' t := by
    unfold FriedmannEq5
    dsimp only [ρ']
    field_simp [hRt']
  have hflrw : flrwFieldEq 1 lam' R ρ' x :=
    (eqFriedmannFieldEquations 1 lam' R ρ' x hR2 hRt hch).mpr ⟨hF4, hF5⟩
  have hbase : einsteinWithLambda lam' (gFLRW R) x μ ν = -lowM (gFLRW R x) (T6 (ρ' t)) μ ν := by
    simpa [flrwFieldEq, t] using hflrw μ ν
  have hshift : einsteinWithLambda lam (gFLRW R) x μ ν =
      einsteinWithLambda lam' (gFLRW R) x μ ν + (lam - lam') * gFLRW R x μ ν := by
    unfold einsteinWithLambda
    ring
  rw [hshift, hbase, lowM_gFLRW_T6]
  obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
  all_goals obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
  all_goals
    simp only [gFLRW, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
      Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false,
      mul_zero, add_zero, zero_add, neg_zero]
  all_goals
    dsimp only [ρ', lam', t]
    field_simp [hRt]
    ring

/-! ## 2. Lemaître (1927) eqs. (2)–(3): full 16-component FLRW field equations with pressure -/

theorem eqLemaitreFieldEqs : EqLemaitreFieldEqs := by
  intro κ lam R ρ p x hR2 hRt hch
  rcases hch with ⟨hs0, hs1⟩
  have hch' : flrwChart x := ⟨hs0, hs1⟩
  constructor
  · intro hfeq
    constructor
    · have h33 := hfeq 3 3
      rw [einsteinWithLambda_gFLRW_eval lam R x hR2 hRt hch' 3 3] at h33
      simp only [TfluidFLRW, Matrix.diagonal_apply_eq, Matrix.cons_val_three, Matrix.tail_cons,
        Matrix.head_cons, Fin.reduceEq, and_self, ite_true, ite_false] at h33
      unfold LemaitreEq2
      linarith
    · have h00 := hfeq 0 0
      rw [einsteinWithLambda_gFLRW_eval lam R x hR2 hRt hch' 0 0] at h00
      simp only [TfluidFLRW, Matrix.diagonal_apply_eq, Matrix.cons_val_zero,
        and_self, ite_true] at h00
      unfold LemaitreEq3
      have hR2ne : R (x 3) ^ 2 ≠ 0 := pow_ne_zero 2 hRt
      apply mul_left_cancel₀ hR2ne
      linarith
  · rintro ⟨heq2, heq3⟩ μ ν
    rw [einsteinWithLambda_gFLRW_eval lam R x hR2 hRt hch' μ ν]
    unfold LemaitreEq2 at heq2
    unfold LemaitreEq3 at heq3
    obtain rfl | rfl | rfl | rfl : μ = 0 ∨ μ = 1 ∨ μ = 2 ∨ μ = 3 := by fin_cases μ <;> decide
    all_goals obtain rfl | rfl | rfl | rfl : ν = 0 ∨ ν = 1 ∨ ν = 2 ∨ ν = 3 := by fin_cases ν <;> decide
    all_goals
      simp only [TfluidFLRW, Matrix.diagonal_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons,
        Fin.reduceEq, and_self, and_false, false_and, ite_true, ite_false, mul_zero]
    · rw [heq3]; ring
    · rw [heq3]; ring
    · rw [heq3]; ring
    · rw [heq2]; ring

/-! ## 3. Lemaître (1927) eqs. (4)–(5): adiabatic energy conservation -/

theorem eqLemaitreEnergyCons : EqLemaitreEnergyCons := by
  intro κ lam R ρ p t hκ hR2 hRt hρ heq2 heq3
  have hR1 : DifferentiableAt ℝ R t := hR2.differentiableAt (by norm_num)
  have hRd1 : DifferentiableAt ℝ (deriv R) t := differentiableAt_deriv_of_contDiffAt2 hR2
  have hRne_ev : ∀ᶠ s in 𝓝 t, R s ≠ 0 := hR1.continuousAt.eventually_ne hRt
  have hpoly_ev :
      (fun s => 3 * ((deriv R s) ^ 2 + 1) * R s - lam * R s ^ 3) =ᶠ[𝓝 t]
      (fun s => κ * (ρ s * R s ^ 3)) := by
    filter_upwards [heq2, hRne_ev] with s hs hRs
    unfold LemaitreEq2 at hs
    have hmul : (3 * ((deriv R s) ^ 2 + 1) / R s ^ 2 - lam) * R s ^ 3 = (κ * ρ s) * R s ^ 3 :=
      congrArg (· * R s ^ 3) hs
    have hlhs : (3 * ((deriv R s) ^ 2 + 1) / R s ^ 2 - lam) * R s ^ 3 =
        3 * ((deriv R s) ^ 2 + 1) * R s - lam * R s ^ 3 := by
      field_simp [hRs]
    linarith
  have hd_lhs : HasDerivAt (fun s => 3 * ((deriv R s) ^ 2 + 1) * R s - lam * R s ^ 3)
      (3 * deriv R t * (2 * R t * deriv (deriv R) t + (deriv R t) ^ 2 + 1 - lam * R t ^ 2)) t := by
    have h1 : HasDerivAt (fun s => (deriv R s) ^ 2 + 1) (2 * deriv R t * deriv (deriv R) t) t := by
      convert (hRd1.hasDerivAt.pow 2).add (hasDerivAt_const t (1 : ℝ)) using 1; ring
    have h2 : HasDerivAt (fun s => 3 * ((deriv R s) ^ 2 + 1) * R s)
        (3 * (2 * deriv R t * deriv (deriv R) t) * R t + 3 * ((deriv R t) ^ 2 + 1) * deriv R t) t := by
      convert (h1.const_mul 3).mul hR1.hasDerivAt using 1
    have h3 : HasDerivAt (fun s => lam * R s ^ 3) (lam * (3 * R t ^ 2 * deriv R t)) t := by
      convert (hR1.hasDerivAt.pow 3).const_mul lam using 1
    convert h2.sub h3 using 1; ring
  have hd_R3 : HasDerivAt (fun s => R s ^ 3) (3 * R t ^ 2 * deriv R t) t := by
    convert hR1.hasDerivAt.pow 3 using 1
  have hd_ρR3 : HasDerivAt (fun s => ρ s * R s ^ 3)
      (deriv ρ t * R t ^ 3 + ρ t * (3 * R t ^ 2 * deriv R t)) t :=
    hρ.hasDerivAt.mul hd_R3
  have hd_rhs : HasDerivAt (fun s => κ * (ρ s * R s ^ 3))
      (κ * (deriv ρ t * R t ^ 3 + ρ t * (3 * R t ^ 2 * deriv R t))) t :=
    hd_ρR3.const_mul κ
  have hderiv_eq :
      3 * deriv R t * (2 * R t * deriv (deriv R) t + (deriv R t) ^ 2 + 1 - lam * R t ^ 2) =
        κ * (deriv ρ t * R t ^ 3 + ρ t * (3 * R t ^ 2 * deriv R t)) := by
    rw [← hd_lhs.deriv, ← hd_rhs.deriv]
    exact hpoly_ev.deriv_eq
  have heq3' : 2 * R t * deriv (deriv R) t + (deriv R t) ^ 2 + 1 - lam * R t ^ 2 =
      -(κ * p t * R t ^ 2) := by
    unfold LemaitreEq3 at heq3
    have hmul := congrArg (· * R t ^ 2) heq3
    have hlhs : (2 * deriv (deriv R) t / R t + ((deriv R t) ^ 2 + 1) / R t ^ 2 - lam) * R t ^ 2 =
        2 * R t * deriv (deriv R) t + (deriv R t) ^ 2 + 1 - lam * R t ^ 2 := by
      field_simp [hRt]; ring
    linarith
  rw [heq3'] at hderiv_eq
  have hsum0 : κ * ((deriv ρ t * R t ^ 3 + ρ t * (3 * R t ^ 2 * deriv R t)) +
      p t * (3 * R t ^ 2 * deriv R t)) = 0 := by linarith
  have hcons : (deriv ρ t * R t ^ 3 + ρ t * (3 * R t ^ 2 * deriv R t)) +
      p t * (3 * R t ^ 2 * deriv R t) = 0 :=
    (mul_eq_zero.mp hsum0).resolve_left hκ
  constructor
  · unfold LemaitreEq4
    rw [hd_ρR3.deriv, hd_R3.deriv]
    exact hcons
  · have hR3 : R t ^ 3 ≠ 0 := pow_ne_zero 3 hRt
    apply mul_right_cancel₀ hR3
    calc (deriv ρ t + 3 * (deriv R t / R t) * (ρ t + p t)) * R t ^ 3
        = (deriv ρ t * R t ^ 3 + ρ t * (3 * R t ^ 2 * deriv R t)) +
            p t * (3 * R t ^ 2 * deriv R t) := by
          field_simp [hRt]; ring
      _ = 0 := hcons
      _ = 0 * R t ^ 3 := by ring

/-! ## 4. Lemaître (1927) eqs. (20)–(22): exact cosmological redshift -/

theorem eqLemaitreRedshift : EqLemaitreRedshift := by
  intro R τ t_e χ hRcont hRpos hτ hconst
  have hinvCont : Continuous (fun u : ℝ => (R u)⁻¹) :=
    hRcont.inv₀ (fun u => (hRpos u).ne')
  let G : ℝ → ℝ := fun u => ∫ w in t_e..u, (R w)⁻¹
  have hGderiv : ∀ u : ℝ, HasDerivAt G (R u)⁻¹ u := fun u =>
    intervalIntegral.integral_hasDerivAt_right
      (hinvCont.intervalIntegrable (μ := volume) t_e u)
      (hinvCont.stronglyMeasurableAtFilter volume (𝓝 u))
      hinvCont.continuousAt
  have hsplit : ∀ s : ℝ, comovingDist R s (τ s) = G (τ s) - G s := fun s => by
    unfold comovingDist
    dsimp only [G]
    have hadj := intervalIntegral.integral_add_adjacent_intervals
      (hinvCont.intervalIntegrable (μ := volume) t_e s)
      (hinvCont.intervalIntegrable (μ := volume) s (τ s))
    linarith
  have hd_diff : HasDerivAt (fun s => G (τ s) - G s)
      ((R (τ t_e))⁻¹ * deriv τ t_e - (R t_e)⁻¹) t_e := by
    have hcomp : HasDerivAt (fun s => G (τ s)) ((R (τ t_e))⁻¹ * deriv τ t_e) t_e := by
      simpa only [Function.comp_def] using (hGderiv (τ t_e)).comp t_e hτ.hasDerivAt
    exact hcomp.sub (hGderiv t_e)
  have hev : (fun s => G (τ s) - G s) =ᶠ[𝓝 t_e] (fun _ => χ) := by
    filter_upwards [hconst] with s hs
    rw [← hsplit s, hs]
  have hzero : (R (τ t_e))⁻¹ * deriv τ t_e - (R t_e)⁻¹ = 0 := by
    rw [← hd_diff.deriv, hev.deriv_eq, deriv_const]
  have hRτ : R (τ t_e) ≠ 0 := (hRpos (τ t_e)).ne'
  have hRe : R t_e ≠ 0 := (hRpos t_e).ne'
  have hinv_eq : (R (τ t_e))⁻¹ * deriv τ t_e = (R t_e)⁻¹ := sub_eq_zero.mp hzero
  calc deriv τ t_e = R (τ t_e) * ((R (τ t_e))⁻¹ * deriv τ t_e) := by field_simp [hRτ]
    _ = R (τ t_e) * (R t_e)⁻¹ := by rw [hinv_eq]
    _ = R (τ t_e) / R t_e := by rw [div_eq_mul_inv]

/-! ## 5. Lemaître (1927) eq. (11) and perturbation modes of Einstein's static universe (not in the 1927 paper) -/

theorem eqEinsteinStaticUnstable : EqEinsteinStaticUnstable := by
  refine ⟨?_, ?_, ?_⟩
  · intro R_E r hRE hr
    refine ⟨?_, ?_, ?_⟩
    · unfold eddLemaitrePotential
      field_simp [hRE.ne', hr.ne']
      ring
    · unfold eddLemaitrePotential
      simp
    · intro hgt
      unfold eddLemaitrePotential
      have hsq : 0 < (r - R_E) ^ 2 := sq_pos_of_pos (by linarith)
      have hsum : 0 < r + 2 * R_E := by linarith
      have hden : 0 < 3 * R_E ^ 2 * r := by positivity
      exact div_pos (mul_pos hsq hsum) hden
  · intro κ R_E R ρ t hRE hRt heq2 heq3 hmass
    unfold LemaitreEq2 at heq2
    unfold LemaitreEq3 at heq3
    have hacc : deriv (deriv R) t =
        (R t - R_E) * (R t ^ 2 + R t * R_E + R_E ^ 2) / (3 * R_E ^ 2 * R t ^ 2) := by
      have h1 : 3 * ((deriv R t) ^ 2 + 1) - (1 / R_E ^ 2) * R t ^ 2 = κ * ρ t * R t ^ 2 := by
        have hmul := congrArg (· * R t ^ 2) heq2
        have hlhs : (3 * ((deriv R t) ^ 2 + 1) / R t ^ 2 - 1 / R_E ^ 2) * R t ^ 2 =
            3 * ((deriv R t) ^ 2 + 1) - (1 / R_E ^ 2) * R t ^ 2 := by
          field_simp [hRt.ne']
        linarith
      have h2 : 2 * R t * deriv (deriv R) t + ((deriv R t) ^ 2 + 1) - (1 / R_E ^ 2) * R t ^ 2 = 0 := by
        have hmul := congrArg (· * R t ^ 2) heq3
        have hlhs : (2 * deriv (deriv R) t / R t + ((deriv R t) ^ 2 + 1) / R t ^ 2 - 1 / R_E ^ 2) * R t ^ 2 =
            2 * R t * deriv (deriv R) t + ((deriv R t) ^ 2 + 1) - (1 / R_E ^ 2) * R t ^ 2 := by
          field_simp [hRt.ne']
        have hrhs : -κ * (0 : ℝ) * R t ^ 2 = 0 := by ring
        linarith
      have h6 : 6 * R t * deriv (deriv R) t = 2 * (1 / R_E ^ 2) * R t ^ 2 - κ * ρ t * R t ^ 2 := by
        linarith
      have h6R : 6 * R t ^ 2 * deriv (deriv R) t = 2 * (1 / R_E ^ 2) * R t ^ 3 - 2 * R_E := by
        have hmul := congrArg (· * R t) h6
        have : κ * ρ t * R t ^ 2 * R t = 2 * R_E := by
          calc κ * ρ t * R t ^ 2 * R t = κ * ρ t * R t ^ 3 := by ring
            _ = 2 * R_E := hmass
        linarith
      have hden_ne : 3 * R_E ^ 2 * R t ^ 2 ≠ 0 := by positivity
      rw [eq_div_iff hden_ne]
      have h6R' : 6 * R_E ^ 2 * R t ^ 2 * deriv (deriv R) t = 2 * R t ^ 3 - 2 * R_E ^ 3 := by
        have hmul := congrArg (· * R_E ^ 2) h6R
        have hrhs : (2 * (1 / R_E ^ 2) * R t ^ 3 - 2 * R_E) * R_E ^ 2 = 2 * R t ^ 3 - 2 * R_E ^ 3 := by
          field_simp [hRE.ne']
        linarith
      linarith
    refine ⟨hacc, ?_, ?_⟩
    · intro hgt
      rw [hacc]
      have hquad : 0 < R t ^ 2 + R t * R_E + R_E ^ 2 := by positivity
      have hden : 0 < 3 * R_E ^ 2 * R t ^ 2 := by positivity
      exact div_pos (mul_pos (by linarith) hquad) hden
    · intro hlt
      rw [hacc]
      have hquad : 0 < R t ^ 2 + R t * R_E + R_E ^ 2 := by positivity
      have hden : 0 < 3 * R_E ^ 2 * R t ^ 2 := by positivity
      exact div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (by linarith) hquad) hden
  · intro R_E A B t hRE
    dsimp only
    let δ : ℝ → ℝ := fun s => A * Real.exp (s / R_E) + B * Real.exp (-(s / R_E))
    have hd1 : ∀ s : ℝ, HasDerivAt δ
        ((A / R_E) * Real.exp (s / R_E) - (B / R_E) * Real.exp (-(s / R_E))) s := fun s => by
      have ha : HasDerivAt (fun u => A * Real.exp (u / R_E)) ((A / R_E) * Real.exp (s / R_E)) s := by
        have hdiv : HasDerivAt (fun u : ℝ => u / R_E) (1 / R_E) s :=
          (hasDerivAt_id' s).div_const R_E
        have hexp : HasDerivAt (fun u => Real.exp (u / R_E)) (Real.exp (s / R_E) * (1 / R_E)) s := by
          simpa only [Function.comp_def] using (Real.hasDerivAt_exp (s / R_E)).comp s hdiv
        convert hexp.const_mul A using 1; ring
      have hb : HasDerivAt (fun u => B * Real.exp (-(u / R_E)))
          (-(B / R_E) * Real.exp (-(s / R_E))) s := by
        have hdiv : HasDerivAt (fun u : ℝ => -(u / R_E)) (-(1 / R_E)) s :=
          ((hasDerivAt_id' s).div_const R_E).neg
        have hexp : HasDerivAt (fun u => Real.exp (-(u / R_E)))
            (Real.exp (-(s / R_E)) * (-(1 / R_E))) s := by
          simpa only [Function.comp_def] using (Real.hasDerivAt_exp (-(s / R_E))).comp s hdiv
        convert hexp.const_mul B using 1; ring
      convert ha.add hb using 1; ring
    have hderiv_eq : deriv δ = fun s =>
        (A / R_E) * Real.exp (s / R_E) - (B / R_E) * Real.exp (-(s / R_E)) := by
      funext s; exact (hd1 s).deriv
    rw [hderiv_eq]
    have ha2 : HasDerivAt (fun u => (A / R_E) * Real.exp (u / R_E))
        ((A / R_E ^ 2) * Real.exp (t / R_E)) t := by
      have hdiv : HasDerivAt (fun u : ℝ => u / R_E) (1 / R_E) t :=
        (hasDerivAt_id' t).div_const R_E
      have hexp : HasDerivAt (fun u => Real.exp (u / R_E)) (Real.exp (t / R_E) * (1 / R_E)) t := by
        simpa only [Function.comp_def] using (Real.hasDerivAt_exp (t / R_E)).comp t hdiv
      convert hexp.const_mul (A / R_E) using 1; ring
    have hb2 : HasDerivAt (fun u => (B / R_E) * Real.exp (-(u / R_E)))
        (-(B / R_E ^ 2) * Real.exp (-(t / R_E))) t := by
      have hdiv : HasDerivAt (fun u : ℝ => -(u / R_E)) (-(1 / R_E)) t :=
        ((hasDerivAt_id' t).div_const R_E).neg
      have hexp : HasDerivAt (fun u => Real.exp (-(u / R_E)))
          (Real.exp (-(t / R_E)) * (-(1 / R_E))) t := by
        simpa only [Function.comp_def] using (Real.hasDerivAt_exp (-(t / R_E))).comp t hdiv
      convert hexp.const_mul (B / R_E) using 1; ring
    rw [(ha2.fun_sub hb2).deriv]
    ring

/-! ## 6. Lemaître (1927) eq. (23): Hubble–Lemaître velocity-distance law -/

theorem eqHubbleLemaitreLaw : EqHubbleLemaitreLaw := by
  intro R t₀ hRcont hRpos hRdiff
  have hRt₀ : 0 < R t₀ := hRpos t₀
  have hinvCont : Continuous (fun u : ℝ => (R u)⁻¹) :=
    hRcont.inv₀ (fun u => (hRpos u).ne')
  let G : ℝ → ℝ := fun u => ∫ w in t₀..u, (R w)⁻¹
  have hG0 : G t₀ = 0 := intervalIntegral.integral_same
  have hGderiv : HasDerivAt G (R t₀)⁻¹ t₀ :=
    intervalIntegral.integral_hasDerivAt_right
      (hinvCont.intervalIntegrable t₀ t₀)
      (hinvCont.stronglyMeasurableAtFilter _ _)
      hinvCont.continuousAt
  have hle : 𝓝[<] t₀ ≤ 𝓝[≠] t₀ := nhdsWithin_mono t₀ (fun _ hx => ne_of_lt hx)
  have hRslope : Tendsto (fun t_e : ℝ => (R t₀ - R t_e) / (t₀ - t_e))
      (𝓝[<] t₀) (𝓝 (deriv R t₀)) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hRdiff.hasDerivAt).mono_left hle
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t_e ht_e
    have hne : t_e - t₀ ≠ 0 := sub_ne_zero.mpr (ne_of_lt ht_e)
    have hne' : t₀ - t_e ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht_e)
    simp only [slope_def_field]
    field_simp [hne, hne']
    ring
  have hDslope : Tendsto (fun t_e : ℝ => comovingDist R t_e t₀ / (t₀ - t_e))
      (𝓝[<] t₀) (𝓝 (R t₀)⁻¹) := by
    have h1 := (hasDerivAt_iff_tendsto_slope.mp hGderiv).mono_left hle
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t_e ht_e
    have hne : t_e - t₀ ≠ 0 := sub_ne_zero.mpr (ne_of_lt ht_e)
    have hne' : t₀ - t_e ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht_e)
    have hcd : comovingDist R t_e t₀ = -G t_e := by
      unfold comovingDist
      dsimp only [G]
      exact intervalIntegral.integral_symm t₀ t_e
    rw [hcd]
    simp only [slope_def_field, hG0, sub_zero]
    field_simp [hne, hne']
    ring
  have hRlim : Tendsto R (𝓝[<] t₀) (𝓝 (R t₀)) :=
    hRcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hden_lim : Tendsto (fun t_e : ℝ => R t_e * R t₀ * (comovingDist R t_e t₀ / (t₀ - t_e)))
      (𝓝[<] t₀) (𝓝 (R t₀ * R t₀ * (R t₀)⁻¹)) :=
    (hRlim.mul tendsto_const_nhds).mul hDslope
  have hden_val : R t₀ * R t₀ * (R t₀)⁻¹ = R t₀ := by field_simp [hRt₀.ne']
  rw [hden_val] at hden_lim
  have hquot : Tendsto
      (fun t_e : ℝ => ((R t₀ - R t_e) / (t₀ - t_e)) /
        (R t_e * R t₀ * (comovingDist R t_e t₀ / (t₀ - t_e))))
      (𝓝[<] t₀) (𝓝 (deriv R t₀ / R t₀)) :=
    hRslope.div hden_lim hRt₀.ne'
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t_e ht_e
  have hne : t₀ - t_e ≠ 0 := sub_ne_zero.mpr (ne_of_gt ht_e)
  have hRe : R t_e ≠ 0 := (hRpos t_e).ne'
  have hcd_pos : 0 < comovingDist R t_e t₀ := by
    unfold comovingDist
    exact intervalIntegral.integral_pos ht_e hinvCont.continuousOn
      (fun u _ => (inv_pos.mpr (hRpos u)).le) ⟨t_e, Set.left_mem_Icc.mpr ht_e.le, inv_pos.mpr (hRpos t_e)⟩
  field_simp [hne, hRe, hRt₀.ne', hcd_pos.ne']

end Einstein1927.Lemaitre
