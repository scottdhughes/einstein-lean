import EinsteinFormal.Schwerkraft1911.Statements58
import EinsteinFormal.Elektrodynamik1905.Proofs17
import EinsteinFormal.Elektrodynamik1905.Proofs16

namespace Einstein1911.Schwerkraft

/-!
# Proofs of leg 58 (1911, *Über den Einfluß der Schwerkraft auf die Ausbreitung des Lichtes*), pp. 899–905

* `Eq899`: the first derivatives as functions (`HasDerivAt` for the polynomials), then the second.
* `Eq902First`: `entgegen c` at 0 by `HasDerivAt.div` of 1 + v/c by √(1 − (v/c)²) (the inner derivative 0 at 0);
  the square-root form from 1 − x² = (1 + x)(1 − x) with x = v/c, |x| < 1; the strict bound from √(1 − x²) < 1.
* `Eq901`: T = (S − c)/γ with S = √(c² + 2γh), S² = c² + 2γh, S > c; the derivative h/c of S − c at γ = 0
  (`HasDerivAt.sqrt`, inner value c² ≠ 0); S < c + γh/c by squaring; the chain rule with `Eq902First`'s 1/c at the
  inner value 0 (`HasDerivAt.comp_of_eq`).
* `Eq902Bridge`: leg 17's `eq913EnergyRatio` at a = −1, b = c = 0, φ = π, and ω′ unfolded.
* `Eq1Eq2`, `Eq903Cycle`, `Eq905`: field algebra; the iff of `Eq903Cycle` by cancelling γh ≠ 0.
-/

open Einstein1915.Nov4 (Pt pd)
open Einstein1915.Nov18 (rr pl cOldFirst huygens)
open Einstein1905.Elektrodynamik (omega' energyE energyE' amp2E Transverse)

theorem eq899 : Eq899 := by
  intro a b u γ t
  have d1 : deriv (fun s : ℝ => (a + b * s) - (u * s + γ * s ^ 2 / 2)) = fun s => b - (u + γ * s) := by
    funext s
    have h : HasDerivAt (fun s : ℝ => (a + b * s) - (u * s + γ * s ^ 2 / 2)) (b - (u + γ * s)) s :=
      ((((hasDerivAt_id s).const_mul b).const_add a).sub
        (((hasDerivAt_id s).const_mul u).add (((hasDerivAt_pow 2 s).const_mul γ).div_const 2))).congr_deriv
        (by norm_num; ring)
    exact h.deriv
  have d2 : deriv (fun s : ℝ => b - (u + γ * s)) t = -γ := by
    have h : HasDerivAt (fun s : ℝ => b - (u + γ * s)) (-γ) t :=
      ((((hasDerivAt_id t).const_mul γ).const_add u).const_sub b).congr_deriv (by ring)
    exact h.deriv
  have d3 : deriv (fun s : ℝ => a + b * s) = fun _ => b := by
    funext s
    have h : HasDerivAt (fun s : ℝ => a + b * s) b s :=
      (((hasDerivAt_id s).const_mul b).const_add a).congr_deriv (by ring)
    exact h.deriv
  refine ⟨?_, ?_⟩
  · rw [d1, d2]
  · rw [d3]
    simp

theorem eq902First : Eq902First := by
  intro c hc
  have hc0 : c ≠ 0 := hc.ne'
  have e0 : entgegen c 0 = 1 := by simp [entgegen]
  refine ⟨e0, ?_, ?_, ?_, ?_, ?_⟩
  · have hnum : HasDerivAt (fun v : ℝ => 1 + v / c) (1 / c) 0 :=
      (((hasDerivAt_id (0 : ℝ)).div_const c).const_add 1).congr_deriv (by simp)
    have hin : HasDerivAt (fun v : ℝ => 1 - (v / c) ^ 2) 0 0 :=
      ((((hasDerivAt_id (0 : ℝ)).div_const c).pow 2).const_sub 1).congr_deriv (by simp)
    have hden : HasDerivAt (fun v : ℝ => Real.sqrt (1 - (v / c) ^ 2)) 0 0 :=
      (hin.sqrt (by simp)).congr_deriv (by simp)
    have h := hnum.div hden (by simp)
    exact h.congr_deriv (by simp)
  · intro v
    rw [e0]
    unfold entgegenFirst
    ring
  · intro γ h
    unfold entgegenFirst
    ring
  · intro v hv
    have hx : |v / c| < 1 := by
      rw [abs_div, abs_of_pos hc, div_lt_one hc]
      exact hv
    unfold entgegen
    generalize v / c = x at *
    obtain ⟨h1, h2⟩ := abs_lt.mp hx
    have hp : 0 < 1 + x := by linarith
    have hm : 0 < 1 - x := by linarith
    have hfac : 1 - x ^ 2 = (1 + x) * (1 - x) := by ring
    rw [hfac, Real.sqrt_mul hp.le, Real.sqrt_div hp.le]
    have hsp : 0 < Real.sqrt (1 + x) := Real.sqrt_pos.mpr hp
    have hsm : 0 < Real.sqrt (1 - x) := Real.sqrt_pos.mpr hm
    have hsq : Real.sqrt (1 + x) * Real.sqrt (1 + x) = 1 + x := Real.mul_self_sqrt hp.le
    field_simp
    linarith
  · intro v hv0 hvc
    unfold entgegenFirst entgegen
    have hx0 : 0 < v / c := div_pos hv0 hc
    have hx1 : v / c < 1 := (div_lt_one hc).mpr hvc
    generalize v / c = x at *
    have hq : 0 < 1 - x ^ 2 := by nlinarith
    have hs : 0 < Real.sqrt (1 - x ^ 2) := Real.sqrt_pos.mpr hq
    have hs1 : Real.sqrt (1 - x ^ 2) < 1 := by
      rw [Real.sqrt_lt' one_pos]
      nlinarith
    rw [lt_div_iff₀ hs]
    have := mul_lt_mul_of_pos_left hs1 (by linarith : (0 : ℝ) < 1 + x)
    linarith

theorem eq901 : Eq901 := by
  intro c h hc hh
  have hc0 : c ≠ 0 := hc.ne'
  have h0 : Real.sqrt (c ^ 2 + 2 * 0 * h) - c = 0 := by
    rw [show c ^ 2 + 2 * 0 * h = c ^ 2 by ring, Real.sqrt_sq hc.le]
    ring
  have hin : HasDerivAt (fun γ : ℝ => c ^ 2 + 2 * γ * h) (2 * h) 0 :=
    ((((hasDerivAt_id (0 : ℝ)).const_mul 2).mul_const h).const_add (c ^ 2)).congr_deriv (by ring)
  have hS : HasDerivAt (fun γ : ℝ => Real.sqrt (c ^ 2 + 2 * γ * h) - c) (h / c) 0 := by
    have hs := (hin.sqrt (by simp [hc0])).sub_const c
    refine hs.congr_deriv ?_
    rw [show c ^ 2 + 2 * 0 * h = c ^ 2 by ring, Real.sqrt_sq hc.le]
    field_simp
  refine ⟨?_, h0, hS, ?_, ?_⟩
  · intro γ hγ
    have hγ0 : γ ≠ 0 := hγ.ne'
    have hpos : 0 ≤ c ^ 2 + 2 * γ * h := by positivity
    have hsq := Real.sq_sqrt hpos
    have hlt : c < Real.sqrt (c ^ 2 + 2 * γ * h) := by
      rw [Real.lt_sqrt hc.le]
      nlinarith
    unfold ankunft
    generalize Real.sqrt (c ^ 2 + 2 * γ * h) = S at *
    refine ⟨div_pos (by linarith) hγ, ?_, ?_⟩
    · field_simp
      linear_combination (-1 : ℝ) * hsq
    · field_simp
  · intro γ hγ
    have hy : 0 < c + γ * h / c := by positivity
    have hlt : Real.sqrt (c ^ 2 + 2 * γ * h) < c + γ * h / c := by
      rw [Real.sqrt_lt' hy]
      have hq : (c + γ * h / c) ^ 2 = c ^ 2 + 2 * γ * h + (γ * h / c) ^ 2 := by
        field_simp
        ring
      rw [hq]
      have : 0 < (γ * h / c) ^ 2 := by positivity
      linarith
    linarith
  · have hE : HasDerivAt (fun v => entgegen c v) (1 / c) 0 := (eq902First c hc).2.1
    have hc := HasDerivAt.comp_of_eq 0 hE hS h0.symm
    exact hc.congr_deriv (by field_simp)

theorem eq902Bridge : Eq902Bridge := by
  intro V v ω R A hv hT hR hA
  have hd : Einstein1905.Elektrodynamik.IsDirection (-1) 0 0 := by
    unfold Einstein1905.Elektrodynamik.IsDirection
    norm_num
  have h := (Einstein1905.Elektrodynamik.eq913EnergyRatio V v ω (-1) 0 0 Real.pi R A hv hd
    Real.cos_pi.symm hT hR hA).2.1
  rw [Real.cos_pi] at h
  refine ⟨?_, ?_⟩
  · rw [h]
    unfold entgegen
    congr 1
    ring
  · unfold omega' Einstein1905.Elektrodynamik.beta entgegen
    ring

theorem eq1Eq2 : Eq1Eq2 := by
  intro E₂ ν₂ γ h c Φ hc
  unfold entgegenFirst
  refine ⟨rfl, by ring, fun hΦ => by rw [hΦ]; ring, by ring, by ring, fun hΦ => by rw [hΦ]⟩

theorem eq903Cycle : Eq903Cycle := by
  intro E M M' M₀ γ h c hc
  refine ⟨by ring, by ring, fun hgh => ?_, fun hgh => ?_, by ring⟩
  · constructor
    · intro heq
      have h2 : (M' - M) * (γ * h) = E / c ^ 2 * (γ * h) := by
        linear_combination (-1 : ℝ) * heq
      exact mul_right_cancel₀ hgh h2
    · intro heq
      linear_combination (-(γ * h)) * heq
  · linear_combination (E / c ^ 2 - M' + M) * hgh

theorem eq905 : Eq905 := by
  intro ν₀ Φ c hν
  refine ⟨?_, fun hΦ hν0 hc => ?_⟩
  · rw [show ν₀ - ν₀ * (1 + Φ / c ^ 2) = ν₀ * (-Φ / c ^ 2) by ring, mul_div_cancel_left₀ _ hν]
  · have hc2 : 0 < c ^ 2 := lt_of_le_of_ne (sq_nonneg c) (Ne.symm (pow_ne_zero 2 hc))
    have hneg : Φ / c ^ 2 < 0 := div_neg_of_neg_of_pos hΦ hc2
    have := mul_neg_of_pos_of_neg hν0 hneg
    linarith

end Einstein1911.Schwerkraft
