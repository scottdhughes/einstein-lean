import EinsteinFormal.WeylPenrose1963.Proofs78
import EinsteinFormal.WeylPenrose1963.Statements78b

/-!
# Proofs of the statements of leg 78b

Proves `EinsteinFormal.WeylPenrose1963.Statements78b`. The trace over the first and fourth indices is computed term by
term; the other one follows by the skew-symmetry in the last pair, so the symmetry of the Ricci tensor is not used.
-/

set_option autoImplicit false

namespace Einstein1963.WeylPenrose

open Matrix Filter Topology Real
open EinsteinFormal.Core

private lemma riemann_skew_last (g : MetricField 4) (x : Point 4) (lam σ μ ν : Fin 4) :
    riemann g x lam σ μ ν = -(riemann g x lam σ ν μ) := by
  unfold riemann; ring

theorem eqWeylTraceFree : EqWeylTraceFree := by
    intro g x hgsym hdet
    have hmul_left : invMetric g x * g x = 1 := Matrix.nonsing_inv_mul (g x) hdet
    have hg_e : ∀ a b : Fin 4, g x a b = g x b a := fun a b => by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hgsym b) a
    have hgI_sym : (invMetric g x)ᵀ = invMetric g x := by
      unfold invMetric
      rw [Matrix.transpose_nonsing_inv, hgsym]
    have hgI_e : ∀ a b : Fin 4, invMetric g x a b = invMetric g x b a := fun a b => by
      simpa [Matrix.transpose_apply] using congrFun (congrFun hgI_sym b) a
    have hcontract_r : ∀ ν a : Fin 4,
        (∑ ρ : Fin 4, invMetric g x ρ ν * g x ρ a) = if ν = a then 1 else 0 := by
      intro ν a
      calc ∑ ρ : Fin 4, invMetric g x ρ ν * g x ρ a
        _ = ∑ ρ : Fin 4, invMetric g x ν ρ * g x ρ a := by
          refine Finset.sum_congr rfl fun ρ _ => ?_; rw [hgI_e ρ ν]
        _ = (invMetric g x * g x) ν a := by simp [Matrix.mul_apply]
        _ = if ν = a then 1 else 0 := by rw [hmul_left]; simp [Matrix.one_apply]
    have hcontract_tr : (∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * g x ρ ν) = 4 := by
      rw [Finset.sum_comm]
      calc ∑ ν : Fin 4, ∑ ρ : Fin 4, invMetric g x ρ ν * g x ρ ν
        _ = ∑ ν : Fin 4, (if ν = ν then (1 : ℝ) else 0) :=
          Finset.sum_congr rfl fun ν _ => hcontract_r ν ν
        _ = 4 := by simp
    have htr1 : ∀ σ μ : Fin 4,
        (∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * weylLow g x ρ σ μ ν) = 0 := by
      intro σ μ
      have hriem : (∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * riemannLow g x ρ σ μ ν) =
          ricci g x σ μ := by
        unfold riemannLow ricci
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        calc ∑ ν : Fin 4, ∑ ρ : Fin 4, ∑ lam : Fin 4,
              invMetric g x ρ ν * (g x ρ lam * riemann g x lam σ μ ν)
          _ = ∑ ν : Fin 4, ∑ lam : Fin 4,
                (∑ ρ : Fin 4, invMetric g x ρ ν * g x ρ lam) * riemann g x lam σ μ ν := by
            refine Finset.sum_congr rfl fun ν _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun lam _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ρ _ => ?_
            ring
          _ = ∑ ν : Fin 4, riemann g x ν σ μ ν := by
            refine Finset.sum_congr rfl fun ν _ => ?_
            simp_rw [hcontract_r ν]
            simp
      have hterm1 :
          (∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * (g x ρ μ * ricci g x σ ν)) =
            ricci g x σ μ := by
        rw [Finset.sum_comm]
        calc ∑ ν : Fin 4, ∑ ρ : Fin 4, invMetric g x ρ ν * (g x ρ μ * ricci g x σ ν)
          _ = ∑ ν : Fin 4, (∑ ρ : Fin 4, invMetric g x ρ ν * g x ρ μ) * ricci g x σ ν := by
            refine Finset.sum_congr rfl fun ν _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ρ _ => ?_
            ring
          _ = ∑ ν : Fin 4, (if ν = μ then 1 else 0) * ricci g x σ ν := by
            refine Finset.sum_congr rfl fun ν _ => ?_; rw [hcontract_r ν μ]
          _ = ricci g x σ μ := by simp
      have hterm2 :
          (∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * (g x ρ ν * ricci g x σ μ)) =
            4 * ricci g x σ μ := by
        calc ∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * (g x ρ ν * ricci g x σ μ)
          _ = (∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * g x ρ ν) * ricci g x σ μ := by
            simp_rw [← mul_assoc, ← Finset.sum_mul]
          _ = 4 * ricci g x σ μ := by rw [hcontract_tr]
      have hterm3 :
          (∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * (g x σ μ * ricci g x ρ ν)) =
            g x σ μ * ricciScalar g x := by
        unfold ricciScalar
        simp_rw [show ∀ ρ ν : Fin 4, invMetric g x ρ ν * (g x σ μ * ricci g x ρ ν) =
          g x σ μ * (invMetric g x ρ ν * ricci g x ρ ν) from fun _ _ => by ring]
        simp_rw [← Finset.mul_sum]
      have hterm4 :
          (∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * (g x σ ν * ricci g x ρ μ)) =
            ricci g x σ μ := by
        calc ∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * (g x σ ν * ricci g x ρ μ)
          _ = ∑ ρ : Fin 4, (∑ ν : Fin 4, invMetric g x ν ρ * g x ν σ) * ricci g x ρ μ := by
            refine Finset.sum_congr rfl fun ρ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ν _ => ?_
            rw [hgI_e ρ ν, hg_e σ ν]; ring
          _ = ∑ ρ : Fin 4, (if ρ = σ then 1 else 0) * ricci g x ρ μ := by
            refine Finset.sum_congr rfl fun ρ _ => ?_; rw [hcontract_r ρ σ]
          _ = ricci g x σ μ := by simp
      have hterm5 :
          (∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * (g x ρ μ * g x σ ν)) = g x σ μ := by
        rw [Finset.sum_comm]
        calc ∑ ν : Fin 4, ∑ ρ : Fin 4, invMetric g x ρ ν * (g x ρ μ * g x σ ν)
          _ = ∑ ν : Fin 4, (∑ ρ : Fin 4, invMetric g x ρ ν * g x ρ μ) * g x σ ν := by
            refine Finset.sum_congr rfl fun ν _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ρ _ => ?_
            ring
          _ = ∑ ν : Fin 4, (if ν = μ then 1 else 0) * g x σ ν := by
            refine Finset.sum_congr rfl fun ν _ => ?_; rw [hcontract_r ν μ]
          _ = g x σ μ := by simp
      have hterm6 :
          (∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * (g x ρ ν * g x σ μ)) = 4 * g x σ μ := by
        calc ∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * (g x ρ ν * g x σ μ)
          _ = ∑ ρ : Fin 4, (∑ ν : Fin 4, invMetric g x ρ ν * g x ρ ν) * g x σ μ := by
            refine Finset.sum_congr rfl fun ρ _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun ν _ => ?_; ring
          _ = (∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * g x ρ ν) * g x σ μ := by
            rw [← Finset.sum_mul]
          _ = 4 * g x σ μ := by rw [hcontract_tr]
      have hsplit :
          (∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * weylLow g x ρ σ μ ν) =
          (∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * riemannLow g x ρ σ μ ν) +
          (1 / 2 : ℝ) *
            ((∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * (g x ρ μ * ricci g x σ ν)) -
             (∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * (g x ρ ν * ricci g x σ μ)) -
             (∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * (g x σ μ * ricci g x ρ ν)) +
             (∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * (g x σ ν * ricci g x ρ μ))) -
          (ricciScalar g x / 6) *
            ((∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * (g x ρ μ * g x σ ν)) -
             (∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * (g x ρ ν * g x σ μ))) := by
        have hterm : ∀ (c : ℝ) (f : Fin 4 → Fin 4 → ℝ),
            (∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * (c * f ρ ν)) =
            c * ∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * f ρ ν := fun c f => by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ρ _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun ν _ => by ring
        unfold weylLow
        simp only [mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib, hterm]
      rw [hsplit, hriem, hterm1, hterm2, hterm3, hterm4, hterm5, hterm6]
      ring
    refine ⟨htr1, ?_⟩
    intro σ ν
    have hneg :
        (∑ ρ : Fin 4, ∑ μ : Fin 4, invMetric g x ρ μ * weylLow g x ρ σ μ ν) =
        -(∑ ρ : Fin 4, ∑ μ : Fin 4, invMetric g x ρ μ * weylLow g x ρ σ ν μ) := by
      simp_rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun μ _ => ?_
      have hsk : weylLow g x ρ σ μ ν = -(weylLow g x ρ σ ν μ) := by
        have hr_skew : riemannLow g x ρ σ μ ν = -(riemannLow g x ρ σ ν μ) := by
          unfold riemannLow
          simp_rw [riemann_skew_last g x _ σ μ ν, mul_neg, Finset.sum_neg_distrib]
        unfold weylLow; rw [hr_skew]; ring
      rw [hsk, mul_neg]
    rw [hneg, htr1 σ ν, neg_zero]

/-- The two coordinate formulas undo the map on the open diamond. -/
theorem penrose_inverse_left (y : Point 4) (hy : penroseDiamond y) :
    minkToPenroseT (penroseToMink y 0) (penroseToMink y 3) = y 3 ∧
    minkToPenroseChi (penroseToMink y 0) (penroseToMink y 3) = y 0 := by
  obtain ⟨h0, h1⟩ := hy
  have ha := abs_lt.mp (show |y 3| < π - y 0 by linarith)
  have e1 : penroseToMink y 3 + penroseToMink y 0 = tan ((y 3 + y 0) / 2) := by
    simp [penroseToMink]; ring
  have e2 : penroseToMink y 3 - penroseToMink y 0 = tan ((y 3 - y 0) / 2) := by
    simp [penroseToMink]; ring
  unfold minkToPenroseT minkToPenroseChi
  rw [e1, e2, arctan_tan (by linarith) (by linarith), arctan_tan (by linarith) (by linarith)]
  constructor <;> ring

/-- Every point of Minkowski space off the axis is reached: the image is all of `r > 0`. -/
theorem penrose_inverse_right (r t θ φ : ℝ) (hr : 0 < r) :
    penroseDiamond ![minkToPenroseChi r t, θ, φ, minkToPenroseT r t] ∧
    penroseToMink ![minkToPenroseChi r t, θ, φ, minkToPenroseT r t] = ![r, θ, φ, t] := by
  have hlt : arctan (t - r) < arctan (t + r) := arctan_strictMono (by linarith)
  have a1 := arctan_lt_pi_div_two (t + r)
  have a2 := neg_pi_div_two_lt_arctan (t - r)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [minkToPenroseChi]; linarith
  · have : |minkToPenroseT r t| < π - minkToPenroseChi r t := by
      unfold minkToPenroseT minkToPenroseChi
      rw [abs_lt]; constructor <;> linarith
    simp; linarith
  · have e1 : (minkToPenroseT r t + minkToPenroseChi r t) / 2 = arctan (t + r) := by
      unfold minkToPenroseT minkToPenroseChi; ring
    have e2 : (minkToPenroseT r t - minkToPenroseChi r t) / 2 = arctan (t - r) := by
      unfold minkToPenroseT minkToPenroseChi; ring
    ext i; fin_cases i <;> simp [penroseToMink, e1, e2, tan_arctan]

/-- `ℐ⁺` (`T = π - χ`) is null: its tangent direction `∂_χ - ∂_T` is orthogonal to every tangent vector, itself
included. The metric does not depend on `T`, so the point is general. -/
theorem scriPlus_null (y w : Point 4) (hw : w 3 = -w 0) :
    ∑ a, ∑ b, (![1, 0, 0, -1] : Point 4) a * gEinsteinCylinder y a b * w b = 0 := by
  simp [gEinsteinCylinder, Einstein1922.Friedmann.gFLRW, Fin.sum_univ_four, hw]

/-- `ℐ⁻` (`T = χ - π`) is null in the same sense. -/
theorem scriMinus_null (y w : Point 4) (hw : w 3 = w 0) :
    ∑ a, ∑ b, (![1, 0, 0, 1] : Point 4) a * gEinsteinCylinder y a b * w b = 0 := by
  simp [gEinsteinCylinder, Einstein1922.Friedmann.gFLRW, Fin.sum_univ_four, hw]

/-- The end point of the outgoing ray `t - r = u` lies on `ℐ⁺`, and each point of `ℐ⁺` belongs to exactly one `u`. -/
theorem scriPlus_endpoint :
    (∀ u : ℝ, π / 2 + arctan u = π - (π / 2 - arctan u) ∧ 0 < π / 2 - arctan u ∧ π / 2 - arctan u < π) ∧
    (∀ χ : ℝ, 0 < χ → χ < π → ∃! u : ℝ, π / 2 - arctan u = χ) := by
  refine ⟨fun u => ⟨by ring, ?_, ?_⟩, fun χ h0 h1 => ⟨tan (π / 2 - χ), ?_, ?_⟩⟩
  · linarith [arctan_lt_pi_div_two u]
  · linarith [neg_pi_div_two_lt_arctan u]
  · show π / 2 - arctan (tan (π / 2 - χ)) = χ
    rw [arctan_tan (by linarith) (by linarith)]; ring
  · intro u hu
    have : arctan u = π / 2 - χ := by linarith
    rw [← this, tan_arctan]

/-- Past null infinity: `Ω = 0`, `∂_T Ω = sin χ ≠ 0`, and incoming rays `t + r = v` start on it. -/
theorem scriMinus_clauses :
    (∀ χ : ℝ, 0 < χ → χ < π → penroseOmega (χ - π) χ = 0 ∧
      deriv (fun s => penroseOmega s χ) (χ - π) = sin χ ∧ sin χ ≠ 0) ∧
    (∀ v : ℝ, Tendsto (fun r => minkToPenroseT r (v - r)) atTop (𝓝 (arctan v - π / 2)) ∧
      Tendsto (fun r => minkToPenroseChi r (v - r)) atTop (𝓝 (arctan v + π / 2)) ∧
      arctan v - π / 2 = (arctan v + π / 2) - π) := by
  have hO : ∀ T χ : ℝ, penroseOmega T χ = cos T + cos χ := eqPenroseConformalCompactification.1
  refine ⟨fun χ h0 h1 => ⟨?_, ?_, (sin_pos_of_pos_of_lt_pi h0 h1).ne'⟩, fun v => ?_⟩
  · rw [hO, cos_sub_pi]; ring
  · simp_rw [hO]
    simp [sin_sub_pi]
  · have hl : Tendsto (fun r : ℝ => arctan (v - r - r)) atTop (𝓝 (-(π / 2))) := by
      have : Tendsto (fun r : ℝ => v - r - r) atTop atBot := by
        have h2 : Tendsto (fun r : ℝ => v + (-2) * r) atTop atBot :=
          tendsto_atBot_add_const_left _ v (tendsto_id.const_mul_atTop_of_neg (by norm_num))
        exact h2.congr fun r => by ring
      exact (tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp this
    refine ⟨?_, ?_, by ring⟩
    · have := (tendsto_const_nhds (x := arctan v)).add hl
      simpa [minkToPenroseT, sub_eq_add_neg] using this
    · have := (tendsto_const_nhds (x := arctan v)).sub hl
      simpa [minkToPenroseChi, sub_neg_eq_add] using this

/-- `I⁺`, `I⁻`, `I⁰`: `Ω` and both its first derivatives vanish there. -/
theorem exceptional_points :
    ∀ p ∈ ({(π, 0), (-π, 0), (0, π)} : Set (ℝ × ℝ)),
      penroseOmega p.1 p.2 = 0 ∧ deriv (fun s => penroseOmega s p.2) p.1 = 0 ∧
      deriv (fun s => penroseOmega p.1 s) p.2 = 0 := by
  have hO : ∀ T χ : ℝ, penroseOmega T χ = cos T + cos χ := eqPenroseConformalCompactification.1
  rintro p (rfl | rfl | rfl) <;> simp [hO]

/-- On the closed diamond, `Ω = 0` exactly on the outer edge `|T| + χ = π`. -/
theorem omega_zero_iff (T χ : ℝ) (h0 : 0 ≤ χ) (h : |T| + χ ≤ π) :
    penroseOmega T χ = 0 ↔ |T| + χ = π := by
  have hO : penroseOmega T χ = cos |T| + cos χ := by
    rw [cos_abs]; exact eqPenroseConformalCompactification.1 T χ
  have hT := abs_nonneg T
  rw [hO]
  constructor
  · intro hz
    by_contra hne
    have hlt : |T| < π - χ := lt_of_le_of_ne (by linarith) (fun e => hne (by linarith))
    have := cos_lt_cos_of_nonneg_of_le_pi hT (by linarith) hlt
    rw [cos_pi_sub] at this; linarith
  · intro he
    rw [show |T| = π - χ by linarith, cos_pi_sub]; ring

theorem eqPenroseInverse : EqPenroseInverse :=
  ⟨penrose_inverse_left, fun r t θ φ hr => penrose_inverse_right r t θ φ hr⟩

theorem eqPenroseScriNull : EqPenroseScriNull :=
  ⟨fun y w hw => scriPlus_null y w hw, fun y w hw => scriMinus_null y w hw⟩

theorem eqPenroseRays : EqPenroseRays := by
  refine ⟨scriPlus_endpoint.1, scriPlus_endpoint.2, fun v => ?_, fun χ h0 h1 => ⟨tan (χ - π / 2), ?_, ?_⟩⟩
  · obtain ⟨h1, h2, h3⟩ := scriMinus_clauses.2 v
    exact ⟨h1, h2, h3, by linarith [neg_pi_div_two_lt_arctan v], by linarith [arctan_lt_pi_div_two v]⟩
  · show arctan (tan (χ - π / 2)) + π / 2 = χ
    rw [arctan_tan (by linarith) (by linarith)]; ring
  · intro v hv
    have : arctan v = χ - π / 2 := by linarith
    rw [← this, tan_arctan]

theorem eqPenroseScriMinus : EqPenroseScriMinus := scriMinus_clauses.1

theorem eqPenroseEdge : EqPenroseEdge := ⟨omega_zero_iff, exceptional_points⟩

end Einstein1963.WeylPenrose
