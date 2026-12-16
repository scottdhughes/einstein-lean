import EinsteinFormal.TOV1939.Defs75b

/-!
# Statements for Buchdahl (1959) Quantitative Central-Lapse Margin, leg 75b

Strictly proof-isolated statement file (imports only `Defs75b`). Strengthens leg 75's headline `2M/R < 8/9` bound by
exposing the sharp quadratic central-lapse margin `2M/R ≤ 8/9 − (4/9) ζ(0) (1 + ζ(0))`:

* `EqBuchdahlQuantitativeMargin`:
  (1) algebraic margin and equality characterization for `0 < R`, `2M < R`, `0 ≤ ζ₀`:
      `ζ₀ ≤ (3/2) √(1 − 2M/R) − 1/2 → 2M/R ≤ buchdahlMaxCompactness ζ₀`, with equality iff
      `ζ₀ = (3/2) √(1 − 2M/R) − 1/2`, and monotonicity below `8/9` for any lower bound `0 < ε ≤ ζ₀`;
  (2) the same margin for any `m`, `ζ` satisfying Buchdahl's identity, non-increasing `m / r³` and the boundary
      matching (the hypotheses of leg 75);
  (3) exact saturation `2M/Ra = buchdahlMaxCompactness (schwIntB Rc Ra 0)` by Schwarzschild's 1916 constant-density
      interior fluid sphere.
-/

namespace Einstein1939.TOV

open Set
open Einstein1916.Schwarzschild (schwIntB)

/-- Central-lapse compactness margin `2M/R ≤ 8/9 − (4/9) ζ(0) (1 + ζ(0))` and its exact saturation by Schwarzschild's
constant-density interior solution. The margin is Buchdahl's (1959) (3.8), p. 1029, solved for `2M/R`. In print:
`0 ≤ ζ(0)`, p. 1029, there a requirement on the sphere, here a conclusion; and `0 < ζ(0)` for the constant-density
sphere below the limit, Schwarzschild (1916), p. 433: the velocity of light at the centre, `2 / (3 cos χ_a − 1)`, whose
reciprocal is this `ζ(0)`, becomes infinite as soon as `cos χ_a = 1/3`. That `ζ` is `C²` and `m` differentiable on
`(0, R]` is an added hypothesis. Unprinted: the margin in this form with its equality clauses, its monotonicity and the
comparison with `8/9`, and the saturation. -/
def EqBuchdahlQuantitativeMargin : Prop :=
  (∀ M R ζ₀ : ℝ, 0 < R → 2 * M < R → 0 ≤ ζ₀ →
    (ζ₀ ≤ (3 / 2 : ℝ) * Real.sqrt (1 - 2 * M / R) - 1 / 2 →
      2 * M / R ≤ buchdahlMaxCompactness ζ₀) ∧
    (ζ₀ = (3 / 2 : ℝ) * Real.sqrt (1 - 2 * M / R) - 1 / 2 ↔
      2 * M / R = buchdahlMaxCompactness ζ₀) ∧
    (∀ ε : ℝ, 0 < ε → ε ≤ ζ₀ →
      buchdahlMaxCompactness ζ₀ ≤ buchdahlMaxCompactness ε ∧
      buchdahlMaxCompactness ε < 8 / 9)) ∧
  (∀ (m ζ : ℝ → ℝ) (R : ℝ),
    0 < R → 0 < m R → 2 * m R < R →
    ContinuousOn ζ (Icc 0 R) →
    (∀ r ∈ Ioc 0 R, 2 * m r < r) →
    (∀ r ∈ Ioc 0 R, ContDiffAt ℝ 2 ζ r ∧ 0 < ζ r) →
    (∀ r ∈ Ioc 0 R, DifferentiableAt ℝ m r ∧ deriv (fun s => m s / s ^ 3) r ≤ 0) →
    (∀ r ∈ Ioc 0 R,
      deriv (fun s => Real.sqrt (1 - 2 * m s / s) * deriv ζ s / s) r =
        (ζ r / Real.sqrt (1 - 2 * m r / r)) * deriv (fun s => m s / s ^ 3) r) →
    ζ R = Real.sqrt (1 - 2 * m R / R) →
    Real.sqrt (1 - 2 * m R / R) * deriv ζ R / R = m R / R ^ 3 →
    0 ≤ ζ 0 ∧ 2 * m R / R ≤ buchdahlMaxCompactness (ζ 0)) ∧
  (∀ Rc Ra : ℝ, 0 < Rc → 0 < Ra → Ra < Rc → (9 / 8 : ℝ) * (Ra ^ 3 / Rc ^ 2) < Ra →
    let M := Ra ^ 3 / (2 * Rc ^ 2)
    let ζ₀ := schwIntB Rc Ra 0
    0 < ζ₀ ∧ 2 * M / Ra = buchdahlMaxCompactness ζ₀)

end Einstein1939.TOV
