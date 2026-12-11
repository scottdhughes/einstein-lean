import EinsteinFormal.TOV1939.Defs75

/-!
# Statements for Tolman (1939), Oppenheimer–Volkoff (1939), and Buchdahl (1959): Relativistic Stars, leg 75

Strictly proof-isolated statement file (imports only `Defs75`). Each statement is a standalone `Prop` proved in
`Proofs75`:

* `EqTOVFieldEquationsAndODE`:
  For any `C²` static spherically symmetric metric `gTOV A B` on `tovChart A B x` with enclosed mass
  `m = tovMass A`:
  (1) `invMetric (gTOV A B) x = gTOVInv A B x`, and `tovFieldEq A B ρ p x` implies the TOV mass equation
      `TOVMassODE m ρ r` and potential equation `TOVPotentialODE B m p r`;
  (2) when `tovFieldEq A B ρ p` holds on a neighborhood of `x` (`A` is `C²`, `B` is `C²`, `p` is differentiable),
      pressure isotropy and the Bianchi identity derive the exact **Tolman–Oppenheimer–Volkoff (1939) ODE**
      `TOVPressureODE m ρ p r`;
  (3) relativistic gravity strictly steepens the pressure gradient relative to Newtonian hydrostatic equilibrium:
      whenever `ρ > 0`, `p > 0`, `0 < m`, `2 m < r`, `TOVPressureODE m ρ p r` implies
      `deriv p r < -(ρ r * m r / r ^ 2)`.
* `EqTOVSchwarzschildInteriorMatch`:
  Schwarzschild's Feb. 1916 constant-density fluid sphere (`Schwarzschild1916.gSchwInt Rc Ra`, `pSchwInt ρ₀ Rc Ra`)
  with `ρ₀ = 3 / (8 π Rc²)` and `m(r) = r³ / (2 Rc²)` is an exact solution of all three TOV equations
  (`TOVMassODE`, `TOVPotentialODE`, `TOVPressureODE`) throughout `0 < r < Ra`, with `gTOV` matching `gSchwInt`
  identically and agreeing with `gSchw (2 M)` at `r = Ra`, with `p(Ra) = 0` (`M = (4 π / 3) ρ₀ Ra³`).
* `EqBuchdahlCompactnessBound`:
  **Buchdahl's (1959) compactness bound (`2 M / R < 8/9`) for supplied `m`, `ζ`:**
  (1) **Buchdahl differential identity:** for any `C²` metric `gTOV A B` with `A = f⁻²`, `B = ζ²` (`f, ζ > 0`),
      and `f(r)² = 1 − 2 m(r)/r`, isotropic pressure (`G_{00}/A = G_{11}/r²`) yields the exact identity
      `deriv (fun r => f r * deriv ζ r / r) r = (ζ r / f r) * deriv (fun r => m r / r ^ 3) r`;
  (2) **Compactness bound:** for any functions `m`, `ζ` on `[0, R]` (`R > 0`,
      total mass `M = m(R) > 0`, `2 M < R`) with positive continuous lapse `ζ` on `[0, R]` (`ζ` `C²` on `(0, R]`),
      positive `f = √(1 − 2 m/r)` on `(0, R]`, non-increasing average density `deriv (fun r => m r / r ^ 3) r ≤ 0`
      on `(0, R]`, exterior Schwarzschild surface matching `ζ(R) = √(1 − 2 M / R)` and
      `f(R) · ζ'(R) / R = M / R³`, and Buchdahl's identity (1) as a hypothesis on `(0, R]`:
      the central lapse obeys `ζ(0) ≤ (3 / 2) √(1 − 2 M / R) − 1 / 2`, and consequently `0 < ζ(0)` forces
      **`2 * M / R < 8 / 9`**!
-/

namespace Einstein1939.TOV

open Matrix Filter Topology Set
open EinsteinFormal.Core
open Einstein1916.Schwarzschild (gSchw gSchwInt schwIntS schwIntB pSchwInt TfluidStatic)

/-- Derivation of the exact Tolman–Oppenheimer–Volkoff (1939) mass, potential, and hydrostatic-equilibrium
equations directly from all 16 components of `Core.einsteinTensor` on `gTOV A B`, plus strict steepening
relative to Newtonian gravity. -/
def EqTOVFieldEquationsAndODE : Prop :=
  (∀ (A B ρ p : ℝ → ℝ) (x : Point 4),
    ContDiffAt ℝ 2 A (x 0) → ContDiffAt ℝ 2 B (x 0) → tovChart A B x →
    invMetric (gTOV A B) x = gTOVInv A B x ∧
    (tovFieldEq A B ρ p x →
      TOVMassODE (tovMass A) ρ (x 0) ∧ TOVPotentialODE B (tovMass A) p (x 0))) ∧
  (∀ (A B ρ p : ℝ → ℝ) (x : Point 4),
    ContDiffAt ℝ 2 A (x 0) → ContDiffAt ℝ 2 B (x 0) → DifferentiableAt ℝ p (x 0) →
    tovChart A B x →
    (∀ᶠ r in 𝓝 (x 0), tovFieldEq A B ρ p (Function.update x 0 r)) →
    TOVPressureODE (tovMass A) ρ p (x 0)) ∧
  (∀ (m ρ p : ℝ → ℝ) (r : ℝ),
    0 < r → 0 < m r → 2 * m r < r → 0 < ρ r → 0 < p r →
    TOVPressureODE m ρ p r →
    deriv p r < -(ρ r * m r / r ^ 2))

/-- Exact identification of Schwarzschild's (1916) incompressible fluid sphere as an analytic constant-density
solution of the Tolman–Oppenheimer–Volkoff equations matching exterior `gSchw (2 M)` at `r = Ra`. -/
def EqTOVSchwarzschildInteriorMatch : Prop :=
  ∀ (Rc Ra : ℝ), 0 < Rc → 0 < Ra → Ra < Rc → (9 / 8 : ℝ) * (Ra ^ 3 / Rc ^ 2) < Ra →
    let ρ₀ := 3 / (8 * Real.pi * Rc ^ 2)
    let A := fun r : ℝ => (1 - r ^ 2 / Rc ^ 2)⁻¹
    let B := fun r : ℝ => schwIntB Rc Ra r ^ 2
    let p := pSchwInt ρ₀ Rc Ra
    (∀ x : Point 4, gTOV A B x = gSchwInt Rc Ra x) ∧
    (∀ r : ℝ, 0 < r → r < Ra →
      tovMass A r = r ^ 3 / (2 * Rc ^ 2) ∧
      tovMass A r = (4 * Real.pi / 3) * ρ₀ * r ^ 3 ∧
      TOVMassODE (tovMass A) (fun _ => ρ₀) r ∧
      TOVPotentialODE B (tovMass A) p r ∧
      TOVPressureODE (tovMass A) (fun _ => ρ₀) p r) ∧
    (∀ x : Point 4, x 0 = Ra →
      gTOV A B x = gSchw (2 * tovMass A Ra) x ∧ p Ra = 0)

/-- Buchdahl's (1959) compactness bound (`2 M / R < 8/9`) for supplied `m`, `ζ`:
(1) exact derivation of Buchdahl's differential identity `d/dr (f ζ' / r) = (ζ / f) d/dr (m / r³)` from
    isotropic pressure `G_{00}/A = G_{11}/r²` in `Core.CoordinateGR`;
(2) for any `m`, `ζ` satisfying Buchdahl's identity, non-increasing `m / r³` and the boundary matching at `R`,
    `ζ(0) ≤ (3/2) √(1 − 2 M / R) − 1/2`, and hence `0 < ζ(0)` forces `2 M / R < 8/9`. -/
def EqBuchdahlCompactnessBound : Prop :=
  (∀ (f ζ : ℝ → ℝ) (x : Point 4),
    let A := fun r => (f r ^ 2)⁻¹
    let B := fun r => ζ r ^ 2
    ContDiffAt ℝ 2 f (x 0) → ContDiffAt ℝ 2 ζ (x 0) →
    0 < x 0 → 0 < f (x 0) → 0 < ζ (x 0) → Real.sin (x 1) ≠ 0 →
    einsteinTensor (gTOV A B) x 0 0 / A (x 0) = einsteinTensor (gTOV A B) x 1 1 / x 0 ^ 2 →
    deriv (fun r => f r * deriv ζ r / r) (x 0) =
      (ζ (x 0) / f (x 0)) * deriv (fun r => tovMass A r / r ^ 3) (x 0)) ∧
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
    ζ 0 ≤ (3 / 2 : ℝ) * Real.sqrt (1 - 2 * m R / R) - 1 / 2 ∧
    (0 < ζ 0 → 2 * m R / R < 8 / 9))

end Einstein1939.TOV
