import EinsteinFormal.KerrNewman1965.Defs72

/-!
# Statements for Kerr–Newman (1965) charged rotating black holes, leg 72

Strictly proof-isolated statement file (imports only `Defs72`). Each statement is a `Prop`, proved in `Proofs72`:

* `EqKerrNewmanMetricAndLimits`: algebraic structure, exact limits, and the roots of `Δ` for `gKN M a Q`:
  (1) symmetry `g_{μν} = g_{νμ}`, determinant `det gKN = −Σ² sin² θ ≠ 0`, and exact inverse `gKNInv` on `knChart`;
  (2) exact Kerr limit (`Q = 0`): `gKN M a 0 x = gKerr M a x` and `emFieldKN a 0 x = 0`;
  (3) exact Reissner–Nordström limit (`a = 0`): `gKN M 0 Q x = gRN (2 * M) Q x` and `emFieldKN 0 Q x = emFieldRN Q x`
      whenever `r > 0` and `rnFactor (2 * M) Q r ≠ 0`;
  (4) classification of the roots of `Δ` (`M > 0`, `a² + Q² > 0`): sub-extremal (`0 < a² + Q² < M²`, two
      roots `0 < r_- < M < r_+ < 2M`),
      extremal (`a² + Q² = M²`, a double root `r = M` with `Δ'(M) = 0`), and super-extremal (`M² < a² + Q²`,
      strictly `Δ(r) > 0` everywhere).
* `EqKerrNewmanMaxwell`: exact curved-space electrodynamics of the Kerr–Newman electromagnetic field on `knChart`:
  (1) antisymmetry `F_{μν} = −F_{νμ}`;
  (2) exact exterior derivative from the 4-potential `knPotential`: `F_{μν} = ∂_μ A_ν − ∂_ν A_μ`;
  (3) homogeneous Maxwell (Bianchi) identity `∂_μ F_{νρ} + ∂_ν F_{ρμ} + ∂_ρ F_{μν} = 0` for all `μ ν ρ : Fin 4`;
  (4) exact source-free curved-space covariant Maxwell equations in both Voss–Weyl divergence form
      `∑_μ ∂_μ (Σ sin θ · F^{μν}) = 0` and full Christoffel covariant divergence form `∇_μ F^{μν} = 0` for all `ν`.
* `EqKerrNewmanEinsteinMaxwell`: Newman et al. (1965) exact coupled 16-component rotating electrovacuum solution,
  in Boyer–Lindquist (1967) coordinates: on `knChart M a Q x`, the electromagnetic stress-energy tensor is
  trace-free (`g^{μν} T^{EM}_{μν} = 0`),
  the Ricci scalar vanishes (`ricciScalar (gKN M a Q) x = 0`), and all 16 coupled Einstein–Maxwell field equations
  hold identically:
  `ricci (gKN M a Q) x μ ν = -(8 * Real.pi) * emStressTensor (gKN M a Q) (emFieldKN a Q) x μ ν` and
  `einsteinTensor (gKN M a Q) x μ ν = -(8 * Real.pi) * emStressTensor (gKN M a Q) (emFieldKN a Q) x μ ν`.
-/

namespace Einstein1965.KerrNewman

open Matrix Finset
open EinsteinFormal.Core
open Einstein1963.Kerr (kerrSigma gKerr)
open Einstein1916.ReissnerNordstrom (rnFactor gRN emFieldRN emFieldUp emStressTensor)

/-- Unprinted: Algebraic invariants, exact inverse, Kerr (`Q = 0`) and Reissner–Nordström (`a = 0`) limits, and
classification of the roots of `Δ` (`a² + Q² > 0`) of the Boyer–Lindquist Kerr–Newman metric `gKN M a Q`. -/
def EqKerrNewmanMetricAndLimits : Prop :=
  (∀ (M a Q : ℝ) (x : Point 4),
    (∀ μ ν : Fin 4, gKN M a Q x μ ν = gKN M a Q x ν μ) ∧
    (knChart M a Q x →
      (gKN M a Q x).det = -(kerrSigma a (x 0) (x 1) ^ 2 * Real.sin (x 1) ^ 2) ∧
      (gKN M a Q x).det ≠ 0 ∧
      invMetric (gKN M a Q) x = gKNInv M a Q x)) ∧
  (∀ (M a : ℝ) (x : Point 4),
    gKN M a 0 x = gKerr M a x ∧ emFieldKN a 0 x = 0) ∧
  (∀ (M Q : ℝ) (x : Point 4), 0 < x 0 → rnFactor (2 * M) Q (x 0) ≠ 0 →
    gKN M 0 Q x = gRN (2 * M) Q x ∧ emFieldKN 0 Q x = emFieldRN Q x) ∧
  (∀ M a Q : ℝ, 0 < M →
    (0 < a ^ 2 + Q ^ 2 → a ^ 2 + Q ^ 2 < M ^ 2 →
      let rMinus := M - Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2)
      let rPlus := M + Real.sqrt (M ^ 2 - a ^ 2 - Q ^ 2)
      0 < rMinus ∧ rMinus < M ∧ M < rPlus ∧ rPlus < 2 * M ∧
      knDelta M a Q rMinus = 0 ∧ knDelta M a Q rPlus = 0 ∧
      (∀ r : ℝ, knDelta M a Q r = 0 ↔ r = rMinus ∨ r = rPlus) ∧
      (∀ r : ℝ, knDelta M a Q r < 0 ↔ rMinus < r ∧ r < rPlus)) ∧
    (a ^ 2 + Q ^ 2 = M ^ 2 →
      (∀ r : ℝ, knDelta M a Q r = (r - M) ^ 2) ∧
      (∀ r : ℝ, knDelta M a Q r = 0 ↔ r = M) ∧
      deriv (knDelta M a Q) M = 0) ∧
    (M ^ 2 < a ^ 2 + Q ^ 2 → ∀ r : ℝ, 0 < knDelta M a Q r))

/-- Exact curved-space Maxwell equations of the Kerr–Newman electromagnetic field `emFieldKN a Q` in `gKN M a Q`:
antisymmetry, exterior derivative `F_{μν} = ∂_μ A_ν − ∂_ν A_μ`, Bianchi identity, Voss–Weyl divergence
`∑_μ ∂_μ (Σ sin θ · F^{μν}) = 0`, and full Christoffel covariant divergence `∇_μ F^{μν} = 0`. -/
def EqKerrNewmanMaxwell : Prop :=
  ∀ (M a Q : ℝ) (x : Point 4), knChart M a Q x →
    (∀ μ ν : Fin 4, emFieldKN a Q x μ ν = -emFieldKN a Q x ν μ) ∧
    (∀ μ ν : Fin 4,
      emFieldKN a Q x μ ν =
        pderiv (fun z => knPotential a Q z ν) μ x - pderiv (fun z => knPotential a Q z μ) ν x) ∧
    (∀ μ ν ρ : Fin 4,
      pderiv (fun z => emFieldKN a Q z ν ρ) μ x +
      pderiv (fun z => emFieldKN a Q z ρ μ) ν x +
      pderiv (fun z => emFieldKN a Q z μ ν) ρ x = 0) ∧
    (∀ ν : Fin 4,
      ∑ μ : Fin 4,
        pderiv (fun z => kerrSigma a (z 0) (z 1) * Real.sin (z 1) *
          emFieldUp (gKN M a Q) (emFieldKN a Q) z μ ν) μ x = 0) ∧
    (∀ ν : Fin 4,
      ∑ μ : Fin 4,
        (pderiv (fun z => emFieldUp (gKN M a Q) (emFieldKN a Q) z μ ν) μ x +
          ∑ α : Fin 4, christoffel2 (gKN M a Q) μ α μ x * emFieldUp (gKN M a Q) (emFieldKN a Q) x α ν +
          ∑ α : Fin 4, christoffel2 (gKN M a Q) μ α ν x * emFieldUp (gKN M a Q) (emFieldKN a Q) x μ α) = 0)

/-- Newman et al. (1965) exact 16-component coupled rotating electrovacuum solution, in Boyer–Lindquist (1967)
coordinates: trace-free electromagnetic
stress-energy tensor, vanishing Ricci scalar, and all 16 Boyer–Lindquist Einstein–Maxwell field equations
`G_{μν} = R_{μν} = −8 π T^{EM}_{μν}` across `knChart M a Q x`. -/
def EqKerrNewmanEinsteinMaxwell : Prop :=
  ∀ (M a Q : ℝ) (x : Point 4), knChart M a Q x →
    (∑ μ : Fin 4, ∑ ν : Fin 4,
      invMetric (gKN M a Q) x μ ν * emStressTensor (gKN M a Q) (emFieldKN a Q) x μ ν = 0) ∧
    ricciScalar (gKN M a Q) x = 0 ∧
    (∀ μ ν : Fin 4,
      ricci (gKN M a Q) x μ ν =
        -(8 * Real.pi) * emStressTensor (gKN M a Q) (emFieldKN a Q) x μ ν) ∧
    (∀ μ ν : Fin 4,
      einsteinTensor (gKN M a Q) x μ ν =
        -(8 * Real.pi) * emStressTensor (gKN M a Q) (emFieldKN a Q) x μ ν)

end Einstein1965.KerrNewman
