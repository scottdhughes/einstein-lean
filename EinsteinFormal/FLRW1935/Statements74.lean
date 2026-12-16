import EinsteinFormal.FLRW1935.Defs74

/-!
# Statements for Robertson (1933–1936), Walker (1937), and Etherington (1933): Unified FLRW Cosmology, leg 74

Strictly proof-isolated statement file (imports only `Defs74`). Each statement is a standalone `Prop` proved in
`Proofs74`:

* `EqRWEinsteinEquations`:
  For arbitrary spatial curvature `k : ℝ` and any `C²` scale factor `a` (`a(t) ≠ 0`) on `rwChart k x`:
  (1) `invMetric (gRW k a) x = gRWInv k a x` and exact Ricci scalar
      `ricciScalar (gRW k a) x = 6 (a'' / a + ((a')² + k) / a²)`;
  (2) exact equivalence between ALL 16 cosmological Einstein field equations `rwFieldEq κ lam k a ρ p x`
      and the unified Friedmann–Robertson–Walker ODEs `RWEq1 κ lam k a ρ t ∧ RWEq2 κ lam k a p t`;
  (3) direct deduction of the cosmic acceleration equation `a'' / a = −(κ / 6)(ρ + 3 p) + λ / 3` and
      adiabatic fluid conservation `d(ρ a³)/dt + p d(a³)/dt = 0`.
  Robertson 1933 states the Ricci scalar as (A.9), p. 83, the equivalence (2) as (3.1)–(3.2), p. 66 (`RWEq1`,
  `RWEq2` at `c = 1`), and the conservation law as (3.3) and (3.6), p. 66, for the line element (2.2) with any
  spatial metric of constant curvature `k` (2.3) in which `du² > 0` (p. 65). The statement has (1) and (2) in
  Walker's chart (90) at every point of `rwChart`, also where `1 − k r² < 0`. The inverse metric (nearest, Note A,
  p. 83) and the acceleration equation (nearest, (3.2), and Robertson 1936a, (6.4), p. 197) are unprinted.
* `EqRWCurvaturePullbacks`:
  Exact coordinate bridges connecting `gRW k a` to all three classical spatial geometries and benchmark models:
  (1) `k = +1`: `Jᵀ g J` identity with the supplied Jacobian `J = rwClosedJac` of `rwClosedMap` (`r = sin χ`),
      taking `gRW 1 a` to `Friedmann1922.gFLRW a`;
  (2) `k = 0`: `gRW 0 a = gRWFlat a`, and the flat Einstein–de Sitter dust solution `a(t) = a₀ (t / t₀)^{2/3}`
      satisfies `RWEq1` and `RWEq2` with `k = 0, λ = 0, p = 0, κ ρ(t) = 4 / (3 t²)`;
  (3) `k = −1`: `Jᵀ g J` identity with the supplied Jacobian `J = rwOpenJac` of `rwOpenMap` (`r = sinh χ`),
      taking `gRW (−1) a` to `gRWOpen a`, and the open
      empty Milne universe `a(t) = t` satisfies `RWEq1` and `RWEq2` with `k = −1, λ = 0, ρ = p = 0`.
* `EqRWRedshiftAndEtherington`:
  Cosmological observables for arbitrary spatial curvature `k : ℝ`:
  (1) the FLRW closed forms `luminosityDist`, `angularDiamDist` satisfy `d_L = (1 + z)² d_A` for all `k : ℝ`
      (here it follows from the definitions). Etherington's (23), p. 770, `Δ = (1 + δλ/λ) Δ′`, with `Δ` the
      distance from brightness and `Δ′` the distance from apparent size (p. 762), has the first power; the square
      follows from it with `d_L = (1 + δλ/λ) Δ`, which the paper does not state. Etherington gives the square only
      as Tolman's, from a different interpretation of absolute brightness (p. 771);
  (2) redshift for rays with fixed `∫ dt / a`: along a family of radial light rays `t₀(tₑ)` maintaining constant
      comoving separation `comovingDist a tₑ (t₀ tₑ) = χ₀`, `deriv t₀ tₑ = a(t₀ tₑ) / a(tₑ) = 1 + z`
      (Robertson 1935, p. 292, (1.8): `s(t₂) = dt₂/dt′₂ = ξ(t₂)/ξ(t′₂)`, with `ξ` for `a` and the
      "Doppler shift-ratio" `s` for `1 + z`; earlier, Robertson 1933, p. 68: `Δt₀ = Δt₁ · R₀ / R₁`);
  (3) exact first- and second-order Hubble–deceleration expansion of luminosity distance at `tₑ = t₀`
      for `H₀ = a'(t₀) / a(t₀) > 0` and `q₀ = −a''(t₀) a(t₀) / a'(t₀)²`:
      `z'(t₀) = −H₀`, `z''(t₀) = (2 + q₀) H₀²`, `d_L'(t₀) = −1`, `d_L''(t₀) = 3 H₀`, giving exact
      first and second redshift derivatives `d(d_L)/dz|_{z=0} = 1 / H₀` and
      `d²(d_L)/dz²|_{z=0} = (d_L'' z' − d_L' z'') / (z')³ = (1 − q₀) / H₀` (independent of `k` through `O(z²)`!).
      Not in the six cited papers (Robertson 1933, 1935, 1936 (two papers), Walker 1937, Etherington 1933); the
      nearest is Robertson 1933, p. 68, (4.9), a red-shift law to second order in the distance, not in the time
      of emission; it expands (4.8), `1 − R₁/R₀`, not `z = R₀/R₁ − 1`. Robertson 1935, p. 292, is to first order.

The pullbacks of `EqRWCurvaturePullbacks` for `k = ±1`, with their Jacobians, are not stated in the six cited papers;
its identity for `k = 0` is Walker 1937, (90), p. 121, at `K = 0` (the flat form also in Robertson 1935, (0.3)–(0.4),
p. 286). The nearest printed forms for `k = ±1` are
the line elements of Robertson 1935, p. 286, (0.3)–(0.4), Robertson 1933, p. 84, (B.4) and (B.8), and Walker 1937,
p. 121, (90), with Walker's radial integral (96), p. 123. Robertson 1933 prints the Einstein–de Sitter scale factor,
`R = (0.75 κ E)^{1/3} (c t)^{2/3}`, (8.8), p. 78, among the universes of vanishing pressure (Table II, p. 77), which
gives the statement's `a` and its second equation; the density `κ ρ = 4 / (3 t²)` is not printed. Robertson 1935 names the
model (p. 300). Robertson 1933, Table II, p. 77, lists `R = c t` for `k = −1`, `E = 0`, `λ = 0` ("Minkowski space"),
the statement's case `a(t) = t`. Robertson 1935 gives Milne's model as the special case `R(T) = cT`, `k = −1` of his
(0.1) (p. 287) and `ξ(τ) = τ`, `k = −1` of his (2.1) (p. 298), and Walker 1937, (92), p. 121, has `R(t) ≡ t` under
Milne's hypothesis.
-/

namespace Einstein1935.FLRW

open Matrix Finset
open EinsteinFormal.Core
open Einstein1922.Friedmann (gFLRW)
open Einstein1927.Lemaitre (comovingDist)

/-- Full 16-component unified FLRW Einstein field equations over `Core.CoordinateGR` for arbitrary spatial
curvature `k : ℝ`, exact Ricci scalar, cosmic acceleration equation, and adiabatic conservation (Robertson 1933,
(3.1)–(3.2), (3.3), (3.6), p. 66, and (A.9), p. 83, there for any spatial metric of constant curvature; the inverse
metric and the acceleration equation unprinted; see the header). -/
def EqRWEinsteinEquations : Prop :=
  (∀ (k κ lam : ℝ) (a ρ p : ℝ → ℝ) (x : Point 4),
    ContDiffAt ℝ 2 a (x 3) → a (x 3) ≠ 0 → rwChart k x →
    invMetric (gRW k a) x = gRWInv k a x ∧
    ricciScalar (gRW k a) x =
      6 * (deriv (deriv a) (x 3) / a (x 3) + ((deriv a (x 3)) ^ 2 + k) / a (x 3) ^ 2) ∧
    (rwFieldEq κ lam k a ρ p x ↔
      RWEq1 κ lam k a ρ (x 3) ∧ RWEq2 κ lam k a p (x 3))) ∧
  (∀ (κ lam k : ℝ) (a ρ p : ℝ → ℝ) (t : ℝ),
    a t ≠ 0 → RWEq1 κ lam k a ρ t → RWEq2 κ lam k a p t →
    deriv (deriv a) t / a t = -(κ / 6) * (ρ t + 3 * p t) + lam / 3) ∧
  (∀ (κ lam k : ℝ) (a ρ p : ℝ → ℝ) (t : ℝ),
    κ ≠ 0 → a t ≠ 0 → ContDiffAt ℝ 3 a t → DifferentiableAt ℝ ρ t →
    (∀ᶠ s in nhds t, RWEq1 κ lam k a ρ s) →
    RWEq2 κ lam k a p t →
    deriv (fun s => ρ s * a s ^ 3) t + p t * deriv (fun s => a s ^ 3) t = 0)

/-- Coordinate identities (`Jᵀ g J` with supplied Jacobians for `k = ±1`) from `gRW k a` to closed (`k = +1`,
`Friedmann1922.gFLRW`), flat (`k = 0`, Einstein–de Sitter dust `a(t) = a₀ (t/t₀)^{2/3}`), and open hyperbolic
(`k = −1`, Milne universe `a(t) = t`) cosmologies. The `k = ±1` pullbacks and the Einstein–de Sitter density are not
stated in the six cited papers; the `k = 0` identity is Walker's (90) at `K = 0`; Robertson 1933 prints the Einstein–de
Sitter scale factor ((8.8), p. 78) and `R = c t` for `k = −1` (Table II, p. 77), and Robertson 1935 gives Milne's metric
(pp. 287, 298) (see the header). -/
def EqRWCurvaturePullbacks : Prop :=
  (∀ (a : ℝ → ℝ) (x : Point 4), Real.cos (x 0) ≠ 0 →
    (rwClosedJac x).transpose * gRW 1 a (rwClosedMap x) * rwClosedJac x = gFLRW a x) ∧
  (∀ (a : ℝ → ℝ) (x : Point 4), gRW 0 a x = gRWFlat a x) ∧
  (∀ (a₀ t₀ κ t : ℝ), 0 < a₀ → 0 < t₀ → κ ≠ 0 → 0 < t →
    let a := fun s : ℝ => a₀ * (s / t₀) ^ ((2 : ℝ) / 3)
    let ρ := fun s : ℝ => 4 / (3 * κ * s ^ 2)
    RWEq1 κ 0 0 a ρ t ∧ RWEq2 κ 0 0 a (fun _ => 0) t) ∧
  (∀ (a : ℝ → ℝ) (x : Point 4),
    (rwOpenJac x).transpose * gRW (-1) a (rwOpenMap x) * rwOpenJac x = gRWOpen a x) ∧
  (∀ (κ t : ℝ), t ≠ 0 →
    RWEq1 κ 0 (-1) id (fun _ => 0) t ∧ RWEq2 κ 0 (-1) id (fun _ => 0) t)

/-- `d_L = (1 + z)² d_A` for the FLRW closed forms (Etherington's (23), p. 770, has the first power; the square
needs a step the paper does not state, see the header), redshift
for rays with fixed `∫ dt / a` (`dt₀ / dtₑ = a(t₀)/a(tₑ) = 1 + z`; Robertson 1935, p. 292, (1.8); Robertson 1933,
p. 68), and curvature-independent Hubble + deceleration expansion of `d_L` (not in the six cited papers; nearest,
Robertson 1933, p. 68, (4.9)). -/
def EqRWRedshiftAndEtherington : Prop :=
  (∀ (k : ℝ) (a : ℝ → ℝ) (tₑ t₀ : ℝ), a tₑ ≠ 0 → a t₀ ≠ 0 →
    luminosityDist k a tₑ t₀ = (1 + cosmoRedshift a tₑ t₀) ^ 2 * angularDiamDist k a tₑ t₀) ∧
  (∀ (a t₀ : ℝ → ℝ) (tₑ χ₀ : ℝ),
    Continuous a → (∀ s, a s ≠ 0) → DifferentiableAt ℝ t₀ tₑ →
    (∀ᶠ s in nhds tₑ, comovingDist a s (t₀ s) = χ₀) →
    deriv t₀ tₑ = a (t₀ tₑ) / a tₑ ∧ deriv t₀ tₑ = 1 + cosmoRedshift a tₑ (t₀ tₑ)) ∧
  (∀ (k : ℝ) (a : ℝ → ℝ) (t₀ : ℝ),
    ContDiff ℝ 2 a → (∀ s, 0 < a s) → 0 < deriv a t₀ →
    let H₀ := deriv a t₀ / a t₀
    let q₀ := -(deriv (deriv a) t₀ * a t₀) / (deriv a t₀) ^ 2
    let z' := deriv (fun t => cosmoRedshift a t t₀) t₀
    let z'' := deriv (deriv (fun t => cosmoRedshift a t t₀)) t₀
    let dL' := deriv (fun t => luminosityDist k a t t₀) t₀
    let dL'' := deriv (deriv (fun t => luminosityDist k a t t₀)) t₀
    z' = -H₀ ∧
    z'' = (2 + q₀) * H₀ ^ 2 ∧
    dL' = -1 ∧
    dL'' = 3 * H₀ ∧
    dL' / z' = 1 / H₀ ∧
    (dL'' * z' - dL' * z'') / z' ^ 3 = (1 - q₀) / H₀)

end Einstein1935.FLRW
