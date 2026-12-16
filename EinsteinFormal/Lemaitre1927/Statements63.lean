import EinsteinFormal.Lemaitre1927.Defs63

/-!
# Statements for Lemaître (1927): expanding universe, cosmological redshift, and Hubble–Lemaître law, leg 63

G. Lemaître, *Un Univers homogène de masse constante et de rayon croissant rendant compte de la vitesse radiale
des nébuleuses extra-galactiques*, Annales de la Société Scientifique de Bruxelles **47A** (1927), 49–59.

Strictly proof-isolated statement file (imports only `Defs63`). Each statement is a `Prop`, proved in `Proofs63`:

* `EqLemaitreFieldEqs`: all 16 components of `lemaitreFieldEq κ lam R ρ p x` (closed FLRW with pressure `p`)
  are equivalent to Lemaître's eqs. (2) and (3) (`LemaitreEq2 κ lam R ρ t ∧ LemaitreEq3 κ lam R p t`).
* `EqLemaitreEnergyCons`: Lemaître's eqs. (2) and (3) imply adiabatic energy conservation eqs. (4)–(5),
  `d(ρ R³)/dt + p d(R³)/dt = 0` (equivalently `ρ' + 3 (R'/R) (ρ + p) = 0`).
* `EqLemaitreRedshift`: exact radial null-geodesic cosmological redshift law (eqs. (20)–(22), pp. 54–55):
  for constant comoving distance `comovingDist R s (τ s) = χ`, the arrival-time rate satisfies
  `deriv τ t_e = R (τ t_e) / R t_e` (in later notation `1 + z = λ₀ / λ_e = R(t₀) / R(t_e)`; the print compares the
  periods `δt₂ / δt₁` and writes `v / c`).
* `EqEinsteinStaticUnstable`: exact Eddington–Lemaître potential factorization (the radicand of (11), p. 53, at
  `β = 0`, `α = 2 R₀`, `λ = 1 / R₀²`, factored as in the integrand of the print's (16), p. 54); the acceleration
  `R'' = (R − R_E)(R² + R R_E + R_E²) / (3 R_E² R²)` at one instant (positive above, negative below Einstein's
  static radius `R_E`), which is not in Lemaître's paper and which Eddington (1930), p. 670, prints as
  `3 d²a/dt² = a(λ − 4πρ)`, with the words that it is positive for `ρ < λ/4π` and that an
  excess of mass gives a growing contraction; and, unprinted, the functions `A e^{t/R_E} + B e^{-t/R_E}`
  solving `δ'' = (1 / R_E²) δ` (no linearization is stated). `R_E` is the print's `R₀` ((15), p. 54); the print's
  own `R_E`, (17), p. 54, is a different radius.
* `EqHubbleLemaitreLaw`: Lemaître's (1927, eq. (23), p. 55) first-order velocity-distance law, stated as an exact
  limit: as `t_e → t₀⁻`, the ratio of exact redshift `z = R(t₀)/R(t_e) − 1` to proper distance
  `d = R(t₀) ∫_{t_e}^{t₀} dt / R(t)` converges to `H(t₀) = R'(t₀) / R(t₀)`.
-/

namespace Einstein1927.Lemaitre

open Filter Topology
open EinsteinFormal.Core
open Einstein1922.Friedmann (flrwChart)

/-- Lemaître (1927) eqs. (2)–(3), p. 52: the full 16-component cosmological Einstein field equations
for a closed FLRW spacetime with isotropic pressure `p` are equivalent to `LemaitreEq2` and `LemaitreEq3`. -/
def EqLemaitreFieldEqs : Prop :=
  ∀ (κ lam : ℝ) (R ρ p : ℝ → ℝ) (x : Point 4),
    ContDiffAt ℝ 2 R (x 3) → R (x 3) ≠ 0 → flrwChart x →
    (lemaitreFieldEq κ lam R ρ p x ↔ LemaitreEq2 κ lam R ρ (x 3) ∧ LemaitreEq3 κ lam R p (x 3))

/-- Lemaître (1927) eqs. (4)–(5), p. 52: adiabatic conservation `d(ρ R³)/dt + p d(R³)/dt = 0` (and
`ρ' + 3 (R'/R)(ρ + p) = 0`) follows from eqs. (2) and (3). -/
def EqLemaitreEnergyCons : Prop :=
  ∀ (κ lam : ℝ) (R ρ p : ℝ → ℝ) (t : ℝ),
    κ ≠ 0 → ContDiffAt ℝ 2 R t → R t ≠ 0 → DifferentiableAt ℝ ρ t →
    (∀ᶠ s in 𝓝 t, LemaitreEq2 κ lam R ρ s) →
    LemaitreEq3 κ lam R p t →
    LemaitreEq4 R ρ p t ∧
    deriv ρ t + 3 * (deriv R t / R t) * (ρ t + p t) = 0

/-- Lemaître (1927) eqs. (20)–(22), pp. 54–55: the exact ratio of the periods, `δt₀ / δt_e = R(t₀) / R(t_e)` (`1 + z`
in later notation; also Eddington (1930), (9), p. 674), derived by differentiating the radial null-geodesic integral
`∫_{s}^{τ s} dt / R(t) = χ`. -/
def EqLemaitreRedshift : Prop :=
  ∀ (R τ : ℝ → ℝ) (t_e χ : ℝ),
    Continuous R → (∀ t, 0 < R t) → DifferentiableAt ℝ τ t_e →
    (∀ᶠ s in 𝓝 t_e, comovingDist R s (τ s) = χ) →
    deriv τ t_e = R (τ t_e) / R t_e

/-- Lemaître (1927) eq. (11), p. 53, at `β = 0`, `α = 2 R_E`, `λ = 1 / R_E²` (`R_E` is the print's `R₀`, (15), p. 54):
(1) exact factorization `(λ/3) r² − 1 + 2 R_E / (3 r) = eddLemaitrePotential R_E r` for `λ = 1 / R_E²` (the print's
    (16), p. 54, has the factored integrand), with a zero at `r = R_E` ("une racine double `R₀`", p. 58; the
    statement gives the zero, not its multiplicity) and positivity for `r > R_E` (unprinted);
(2) exact acceleration `R'' = (R − R_E)(R² + R R_E + R_E²) / (3 R_E² R²)` for critical-mass dust
    (`κ ρ R³ = 2 R_E`, `p = 0`, `λ = 1 / R_E²`), with `R'' > 0` for `R > R_E` and `R'' < 0` for `0 < R < R_E` at that
    instant: not in Lemaître's paper; Eddington (1930), p. 670, prints it as `3 d²a/dt² = a(λ − 4πρ)`; he has in
    words that it is positive for `ρ < λ/4π` and that an excess of mass gives a growing contraction, and concludes
    that Einstein's world is unstable;
(3) unprinted: the functions `δ(t) = A exp(t/R_E) + B exp(−t/R_E)` solve `δ'' = (1/R_E²) δ` (no linearization is
    stated; the nearest is Eddington (1930), p. 672, that `da/dt → 0` like `a − a_e`). -/
def EqEinsteinStaticUnstable : Prop :=
  (∀ R_E r : ℝ, 0 < R_E → 0 < r →
    (1 / R_E ^ 2) / 3 * r ^ 2 - 1 + 2 * R_E / (3 * r) = eddLemaitrePotential R_E r ∧
    eddLemaitrePotential R_E R_E = 0 ∧
    (R_E < r → 0 < eddLemaitrePotential R_E r)) ∧
  (∀ (κ R_E : ℝ) (R ρ : ℝ → ℝ) (t : ℝ),
    0 < R_E → 0 < R t →
    LemaitreEq2 κ (1 / R_E ^ 2) R ρ t →
    LemaitreEq3 κ (1 / R_E ^ 2) R (fun _ => 0) t →
    κ * ρ t * R t ^ 3 = 2 * R_E →
    deriv (deriv R) t = (R t - R_E) * (R t ^ 2 + R t * R_E + R_E ^ 2) / (3 * R_E ^ 2 * R t ^ 2) ∧
    (R_E < R t → 0 < deriv (deriv R) t) ∧
    (R t < R_E → deriv (deriv R) t < 0)) ∧
  (∀ (R_E A B t : ℝ), R_E ≠ 0 →
    let δ : ℝ → ℝ := fun s => A * Real.exp (s / R_E) + B * Real.exp (-(s / R_E))
    deriv (deriv δ) t = (1 / R_E ^ 2) * δ t)

/-- Lemaître (1927) eq. (23), p. 55 (Hubble–Lemaître velocity-distance law):
for a scale factor `R` that is continuous and positive everywhere and differentiable at `t₀`, as emission time
`t_e → t₀⁻`, the ratio of exact redshift `z(t_e) = R(t₀)/R(t_e) − 1` to proper distance
`d(t_e) = R(t₀) ∫_{t_e}^{t₀} dt / R(t)` converges to `H(t₀) = R'(t₀) / R(t₀)`. The print states the law to first
order, for a source "suffisamment proche" (p. 55); this statement makes it an exact limit. -/
def EqHubbleLemaitreLaw : Prop :=
  ∀ (R : ℝ → ℝ) (t₀ : ℝ),
    Continuous R → (∀ t, 0 < R t) → DifferentiableAt ℝ R t₀ →
    Tendsto (fun t_e : ℝ => (R t₀ / R t_e - 1) / (R t₀ * comovingDist R t_e t₀))
      (𝓝[<] t₀) (𝓝 (deriv R t₀ / R t₀))

end Einstein1927.Lemaitre
