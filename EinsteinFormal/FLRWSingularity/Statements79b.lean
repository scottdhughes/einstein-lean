import EinsteinFormal.FLRWSingularity.Defs79

/-!
# Statements: a sharp bound on the affine length of past null geodesics, leg 79b

A modern statement, in the setting of leg 79; it is not taken from a historical paper. `PastNullBound` of leg 79 bounds
the affine length `S` by `(t₀ − tb)·a(t₀)/E`, with `E = a·|dt/ds|`, which is constant along the geodesic. Here `τ` is
the time at which the geodesic starts, `τ ≤ t₀`. Each statement is a `Prop`, proved in `Proofs79b`.

* `PastNullBoundSharp`: `S ≤ A/E`, where `A` is the area under the tangent to the graph of `a` at `τ`, over `[tb, τ]`; and
  `A/E ≤ a(τ)²/(2 a'(τ) E)`, which does not contain `tb`.
* `PastNullBoundDeceleration`: `S ≤ a(τ)²/((2 + q) a'(τ) E)` if the deceleration parameter `−a a''/a'²` is at least `q ≥ 0`
  along the geodesic.
* `CoastingSharp`: a universe and a null geodesic for which both bounds of `PastNullBoundSharp` are equalities.

As in leg 79 this is about null geodesic segments in the chart, and `ρ + 3p ≥ 0` is assumed; nothing is assumed at `tb`, and
the density need not be positive. `A/E` is always smaller than the bound of `PastNullBound`; `a(τ)²/(2 a'(τ) E)` need not be
(for `a = tⁿ` with `n < 1/2`, `tb = 0` and `τ = t₀` it is larger). That the bound with `q > 0` is attained is in leg 79c.
-/

namespace EinsteinFormal.FLRWSingularity

open Set
open EinsteinFormal.Core
open Einstein1935.FLRW

/-- With `τ = γ 0 3` and `E = a(τ)·|dt/ds|` at the start:
`S ≤ (a(τ)(τ − tb) − ½ a'(τ)(τ − tb)²)/E ≤ a(τ)²/(2 a'(τ) E)`. -/
def PastNullBoundSharp : Prop :=
  ∀ (κ k : ℝ) (a ρ p : ℝ → ℝ) (tb t₀ : ℝ), 0 < κ → ExpandingUniverse κ k a ρ p tb t₀ →
    ∀ (γ : ℝ → Point 4) (S : ℝ), PastCurve k a tb t₀ 0 γ S →
      (∀ s ∈ Ico 0 S, IsGeodesicAt (gRW k a) γ s) →
      let τ := γ 0 3
      let E := a τ * -deriv (fun u => γ u 3) 0
      S ≤ (a τ * (τ - tb) - deriv a τ * (τ - tb) ^ 2 / 2) / E ∧
      (a τ * (τ - tb) - deriv a τ * (τ - tb) ^ 2 / 2) / E ≤ a τ ^ 2 / (2 * deriv a τ * E)

/-- If `q ≥ 0` and `q a'² ≤ −a a''` at the times the geodesic visits, then `S ≤ a(τ)²/((2 + q) a'(τ) E)`. -/
def PastNullBoundDeceleration : Prop :=
  ∀ (κ k : ℝ) (a ρ p : ℝ → ℝ) (tb t₀ : ℝ), 0 < κ → ExpandingUniverse κ k a ρ p tb t₀ →
    ∀ (γ : ℝ → Point 4) (S : ℝ), PastCurve k a tb t₀ 0 γ S →
      (∀ s ∈ Ico 0 S, IsGeodesicAt (gRW k a) γ s) →
      ∀ q : ℝ, 0 ≤ q →
        (∀ s ∈ Ico 0 S, q * deriv a (γ s 3) ^ 2 ≤ -(a (γ s 3) * deriv (deriv a) (γ s 3))) →
        let τ := γ 0 3
        let E := a τ * -deriv (fun u => γ u 3) 0
        S ≤ a τ ^ 2 / ((2 + q) * deriv a τ * E)

/-- `k = 0`, `a = t`, `κρ = 3/t²`, `p = −ρ/3` (so `ρ + 3p = 0`), `tb = 0`, and the radial null geodesic
`t = √(t₀² − 2es)`, `r = 1 + log(t₀/t)`, which starts at `t₀` with `E = e` and has affine length
`S = t₀²/(2e)`. Both bounds of `PastNullBoundSharp` equal `S`. -/
def CoastingSharp : Prop :=
  ∀ (κ t₀ e : ℝ), 0 < κ → 0 < t₀ → 0 < e →
    let ρ := fun t : ℝ => 3 / (κ * t ^ 2)
    let S := t₀ ^ 2 / (2 * e)
    let γ := fun s : ℝ => (![1 + Real.log (t₀ / Real.sqrt (t₀ ^ 2 - 2 * e * s)), Real.pi / 2, 0,
      Real.sqrt (t₀ ^ 2 - 2 * e * s)] : Point 4)
    ExpandingUniverse κ 0 id ρ (fun t => -(ρ t / 3)) 0 t₀ ∧ PastCurve 0 id 0 t₀ 0 γ S ∧
    (∀ s ∈ Ico 0 S, IsGeodesicAt (gRW 0 id) γ s) ∧ γ 0 3 = t₀ ∧ id t₀ * -deriv (fun u => γ u 3) 0 = e ∧
    S = (id t₀ * (t₀ - 0) - deriv id t₀ * (t₀ - 0) ^ 2 / 2) / e ∧
    S = id t₀ ^ 2 / (2 * deriv id t₀ * e)

end EinsteinFormal.FLRWSingularity
