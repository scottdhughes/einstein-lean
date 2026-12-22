import EinsteinFormal.FLRW1935.Defs74b
import EinsteinFormal.Schwarzschild1916.Defs61

/-!
# Definitions for the initial singularity of Robertson–Walker universes, leg 79

A modern statement; it is not taken from a historical paper. Conventions are those of `FLRW1935.Defs74`:
`c = 1`, signature `(−, −, −, +)`, coordinates `(r, θ, φ, t)`, metric `gRW k a` with any `k : ℝ`.

* `ExpandingUniverse κ k a ρ p tb t₀`: on the half-open interval `(tb, t₀]` the scale factor is `C²` and positive,
  the full Einstein equations (`Λ = 0`) hold with a perfect fluid, and `ρ + 3p ≥ 0`; at `t₀` the universe expands.
  Nothing is assumed about `a`, `ρ`, `p` at `tb` or before it. (`ContDiffAt` at `t₀` refers to a neighbourhood of `t₀`.)
* `IsGeodesicAt g γ s`: the geodesic equation of `g` for the curve `γ` at parameter `s`.
* `PastCurve k a tb t₀ q γ S`: a curve on `0 ≤ s < S` that stays in the spacetime region `tb < t ≤ t₀`, has `t`
  decreasing, and has `g(γ', γ') = q` (`q = 1`: timelike, `s` is proper time; `q = 0`: null). For `q ≥ 0` it is
  past-directed.
* `comoving x₀`: the past-directed world line of the matter through the event `x₀`.
-/

namespace EinsteinFormal.FLRWSingularity

open Set
open EinsteinFormal.Core
open Einstein1935.FLRW

/-- A universe `gRW k a` filled with a perfect fluid with `ρ + 3p ≥ 0`, regular on `(tb, t₀]`, expanding at `t₀`. -/
structure ExpandingUniverse (κ k : ℝ) (a ρ p : ℝ → ℝ) (tb t₀ : ℝ) : Prop where
  lt : tb < t₀
  smooth : ∀ t ∈ Ioc tb t₀, ContDiffAt ℝ 2 a t
  pos : ∀ t ∈ Ioc tb t₀, 0 < a t
  expanding : 0 < deriv a t₀
  einstein : ∀ x : Point 4, rwLorentzianChart k a x → x 3 ∈ Ioc tb t₀ → rwFieldEq κ 0 k a ρ p x
  energy : ∀ t ∈ Ioc tb t₀, 0 ≤ ρ t + 3 * p t

/-- `γ` is `C²` at `s` and satisfies `γ''^σ + Γ^σ_{μν} γ'^μ γ'^ν = 0` there. -/
def IsGeodesicAt (g : MetricField 4) (γ : ℝ → Point 4) (s : ℝ) : Prop :=
  ContDiffAt ℝ 2 γ s ∧ ∀ σ : Fin 4, deriv (deriv fun u => γ u σ) s +
    ∑ μ : Fin 4, ∑ ν : Fin 4,
      christoffel2 g μ ν σ (γ s) * deriv (fun u => γ u μ) s * deriv (fun u => γ u ν) s = 0

/-- `g(γ', γ')` at parameter `s`. -/
noncomputable def speedSq (g : MetricField 4) (γ : ℝ → Point 4) (s : ℝ) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, g (γ s) μ ν * deriv (fun u => γ u μ) s * deriv (fun u => γ u ν) s

/-- A curve in the region `tb < t ≤ t₀` along which `t` decreases (past-directed if `q ≥ 0`), for parameters
`0 ≤ s < S`, with `g(γ', γ') = q`. -/
structure PastCurve (k : ℝ) (a : ℝ → ℝ) (tb t₀ q : ℝ) (γ : ℝ → Point 4) (S : ℝ) : Prop where
  pos : 0 < S
  diff : ∀ s ∈ Ico 0 S, DifferentiableAt ℝ γ s
  chart : ∀ s ∈ Ico 0 S, rwLorentzianChart k a (γ s)
  mem : ∀ s ∈ Ico 0 S, γ s 3 ∈ Ioc tb t₀
  speed : ∀ s ∈ Ico 0 S, speedSq (gRW k a) γ s = q
  past : ∀ s ∈ Ico 0 S, deriv (fun u => γ u 3) s < 0

/-- The past-directed comoving world line through `x₀`: `(r, θ, φ)` fixed, `t = t(x₀) − s`. -/
def comoving (x₀ : Point 4) (s : ℝ) : Point 4 := ![x₀ 0, x₀ 1, x₀ 2, x₀ 3 - s]

end EinsteinFormal.FLRWSingularity
