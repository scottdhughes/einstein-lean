import EinsteinFormal.FLRWSingularity.Defs79

/-!
# Statements: the scale factor along past null geodesic segments, leg 79c

A modern statement, in the setting of legs 79 and 79b; it is not taken from a historical paper. `PastNullBoundDeceleration` of
leg 79b bounds the affine length `S` of a past null geodesic by `Smax = a(τ)²/((2 + q) a'(τ) E)` if the deceleration parameter
is at least `q ≥ 0` along it. Here `τ` is the time at which the geodesic starts and `E = a(τ)·|dt/ds|` there.

* `NullScaleFactorBounds`: at affine parameter `s` the ratio `a(t(s))/a(τ)` lies between `(1 − s/S)^(1/(2+q))` and
  `(1 − s/Smax)^(1/(2+q))`.
* `NullScaleFactorClose`: the ratio differs from `(1 − s/Smax)^(1/(2+q))`, the profile for constant deceleration parameter `q`, by
  at most `(1 − S/Smax)^(1/(2+q))` on the whole segment. This is an absolute error; if `S < Smax`, the upper bound of
  `NullScaleFactorBounds` divided by the lower one tends to `+∞` as `s → S`.
* `PowerLawSharp`: for every `q > 0` a universe with constant deceleration parameter `q` and a null geodesic with `S = Smax`,
  along which the ratio equals both bounds: `q = 1/2` is dust, `q = 1` radiation, `q = 2` a fluid with `p = ρ`. For `q = 0`
  see `CoastingSharp` of leg 79b.

The lower bound uses the length `S` of the given segment; if the geodesic continues, with the same hypotheses and the same `q`, to
a longer segment, the lower bound of that segment is larger for `0 < s < S`. As in leg 79 this is about null geodesic
segments in the chart, and `ρ + 3p ≥ 0` is assumed.

Related: for `q = 0` the upper bound also follows from equations (16)–(17) of A. Heinesen, arXiv:2212.05568, which hold for more
general spacetimes; R. Sengupta, arXiv:2612.06922, equation (3), bounds the affine length by `a(τ)²/(a'(τ) E)` for `ρ > 0`,
`ρ + p ≥ 0` and `k ≤ 0`, and gives the exact length for a flat universe with a power law `a`.
-/

namespace EinsteinFormal.FLRWSingularity

open Set
open EinsteinFormal.Core
open Einstein1935.FLRW

/-- If `q ≥ 0` and `q a'² ≤ −a a''` at the times the geodesic visits, then
`(1 − s/S)^(1/(2+q)) ≤ a(t(s))/a(τ) ≤ (1 − s/Smax)^(1/(2+q))` for `0 ≤ s < S`, with `Smax = a(τ)²/((2 + q) a'(τ) E)`. -/
def NullScaleFactorBounds : Prop :=
  ∀ (κ k : ℝ) (a ρ p : ℝ → ℝ) (tb t₀ : ℝ), 0 < κ → ExpandingUniverse κ k a ρ p tb t₀ →
    ∀ (γ : ℝ → Point 4) (S : ℝ), PastCurve k a tb t₀ 0 γ S →
      (∀ s ∈ Ico 0 S, IsGeodesicAt (gRW k a) γ s) →
      ∀ q : ℝ, 0 ≤ q →
        (∀ s ∈ Ico 0 S, q * deriv a (γ s 3) ^ 2 ≤ -(a (γ s 3) * deriv (deriv a) (γ s 3))) →
        let τ := γ 0 3
        let E := a τ * -deriv (fun u => γ u 3) 0
        let Smax := a τ ^ 2 / ((2 + q) * deriv a τ * E)
        ∀ s ∈ Ico 0 S, (1 - s / S) ^ (1 / (2 + q)) ≤ a (γ s 3) / a τ ∧
          a (γ s 3) / a τ ≤ (1 - s / Smax) ^ (1 / (2 + q))

/-- Under the same hypotheses `|a(t(s))/a(τ) − (1 − s/Smax)^(1/(2+q))| ≤ (1 − S/Smax)^(1/(2+q))` for `0 ≤ s < S`. -/
def NullScaleFactorClose : Prop :=
  ∀ (κ k : ℝ) (a ρ p : ℝ → ℝ) (tb t₀ : ℝ), 0 < κ → ExpandingUniverse κ k a ρ p tb t₀ →
    ∀ (γ : ℝ → Point 4) (S : ℝ), PastCurve k a tb t₀ 0 γ S →
      (∀ s ∈ Ico 0 S, IsGeodesicAt (gRW k a) γ s) →
      ∀ q : ℝ, 0 ≤ q →
        (∀ s ∈ Ico 0 S, q * deriv a (γ s 3) ^ 2 ≤ -(a (γ s 3) * deriv (deriv a) (γ s 3))) →
        let τ := γ 0 3
        let E := a τ * -deriv (fun u => γ u 3) 0
        let Smax := a τ ^ 2 / ((2 + q) * deriv a τ * E)
        ∀ s ∈ Ico 0 S, |a (γ s 3) / a τ - (1 - s / Smax) ^ (1 / (2 + q))| ≤ (1 - S / Smax) ^ (1 / (2 + q))

/-- `k = 0`, `a = tⁿ` with `n = 1/(1+q)`, `κρ = 3n²/t²`, `p = (2q − 1)ρ/3`, `tb = 0`, and the radial null geodesic
`t = T(s) = (t₀ⁿ⁺¹ − (n+1)es)^(1/(n+1))`, which starts at `t₀` with `E = e` and has affine length `S = t₀ⁿ⁺¹/((n+1)e)`. The
deceleration parameter is `q`, `S` equals the bound of `PastNullBoundDeceleration`, and `a(t(s))/a(t₀) = (1 − s/S)^(1/(2+q))`. -/
def PowerLawSharp : Prop :=
  ∀ (κ t₀ e q : ℝ), 0 < κ → 0 < t₀ → 0 < e → 0 < q →
    let n := 1 / (1 + q)
    let a := fun t : ℝ => t ^ n
    let ρ := fun t : ℝ => 3 * n ^ 2 / (κ * t ^ 2)
    let S := t₀ ^ (n + 1) / ((n + 1) * e)
    let T := fun s : ℝ => (t₀ ^ (n + 1) - (n + 1) * e * s) ^ (1 / (n + 1))
    let γ := fun s : ℝ => (![1 + (t₀ ^ (1 - n) - T s ^ (1 - n)) / (1 - n), Real.pi / 2, 0, T s] : Point 4)
    ExpandingUniverse κ 0 a ρ (fun t => (2 * q - 1) / 3 * ρ t) 0 t₀ ∧ PastCurve 0 a 0 t₀ 0 γ S ∧
    (∀ s ∈ Ico 0 S, IsGeodesicAt (gRW 0 a) γ s) ∧ γ 0 3 = t₀ ∧ a t₀ * -deriv (fun u => γ u 3) 0 = e ∧
    (∀ t, 0 < t → q * deriv a t ^ 2 = -(a t * deriv (deriv a) t)) ∧
    S = a t₀ ^ 2 / ((2 + q) * deriv a t₀ * e) ∧
    ∀ s ∈ Ico 0 S, a (γ s 3) / a t₀ = (1 - s / S) ^ (1 / (2 + q))

end EinsteinFormal.FLRWSingularity
