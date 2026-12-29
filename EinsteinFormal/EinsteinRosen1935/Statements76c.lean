import EinsteinFormal.EinsteinRosen1935.Defs76c

/-!
# Statements for Einstein & Rosen (1935), § 1 and § 2: the field equations without denominators, leg 76c

A. Einstein and N. Rosen, *The Particle Problem in the General Theory of Relativity*, Physical Review **48** (1935), 73–77. Each statement is a `Prop`,
proved in `Proofs76c`:

* `EqClearedRicci1935`: `R*_kl = g² R_kl` of (3a), p. 74, has no denominator.
* `EqHomogeneousField1935`: the metric (1), p. 74, satisfies (2) and (3) for `x₁ ≠ 0`, and (3a) at every point.
* `EqBridgeField1935`: the bridge (5a), p. 75, satisfies (3a) at every point, `u = 0` included; and the substitution `u² = r − 2m` for negative `m`.
-/

namespace Einstein1935.EinsteinRosen

open Matrix Filter Topology
open EinsteinFormal.Core

/-- § 1 (p. 74): "in `g² R_kl` there is no longer any denominator", for metrics with continuous second derivatives, in any number `n` of dimensions.

1. `R*_kl` is one polynomial in the `g_μν` and their first and second derivatives, the same for every metric.
2. `R*_kl = g² R_kl` where `g ≠ 0`.
3. Unprinted: if `R_kl = 0` at the points near `x` where `g ≠ 0`, and there are such points in every neighbourhood of `x`, then `R*_kl = 0` at `x`, also if
   `g = 0` there. So (3a) at such a point follows from (3) at the points around it.
4. Unprinted: (3a) is a condition where `g = 0` too. For `ds² = −dx₁² − dx₂² − dx₃² + x₁ dx₄²` one has `g = 0` and `R*₁₁ ≠ 0` at `x₁ = 0`. -/
def EqClearedRicci1935 : Prop :=
  (∀ (n : ℕ) (μ ν : Fin n), ∃ p : MvPolynomial (JetIndex n) ℝ, ∀ (g : MetricField n) (x : Point n), MetricC2At g x →
    ricciStar g x μ ν = MvPolynomial.eval (metricJet g x) p) ∧
  (∀ (n : ℕ) (g : MetricField n) (x : Point n), MetricC2At g x → (g x).det ≠ 0 →
    ∀ μ ν : Fin n, ricciStar g x μ ν = (g x).det ^ 2 * ricci g x μ ν) ∧
  (∀ (n : ℕ) (g : MetricField n) (x : Point n), MetricC2At g x →
    (∀ᶠ z in 𝓝 x, (g z).det ≠ 0 → ∀ μ ν : Fin n, ricci g z μ ν = 0) → (∃ᶠ z in 𝓝 x, (g z).det ≠ 0) →
    ∀ μ ν : Fin n, ricciStar g x μ ν = 0) ∧
  (∀ x : Point 4, x 0 = 0 → (gLin x).det = 0 ∧ ricciStar gLin x 0 0 ≠ 0)

/-- § 1 (pp. 74–75): the metric (1), `ds² = −dx₁² − dx₂² − dx₃² + α² x₁² dx₄²`, for `α ≠ 0`.

1. `g` vanishes for `x₁ = 0`. Unprinted: `g = −α² x₁²`, which vanishes only there.
2. For `x₁ ≠ 0`, `R^i_klm = 0`, (2), and `R_kl = 0`, (3).
3. (3a), `R*_kl = 0`, holds "at all finite points", `x₁ = 0` included.
4. The `g_ik` at `(x₁, x₂, x₃, x₄)` and `(−x₁, x₂, x₃, x₄)` are equal.
5. Note 1: `ξ₁ = x₁ cosh αx₄`, `ξ₂ = x₂`, `ξ₃ = x₃`, `ξ₄ = x₁ sinh αx₄` converts `ds² = −dξ₁² − dξ₂² − dξ₃² + dξ₄²` into (1), and `ξ₁² ≥ ξ₄²`. -/
def EqHomogeneousField1935 : Prop :=
  ∀ (α : ℝ), α ≠ 0 → ∀ x : Point 4,
    (gHom α x).det = -(α ^ 2 * x 0 ^ 2) ∧
    ((gHom α x).det = 0 ↔ x 0 = 0) ∧
    (x 0 ≠ 0 → (∀ i k l m : Fin 4, riemann (gHom α) x i k l m = 0) ∧ ∀ k l : Fin 4, ricci (gHom α) x k l = 0) ∧
    (∀ k l : Fin 4, ricciStar (gHom α) x k l = 0) ∧
    gHom α ![-(x 0), x 1, x 2, x 3] = gHom α x ∧
    ((∀ a μ : Fin 4, pderiv (fun z => homMap α z a) μ x = homJac α x a μ) ∧
      (homJac α x)ᵀ * minkowskiEinstein (homMap α x) * homJac α x = gHom α x ∧
      homMap α x 3 ^ 2 ≤ homMap α x 0 ^ 2)

/-- § 2 (p. 75): the bridge (5a), here with `α = 2m`.

1. For `m > 0` the `g_μν` of (5a) "are regular functions for all values of the variables", and (3a), `R*_kl = 0`, is "satisfied for all values of the
   independent variables": also for `u = 0`, where `g₄₄` and `g` vanish, and on the axis `sin θ = 0`.
2. "no 'bridge' is possible that corresponds to a particle of negative mass", read for the substitution `u² = r − 2m` of (5a): for `m < 0`, `g₄₄` of (5)
   is greater than `1` for every `r > 0`, so that it is nowhere `0`, and `g₄₄` of (5a), `u²/(u² + 2m)`, tends to infinity in absolute value where
   `u² = −2m`, that is `r = 0`. Other changes of the variables are not treated. -/
def EqBridgeField1935 : Prop :=
  (∀ α : ℝ, 0 < α → ∀ x : Point 4,
    (∀ μ ν : Fin 4, ContDiffAt ℝ ⊤ (fun z => gER α z μ ν) x) ∧
    (∀ k l : Fin 4, ricciStar (gER α) x k l = 0) ∧
    (x 0 = 0 → gER α x 3 3 = 0 ∧ (gER α x).det = 0)) ∧
  (∀ α : ℝ, α < 0 →
    (∀ r : ℝ, 0 < r → 1 < 1 - α / r) ∧
    (∀ u₀ : ℝ, u₀ ^ 2 = -α → erRadius α u₀ = 0 ∧
      Tendsto (fun u : ℝ => |u ^ 2 / erRadius α u|) (𝓝[≠] u₀) atTop))

end Einstein1935.EinsteinRosen
