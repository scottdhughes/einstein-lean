import EinsteinFormal.Brownsche1905.Defs65
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Probability.Independence.Basic

/-!
# Statements: the diffusion equation from the displacements of the particles (1905), leg 65f

A. Einstein, *Über die von der molekularkinetischen Theorie der Wärme geforderte Bewegung von in ruhenden Flüssigkeiten
suspendierten Teilchen*, Annalen der Physik **17** (1905), 549–560. Each statement is a `Prop`, proved in `Proofs65f`. § 4 (pp. 556–558):

* p. 556: in the time `τ` the X-coordinate of a particle grows by `Δ`; `dn = n φ(Δ) dΔ` particles have a displacement between `Δ` and `Δ + dΔ`,
  with `∫ φ(Δ) dΔ = 1`, `φ(Δ) = φ(−Δ)`, and `φ` differs from zero "nur für sehr kleine Werte von `Δ`".
* `EqJumpStep1905`: p. 557, the distribution at the time `t + τ` from the one at the time `t`, `f(x, t+τ) dx = dx · ∫ f(x+Δ) φ(Δ) dΔ`.
* `EqJumpExpansion1905`: p. 557, the expansion of `f(x+Δ, t)` in powers of `Δ`, taken under the integral; the second, fourth, etc. terms vanish.
* `EqDiffusionFromJumps1905`: pp. 557–558, equation (1), `∂f/∂t = D ∂²f/∂x²`, with `D = (1/τ) ∫ (Δ²/2) φ(Δ) dΔ`: the error for one `τ`, and the limit
  `τ → 0`.
* `EqManyJumps1905`: unprinted: many independent displacements, for one law `φ` and one `τ`.

The print puts `f(x, t+τ) = f(x, t) + τ ∂f/∂t` "da `τ` sehr klein ist", and keeps "nur das erste und dritte Glied der rechten Seite".
-/

namespace Einstein1905.Brownsche

open MeasureTheory ProbabilityTheory Filter Topology

/-- § 4 (p. 556): the law `φ(Δ)` of the displacements in the time `τ`: `φ ≥ 0`, `∫ φ(Δ) dΔ = 1`, `φ(Δ) = φ(−Δ)`. -/
def JumpLaw (φ : ℝ → ℝ) : Prop :=
  (∀ Δ, 0 ≤ φ Δ) ∧ Integrable φ ∧ ∫ Δ, φ Δ = 1 ∧ ∀ Δ, φ (-Δ) = φ Δ

/-- § 4 (p. 558): `D = (1/τ) ∫ (Δ²/2) φ(Δ) dΔ`. -/
noncomputable def jumpD (φ : ℝ → ℝ) (τ : ℝ) : ℝ := 1 / τ * ∫ Δ, Δ ^ 2 / 2 * φ Δ

/-- § 4 (p. 557): the coordinate `X` of a particle at the time `t` is distributed with the density `f(x)/n`, its displacement `J` in the time `τ` with the
density `φ`, and `X` and `J` are independent. The number of particles in a set is taken as `n > 0` times the probability for one particle. Then, for `φ`
with `φ(Δ) = φ(−Δ)`, the number of particles that are in the measurable set `B` at the time `t + τ` is `∫_B (∫ f(x+Δ) φ(Δ) dΔ) dx`. Unprinted: for a
density `φ` that need not satisfy `φ(Δ) = φ(−Δ)` it is `∫_B (∫ f(x−Δ) φ(Δ) dΔ) dx`. -/
def EqJumpStep1905 : Prop :=
  ∀ (S : Type) [MeasurableSpace S] (μ : Measure S) (X J : S → ℝ) (n : ℝ) (f φ : ℝ → ℝ), IsProbabilityMeasure μ → 0 < n →
    Measurable f → (∀ x, 0 ≤ f x) → Measurable φ → (∀ Δ, 0 ≤ φ Δ) → AEMeasurable X μ → AEMeasurable J μ → IndepFun X J μ →
    μ.map X = volume.withDensity (fun x => ENNReal.ofReal (f x / n)) → μ.map J = volume.withDensity (fun Δ => ENNReal.ofReal (φ Δ)) →
    ∀ B, MeasurableSet B →
      n * (μ {s | X s + J s ∈ B}).toReal = ∫ x in B, ∫ Δ, f (x - Δ) * φ Δ ∧
      ((∀ Δ, φ (-Δ) = φ Δ) → n * (μ {s | X s + J s ∈ B}).toReal = ∫ x in B, ∫ Δ, f (x + Δ) * φ Δ)

/-- § 4 (p. 557): let `φ(Δ) = 0` for `|Δ| > δ`.

1. `∫ Δᵏ φ(Δ) dΔ = 0` for odd `k`: "verschwindet wegen `φ(x) = φ(−x)` das zweite, vierte etc. Glied".
2. Unprinted: `∫ Δ^(2j+2) φ(Δ) dΔ ≤ δ² ∫ Δ^(2j) φ(Δ) dΔ`: of the integrals that are left, each is at most `δ²` times the one before.
3. Let `g(x+Δ) = Σ (Δᵏ/k!) g⁽ᵏ⁾(x)` for `|Δ| < r`, with some `r > δ`. Then `∫ g(x+Δ) φ(Δ) dΔ` is the sum of the series integrated term by
   term, and of its first, third, fifth etc. terms alone. -/
def EqJumpExpansion1905 : Prop :=
  ∀ (φ : ℝ → ℝ) (δ : ℝ), JumpLaw φ → 0 < δ → (∀ Δ, δ < |Δ| → φ Δ = 0) →
    (∀ j : ℕ, ∫ Δ, Δ ^ (2 * j + 1) * φ Δ = 0) ∧
    (∀ j : ℕ, ∫ Δ, Δ ^ (2 * j + 2) * φ Δ ≤ δ ^ 2 * ∫ Δ, Δ ^ (2 * j) * φ Δ) ∧
    ∀ (g : ℝ → ℝ) (x r : ℝ), δ < r →
      (∀ Δ, |Δ| < r → HasSum (fun k : ℕ => Δ ^ k / (k.factorial : ℝ) * iteratedDeriv k g x) (g (x + Δ))) →
      HasSum (fun k : ℕ => iteratedDeriv k g x * ∫ Δ, Δ ^ k / (k.factorial : ℝ) * φ Δ) (∫ Δ, g (x + Δ) * φ Δ) ∧
      HasSum (fun j : ℕ => iteratedDeriv (2 * j) g x * ∫ Δ, Δ ^ (2 * j) / ((2 * j).factorial : ℝ) * φ Δ) (∫ Δ, g (x + Δ) * φ Δ)

/-- § 4 (pp. 557–558): equation (1), `∂f/∂t = D ∂²f/∂x²`, from `f(x, t+τ) = ∫ f(x+Δ, t) φ(Δ) dΔ`.

1. For one `τ > 0`, and `φ(Δ) = 0` for `|Δ| > δ`: let `f(x, ·)` be `C²` at the times from `t` to `t + τ`, with `|∂²f/∂t²| ≤ A` there, and
   `f(·, t)` be `C⁴` at the points from `x − δ` to `x + δ`, with `|∂⁴f/∂x⁴| ≤ B` there. Then, at `x` and `t`,
   `|∂f/∂t − D ∂²f/∂x²| ≤ A τ/2 + B D δ²/12`, with `D = (1/τ) ∫ (Δ²/2) φ(Δ) dΔ`. The bound is unprinted.
2. For laws `φ_τ` with `∫ Δ² φ_τ(Δ) dΔ` finite, let `(1/τ) ∫ (Δ²/2) φ_τ(Δ) dΔ → D` for `τ → 0`, and let `(1/τ) ∫ Δ² φ_τ(Δ) dΔ`, taken over
   `|Δ| > δ`, tend to `0` for each `δ > 0`. Let `f(·, t)` be measurable, bounded, and `C²` at `x`, and `f(x, ·)` differentiable at `t`. If
   `f(x, t+τ) = ∫ f(x+Δ, t) φ_τ(Δ) dΔ` for all small `τ > 0`, then (1) holds at `x` and `t`. The print has one `τ`, "sehr klein", and no limit.
3. Unprinted: for `D > 0`, `φ_τ(Δ) = e^{−Δ²/(4Dτ)}/√(4πDτ)` meets the conditions on the laws in 2 with this `D`, and
   `f(x, t) = (n/√(4πDt)) e^{−x²/(4Dt)}` satisfies `f(x, t+τ) = ∫ f(x+Δ, t) φ_τ(Δ) dΔ` for all `t, τ > 0`. -/
def EqDiffusionFromJumps1905 : Prop :=
  (∀ (f : ℝ → ℝ → ℝ) (φ : ℝ → ℝ) (x t τ δ A B : ℝ), JumpLaw φ → 0 < τ → 0 < δ → (∀ Δ, δ < |Δ| → φ Δ = 0) →
    (∀ s ∈ Set.Icc t (t + τ), ContDiffAt ℝ 2 (f x) s ∧ |iteratedDeriv 2 (f x) s| ≤ A) →
    (∀ y ∈ Set.Icc (x - δ) (x + δ), ContDiffAt ℝ 4 (fun y => f y t) y ∧ |iteratedDeriv 4 (fun y => f y t) y| ≤ B) →
    f x (t + τ) = ∫ Δ, f (x + Δ) t * φ Δ →
    |deriv (f x) t - jumpD φ τ * deriv (deriv fun y => f y t) x| ≤ A * τ / 2 + B * jumpD φ τ * δ ^ 2 / 12) ∧
  (∀ (f : ℝ → ℝ → ℝ) (φ : ℝ → ℝ → ℝ) (x t D M : ℝ), (∀ τ, 0 < τ → JumpLaw (φ τ) ∧ Integrable fun Δ => Δ ^ 2 * φ τ Δ) →
    Tendsto (fun τ => jumpD (φ τ) τ) (𝓝[>] 0) (𝓝 D) →
    (∀ δ, 0 < δ → Tendsto (fun τ => 1 / τ * ∫ Δ in {Δ | δ < |Δ|}, Δ ^ 2 * φ τ Δ) (𝓝[>] 0) (𝓝 0)) →
    Measurable (fun y => f y t) → (∀ y, |f y t| ≤ M) → ContDiffAt ℝ 2 (fun y => f y t) x → DifferentiableAt ℝ (f x) t →
    (∀ᶠ τ in 𝓝[>] 0, f x (t + τ) = ∫ Δ, f (x + Δ) t * φ τ Δ) →
    deriv (f x) t = D * deriv (deriv fun y => f y t) x) ∧
  ∀ D : ℝ, 0 < D →
    (∀ τ, 0 < τ → JumpLaw (fun Δ => brownianDensity 1 D Δ τ) ∧ Integrable (fun Δ => Δ ^ 2 * brownianDensity 1 D Δ τ) ∧
      jumpD (fun Δ => brownianDensity 1 D Δ τ) τ = D) ∧
    (∀ δ, 0 < δ → Tendsto (fun τ => 1 / τ * ∫ Δ in {Δ | δ < |Δ|}, Δ ^ 2 * brownianDensity 1 D Δ τ) (𝓝[>] 0) (𝓝 0)) ∧
    ∀ n x t τ : ℝ, 0 < t → 0 < τ → brownianDensity n D x (t + τ) = ∫ Δ, brownianDensity n D (x + Δ) t * brownianDensity 1 D Δ τ

/-- Unprinted, for § 4 (pp. 556–559): `J 0, J 1, …` are the displacements of one particle in successive times `τ > 0`, independent, each with the same law `φ`,
`∫ Δ² φ(Δ) dΔ` finite; `D = (1/τ) ∫ (Δ²/2) φ(Δ) dΔ`. Then `D > 0`, and

1. after `m` of the times, the mean of the square of the whole displacement is `2 D (m τ)`, without use of (1): `λ_x = √(2Dt)` (p. 559) for `t = m τ`;
2. for `m → ∞`, with `φ` and `τ` fixed, the whole displacement divided by `√(m τ)` is distributed in the limit with the density
   `e^{−x²/(4D)}/√(4πD)`: the mean of each bounded continuous function of it tends to the mean with this density. -/
def EqManyJumps1905 : Prop :=
  ∀ (S : Type) [MeasurableSpace S] (μ : Measure S) (J : ℕ → S → ℝ) (φ : ℝ → ℝ) (τ : ℝ), IsProbabilityMeasure μ → JumpLaw φ →
    Integrable (fun Δ => Δ ^ 2 * φ Δ) → 0 < τ → (∀ i, AEMeasurable (J i) μ) → iIndepFun J μ →
    (∀ i, μ.map (J i) = volume.withDensity (fun Δ => ENNReal.ofReal (φ Δ))) →
    0 < jumpD φ τ ∧
    (∀ m : ℕ, ∫ s, (∑ i ∈ Finset.range m, J i s) ^ 2 ∂μ = 2 * jumpD φ τ * (m * τ)) ∧
    ∀ g : ℝ → ℝ, Continuous g → (∃ C, ∀ x, |g x| ≤ C) →
      Tendsto (fun m : ℕ => ∫ s, g ((∑ i ∈ Finset.range m, J i s) / √(m * τ)) ∂μ) atTop (𝓝 (∫ x, g x * brownianDensity 1 (jumpD φ τ) x 1))

end Einstein1905.Brownsche
