import EinsteinFormal.FLRWSingularity.Defs79

/-!
# Statements for the initial singularity of Robertson–Walker universes, leg 79

A modern statement; it is not taken from a historical paper. Each statement is a standalone `Prop`, proved in
`Proofs79`. Throughout, `κ > 0` and everything takes place in the regular chart on `(tb, t₀]`; timelike curves are
parametrized by proper time, null geodesics affinely.

* `FiniteAge`: the regular past of an expanding universe with `ρ + 3p ≥ 0` is no longer than `1/H₀ = a(t₀)/a'(t₀)`.
* `PastTimelikeBound`: neither is the proper time along any past-directed timelike curve in the chart, accelerated or
  not.
* `PastNullBound`: the affine length of every past-directed null geodesic segment in the chart has a bound fixed by its
  initial data. Leg 79b has a sharper bound.
* `InitialSingularity`: if moreover `ρ(t₀) > 0` and `a → 0` at `tb`, then through every present event the comoving
  timelike geodesic reaches unbounded density and unbounded `R_{abcd} R^{abcd}` within proper time `1/H₀`.
* `PastIncompleteness`: this geodesic has proper time at most `1/H₀` and no continuation: it approaches `t = tb` as
  `s → t₀ − tb`, and in no larger space is there an end point at which the scalar `R_{abcd} R^{abcd}` is still continuous.
  Whether the whole spacetime can be extended in some other way is a separate question.
* `BlowUpAlong`: the same divergence along every `PastCurve` on which `t → tb`.
* `RadiationUniverse` (every `k`), `DustUniverse` (`k = 0`): both satisfy all hypotheses of `InitialSingularity`.
* `MilneControl`: the empty Milne universe satisfies the hypotheses of the first three statements, and its Riemann
  tensor is zero.
* `DeSitterControl`: without `ρ + 3p ≥ 0` the regular past can be arbitrarily long.

`a → 0` is a hypothesis: the regular past could also end while `a` stays positive, with `a''` unbounded. For
the two families of examples it is proved. Incompleteness is stated for the comoving geodesics only.
-/

namespace EinsteinFormal.FLRWSingularity

open Set Filter Topology
open EinsteinFormal.Core
open Einstein1916.Schwarzschild (kretschmann)
open Einstein1935.FLRW

/-- The regular past is no longer than `1/H₀`: `t₀ − tb ≤ a(t₀)/a'(t₀)`. -/
def FiniteAge : Prop :=
  ∀ (κ k : ℝ) (a ρ p : ℝ → ℝ) (tb t₀ : ℝ), 0 < κ → ExpandingUniverse κ k a ρ p tb t₀ →
    t₀ - tb ≤ a t₀ / deriv a t₀

/-- The proper time `S` along any past-directed timelike curve in the chart, accelerated or not, is at most `1/H₀`. -/
def PastTimelikeBound : Prop :=
  ∀ (κ k : ℝ) (a ρ p : ℝ → ℝ) (tb t₀ : ℝ), 0 < κ → ExpandingUniverse κ k a ρ p tb t₀ →
    ∀ (γ : ℝ → Point 4) (S : ℝ), PastCurve k a tb t₀ 1 γ S → S ≤ a t₀ / deriv a t₀

/-- The bound is `(t₀ − tb)·a(t₀)/(a·|dt/ds|)`, the last factor taken at the start of the geodesic. -/
def PastNullBound : Prop :=
  ∀ (κ k : ℝ) (a ρ p : ℝ → ℝ) (tb t₀ : ℝ), 0 < κ → ExpandingUniverse κ k a ρ p tb t₀ →
    ∀ (γ : ℝ → Point 4) (S : ℝ), PastCurve k a tb t₀ 0 γ S →
      (∀ s ∈ Ico 0 S, IsGeodesicAt (gRW k a) γ s) →
      S ≤ (t₀ - tb) * a t₀ / (a (γ 0 3) * -deriv (fun u => γ u 3) 0)

/-- `ρ` and `R_{abcd} R^{abcd}` tend to `+∞` along every `PastCurve` on which `t → tb`, if `ρ(t₀) > 0` and `a → 0`. -/
def BlowUpAlong : Prop :=
  ∀ (κ k : ℝ) (a ρ p : ℝ → ℝ) (tb t₀ : ℝ), 0 < κ → ExpandingUniverse κ k a ρ p tb t₀ →
    0 < ρ t₀ → Tendsto a (𝓝[>] tb) (𝓝 0) →
    ∀ (q : ℝ) (γ : ℝ → Point 4) (S : ℝ), PastCurve k a tb t₀ q γ S →
      Tendsto (fun s => γ s 3) (𝓝[<] S) (𝓝 tb) →
      Tendsto (fun s => ρ (γ s 3)) (𝓝[<] S) atTop ∧
      Tendsto (fun s => kretschmann (gRW k a) (γ s)) (𝓝[<] S) atTop

/-- Through every event at `t₀` the comoving timelike geodesic reaches unbounded `ρ` and unbounded `R_{abcd} R^{abcd}`
within proper time `1/H₀`, if `ρ(t₀) > 0` and `a → 0` at `tb`. -/
def InitialSingularity : Prop :=
  ∀ (κ k : ℝ) (a ρ p : ℝ → ℝ) (tb t₀ : ℝ), 0 < κ → ExpandingUniverse κ k a ρ p tb t₀ →
    0 < ρ t₀ → Tendsto a (𝓝[>] tb) (𝓝 0) →
    ∀ x₀ : Point 4, rwLorentzianChart k a x₀ → x₀ 3 = t₀ →
      comoving x₀ 0 = x₀ ∧
      PastCurve k a tb t₀ 1 (comoving x₀) (t₀ - tb) ∧
      (∀ s ∈ Ico 0 (t₀ - tb), IsGeodesicAt (gRW k a) (comoving x₀) s) ∧
      t₀ - tb ≤ a t₀ / deriv a t₀ ∧
      Tendsto (fun s => ρ (comoving x₀ s 3)) (𝓝[<] (t₀ - tb)) atTop ∧
      Tendsto (fun s => kretschmann (gRW k a) (comoving x₀ s)) (𝓝[<] (t₀ - tb)) atTop

/-- `S = t₀ − tb`. The curve is a past-directed timelike geodesic on `0 ≤ s < S`, `s` its proper time, and `S ≤ 1/H₀`.
It has no end point in the region `t > tb`; this clause uses only the time coordinate. The last clause uses the curvature:
`X` is any topological space (`X : Type`), `δ` any curve in it and `K` any real function on it that agrees along `δ` with `R_{abcd} R^{abcd}` along the
geodesic; if `δ` has an end point, `K` is not continuous there. -/
def PastIncompleteness : Prop :=
  ∀ (κ k : ℝ) (a ρ p : ℝ → ℝ) (tb t₀ : ℝ), 0 < κ → ExpandingUniverse κ k a ρ p tb t₀ →
    0 < ρ t₀ → Tendsto a (𝓝[>] tb) (𝓝 0) →
    ∀ x₀ : Point 4, rwLorentzianChart k a x₀ → x₀ 3 = t₀ →
      PastCurve k a tb t₀ 1 (comoving x₀) (t₀ - tb) ∧
      (∀ s ∈ Ico 0 (t₀ - tb), IsGeodesicAt (gRW k a) (comoving x₀) s) ∧
      t₀ - tb ≤ a t₀ / deriv a t₀ ∧
      (¬ ∃ δ : ℝ → Point 4, (∀ s ∈ Ico 0 (t₀ - tb), δ s = comoving x₀ s) ∧
        ContinuousAt δ (t₀ - tb) ∧ tb < δ (t₀ - tb) 3) ∧
      (∀ (X : Type) [TopologicalSpace X] (δ : ℝ → X) (K : X → ℝ),
        (∀ s ∈ Ico 0 (t₀ - tb), K (δ s) = kretschmann (gRW k a) (comoving x₀ s)) →
        ContinuousAt δ (t₀ - tb) → ¬ ContinuousAt K (δ (t₀ - tb)))

/-- `a = √(2t − k t²)`, `κρ = 3/a⁴`, `p = ρ/3`, at any time while it expands (`k t₀ < 1`). -/
def RadiationUniverse : Prop :=
  ∀ (κ k t₀ : ℝ), 0 < κ → 0 < t₀ → k * t₀ < 1 →
    let a := fun t : ℝ => Real.sqrt (2 * t - k * t ^ 2)
    let ρ := fun t : ℝ => 3 / (κ * (2 * t - k * t ^ 2) ^ 2)
    ExpandingUniverse κ k a ρ (fun t => ρ t / 3) 0 t₀ ∧ 0 < ρ t₀ ∧ Tendsto a (𝓝[>] 0) (𝓝 0)

/-- Einstein–de Sitter: `a = t^{2/3}`, `κρ = 4/(3t²)`, `p = 0`. -/
def DustUniverse : Prop :=
  ∀ (κ t₀ : ℝ), 0 < κ → 0 < t₀ →
    let a := fun t : ℝ => t ^ ((2 : ℝ) / 3)
    let ρ := fun t : ℝ => 4 / (3 * κ * t ^ 2)
    ExpandingUniverse κ 0 a ρ (fun _ => 0) 0 t₀ ∧ 0 < ρ t₀ ∧ Tendsto a (𝓝[>] 0) (𝓝 0)

/-- `k = −1`, `a = t`, empty: `ρ(t₀) > 0` cannot be dropped from `InitialSingularity`. -/
def MilneControl : Prop :=
  ∀ (κ t₀ : ℝ), 0 < κ → 0 < t₀ →
    ExpandingUniverse κ (-1) id (fun _ => 0) (fun _ => 0) 0 t₀ ∧ Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) ∧
    ∀ x : Point 4, rwLorentzianChart (-1) id x →
      (∀ i j l m : Fin 4, riemann (gRW (-1) id) x i j l m = 0) ∧ kretschmann (gRW (-1) id) x = 0

/-- `k = 0`, `a = eᵗ`, `κρ = 3 = −κp`: `ρ + 3p ≥ 0` cannot be dropped from `FiniteAge`. -/
def DeSitterControl : Prop :=
  ∀ (κ tb t₀ : ℝ), 0 < κ → tb < t₀ →
    (∀ t, ContDiffAt ℝ 2 Real.exp t ∧ 0 < Real.exp t) ∧ 0 < deriv Real.exp t₀ ∧
    (∀ x : Point 4, rwLorentzianChart 0 Real.exp x → x 3 ∈ Ioc tb t₀ →
      rwFieldEq κ 0 0 Real.exp (fun _ => 3 / κ) (fun _ => -(3 / κ)) x) ∧
    (1 < t₀ - tb → ¬ t₀ - tb ≤ Real.exp t₀ / deriv Real.exp t₀)

end EinsteinFormal.FLRWSingularity
