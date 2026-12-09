import EinsteinFormal.Hamilton1916.Defs51c

/-!
# Statements: Integral variational Euler–Lagrange derivations (1916 *Hamilton*), leg 51c

A. Einstein, *Hamiltonsches Prinzip und allgemeine Relativitätstheorie*, Sitzungsberichte 1916,
pp. 1111–1113, equations (1), (1a), (3), (4), (5), and (7).

Same layout as `Statements51` / `Statements51b`: each statement is a `Prop`, proved in `Proofs51c`.

* `EqEulerLagrangeIntegral`: equations (1), (1a), (4), (5) as a genuine 4D Lebesgue integral
  variational theorem:
  (A) For any `C²` first-order Lagrangian `L(q, ∂q)`, any `C²` field `q` on `ℝ⁴`, and any compactly
      supported `C²` variation `η`, the 4D integral variation `actionDiffQ L q η ε` is differentiable
      at `ε = 0` with derivative `∫ x, ∑ i, eulerLagrange L q i x * η x i`.
  (B) (Fundamental lemma of the calculus of variations on an open set `U ⊆ ℝ⁴`): the first
      variation vanishes for all compactly supported `C^∞` variations `η` with `tsupport η ⊆ U`
      if and only if the Euler–Lagrange equations `eulerLagrange L q i x = 0` hold at every
      `x ∈ U` and every component `i`.
* `EqHamiltonIntegralGstar`: equations (1), (3), (4), (7) applied directly to Einstein's
  gravitational Lagrangian density `𝔊* = GsG κ lam`:
  (A) For every `κ ≠ 0`, `lam`, `Fld 2 g U`, and every compactly supported `C²` symmetric
      variation `h` of `g^{μν}` with `tsupport h ⊆ U`, the gravitational action variation
      `actionDiffGstar κ lam g h ε` has derivative at `ε = 0` equal to
      `− ∫ x, ∑ μ, ∑ ν, E7 κ lam g μ ν x * h x μ ν`.
  (B) For any symmetric continuous matter-variation array `m` (`∂𝔐/∂g^{μν}`), stationarity of
      the total gravitational + matter action (`δ(∫ 𝔊* dτ) + ∫ ∑ m_{μν} δg^{μν} dτ = 0`, i.e.,
      `deriv (actionDiffGstar κ lam g h) 0 + ∫ x, ∑ μ, ∑ ν, m μ ν x * h x μ ν = 0`) for all
      compactly supported `C^∞` symmetric variations `h` with `tsupport h ⊆ U` holds if and only
      if Einstein's gravitational field equations `(7)` (`E7 κ lam g μ ν x = m μ ν x`) hold at
      every `x ∈ U` and every `μ, ν`.
-/

namespace Einstein1916.Hamilton

open Matrix Finset MeasureTheory
open Einstein1915.Nov4 (Pt)

/-- (1), (1a), (4), (5), pp. 1111–1112: integral variational first-variation formula and fundamental
lemma of the calculus of variations for any `C²` first-order Lagrangian `L(q, ∂q)` on `ℝ⁴`. -/
def EqEulerLagrangeIntegral : Prop :=
  (∀ (m : ℕ) (L : (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ) (q η : Pt → Fin m → ℝ),
    ContDiff ℝ 2 (Function.uncurry L) →
    ContDiff ℝ 2 q → ContDiff ℝ 2 η → HasCompactSupport η →
    HasDerivAt (actionDiffQ L q η) (∫ x, ∑ i, eulerLagrange L q i x * η x i) 0) ∧
  (∀ (m : ℕ) (L : (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ) (q : Pt → Fin m → ℝ) (U : Set Pt),
    IsOpen U → ContDiff ℝ 2 (Function.uncurry L) → ContDiff ℝ 2 q →
    ((∀ η : Pt → Fin m → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ U →
        deriv (actionDiffQ L q η) 0 = 0) ↔
      (∀ x ∈ U, ∀ i : Fin m, eulerLagrange L q i x = 0)))

/-- (1), (3), (4), (7), pp. 1111–1113: integral variational derivation of Einstein's gravitational
field equations `(7)` (`E7 κ lam g μ ν x = m μ ν x`) from `δ ∫ (𝔊* + 𝔐) dτ = 0` over compactly
supported symmetric variations `h` of `g^{μν}` inside `U`. -/
def EqHamiltonIntegralGstar : Prop :=
  (∀ (κ lam : ℝ) (g h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt),
    κ ≠ 0 → Fld 2 g U →
    (∀ μ ν, ContDiff ℝ 2 (fun z => h z μ ν)) →
    (∀ z μ ν, h z μ ν = h z ν μ) →
    HasCompactSupport h → tsupport h ⊆ U →
    HasDerivAt (actionDiffGstar κ lam g h) (- ∫ x, ∑ μ, ∑ ν, E7 κ lam g μ ν x * h x μ ν) 0) ∧
  (∀ (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (m : Fin 4 → Fin 4 → Pt → ℝ),
    κ ≠ 0 → Fld 2 g U →
    (∀ μ ν, ContinuousOn (m μ ν) U) →
    (∀ x ∈ U, ∀ μ ν, m μ ν x = m ν μ x) →
    ((∀ h : Pt → Matrix (Fin 4) (Fin 4) ℝ,
        (∀ μ ν, ContDiff ℝ (⊤ : ℕ∞) (fun z => h z μ ν)) →
        (∀ z μ ν, h z μ ν = h z ν μ) →
        HasCompactSupport h → tsupport h ⊆ U →
        deriv (actionDiffGstar κ lam g h) 0 + ∫ x, ∑ μ, ∑ ν, m μ ν x * h x μ ν = 0) ↔
      (∀ x ∈ U, ∀ μ ν, E7 κ lam g μ ν x = m μ ν x)))

end Einstein1916.Hamilton
