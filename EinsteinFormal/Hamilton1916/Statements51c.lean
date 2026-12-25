import EinsteinFormal.Hamilton1916.Defs51c

/-!
# Statements: the variational principle as an integral (1916 *Hamilton*), leg 51c

A. Einstein, *Hamiltonsches Prinzip und allgemeine Relativitätstheorie*, Sitzungsberichte 1916,
pp. 1111–1113: the step from (1a) to equations of the form (4), (5), and (7) for a given matter term.

Same layout as `Statements51` / `Statements51b`: each statement is a `Prop`, proved in `Proofs51c`. Integrals are Lebesgue
integrals over `ℝ⁴`, and the variations have compact support.

* `EqEulerLagrangeIntegral`: a function `L(q, ∂q)` of first order, `C²` on the whole space of its arguments.
  (A) For a `C²` field `q` on `ℝ⁴` and a `C²` variation `η` with compact support, `actionDiffQ L q η ε` is differentiable
      at `ε = 0` with derivative `∫ x, ∑ i, eulerLagrange L q i x * η x i`.
  (B) On an open set `U`, the first variation vanishes for all `C^∞` variations with compact support inside `U` if and
      only if `eulerLagrange L q i x = 0` for every `x ∈ U` and every `i`.
  `eulerLagrange` is minus the left side of (4) and (5) as printed.
* `EqHamiltonIntegralGstar`: `𝔊* = GsG κ lam`, varied in the `g^{μν}`.
  (A) For `κ ≠ 0`, `Fld 2 g U` and a symmetric `C²` variation `h` of `g^{μν}` with compact support inside `U`,
      `actionDiffGstar κ lam g h ε` has the derivative `− ∫ x, ∑ μ, ∑ ν, E7 κ lam g μ ν x * h x μ ν` at `ε = 0`.
  (B) For a given symmetric array `m`, continuous on `U`, the sum of this derivative and `∫ ∑ m_{μν} h^{μν}` vanishes for
      all symmetric `C^∞` variations with compact support inside `U` if and only if `E7 κ lam g μ ν x = m μ ν x` for every
      `x ∈ U` and every `μ, ν`. With `m_{μν}` in the place of `∂𝔐/∂g^{μν}` this is (7), with the sign of the print.

The paper's `𝔊*` is `κ = 1`, `lam = 0` (`Statements51`).

Not stated here: (1) for a function `ℌ` that contains second derivatives, and the step from it to (1a) through (2) and (3)
(`Eq2` of `Statements51` has the
divergence identity behind them and the invariance of the integrated difference). `𝔐` as a function of the `g^{μν}` and the `q_(ϱ)`, the
separation (6), the matter equations (8), and a common variation of the `g^{μν}` and the `q_(ϱ)` are in `Statements51d`. The first statement does not
cover `𝔊*`, which contains `√−g` and is not `C²` for all values of its arguments; the second statement treats it directly.
What the paper says of covariance and of the uniqueness of `G` is listed in `Statements51`.
-/

namespace Einstein1916.Hamilton

open Matrix Finset MeasureTheory
open Einstein1915.Nov4 (Pt)

/-- (1a), (4), (5), p. 1112, for a function `L(q, ∂q)` that is `C²` for all values of its arguments and a field `q` that is `C²` on
`ℝ⁴`: the derivative at `ε = 0`
of the integral over `ℝ⁴` of `L` at `q + ε η` minus `L` at `q`, and, on an open set, the equivalence of a vanishing first
variation with the equations `eulerLagrange L q i x = 0`, which are (4) and (5) with the opposite overall sign. -/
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

/-- (7), p. 1113, for a given matter term, for `κ ≠ 0`, every `lam`, and a field `g` with `Fld 2 g U`: the derivative at `ε = 0` of the
integral of the change of `𝔊*` under a symmetric `C²` variation `h` of the `g^{μν}` with compact support inside `U` is `−∫ ∑ E7 h^{μν}`; and
"this derivative plus `∫ ∑ m_{μν} h^{μν}` vanishes for all such `C^∞` variations" is equivalent to `E7 κ lam g μ ν x = m μ ν x` on `U`. The
array `m` stands for `∂𝔐/∂g^{μν}`; it is given, symmetric and continuous on `U`, and `𝔐` itself does not occur. -/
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
