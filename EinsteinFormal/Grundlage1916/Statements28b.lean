import EinsteinFormal.Grundlage1916.Defs28

/-!
# Statements: Riemann flatness sufficiency (p. 801 fn. 1), leg 28b

A. Einstein, *Die Grundlage der allgemeinen Relativitätstheorie*, Annalen der Physik 49 (1916), 769–822;
§ 12, p. 801, footnote 1: "Die Mathematiker haben bewiesen, daß diese Bedingung auch eine hinreichende ist."

Same layout as `EinsteinFormal.Grundlage1916.Statements28`: each statement is a `Prop`, proved in
`EinsteinFormal.Grundlage1916.Proofs28b`.

This leg closes the Riemann flatness sufficiency gap documented in `Statements28.lean`:
* `EqFlatParallelFrame`: on a neighborhood of `y₀`, vanishing of `B43` for a `C³` symmetric nondegenerate metric `g`
  yields a `C²` parallel coframe `A : Pt → Matrix (Fin 4) (Fin 4) ℝ` with `A y₀ = 1` and
  `∂_σ A^a_μ = ∑_ρ {μσ, ρ} A^a_ρ` (equivalently `ext1 g (fun z μ => A z a μ) z μ σ = 0`).
* `EqFlatSufficient`: integrating the closed 1-forms `A^a_μ dx^μ` on a star-shaped cube and applying the inverse
  function theorem yields a `C²` local diffeomorphism `e : OpenPartialHomeomorph Pt Pt` around `y₀` whose transformed
  metric `cov2 (jac e z) (g z)` is identically constant (`g y₀`) on `e.source`.

The footnote names no region. The statement is local: constant g_{μν} near each point of `U`, with the values `g y₀`,
and not one system of coordinates for all of `U`. Leg 28c joins it with the necessary condition. -/

namespace Einstein1916.Grundlage

open Matrix Finset
open Einstein1915.Nov4 (Pt pd)

/-- Auxiliary step for p. 801 fn. 1 (parallel coframe integrability): if a symmetric nondegenerate `C³` metric `g` on
an open set `U ∋ y₀` satisfies `B43 g z ρ μ σ τ = 0` everywhere on `U`, then on some open cube
`Q = {z | ∀ i, |z i - y₀ i| < δ} ⊆ U` (`δ > 0`) there exists a `C²` matrix field `A : Pt → Matrix (Fin 4) (Fin 4) ℝ`
with `A y₀ = 1` and `∂A_{aμ}/∂x_σ = ∑_ρ {μσ, ρ} A_{aρ}` (zero covariant derivative `ext1`) at every `z ∈ Q`. -/
def EqFlatParallelFrame : Prop :=
  ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y₀ : Pt),
    IsOpen U → y₀ ∈ U →
    (∀ μ ν, ContDiffOn ℝ 3 (fun z => g z μ ν) U) →
    (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) →
    (∀ z ∈ U, (g z).det ≠ 0) →
    (∀ z ∈ U, ∀ ρ μ σ τ, B43 g z ρ μ σ τ = 0) →
    ∃ (δ : ℝ), 0 < δ ∧
      let Q : Set Pt := {z | ∀ i, |z i - y₀ i| < δ}
      Q ⊆ U ∧
      ∃ A : Pt → Matrix (Fin 4) (Fin 4) ℝ,
        (∀ a μ, ContDiffOn ℝ 2 (fun z => A z a μ) Q) ∧
        A y₀ = 1 ∧
        ∀ z ∈ Q, ∀ a μ σ,
          pd (fun w => A w a μ) σ z = ∑ ρ, chr23 g μ σ ρ z * A z a ρ

/-- Footnote 1, p. 801, "Die Mathematiker haben bewiesen, daß diese Bedingung auch eine hinreichende ist"
(converse to `EqFlatNecessary`): if a symmetric nondegenerate `C³` metric `g` on an open set `U ∋ y₀` has
vanishing Riemann-Christoffel tensor `B43 g z ρ μ σ τ = 0` everywhere on `U`, then there exists a `C²` local
diffeomorphism `e : OpenPartialHomeomorph Pt Pt` with `y₀ ∈ e.source`, `e.source ⊆ U`, `ContDiffOn ℝ 2 e e.source`,
`ContDiffOn ℝ 2 e.symm e.target`, `jac e y₀ = 1`, and such that the transformed metric `cov2 (jac e z) (g z)` is
identically constant (equal to `g y₀`) on `e.source`. -/
def EqFlatSufficient : Prop :=
  ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y₀ : Pt),
    IsOpen U → y₀ ∈ U →
    (∀ μ ν, ContDiffOn ℝ 3 (fun z => g z μ ν) U) →
    (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) →
    (∀ z ∈ U, (g z).det ≠ 0) →
    (∀ z ∈ U, ∀ ρ μ σ τ, B43 g z ρ μ σ τ = 0) →
    ∃ e : OpenPartialHomeomorph Pt Pt,
      y₀ ∈ e.source ∧ e.source ⊆ U ∧
      ContDiffOn ℝ 2 e e.source ∧ ContDiffOn ℝ 2 e.symm e.target ∧
      jac e y₀ = 1 ∧
      ∀ z ∈ e.source, Matrix.of (cov2 (jac e z) (g z)) = g y₀

end Einstein1916.Grundlage
