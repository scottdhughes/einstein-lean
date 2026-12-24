import EinsteinFormal.Grundlage1916.Statements28b

/-!
# Statements: the Riemann-Christoffel tensor on a region (pp. 800–801), leg 28c

A. Einstein, *Die Grundlage der allgemeinen Relativitätstheorie*, Annalen der Physik 49 (1916), 769–822; § 12. Added
after the comparison with the print.

Leg 28 states the tensor law and the necessary condition for changes of coordinates that are bijections of the whole
space. Here they are stated for changes of coordinates between open regions:
* `EqRiemTensorRegion`: B^ϱ_{μστ} of (43) is a tensor.
* `EqFlatIff`: B^ϱ_{μστ} = 0 on an open set is necessary and sufficient for coordinates with constant g_{μν} near each
  of its points.

Contracting `EqRiemTensorRegion` over ϱ and τ gives the law for the B_{μν} of (44) on regions. The first clause of
`CovG800` in leg 80b (`EinsteinFormal/Nov1915/Statements80b.lean`) is the corresponding law for the G_{μν} of 4
November 1915.

Not formalized here: the tensor A_{μστ} of rank 3 of p. 799 on a region.
-/

namespace Einstein1916.Grundlage

open Matrix Finset
open Einstein1915.Nov4 (Pt pd)

/-- p. 800, "daß B^ϱ_{μστ} ein Tensor ist (Riemann-Christoffelscher Tensor)", for a change of coordinates x = φ(x′)
given only on an open set V, with values in the open set U on which the g_{μν} are given: φ is C³ on V with a Jacobian
of nonzero determinant at each point, g is C² and symmetric on U with det g ≠ 0. φ need not be one to one. With J the
matrix ∂x_a/∂x′_μ at y ∈ V, the B of the transformed field is Σ (J⁻¹)^ϱ_d J^a_μ J^b_σ J^c_τ B^d_{abc}(φ(y)). -/
def EqRiemTensorRegion : Prop :=
  ∀ (U V : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (φ : Pt → Pt), IsOpen U → IsOpen V →
    (∀ y ∈ V, φ y ∈ U) → (∀ a, ContDiffOn ℝ 3 (fun z => φ z a) V) → (∀ y ∈ V, (jac φ y).det ≠ 0) →
    (∀ μ ν, ContDiffOn ℝ 2 (fun z => g z μ ν) U) → (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) →
    (∀ z ∈ U, (g z).det ≠ 0) →
    ∀ y ∈ V, ∀ ρ μ σ τ,
      B43 (fun z => (jac φ z).transpose * g (φ z) * jac φ z) y ρ μ σ τ =
        ∑ d, ∑ a, ∑ b, ∑ c, (jac φ y)⁻¹ ρ d * jac φ y a μ * jac φ y b σ * jac φ y c τ * B43 g (φ y) d a b c

/-- pp. 800–801 with footnote 1) of p. 801, the necessary and the sufficient condition as one equivalence, near each
point: for g C³ and symmetric with det g ≠ 0 on an open set U, B^ϱ_{μστ} = 0 at every point of U exactly when every
point of U has a neighbourhood in U on which some C² change of coordinates with C² inverse makes the g_{μν} constant.
That one system of coordinates serves for all of U is not stated. -/
def EqFlatIff : Prop :=
  ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 3 (fun z => g z μ ν) U) → (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) →
    (∀ z ∈ U, (g z).det ≠ 0) →
    ((∀ z ∈ U, ∀ ρ μ σ τ, B43 g z ρ μ σ τ = 0) ↔
      ∀ y₀ ∈ U, ∃ (e : OpenPartialHomeomorph Pt Pt) (G : Matrix (Fin 4) (Fin 4) ℝ),
        y₀ ∈ e.source ∧ e.source ⊆ U ∧ ContDiffOn ℝ 2 e e.source ∧ ContDiffOn ℝ 2 e.symm e.target ∧
        ∀ z ∈ e.source, Matrix.of (cov2 (jac e z) (g z)) = G)

end Einstein1916.Grundlage
