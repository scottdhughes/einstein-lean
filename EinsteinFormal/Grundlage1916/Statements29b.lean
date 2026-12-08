import EinsteinFormal.Grundlage1916.Defs29

/-!
# Statements: geodesic existence in every direction and local diffeomorphism of `EqNoRelations`, leg 29b

Same layout as `EinsteinFormal.Grundlage1916.Statements29`: each statement is a `Prop`, proved in
`EinsteinFormal.Grundlage1916.Proofs29b`.

This leg closes two gaps documented in `Statements26.lean` and `Statements29.lean`:
* `EqGeodesicInDirection` (p. 793, "Da man von einem Punkt des Kontinuums aus in beliebiger Richtung eine
  geodätische Linie ziehen kann"): for any `C²` symmetric nondegenerate metric `g` on an open `U ∋ y` and every
  direction `v` of real arc length (`quad (g y) v = 1`), constructs a globally `C²` curve `x : ℝ → Pt` with
  `x 0 = y`, `deriv x 0 = v` that lies in `U`, maintains `dsdl g x s = 1`, and satisfies the geodesic equation
  (22) on `[-ε, ε]` for some `ε > 0` — directly discharging the premise of `Statements26.Eq25Route`.
* `Eq25RouteUnconditional`: assembles Einstein's § 10 geodesic proof of the tensor law (25) (`Eq25Route`) with
  the geodesic-existence premise eliminated for `C²` metrics.
* `EqNoRelationsDiffeo` (p. 802, "zwischen denen auch im Spezialfalle der Existenz von K₀ keine Beziehungen
  bestehen"): upgrades `Statements29.EqNoRelations` via the inverse function theorem to a genuine `C^∞` local
  diffeomorphism `e : OpenPartialHomeomorph Pt Pt` around `y` (`ContDiffOn ℝ ∞ e e.source` and
  `ContDiffOn ℝ ∞ e.symm e.target`).
-/

namespace Einstein1916.Grundlage

open Matrix Finset
open Einstein1915.Nov4 (Pt pd)
open scoped ContDiff

/-- p. 793, "Da man von einem Punkt des Kontinuums aus in beliebiger Richtung eine geodätische Linie ziehen kann"
(discharging the geodesic-existence premise of `Statements26.Eq25Route`): for open `U ∋ y`, each `g_{μν}` `C²` on `U`,
`g` symmetric and `det g ≠ 0` on `U`, and every `v` with `g_{μν}(y) v_μ v_ν = 1`, there exists a globally `C²` curve
`x : ℝ → Pt` with `x 0 = y`, `dx/ds(0) = v`, and `ε > 0` such that on `[-ε, ε]`, `x(s) ∈ U`, `ds/dλ = 1`, and `x`
satisfies (22). -/
def EqGeodesicInDirection : Prop :=
  ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y v : Pt),
    IsOpen U → y ∈ U → (∀ μ ν, ContDiffOn ℝ 2 (fun z => g z μ ν) U) →
    (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (∀ z ∈ U, (g z).det ≠ 0) →
    quad (g y) v = 1 →
    ∃ x : ℝ → Pt, ContDiff ℝ 2 x ∧ x 0 = y ∧ deriv x 0 = v ∧ ∃ ε > 0,
      ∀ s ∈ Set.Icc (-ε) ε, x s ∈ U ∧ dsdl g x s = 1 ∧
        ∀ τ, deriv (deriv x) s τ + ∑ μ, ∑ ν, chr23 g μ ν τ (x s) * deriv x s μ * deriv x s ν = 0

/-- pp. 792–793, Einstein's geodesic route to the tensor law (25) (`Eq25Route`) without taking geodesic existence
as a hypothesis: for `g` `C²`, symmetric, and nondegenerate on an open `U ∋ y` with some direction of real `ds`,
`A25 g' φ' (e y)` obeys the covariant tensor law (11). -/
def Eq25RouteUnconditional : Prop :=
  ∀ (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (e : Pt ≃ Pt) (φ φ' : Pt → ℝ) (U : Set Pt) (y : Pt),
    ContDiff ℝ 2 e → ContDiff ℝ 2 e.symm → (∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z))) →
    (∀ z, φ' (e z) = φ z) → IsOpen U → y ∈ U → (∀ μ ν, ContDiffOn ℝ 2 (fun z => g z μ ν) U) →
    (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (∀ z ∈ U, (g z).det ≠ 0) → ContDiffAt ℝ 2 φ y →
    (∃ v₀, 0 < quad (g y) v₀) →
    ∀ σ τ, A25 g' φ' (e y) σ τ = cov2 (jac e y) (A25 g φ y) σ τ

/-- p. 802, local invertibility of `EqNoRelations` via the inverse function theorem (closing the IFT gap noted in
`Statements29.lean`): for every `y`, nonsingular `M`, and symmetric `D`, there exists a `C^∞` local diffeomorphism
`e : OpenPartialHomeomorph Pt Pt` with `y ∈ e.source`, `ContDiffOn ℝ ∞ e e.source`, `ContDiffOn ℝ ∞ e.symm e.target`,
`jac e y = M`, `flatPull e y = g3 M`, and `∂(flatPull e)_{μν}/∂x_σ(y) = D_{μνσ}`. -/
def EqNoRelationsDiffeo : Prop :=
  ∀ (y : Pt) (M : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ),
    M.det ≠ 0 → (∀ μ ν σ, D μ ν σ = D ν μ σ) →
    ∃ e : OpenPartialHomeomorph Pt Pt,
      y ∈ e.source ∧ ContDiffOn ℝ ∞ e e.source ∧ ContDiffOn ℝ ∞ e.symm e.target
      ∧ jac e y = M ∧ flatPull e y = g3 M
      ∧ ∀ μ ν σ, pd (fun z => flatPull e z μ ν) σ y = D μ ν σ

end Einstein1916.Grundlage
