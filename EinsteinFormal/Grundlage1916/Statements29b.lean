import EinsteinFormal.Grundlage1916.Defs29

/-!
# Statements: geodesic existence in every direction and local diffeomorphism of `EqNoRelations`, leg 29b

Same layout as `EinsteinFormal.Grundlage1916.Statements29`: each statement is a `Prop`, proved in
`EinsteinFormal.Grundlage1916.Proofs29b`.

Two points that `Statements26.lean` and `Statements29.lean` leave open:
* `EqGeodesicInDirection` (p. 793, "Da man von einem Punkt des Kontinuums aus in beliebiger Richtung eine
  geodätische Linie ziehen kann"): for any `C²` symmetric nondegenerate metric `g` on an open `U ∋ y` and every
  direction `v` of real arc length (`quad (g y) v = 1`), there is a curve `x : ℝ → Pt`, `C²` on ℝ, with
  `x 0 = y` and `deriv x 0 = v`, that on `[-ε, ε]` for some `ε > 0` lies in `U`, has `dsdl g x s = 1` and satisfies the geodesic
  equation (22). This is the premise of `Statements26.Eq25Route`.
* `Eq25RouteUnconditional`: the tensor law of (25) as in `Eq25Route`, without the premise that geodesics exist: `e` is a `C²`
  change of all four coordinates with `C²` inverse, `g'` the transform of `g`, `φ'` that of the scalar `φ`, and `g` is `C²` near the
  point (in `Eq25Route` `C¹`) with some direction of real `ds` there.
* `EqNoRelationsDiffeo` (p. 802, "zwischen denen auch im Spezialfalle der Existenz von K₀ keine Beziehungen
  bestehen"): the values and first derivatives of `Statements29.EqNoRelations`, realized by a `C^∞` local
  diffeomorphism `e : OpenPartialHomeomorph Pt Pt` around `y` (`ContDiffOn ℝ ∞ e e.source` and
  `ContDiffOn ℝ ∞ e.symm e.target`).
-/

namespace Einstein1916.Grundlage

open Matrix Finset
open Einstein1915.Nov4 (Pt pd)
open scoped ContDiff

/-- p. 793, "Da man von einem Punkt des Kontinuums aus in beliebiger Richtung eine geodätische Linie ziehen kann"
(the premise of `Statements26.Eq25Route`): for open `U ∋ y`, each `g_{μν}` `C²` on `U`,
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

/-- pp. 792–793, the tensor law (25) as in `Eq25Route`, without geodesic existence as a hypothesis: for a change of coordinates `e`,
`C²` with `C²` inverse, `g'` the transform of `g` by (11), `φ'` a scalar (`φ' ∘ e = φ`) with `φ` `C²` at `y`, and `g` `C²`, symmetric and
nondegenerate on an open `U ∋ y` with some direction of real `ds` at `y`, `A25` at `y` obeys the covariant tensor law (11). -/
def Eq25RouteUnconditional : Prop :=
  ∀ (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (e : Pt ≃ Pt) (φ φ' : Pt → ℝ) (U : Set Pt) (y : Pt),
    ContDiff ℝ 2 e → ContDiff ℝ 2 e.symm → (∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z))) →
    (∀ z, φ' (e z) = φ z) → IsOpen U → y ∈ U → (∀ μ ν, ContDiffOn ℝ 2 (fun z => g z μ ν) U) →
    (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (∀ z ∈ U, (g z).det ≠ 0) → ContDiffAt ℝ 2 φ y →
    (∃ v₀, 0 < quad (g y) v₀) →
    ∀ σ τ, A25 g' φ' (e y) σ τ = cov2 (jac e y) (A25 g φ y) σ τ

/-- p. 802, `EqNoRelations` with a local diffeomorphism: for every `y`, nonsingular `M`, and `D` with `D_{μνσ} = D_{νμσ}`, there
exists a `C^∞` local diffeomorphism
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
