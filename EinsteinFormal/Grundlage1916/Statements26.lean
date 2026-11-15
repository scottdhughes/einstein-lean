import EinsteinFormal.Grundlage1916.Defs26

/-!
# Statements: *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 10, pp. 792–795, leg 26

A. Einstein, Annalen der Physik 49 (1916), 769–822. § 10 "Die Bildung von Tensoren durch Differentiation": the rows
dφ/ds = ∂φ/∂x_μ dx_μ/ds, ψ, (24), χ = dψ/ds and the χ display of p. 792; the χ row on a geodesic, (25), A_μ = ∂φ/∂x_μ,
(26), ψ ∂φ/∂x_μ and S_μ of p. 793; the ψ^{(k)}, φ^{(k)} array, A_μ = ψ ∂φ/∂x_μ, the ψ-multiplied (25), the outer
product, the sum and ψ ∂φ/∂x_μ of p. 794; the two-row array, (27) and the footnote array of p. 795, as printed (pp.
792–795), with the sentences of pp. 792–795 quoted in the docstrings.

Readings, stated once:
* A change of coordinates is a C² bijection e of the whole coordinate space with C² inverse (as in leg 25's
  `EqCoordInv`), J = `jac e y` its Jacobian at y (∂x′_σ/∂x_ν). A field of fundamental tensors transforms by (11):
  g′(e z) = law (11) of g(z) with J = `jac e z`, for every z. "φ eine invariante Raumfunktion" (a scalar): φ′(e z) =
  φ(z) for every z. A covariant four-vector field by (7) (`cov1`), a covariant field of rank 2 by (11) (`cov2`), of
  rank n by the law of leg 22 (`covN`). "ein kovarianter Tensor ist" for a formation is the law at the point: the
  formation from the primed fields at e(y) is the law applied to the formation from the unprimed fields at y.
* Regularity, carried inline. For the tensor laws `Eq24`, `Eq25`, `Eq26`, `Eq27`, `EqExtN`: each component of the field
  differentiated is differentiable at y (φ C² near y for (25)); and, for all but `Eq24`, which has no g, each g_{μν}
  differentiable at y, g symmetric at y and det g ≠ 0 at y. These five use no regularity and no symmetry of g away from
  y, nor any sign of g. Five others assume differently or more: `EqSym25`, the second part of `EqPsiPhi` and the third
  of `EqSpecialCases` assume g symmetric on an open set around y and neither the differentiability of g nor det g ≠ 0,
  so their identities hold for metrics the tensor laws exclude; `EqGeodesicImage` and `Eq25Route` assume more, g C¹,
  symmetric and det g ≠ 0 on an open set, and `Eq25Route` also some v₀ with g_{μν} v₀_μ v₀_ν > 0 at y.
* The print's second derivative ∂²φ/∂x_μ∂x_ν is `pd2 φ μ ν`, ∂/∂x_ν of ∂φ/∂x_μ; for φ C² near y the order does not
  matter.
* "Da man von einem Punkt des Kontinuums aus in beliebiger Richtung eine geodätische Linie ziehen kann, dx_μ/ds also ein
  Vierervektor mit frei wählbarem Verhältnis der Komponenten ist" (p. 793): with s real (leg 25: w² > 0, w = 1 on a line
  parametrized by s), dx_μ/ds ranges over the vectors with g_{μν} dx_μ dx_ν = 1 (the definition of `dsdl`); in the field
  (4) these are exactly the directions of the timelike cone (`unit_direction_iff`), and `EqDirectionsControl` excludes
  one ray, the multiples of e₁. The conclusion "nach den Ergebnissen des § 7" is stated for these directions
  (`Eq25FromQuadratic`), and the print's argument is assembled in `Eq25Route`, the existence of the geodesics taken as a
  premise. `Eq25` states the law under the regularity above, with no geodesics.
* (26) is printed with {μν, τ}, the derivative index second (`ext1`); (27) and the two expressions before it with
  {σμ, τ}, {σν, τ}, the derivative index first (`ext1b`, `ext2`). The two orders agree where g is symmetric near the
  point (`EqSpecialCases`); both laws hold where g is symmetric at the point only (`Eq26`).
* The reduction of p. 794 (S_μ, then ψ ∂φ/∂x_μ) is stated step by step: `EqSmuCov`, `EqSmuRep`, `Eq26Linear`,
  `EqPsiPhi`, as a corrected reconstruction of the print's argument, not its literal form: the printed sum of p. 794 has
  its indices interchanged, which the third part of `EqPsiPhi` shows and its second part repairs. The decomposition of
  S_μ, like that of the footnote of p. 795, is made "bezüglich des gewählten Koordinatensystems": the scalars x_k of K
  are not the coordinates of K′.

Not formalized here: the existence of geodesics in given directions (an initial-value problem for (22));
"Überhaupt lassen sich alle speziellen Bildungsgesetze von Tensoren auf (27) in Verbindung mit Tensormultiplikationen
auffassen" (p. 795); "allgemein kovariante Differentialgleichungen aufzustellen" (p. 792), the programme; changes of
coordinates defined on a region only.
-/

namespace Einstein1916.Grundlage

open Matrix Finset
open Einstein1915.Nov4 (Pt pd pd2 br)

/-- p. 792, "Ist in unserem Kontinuum eine Kurve gegeben, deren Punkte durch die Bogendistanz s von einem Fixpunkt auf
der Kurve charakterisiert sind, ist ferner φ eine invariante Raumfunktion, so ist auch dφ/ds eine Invariante. Der Beweis
liegt darin, daß sowohl dφ als auch ds Invariante sind": for a change of coordinates e, g′ the law (11) of g, φ′ a
scalar (φ′(e z) = φ(z)) and a differentiable curve c on ℝ, in K′ the curve is e ∘ c and, for all s₀ and s, its ∫ds from
s₀ to s, its ds/dλ at s and the derivative of φ′ along it at s are those of c, g and φ. So a parameter that is the
arc length in K is the arc length in K′, and dφ/ds is the same in both. No regularity of g or φ. -/
def EqSatz : Prop := ∀ (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (e : Pt ≃ Pt) (φ φ' : Pt → ℝ), ContDiff ℝ 2 e →
  ContDiff ℝ 2 e.symm → (∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z))) → (∀ z, φ' (e z) = φ z) →
  ∀ c : ℝ → Pt, Differentiable ℝ c → ∀ s0 s : ℝ,
    len g' (e ∘ c) s0 s = len g c s0 s ∧ dsdl g' (e ∘ c) s = dsdl g c s ∧ deriv (φ' ∘ (e ∘ c)) s = deriv (φ ∘ c) s

/-- p. 792, "Da dφ/ds = ∂φ/∂x_μ dx_μ/ds": along a curve x differentiable at s, φ differentiable at x(s), the derivative
of φ along x is Σ_μ ∂φ/∂x_μ dx_μ/ds. -/
def EqDphiDs : Prop := ∀ (φ : Pt → ℝ) (x : ℝ → Pt) (s : ℝ), DifferentiableAt ℝ x s → DifferentiableAt ℝ φ (x s) →
  deriv (φ ∘ x) s = ∑ μ, pd φ μ (x s) * deriv x s μ

/-- p. 792, "so ist auch ψ = ∂φ/∂x_μ dx_μ/ds eine Invariante, und zwar für alle Kurven, die von einem Punkte des
Kontinuums ausgehen, d. h. für beliebige Wahl des Vektors der dx_μ": for a change of coordinates e, φ′ a scalar, φ
differentiable at y, and every vector v of the dx_μ (transforming by (5a)), Σ ∂φ′/∂x′_μ dx′_μ at e(y) equals
Σ ∂φ/∂x_μ dx_μ at y. -/
def EqPsiInv : Prop := ∀ (e : Pt ≃ Pt) (φ φ' : Pt → ℝ) (y : Pt), ContDiff ℝ 2 e → ContDiff ℝ 2 e.symm →
  (∀ z, φ' (e z) = φ z) → DifferentiableAt ℝ φ y →
  ∀ v : Fin 4 → ℝ, ∑ μ, pd φ' μ (e y) * contra1 (jac e y) v μ = ∑ μ, pd φ μ y * v μ

/-- (24), p. 792, "Daraus folgt unmittelbar, daß A_μ = ∂φ/∂x_μ ein kovarianter Vierervektor ist (Gradient von φ)": for
a change of coordinates e, φ′ a scalar and φ differentiable at y, the gradient of φ′ at e(y) is the law (7) of the
gradient of φ at y. -/
def Eq24 : Prop := ∀ (e : Pt ≃ Pt) (φ φ' : Pt → ℝ) (y : Pt), ContDiff ℝ 2 e → ContDiff ℝ 2 e.symm →
  (∀ z, φ' (e z) = φ z) → DifferentiableAt ℝ φ y → grad φ' (e y) = cov1 (jac e y) (grad φ y)

/-- p. 792, "Nach unserem Satze ist ebenso der auf einer Kurve genommene Differentialquotient χ = dψ/ds eine Invariante.
Durch Einsetzen von ψ erhalten wir zunächst χ = ∂²φ/∂x_μ∂x_ν dx_μ/ds dx_ν/ds + ∂φ/∂x_μ d²x_μ/ds²": for a C² curve x and
φ C² near x(s), the second derivative of φ along x at s. -/
def EqChi : Prop := ∀ (φ : Pt → ℝ) (x : ℝ → Pt) (s : ℝ), ContDiff ℝ 2 x → ContDiffAt ℝ 2 φ (x s) →
  deriv (deriv (φ ∘ x)) s = ∑ μ, ∑ ν, pd2 φ μ ν (x s) * deriv x s μ * deriv x s ν
    + ∑ μ, pd φ μ (x s) * deriv (deriv x) s μ

/-- p. 792, "Hieraus läßt sich zunächst die Existenz eines Tensors nicht ableiten", a control: the second derivatives
alone are no tensor. For the change of coordinates `bend` (x′₂ = x₂ + x₁²) and the scalar φ = x₂, with
φ′ = x′₂ − x′₁² its expression in K′: at every y the second derivatives of φ vanish, so their law (11) is 0, while
∂²φ′/∂x′₁² = −2 at bend(y). -/
def EqHessNotTensor : Prop :=
  ContDiff ℝ 2 bend ∧ ContDiff ℝ 2 bend.symm ∧ (∀ z, bend.symm (bend z) 1 = z 1) ∧ ∀ y : Pt,
    (∀ μ ν, pd2 (fun x => x 1) μ ν y = 0) ∧ pd2 (fun x => bend.symm x 1) 0 0 (bend y) = -2 ∧
    pd2 (fun x => bend.symm x 1) 0 0 (bend y)
      ≠ cov2 (jac bend y) (Matrix.of fun μ ν => pd2 (fun x => x 1) μ ν y) 0 0

/-- pp. 792–793, "Setzen wir nun aber fest, daß die Kurve, auf welcher wir differenziiert haben, eine geodätische Kurve
sei, so erhalten wir nach (22) durch Ersetzen von d²x_ν/ds²: χ = {∂²φ/∂x_μ∂x_ν − {μν, τ} ∂φ/∂x_τ} dx_μ/ds dx_ν/ds": for
a C² curve x satisfying (22) at s and φ C² near x(s), χ is (25) contracted with dx/ds twice. No condition on g. -/
def EqChiGeodesic : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (φ : Pt → ℝ) (x : ℝ → Pt) (s : ℝ),
  ContDiff ℝ 2 x → ContDiffAt ℝ 2 φ (x s) →
  (∀ τ, deriv (deriv x) s τ + ∑ μ, ∑ ν, chr23 g μ ν τ (x s) * deriv x s μ * deriv x s ν = 0) →
  deriv (deriv (φ ∘ x)) s = ∑ μ, ∑ ν, A25 g φ (x s) μ ν * deriv x s μ * deriv x s ν

/-- p. 793, "Aus der Vertauschbarkeit der Differentiationen nach μ und ν und daraus, daß gemäß (23) und (21) die Klammer
{μν, τ} bezüglich μ und ν symmetrisch ist, folgt, daß der Klammerausdruck in μ und ν symmetrisch ist": for g symmetric
on an open set U containing y and φ C² near y, {μν, τ} = {νμ, τ} at y and (25) is symmetric in μ, ν. -/
def EqSym25 : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (φ : Pt → ℝ) (U : Set Pt) (y : Pt), IsOpen U → y ∈ U →
  (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → ContDiffAt ℝ 2 φ y →
  ∀ μ ν, (∀ τ, chr23 g μ ν τ y = chr23 g ν μ τ y) ∧ A25 g φ y μ ν = A25 g φ y ν μ

/-- p. 793, "dx_μ/ds also ein Vierervektor mit frei wählbarem Verhältnis der Komponenten ist", a control: in the field
(4) (`flatMetric`), a curve whose velocity at s is a multiple of the unit vector of x₁ has ds/dλ ≠ 1 there, so no
curve parametrized by its arc length has the ratio (1 : 0 : 0 : 0). -/
def EqDirectionsControl : Prop := ∀ (x : ℝ → Pt) (s c : ℝ), deriv x s = c • Pi.single 0 1 → dsdl flatMetric x s ≠ 1

/-- p. 793, "folgt nach den Ergebnissen des § 7", for the directions of real ds: for det J ≠ 0, A and A′ symmetric, and
a quadratic form G with some v₀ of positive G(v₀, v₀): if A′_{στ} dx′_σ dx′_τ = A_{μν} dx_μ dx_ν for every vector dx
with G(dx, dx) = 1 (dx′ its law (5a)), then A′ is the law (11) of A. -/
def Eq25FromQuadratic : Prop := ∀ J G A A' : Matrix (Fin 4) (Fin 4) ℝ, J.det ≠ 0 → (∀ μ ν, A μ ν = A ν μ) →
  (∀ σ τ, A' σ τ = A' τ σ) → (∃ v₀, 0 < quad G v₀) →
  (∀ v, quad G v = 1 → quad A' (contra1 J v) = quad A v) → ∀ σ τ, A' σ τ = cov2 J A σ τ

/-- (25), p. 793, "daß A_{μν} = ∂²φ/∂x_μ∂x_ν − {μν, τ} ∂φ/∂x_τ ein kovarianter Tensor zweiten Ranges ist": for a change
of coordinates e, g′ the law (11) of g, φ′ a scalar, φ C² near y, each g_{μν} differentiable at y, g symmetric at y
and det g ≠ 0 at y, (25) of g′, φ′ at e(y) is the law (11) of (25) of g, φ at y. -/
def Eq25 : Prop := ∀ (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (e : Pt ≃ Pt) (φ φ' : Pt → ℝ) (y : Pt),
  ContDiff ℝ 2 e → ContDiff ℝ 2 e.symm → (∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z))) →
  (∀ z, φ' (e z) = φ z) → ContDiffAt ℝ 2 φ y → (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) →
  (∀ μ ν, g y μ ν = g y ν μ) → (g y).det ≠ 0 → ∀ σ τ, A25 g' φ' (e y) σ τ = cov2 (jac e y) (A25 g φ y) σ τ

/-- p. 793, the geodesic of the χ row in K′, "eine geodätische Kurve": for a change of coordinates e, g′ the law (11)
of g, U open, each g_{μν} C¹, g symmetric and det g ≠ 0 on U, a C² curve x in U on [λ₁, λ₂] (λ₁ < λ₂) with ds/dλ = 1
and (22) there, the curve e ∘ x has ds/dλ = 1 and satisfies (22) of g′ on [λ₁, λ₂]. -/
def EqGeodesicImage : Prop := ∀ (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (e : Pt ≃ Pt) (U : Set Pt) (x : ℝ → Pt)
  (l1 l2 : ℝ), ContDiff ℝ 2 e → ContDiff ℝ 2 e.symm → (∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z))) →
  IsOpen U → (∀ μ ν, ContDiffOn ℝ 1 (fun z => g z μ ν) U) → (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) →
  (∀ z ∈ U, (g z).det ≠ 0) → ContDiff ℝ 2 x → l1 < l2 → (∀ s ∈ Set.Icc l1 l2, x s ∈ U) →
  (∀ s ∈ Set.Icc l1 l2, dsdl g x s = 1 ∧
    ∀ τ, deriv (deriv x) s τ + ∑ μ, ∑ ν, chr23 g μ ν τ (x s) * deriv x s μ * deriv x s ν = 0) →
  ∀ s ∈ Set.Icc l1 l2, dsdl g' (e ∘ x) s = 1 ∧ ∀ τ, deriv (deriv (e ∘ x)) s τ
    + ∑ μ, ∑ ν, chr23 g' μ ν τ ((e ∘ x) s) * deriv (e ∘ x) s μ * deriv (e ∘ x) s ν = 0

/-- pp. 792–793, the print's argument for (25): χ is invariant along a geodesic, equals (25) contracted with dx/ds
twice, and the geodesics through y have every direction of real ds. For a change of coordinates e, g′ the law (11) of
g, φ′ a scalar, U open containing y, each g_{μν} C¹, g symmetric and det g ≠ 0 on U, φ C² near y, some v₀ with
g_{μν} v₀_μ v₀_ν > 0 at y, and the premise "in beliebiger Richtung eine geodätische Linie": for every v with
g_{μν} v_μ v_ν = 1 at y a C² curve x with x(0) = y, dx/ds = v at 0, in U with ds/dλ = 1 and (22) on [−ε, ε] for some
ε > 0. Then (25) is a tensor at y. The conclusion is that of `Eq25`; this Prop states the print's route to it. -/
def Eq25Route : Prop := ∀ (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (e : Pt ≃ Pt) (φ φ' : Pt → ℝ) (U : Set Pt) (y : Pt),
  ContDiff ℝ 2 e → ContDiff ℝ 2 e.symm → (∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z))) →
  (∀ z, φ' (e z) = φ z) → IsOpen U → y ∈ U → (∀ μ ν, ContDiffOn ℝ 1 (fun z => g z μ ν) U) →
  (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (∀ z ∈ U, (g z).det ≠ 0) → ContDiffAt ℝ 2 φ y →
  (∃ v₀, 0 < quad (g y) v₀) →
  (∀ v, quad (g y) v = 1 → ∃ x : ℝ → Pt, ContDiff ℝ 2 x ∧ x 0 = y ∧ deriv x 0 = v ∧ ∃ ε > 0,
    ∀ s ∈ Set.Icc (-ε) ε, x s ∈ U ∧ dsdl g x s = 1 ∧
      ∀ τ, deriv (deriv x) s τ + ∑ μ, ∑ ν, chr23 g μ ν τ (x s) * deriv x s μ * deriv x s ν = 0) →
  ∀ σ τ, A25 g' φ' (e y) σ τ = cov2 (jac e y) (A25 g φ y) σ τ

/-- p. 793, "Zunächst können wir leicht zeigen, daß diese Bildung auch dann auf einen Tensor führt, wenn der Vektor A_μ
nicht als ein Gradient darstellbar ist": such vectors exist. The field A = (−x₂, x₁, 0, 0) is near no point the
gradient of a function C² there. -/
def EqNotGradient : Prop := ∀ y : Pt, ¬ ∃ φ : Pt → ℝ, ContDiffAt ℝ 2 φ y ∧
  ∀ᶠ z in nhds y, ∀ μ, (![-z 1, z 0, 0, 0] : Fin 4 → ℝ) μ = pd φ μ z

/-- p. 793, "Um dies einzusehen, bemerken wir zunächst, daß ψ ∂φ/∂x_μ ein kovarianter Vierervektor ist, wenn ψ und φ
Skalare sind. Dies ist auch der Fall für eine aus vier solchen Gliedern bestehende Summe S_μ … falls ψ^{(1)} φ^{(1)}
… ψ^{(4)} φ^{(4)} Skalare sind": for a change of coordinates e, scalars ψ^{(k)}, φ^{(k)} with each φ^{(k)}
differentiable at y, each ψ^{(k)} ∂φ^{(k)}/∂x_μ and S_μ at e(y) in K′ are the law (7) of their values at y. -/
def EqSmuCov : Prop := ∀ (e : Pt ≃ Pt) (ψ φ ψ' φ' : Fin 4 → Pt → ℝ) (y : Pt), ContDiff ℝ 2 e → ContDiff ℝ 2 e.symm →
  (∀ k z, ψ' k (e z) = ψ k z) → (∀ k z, φ' k (e z) = φ k z) → (∀ k, DifferentiableAt ℝ (φ k) y) →
  (∀ k, (fun μ => ψ' k (e y) * pd (φ' k) μ (e y)) = cov1 (jac e y) (fun μ => ψ k y * pd (φ k) μ y)) ∧
  Smu ψ' φ' (e y) = cov1 (jac e y) (Smu ψ φ y)

/-- pp. 793–794, "Nun ist aber klar, daß sich jeder kovariante Vierervektor in der Form S_μ darstellen läßt. Ist nämlich
A_μ ein Vierervektor, dessen Komponenten beliebig gegebene Funktionen der x_ν sind, so hat man nur (bezüglich des
gewählten Koordinatensystems) zu setzen ψ^{(1)} = A₁, φ^{(1)} = x₁, …, ψ^{(4)} = A₄, φ^{(4)} = x₄, um zu erreichen, daß
S_μ gleich A_μ wird": for every field A and point y. -/
def EqSmuRep : Prop := ∀ (A : Pt → Fin 4 → ℝ) (y : Pt), Smu (fun k z => A z k) (fun k z => z k) y = A y

/-- p. 794, "Um daher zu beweisen, daß A_{μν} ein Tensor ist, wenn auf der rechten Seite für A_μ ein beliebiger
kovarianter Vierervektor eingesetzt wird, brauchen wir nur zu zeigen, daß dies für den Vierervektor S_μ zutrifft. Für
letzteres ist es aber, wie ein Blick auf die rechte Seite von (26) lehrt, hinreichend, den Nachweis für den Fall
A_μ = ψ ∂φ/∂x_μ zu führen": the right side of (26) is linear in A, for any number m of fields differentiable at y and
for constant multiples, and the law (11) is linear. -/
def Eq26Linear : Prop :=
  (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (m : ℕ) (F : Fin m → Pt → Fin 4 → ℝ) (y : Pt),
    (∀ k μ, DifferentiableAt ℝ (fun z => F k z μ) y) → ext1 g (fun z μ => ∑ k, F k z μ) y = ∑ k, ext1 g (F k) y) ∧
  (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ) (A : Pt → Fin 4 → ℝ) (y : Pt),
    (∀ μ, DifferentiableAt ℝ (fun z => A z μ) y) → ext1 g (fun z μ => c * A z μ) y = c • ext1 g A y) ∧
  ∀ (J : Matrix (Fin 4) (Fin 4) ℝ) (m : ℕ) (X : Fin m → Matrix (Fin 4) (Fin 4) ℝ) (σ τ : Fin 4),
    cov2 J (∑ k, X k) σ τ = ∑ k, cov2 J (X k) σ τ

/-- p. 794, "Es hat nun die mit ψ multiplizierte rechte Seite von (25) ψ ∂²φ/∂x_μ∂x_ν − {μν, τ} ψ ∂φ/∂x_τ
Tensorcharakter. Ebenso ist ∂ψ/∂x_μ ∂φ/∂x_ν ein Tensor (äußeres Produkt zweier Vierervektoren). Durch Addition folgt der
Tensorcharakter von ∂/∂x_ν(ψ ∂φ/∂x_μ) − {μν, τ}(ψ ∂φ/∂x_τ)". First: for ψ differentiable at y and φ C² near y, (26)
of A_μ = ψ ∂φ/∂x_μ is ψ · (25) plus ∂ψ/∂x_ν ∂φ/∂x_μ. Second: where g is symmetric on an open set containing y, the
printed sum ψ · (25) + ∂ψ/∂x_μ ∂φ/∂x_ν is (26) of ψ ∂φ/∂x_μ with μ and ν interchanged. Third: in the field (4), with
ψ = x₁ and φ = x₂, the printed sum and (26) of ψ ∂φ/∂x_μ differ at (μ, ν) = (2, 1), at every point. -/
def EqPsiPhi : Prop :=
  (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ψ φ : Pt → ℝ) (y : Pt), DifferentiableAt ℝ ψ y → ContDiffAt ℝ 2 φ y →
    ∀ μ ν, ext1 g (fun z μ => ψ z * pd φ μ z) y μ ν = ψ y * A25 g φ y μ ν + pd ψ ν y * pd φ μ y) ∧
  (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ψ φ : Pt → ℝ) (U : Set Pt) (y : Pt), IsOpen U → y ∈ U →
    (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → DifferentiableAt ℝ ψ y → ContDiffAt ℝ 2 φ y →
    ∀ μ ν, ψ y * A25 g φ y μ ν + pd ψ μ y * pd φ ν y = ext1 g (fun z μ => ψ z * pd φ μ z) y ν μ) ∧
  ∀ y : Pt, y 0 * A25 flatMetric (fun z => z 1) y 1 0 + pd (fun z => z 0) 1 y * pd (fun z => z 1) 0 y
    ≠ ext1 flatMetric (fun z μ => z 0 * pd (fun z' => z' 1) μ z) y 1 0

/-- (26), p. 793, "Aus dem kovarianten Tensor ersten Ranges A_μ = ∂φ/∂x_μ können wir durch Differentiation einen
kovarianten Tensor zweiten Ranges A_{μν} = ∂A_μ/∂x_ν − {μν, τ} A_τ bilden", and p. 794, "für jeden beliebigen
Vierervektor A_μ": for a change of coordinates e, g′ the law (11) of g, A′ the law (7) of a covariant field A
differentiable at y, each g_{μν} differentiable at y, g symmetric at y and det g ≠ 0 at y, (26) of g′, A′ at e(y) is
the law (11) of (26) of g, A at y; and so is (26) with the bracket in the order of p. 795 ("Nach (26) haben die
Ausdrücke ∂A_μ/∂x_σ − {σμ, τ} A_τ … Tensorcharakter"). -/
def Eq26 : Prop := ∀ (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (e : Pt ≃ Pt) (A A' : Pt → Fin 4 → ℝ) (y : Pt),
  ContDiff ℝ 2 e → ContDiff ℝ 2 e.symm → (∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z))) →
  (∀ z, A' (e z) = cov1 (jac e z) (A z)) → (∀ μ, DifferentiableAt ℝ (fun z => A z μ) y) →
  (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) → (∀ μ ν, g y μ ν = g y ν μ) → (g y).det ≠ 0 →
  ∀ σ τ, ext1 g' A' (e y) σ τ = cov2 (jac e y) (ext1 g A y) σ τ ∧
    ext1b g' A' (e y) σ τ = cov2 (jac e y) (ext1b g A y) σ τ

/-- p. 795, "Wie bereits bemerkt, läßt sich jeder kovariante Tensor zweiten Ranges darstellen als eine Summe von
Tensoren vom Typus A_μ B_ν. … Nach (26) haben die Ausdrücke ∂A_μ/∂x_σ − {σμ, τ} A_τ, ∂B_ν/∂x_σ − {σν, τ} B_τ
Tensorcharakter. Durch äußere Multiplikation des ersten mit B_ν, des zweiten mit A_μ erhält man je einen Tensor dritten
Ranges; deren Addition ergibt den Tensor dritten Ranges (27) …, wobei A_{μν} = A_μ B_ν gesetzt ist" (the print has
"mir" for "mit"): for fields A, B differentiable at y, (27) of A_μ B_ν is the sum of the two products. No condition
on g. -/
def Eq27Product : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (A B : Pt → Fin 4 → ℝ) (y : Pt),
  (∀ μ, DifferentiableAt ℝ (fun z => A z μ) y) → (∀ ν, DifferentiableAt ℝ (fun z => B z ν) y) →
  ∀ μ ν σ, ext2 g (fun z => prod2 (A z) (B z)) y μ ν σ = ext1b g A y μ σ * B y ν + A y μ * ext1b g B y ν σ

/-- p. 795, "Da die rechte Seite von (27) linear und homogen ist bezüglich der A_{μν} und deren ersten Ableitungen,
führt dieses Bildungsgesetz nicht nur bei einem Tensor vom Typus A_μ B_ν, sondern auch bei einer Summe solcher
Tensoren, d. h. bei einem beliebigen kovarianten Tensor zweiten Ranges, zu einem Tensor": (27) of a sum of m fields
differentiable at y is the sum of their (27), and (27) of a constant multiple is the multiple. -/
def Eq27Linear : Prop :=
  (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (m : ℕ) (F : Fin m → Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt),
    (∀ k μ ν, DifferentiableAt ℝ (fun z => F k z μ ν) y) →
    ∀ μ ν σ, ext2 g (fun z => ∑ k, F k z) y μ ν σ = ∑ k, ext2 g (F k) y μ ν σ) ∧
  ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (c : ℝ) (A : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt),
    (∀ μ ν, DifferentiableAt ℝ (fun z => A z μ ν) y) →
    ∀ μ ν σ, ext2 g (fun z => c • A z) y μ ν σ = c * ext2 g A y μ ν σ

/-- Footnote 1 of p. 795, "Durch äußere Multiplikation der Vektoren mit den (beliebig gegebenen) Komponenten A₁₁, A₁₂,
A₁₃, A₁₄ bzw. 1, 0, 0, 0 entsteht ein Tensor mit den Komponenten [the array: first row A₁₁ … A₁₄, the other rows 0].
Durch Addition von vier Tensoren von diesem Typus erhält man den Tensor A_{μν} mit beliebig vorgeschriebenen
Komponenten": the outer product (`prod2`, the indices of the first factor first) with (1, 0, 0, 0) first has the given
components as its first row; with them first, as its first column; and every 16-array is the sum of the four products
of the unit vectors with its rows. -/
def EqFootnote : Prop :=
  (∀ (r : Fin 4 → ℝ) (μ ν : Fin 4), prod2 (Pi.single 0 1) r μ ν = if μ = 0 then r ν else 0) ∧
  (∀ (r : Fin 4 → ℝ) (μ ν : Fin 4), prod2 r (Pi.single 0 1) μ ν = if ν = 0 then r μ else 0) ∧
  ∀ A : Matrix (Fin 4) (Fin 4) ℝ, A = ∑ k, prod2 (Pi.single k 1) (A k)

/-- (27), p. 795, "deren Addition ergibt den Tensor dritten Ranges A_{μνσ} = …", and "d. h. bei einem beliebigen
kovarianten Tensor zweiten Ranges, zu einem Tensor. Wir nennen A_{μνσ} die Erweiterung des Tensors A_{μν}": for a change
of coordinates e, g′ the law (11) of g, A′ the law (11) of a field A differentiable at y, each g_{μν} differentiable at
y, g symmetric at y and det g ≠ 0 at y, (27) of g′, A′ at e(y) is the law of rank 3 (leg 22) of (27) of g, A at y. -/
def Eq27 : Prop := ∀ (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (e : Pt ≃ Pt) (A A' : Pt → Matrix (Fin 4) (Fin 4) ℝ)
  (y : Pt), ContDiff ℝ 2 e → ContDiff ℝ 2 e.symm → (∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z))) →
  (∀ z, A' (e z) = Matrix.of (cov2 (jac e z) (A z))) → (∀ μ ν, DifferentiableAt ℝ (fun z => A z μ ν) y) →
  (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) → (∀ μ ν, g y μ ν = g y ν μ) → (g y).det ≠ 0 →
  ∀ μ ν σ, ext2 g' A' (e y) μ ν σ = covN (jac e y) (fun i => ext2 g A y (i 0) (i 1) (i 2)) ![μ, ν, σ]

/-- p. 795, "Es ist klar, daß (26) und (24) nur spezielle Fälle von (27) sind (Erweiterung des Tensors ersten bzw.
nullten Ranges)": the Erweiterung of rank n is (27) at rank 2; at rank 1 it is (26) with the bracket in the order of
(27), which is (26) as printed where g is symmetric on an open set containing the point; at rank 0 it is (24). -/
def EqSpecialCases : Prop :=
  (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (A : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (μ ν σ : Fin 4),
    extN g (fun z i => A z (i 0) (i 1)) y ![μ, ν, σ] = ext2 g A y μ ν σ) ∧
  (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (A : Pt → Fin 4 → ℝ) (y : Pt) (μ ν : Fin 4),
    extN g (fun z i => A z (i 0)) y ![μ, ν] = ext1b g A y μ ν) ∧
  (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (A : Pt → Fin 4 → ℝ) (U : Set Pt) (y : Pt), IsOpen U → y ∈ U →
    (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → ext1b g A y = ext1 g A y) ∧
  ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (φ : Pt → ℝ) (y : Pt) (σ : Fin 4),
    extN g (fun z (_ : Fin 0 → Fin 4) => φ z) y ![σ] = grad φ y σ

/-- p. 794, "Mit Hilfe der Erweiterung des Vierervektors kann man leicht die „Erweiterung“ eines kovarianten Tensors
beliebigen Ranges definieren": for every rank n, a change of coordinates e, g′ the law (11) of g, T′ the law of rank n
of a field T differentiable at y, each g_{μν} differentiable at y, g symmetric at y and det g ≠ 0 at y, the
Erweiterung of T′ at e(y) is the law of rank n + 1 of the Erweiterung of T at y. -/
def EqExtN : Prop := ∀ (n : ℕ) (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (e : Pt ≃ Pt) (T T' : Pt → Tensor n) (y : Pt),
  ContDiff ℝ 2 e → ContDiff ℝ 2 e.symm → (∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z))) →
  (∀ z, T' (e z) = covN (jac e z) (T z)) → (∀ i, DifferentiableAt ℝ (fun z => T z i) y) →
  (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) → (∀ μ ν, g y μ ν = g y ν μ) → (g y).det ≠ 0 →
  extN g' T' (e y) = covN (jac e y) (extN g T y)

end Einstein1916.Grundlage
