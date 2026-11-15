import EinsteinFormal.Grundlage1916.Defs29

/-!
# Statements: *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 13, pp. 801–802, leg 29

A. Einstein, Annalen der Physik 49 (1916), 769–822. § 13 "Bewegungsgleichung des materiellen Punktes im
Gravitationsfeld. Ausdruck für die Feldkomponenten der Gravitation": (45) and (46) of p. 802, as printed (p. 802), with
the sentences of pp. 801–802 and the footnote of p. 802 quoted in the docstrings. § 13 opens part C, "Theorie des
Gravitationsfeldes", at the foot of p. 801 and ends on p. 802 before § 14.

Readings, stated once:
* (46) is printed d²x_τ/ds² = Γ^τ_{μν} (dx_ν/ds)(dx_ν/ds): the index ν three times and μ once, no well-formed sum under
  the convention of p. 781. It is stated with dx_μ/ds dx_ν/ds (`rhs46`, `Motion46`), the form that (22) of p. 792
  gives with (45) (`Eq46`). The printed form has no control here.
* (46) is stated with the derivatives of the curve in its parameter s. Only `EqStraightGeodesic`, `Eq46K1` and
  `Eq46Covariant` assume that s is the arc length (leg 25: w = ds/dλ = 1 along the curve); `Motion46`, `Eq46`,
  `EqDetermines` and `EqGammaZero` take any parameter ((46) is meaningful for every affine parameter, and `EqDetermines`
  admits every initial velocity), and `EqArcConserved` shows w = 1 kept along a solution under its hypotheses.
* K₀ is a coordinate system in which g has the constant values (4) of p. 778 (`flatMetric`). "einem beliebig gewählten
  Koordinatensystem K₁" is the image under a change of coordinates e, a C² bijection of the whole coordinate space with
  C² inverse, the field transforming by (11) of p. 782 (`cov2` with J = `jac e`), as in legs 25–26. "das
  Bewegungsgesetz eine vierdimensionale Gerade" is a line s ↦ a + s b with g_{μν} b_μ b_ν = 1 in (4), so that s is its
  arc length.
* "eine geodätische Linie" is leg 25's `Stationary` (δ∫ds = 0) or, for a curve with w = 1, (22) of p. 792; leg 25
  proves the two equivalent (`EqGeodesic`) and stationarity independent of the coordinates (`EqCoordInv`), and leg 26
  proves the image of a solution of (22) with w = 1 a solution of (22) of g′ with w = 1 (`EqGeodesicImage`), each
  under the hypotheses stated there: "die geodätische Linie unabhängig vom Bezugssystem definiert".
* "dieses allgemein kovariante Gleichungssystem": under every change of coordinates e (C², C² inverse), a solution of
  (46) with w = 1 is carried to a solution of (46) of g′ with w = 1 (`Eq46Covariant`, g as in the regularity bullet),
  stated from g to g′.
* "die Bewegung des Punktes … bestimmt": the initial-value problem of (46). A solution through every point with every
  initial velocity exists on a parameter interval around 0 where g is C² at the point with det g ≠ 0 there, and two
  solutions with the same point and the same velocity at one parameter value agree on every open interval containing it
  on which both are solutions lying in an open region where g is C² with det g ≠ 0 (`EqDetermines`). Along a solution w²
  is constant where each g_{μν} is C¹, g symmetric and det g ≠ 0 on an open set containing the curve, so there a
  solution that starts with w = 1 keeps s as its arc length (`EqArcConserved`); without the symmetry or where det g = 0
  this fails (`eqArcConserved_needs_det`). The assumption that (46) governs the motion where no K₀ exists is physics and
  is not formalized.
* "nur erste Ableitungen der g_{μν}": the Γ^τ_{μν} at a point are fixed by the values and the first derivatives of g
  there (`EqFirstDerivatives`). "zwischen denen auch im Spezialfalle der Existenz von K₀ keine Beziehungen bestehen":
  for every array M with det M ≠ 0 and every array D symmetric in its first two indices there is a C^∞ substitution φ
  with Jacobian M at y whose field `flatPull φ` (the values (4) of K₀ seen in the system of the points x′ with K₀
  coordinates φ(x′)) has the value g3 M and the first derivatives D at y (`EqNoRelations`). The Prop does not state that
  φ is invertible; det M ≠ 0 makes it a diffeomorphism of a neighbourhood of y onto a neighbourhood of φ(y) by the
  inverse function theorem (not proved here), and the Prop gives no more, so only a local K₀ is guaranteed (for D = 0
  the affine map y + M(z − y) is invertible on the whole space). The values g3 M with det M ≠ 0 are the arrays that (4)
  takes under a linear substitution; their determinant is −(det M)² < 0 (leg 21's `g3_det`), so they are not every
  symmetric array.
* The footnote: the relations B^ϱ_{μστ} = 0 of § 12 hold for the constant field (4) (and, by leg 28's `EqFlatNecessary`,
  for every field obtained from it by a change of coordinates C³ both ways), and the values and first derivatives at a
  point do not fix them: `fnField` has those of (4) at the origin and B¹_{221} = 1 there (`EqFootnoteSecond`). The
  footnote's "(und ersten)", the first derivatives entering through the products of the {μν, τ}, is
  `footnote_first_derivatives`.
* "Verschwinden die Γ^τ_{μν}, so bewegt sich der Punkt geradlinig und gleichförmig" is `EqGammaZero`: Γ = 0 along a C²
  solution of (46) gives the line x(s) = x(0) + s dx/ds(0), each x_i affine in x₄ when dx₄/ds ≠ 0. "diese Größen
  bedingen also die Abweichung der Bewegung von der Gleichförmigkeit" is `EqDeviation`: the deviation
  Γ^τ_{μν} u_μ u_ν at y vanishes for every u with g_{μν} u_μ u_ν = 1 iff every Γ^τ_{μν}(y) is 0.
* Regularity, carried inline. `Eq46` and `EqFirstDerivatives` are pointwise, with no regularity; `EqDeviation` takes g
  symmetric on an open set around y and a v₀ with g_{μν} v₀_μ v₀_ν > 0 at y, no differentiability; `EqGammaZero` a C²
  curve and nothing of g beyond Γ = 0 along it. `Eq46K1` takes e C² with C² inverse. `Eq46Covariant` and
  `EqArcConserved` take each g_{μν} C¹, g symmetric and det g ≠ 0 on an open set U containing the curve (a curve C² on
  the whole line, its other hypotheses on [s₁, s₂], for `Eq46Covariant`, one differentiable with dx/ds differentiable on
  (a, b) for `EqArcConserved`); `EqDetermines` takes g C² at y and det g(y) ≠ 0 for existence, g C² and det g ≠ 0 on an
  open U containing both curves for uniqueness, the curves differentiable with dx/ds differentiable on the interval.

Not formalized here: "Ein frei beweglicher, äußeren Kräften nicht unterworfener Körper bewegt sich nach der speziellen
Relativitätstheorie geradlinig und gleichförmig" (physics: the premise that in K₀ the law of motion is the straight
line); "beurteilt nach den Überlegungen des § 2 in einem Gravitationsfelde" (physics); the assumption itself, "die sehr
naheliegende Annahme"; "Sie sind die Komponenten des Gravitationsfeldes" (a name); changes of coordinates defined only
on a region (the substitution of `EqNoRelations` is a map of the whole space whose invertibility the Prop does not
state); the continuation and the maximal (or global) existence of solutions of (46) for general fields (the lines of
`EqStraightGeodesic` and `Eq46K1` are solutions on the whole line, and `EqDetermines` gives uniqueness on every common
open interval).
-/

namespace Einstein1916.Grundlage

open Matrix Finset
open Einstein1915.Nov4 (Pt pd br)
open scoped ContDiff

/-- pp. 801–802, "Dies gilt auch nach der allgemeinen Relativitätstheorie für einen Teil des vierdimensionalen Raumes,
in welchem das Koordinatensystem K₀ so wählbar und so gewählt ist, daß die g_{μν} die in (4) gegebenen speziellen
konstanten Werte haben", and p. 802, "Mit Bezug auf K₀ ist das Bewegungsgesetz eine vierdimensionale Gerade, also eine
geodätische Linie". In the constant field (4) (`flatMetric`): every Γ^τ_{μν} is 0; a line s ↦ a + s b with
g_{μν} b_μ b_ν = 1 has w = 1, satisfies (46) at every s and is stationary between any s₁ < s₂; and a C² curve with
w = 1 that is stationary between any s₁ < s₂ is the line through x(0) with direction dx/ds(0). -/
def EqStraightGeodesic : Prop :=
  (∀ μ ν τ y, Gam45 flatMetric μ ν τ y = 0) ∧
  (∀ a b : Pt, quad (flatMetric 0) b = 1 →
    (∀ s, dsdl flatMetric (line a b) s = 1 ∧ Motion46 flatMetric (line a b) s) ∧
    ∀ s₁ s₂, s₁ < s₂ → Stationary flatMetric (line a b) s₁ s₂) ∧
  ∀ x : ℝ → Pt, ContDiff ℝ 2 x → (∀ s, dsdl flatMetric x s = 1) →
    (∀ s₁ s₂, s₁ < s₂ → Stationary flatMetric x s₁ s₂) → x = line (x 0) (deriv x 0)

/-- p. 802, "Betrachten wir eben diese Bewegung von einem beliebig gewählten Koordinatensystem K₁ aus" and "Da nun die
geodätische Linie unabhängig vom Bezugssystem definiert ist, wird ihre Gleichung auch die Bewegungsgleichung des
materiellen Punktes in bezug auf K₁ sein", with (45) and (46): for a change of coordinates e from K₀ to K₁ (C², C²
inverse) and g′ the law (11) of the constant field (4), the image e ∘ x of a line x of `EqStraightGeodesic` has w = 1
in g′ and satisfies (46) of g′ at every s, and it is stationary in g′ between any s₁ < s₂. -/
def Eq46K1 : Prop := ∀ (g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (e : Pt ≃ Pt), ContDiff ℝ 2 e → ContDiff ℝ 2 e.symm →
  (∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (flatMetric z))) →
  ∀ a b : Pt, quad (flatMetric 0) b = 1 →
    (∀ s, dsdl g' (e ∘ line a b) s = 1 ∧ Motion46 g' (e ∘ line a b) s) ∧
    ∀ s₁ s₂, s₁ < s₂ → Stationary g' (e ∘ line a b) s₁ s₂

/-- (45), (46), p. 802, "Setzen wir Γ^τ_{μν} = −{μν, τ}, so lautet also die Gleichung der Punktbewegung inbezug auf K₁",
with (22) of p. 792: for every g and every curve x, (46) at s, with dx_μ/ds dx_ν/ds (the print has dx_ν/ds twice; see
the header), holds iff d²x_τ/ds² + {μν, τ} dx_μ/ds dx_ν/ds = 0 for each τ. Pointwise algebra; no regularity. -/
def Eq46 : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : ℝ → Pt) (s : ℝ),
  Motion46 g x s ↔ ∀ τ, deriv (deriv x) s τ + ∑ μ, ∑ ν, chr23 g μ ν τ (x s) * deriv x s μ * deriv x s ν = 0

/-- p. 802, "dieses allgemein kovariante Gleichungssystem": for a change of coordinates e (C², C² inverse), g′ the law
(11) of g, U open with each g_{μν} C¹, g symmetric and det g ≠ 0 on U, and a C² curve x in U on [s₁, s₂] (s₁ < s₂)
with w = 1 and (46) there, the curve e ∘ x has w = 1 and satisfies (46) of g′ on [s₁, s₂]. -/
def Eq46Covariant : Prop := ∀ (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (e : Pt ≃ Pt) (U : Set Pt) (x : ℝ → Pt)
  (s₁ s₂ : ℝ), ContDiff ℝ 2 e → ContDiff ℝ 2 e.symm → (∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z))) →
  IsOpen U → (∀ μ ν, ContDiffOn ℝ 1 (fun z => g z μ ν) U) → (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) →
  (∀ z ∈ U, (g z).det ≠ 0) → ContDiff ℝ 2 x → s₁ < s₂ → (∀ s ∈ Set.Icc s₁ s₂, x s ∈ U) →
  (∀ s ∈ Set.Icc s₁ s₂, dsdl g x s = 1 ∧ Motion46 g x s) →
  ∀ s ∈ Set.Icc s₁ s₂, dsdl g' (e ∘ x) s = 1 ∧ Motion46 g' (e ∘ x) s

/-- p. 802, "daß dieses allgemein kovariante Gleichungssystem die Bewegung des Punktes im Gravitationsfeld auch in dem
Falle bestimmt, daß kein Bezugssystem K₀ existiert", the mathematical presupposition: (46) has a solution and only one
for a given point and velocity. Existence: for g C² at y with det g(y) ≠ 0 and any u, a curve x with x(0) = y,
dx/ds(0) = u, differentiable with dx/ds differentiable and (46) at every s in (−ε, ε), some ε > 0. Uniqueness: for U
open with each g_{μν} C² and det g ≠ 0 on U, and two curves in U, differentiable with dx/ds differentiable and (46) at
every s of an open interval (a, b), with the same point and the same dx/ds at some s₀ in (a, b), the curves agree on
(a, b). -/
def EqDetermines : Prop :=
  (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y u : Pt), (∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) y) →
    (g y).det ≠ 0 → ∃ (x : ℝ → Pt) (ε : ℝ), 0 < ε ∧ x 0 = y ∧ deriv x 0 = u ∧
      ∀ s ∈ Set.Ioo (-ε) ε, DifferentiableAt ℝ x s ∧ DifferentiableAt ℝ (deriv x) s ∧ Motion46 g x s) ∧
  ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (x x' : ℝ → Pt) (a b s₀ : ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 2 (fun z => g z μ ν) U) → (∀ z ∈ U, (g z).det ≠ 0) → s₀ ∈ Set.Ioo a b →
    (∀ s ∈ Set.Ioo a b, x s ∈ U ∧ DifferentiableAt ℝ x s ∧ DifferentiableAt ℝ (deriv x) s ∧ Motion46 g x s) →
    (∀ s ∈ Set.Ioo a b, x' s ∈ U ∧ DifferentiableAt ℝ x' s ∧ DifferentiableAt ℝ (deriv x') s ∧ Motion46 g x' s) →
    x s₀ = x' s₀ → deriv x s₀ = deriv x' s₀ → ∀ s ∈ Set.Ioo a b, x s = x' s

/-- p. 802, (46) with s as its parameter ("d²x_τ/ds²"): along a solution of (46), w² = g_{μν} dx_μ/ds dx_ν/ds is
constant. For U open with each g_{μν} C¹, g symmetric and det g ≠ 0 on U, and a curve x that on an open interval
(a, b) lies in U, is differentiable with dx/ds differentiable and satisfies (46), w² takes the same value at any two
parameter values in (a, b) (so w = 1 at one of them gives w = 1 at the other). -/
def EqArcConserved : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (x : ℝ → Pt) (a b : ℝ), IsOpen U →
  (∀ μ ν, ContDiffOn ℝ 1 (fun z => g z μ ν) U) → (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (∀ z ∈ U, (g z).det ≠ 0) →
  (∀ s ∈ Set.Ioo a b, x s ∈ U ∧ DifferentiableAt ℝ x s ∧ DifferentiableAt ℝ (deriv x) s ∧ Motion46 g x s) →
  ∀ s₁ ∈ Set.Ioo a b, ∀ s₂ ∈ Set.Ioo a b, wsq g x s₁ = wsq g x s₂

/-- p. 802, "Zu dieser Annahme sind wir um so berechtigter, als (46) nur erste Ableitungen der g_{μν} enthält": for any
two fields g, h with the same values and the same first derivatives ∂g_{μν}/∂x_σ at y, every Γ^τ_{μν}, and so the
right side of (46) for every velocity, agree at y. No regularity. -/
def EqFirstDerivatives : Prop := ∀ (g h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt), g y = h y →
  (∀ μ ν σ, pd (fun z => g z μ ν) σ y = pd (fun z => h z μ ν) σ y) →
  (∀ μ ν τ, Gam45 g μ ν τ y = Gam45 h μ ν τ y) ∧ ∀ u τ, rhs46 g y u τ = rhs46 h y u τ

/-- p. 802, "zwischen denen auch im Spezialfalle der Existenz von K₀ keine Beziehungen bestehen": at any point y, for
every array M with det M ≠ 0 and every array D with D_{μνσ} = D_{νμσ}, there is a substitution φ, C^∞ on the whole
space, with Jacobian M at y, such that the field `flatPull φ` (the constant values (4) of K₀ in the system of the
points x′ with K₀ coordinates φ(x′)) has at y the value g3 M and the first derivatives ∂g_{μν}/∂x′_σ = D_{μνσ}. The
symmetry of D in μ, ν is that of every symmetric field. The Prop does not state that φ is invertible (see the
header). -/
def EqNoRelations : Prop := ∀ (y : Pt) (M : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ), M.det ≠ 0 →
  (∀ μ ν σ, D μ ν σ = D ν μ σ) →
  ∃ φ : Pt → Pt, ContDiff ℝ ∞ φ ∧ jac φ y = M ∧ flatPull φ y = g3 M ∧
    ∀ μ ν σ, pd (fun z => flatPull φ z μ ν) σ y = D μ ν σ

/-- Footnote 1) of p. 802, "Erst zwischen den zweiten (und ersten) Ableitungen bestehen gemäß § 12 die Beziehungen
B^ϱ_{μστ} = 0": every B^ϱ_{μστ} of the constant field (4) is 0 at every point, and the values and the first derivatives
at a point do not fix the B^ϱ_{μστ}: `fnField`, whose entries are C^∞, has at the origin the values of (4) and the same
first derivatives, and B¹_{221} = 1 there (Lean's `B43 fnField 0 0 1 1 0`, the indices lowered by one). The footnote's
"(und ersten)", the first derivatives entering through the products of the {μν, τ}, is not in this Prop; it is
`footnote_first_derivatives` (`ffG`, with the second jet of (4) at the origin, has B¹_{221} = −1 there). -/
def EqFootnoteSecond : Prop :=
  (∀ y ρ μ σ τ, B43 flatMetric y ρ μ σ τ = 0) ∧ (∀ μ ν, ContDiff ℝ ∞ (fun z => fnField z μ ν)) ∧
  fnField 0 = flatMetric 0 ∧ (∀ μ ν σ, pd (fun z => fnField z μ ν) σ 0 = pd (fun z => flatMetric z μ ν) σ 0) ∧
  B43 fnField 0 0 1 1 0 = 1

/-- p. 802, "Verschwinden die Γ^τ_{μν}, so bewegt sich der Punkt geradlinig und gleichförmig": for a C² curve x
satisfying (46) at every s, with every Γ^τ_{μν} zero at every point x(s), x is the line through x(0) with direction
dx/ds(0); and if dx₄/ds(0) ≠ 0, each x_i is along it the affine function x_i(0) + (dx_i/ds)/(dx₄/ds) (x₄ − x₄(0)) of
x₄, with dx_i/ds and dx₄/ds taken at 0 (Lean's index 3 for x₄). -/
def EqGammaZero : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : ℝ → Pt), ContDiff ℝ 2 x →
  (∀ s, Motion46 g x s) → (∀ s μ ν τ, Gam45 g μ ν τ (x s) = 0) →
  x = line (x 0) (deriv x 0) ∧
    (deriv x 0 3 ≠ 0 → ∀ s i, x s i = x 0 i + deriv x 0 i / deriv x 0 3 * (x s 3 - x 0 3))

/-- p. 802, "diese Größen bedingen also die Abweichung der Bewegung von der Gleichförmigkeit": by (46) the deviation
d²x_τ/ds² of a motion through y with dx/ds = u is Γ^τ_{μν}(y) u_μ u_ν. For U open with y ∈ U and g symmetric on U, and
some v₀ with g_{μν}(y) v₀_μ v₀_ν > 0 (a direction of real ds), the deviation is 0 for every u with
g_{μν}(y) u_μ u_ν = 1 iff every Γ^τ_{μν}(y) is 0. No differentiability. -/
def EqDeviation : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt), IsOpen U → y ∈ U →
  (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (∃ v₀, 0 < quad (g y) v₀) →
  ((∀ u, quad (g y) u = 1 → ∀ τ, rhs46 g y u τ = 0) ↔ ∀ μ ν τ, Gam45 g μ ν τ y = 0)

end Einstein1916.Grundlage
