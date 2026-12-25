import EinsteinFormal.Grundlage1916.Defs24

/-!
# Statements: *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 8, pp. 786–790, leg 24

A. Einstein, Annalen der Physik 49 (1916), 769–822. § 8 "Einiges über den Fundamentaltensor der g_{μν}": the ds² display
of p. 786, (16) and the four displays of p. 787, the determinant displays, (17), the law of g, Jacobi's theorem and (18)
of p. 788, (18a), dτ′ = dτ and (19) of p. 789, the formations with the fundamental tensor of p. 790, as printed (pp.
786–790), with the sentences of pp. 786–790 quoted in the docstrings. (20) on p. 790 begins § 9 and is leg 25.

Readings, stated once:
* As in legs 21–23, arrays are given at a point for one substitution with Jacobian matrix J (`J σ ν` = ∂x′_σ/∂x_ν); the
  laws are those of `Defs21.lean`–`Defs23.lean`. A fundamental tensor is a 16-array `g`, its determinant `g.det`; in the
  new system its components are the law (11), `cov2 J g`, wrapped as `Matrix.of (cov2 J g)` where a determinant is
  taken. The print assumes g_{μν} = g_{νμ} ("Da ferner g_{μν} = g_{νμ}", p. 787) and divides by g in the definition of
  g^{μν}; the statements carry the symmetry and det g ≠ 0 where the print's argument uses them, which is more than some
  need: det g ≠ 0 is unneeded in all of `Eq790GupComplement` and in the second conjunct of
  `Eq787ContravariantFundamental` (`gupComplement_every_g`, `contravariantScalar_every_g`), det J ≠ 0 in all of
  `Eq787Dxi` and of `Eq19` (`dxi_cov_every_J`, `eq19_every_J`) and in the second conjuncts of `Eq787MixedFundamental`,
  `Eq790Complement` and `Eq790Reduced` (`mixedFundamental_every_J`, `lowerComplement_every_J`, `lowerReduced_every_J`).
* "Unterdeterminante" (p. 787) is read as the minor with the sign of its place, (−1)^{μ+ν} · minor (`gup`), the
  cofactor; with the unsigned minor (16) fails for a symmetric invertible g (`Eq16UnsignedMinor`).
* Index order. (16) is printed g_{μσ} g^{νσ} = δ_μ^ν, the second index of each summed: with the cofactor reading it
  holds for every invertible g, symmetric or not. The middle display of p. 788, |g_{μα} g^{αν}| = |δ_μ^ν|, sums the
  second index of g_{μα} against the first of g^{αν}: the determinant equality holds for every invertible g, the
  equality of the 16 products with δ_μ^ν for symmetric g (`Eq17`), and not for every invertible g
  (`Eq788MiddleStepControl`).
* "g^{στ} ein kontravarianter Tensor" (p. 787) is argued "aus den Ergebnissen des vorigen Paragraphen": the
  symmetric-form theorem of p. 786 at contravariant character, the generalization § 7 announces ("auf den Fall
  kovarianter und kontravarianter Tensoren beliebigen Ranges") without stating it. It is stated here at rank 2
  (`Eq787ContraSymmetricForm`), and the law of g^{στ} itself (`Eq787ContravariantFundamental`).
* √g′ = |∂x_μ/∂x′_σ| √g (p. 788): the bars are the functional determinant. With real square roots the factor is its
  absolute value: `Eq788SqrtLaw` states the law with |det J⁻¹| for every J and g, and a reflection for which the
  form with the signed determinant is false.
* "dτ = ∫dx₁ dx₂ dx₃ dx₄" (p. 788; the print sets a prime on τ, the next display and (18) use dτ for the unprimed
  element): the coordinate volume of a region is its Lebesgue measure `volume` on `Pt`. "Jakobischer Satz" is the change
  of variables: for a constant Jacobian, volume (J '' s) = |det J| · volume s; for a substitution φ differentiable and
  injective on a measurable region s, volume (φ '' s) = ∫_s |det jac φ|. (18) is stated at a point, √−g′ |det J| = √−g
  (and with √g), and over regions, ∫_{φ(s)} √−g′ = ∫_s √−g, the metric in the new coordinates given by (11) at every
  point of the region. The integrals are Bochner integrals, 0 for a density that is not integrable (for η on all of Pt
  both sides are 0 while the volumes are ∞, `eq18_bochner_totalizes`); the two densities are integrable together
  (`eq18_integrableOn_iff`), and the extended-valued form holds with no integrability (`eq18_lintegral`).
* (18a): ds² "gemäß (1) durch die reellen Größen dX₁ … dX₄" is leg 21's form: dX = a dx, (2) of p. 778, and the
  coefficients g3 a of (3); the natural element is the volume of the image region a '' s.
* (19): with −g = −g′ = 1, "dτ′ = dτ" for every region is |det J| = 1, and the substitutions that keep −g = 1 are
  those with det J = 1 or det J = −1 (`Eq19`); a reflection keeps −g = 1 and every volume and has det J = −1
  (`Eq19Reflection`). Leg 6 (`Einstein1915.Nov11.EqDet1`, Nachtrag p. 801) found the same for "Determinante 1".
* The formations of p. 790 have tensor character for det J ≠ 0, the fundamental tensor transforming by (11) and
  g^{μν} as `gup` of the transformed array. "A = g_{μν} A^{μν}" is the second conjunct of `Eq785InnerMixedTensor` with
  A := g and is not restated.

Not formalized here: "im 'örtlichen Bezugssystem' mit starren Maßstäben und Uhren im Sinne der speziellen
Relativitätstheorie gemessen" beyond the linear algebra of (18a); "eine Hypothese über die physikalische Natur des
betrachteten Kontinuums und gleichzeitig eine Festsetzung über die Koordinatenwahl"; that coordinates with −g = 1 can
be chosen ("a posteriori so zu treffen"; near any point for a metric of class C³, leg 80d); "eine bedeutende Vereinfachung der Naturgesetze"; the paragraph on the
general relativity postulate ("Wie heißen die allgemein kovarianten Naturgesetze?"); a tensor as one object with
components in every reference system (the statements see one J, as in legs 21–23).
-/

namespace Einstein1916.Grundlage

open Matrix Finset MeasureTheory
open Einstein1915.Nov4 (Pt)

/-- pp. 786–787, "Der kovariante Fundamentaltensor. In dem invarianten Ausdruck des Quadrates des Linienelementes
ds² = g_{μν} dx_μ dx_ν spielt dx_μ die Rolle eines beliebig wählbaren kontravarianten Vektors. Da ferner g_{μν} = g_{νμ},
so folgt nach den Betrachtungen des letzten Paragraphen hieraus, daß g_{μν} ein kovarianter Tensor zweiten Ranges ist":
for det J ≠ 0, with g and g′ symmetric, if ds² has the same value g′_{στ} dx′_σ dx′_τ = g_{μν} dx_μ dx_ν for every dx
(dx′ the law (5a) of dx), then g′ is the law (11) of g. -/
def Eq787CovariantFundamental : Prop := ∀ J : Matrix (Fin 4) (Fin 4) ℝ, J.det ≠ 0 →
  ∀ g g' : Matrix (Fin 4) (Fin 4) ℝ, (∀ μ ν, g μ ν = g ν μ) → (∀ σ τ, g' σ τ = g' τ σ) →
    (∀ dx : Fin 4 → ℝ, quad g' (contra1 J dx) = quad g dx) → ∀ σ τ, g' σ τ = cov2 J g σ τ

/-- p. 787, "so erhält man gewisse Größen g^{μν} (= g^{νμ})": the signed minor of g_{μν} divided by g is the (ν, μ)
entry of the inverse array, for every g (both 0 when g = 0); for symmetric g the g^{μν} are symmetric and are the
entries of the inverse. -/
def Eq787GupDef : Prop :=
  (∀ (g : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4), gup g μ ν = g⁻¹ ν μ) ∧
  ∀ g : Matrix (Fin 4) (Fin 4) ℝ, (∀ μ ν, g μ ν = g ν μ) →
    ∀ μ ν, gup g μ ν = gup g ν μ ∧ gup g μ ν = g⁻¹ μ ν

/-- (16), p. 787, "Nach einem bekannten Determinantensatze ist g_{μσ} g^{νσ} = δ_μ^ν": for every g with g ≠ 0, in the
print's index order. -/
def Eq16 : Prop := ∀ g : Matrix (Fin 4) (Fin 4) ℝ, g.det ≠ 0 →
  ∀ μ ν, ∑ σ, g μ σ * gup g ν σ = delta μ ν

/-- p. 787, the reading of "Unterdeterminante": with the minor taken without the sign of its place, (16) fails for a
symmetric g with g ≠ 0. -/
def Eq16UnsignedMinor : Prop := ∃ g : Matrix (Fin 4) (Fin 4) ℝ, (∀ μ ν, g μ ν = g ν μ) ∧ g.det ≠ 0 ∧
  ∃ μ ν, ∑ σ, g μ σ * (minor g ν σ / g.det) ≠ delta μ ν

/-- p. 787, "Statt des obigen Ausdruckes für ds² können wir auch g_{μσ} δ_ν^σ dx_μ dx_ν, oder nach (16) auch
g_{μσ} g_{ντ} g^{στ} dx_μ dx_ν schreiben": the first form for every g, the second for g ≠ 0. -/
def Eq787DsRewrites : Prop :=
  (∀ (g : Matrix (Fin 4) (Fin 4) ℝ) (dx : Fin 4 → ℝ),
    quad g dx = ∑ μ, ∑ ν, ∑ σ, g μ σ * delta ν σ * dx μ * dx ν) ∧
  ∀ g : Matrix (Fin 4) (Fin 4) ℝ, g.det ≠ 0 → ∀ dx : Fin 4 → ℝ,
    quad g dx = ∑ μ, ∑ ν, ∑ σ, ∑ τ, g μ σ * g ν τ * gup g σ τ * dx μ * dx ν

/-- p. 787, "Nun bilden aber nach den Multiplikationsregeln des vorigen Paragraphen die Größen dξ_σ = g_{μσ} dx_μ einen
kovarianten Vierervektor, und zwar (wegen der willkürlichen Wählbarkeit der dx_μ) einen beliebig wählbaren
Vierervektor. Indem wir ihn in unseren Ausdruck einführen, erhalten wir ds² = g^{στ} dξ_σ dξ_τ": for det J ≠ 0 the
dξ formed from the transformed g and dx are the law (7) of dξ; for g ≠ 0 every four-vector is a dξ, and ds² is
g^{στ} dξ_σ dξ_τ. -/
def Eq787Dxi : Prop :=
  (∀ J : Matrix (Fin 4) (Fin 4) ℝ, J.det ≠ 0 → ∀ (g : Matrix (Fin 4) (Fin 4) ℝ) (dx : Fin 4 → ℝ),
    dxi (cov2 J g) (contra1 J dx) = cov1 J (dxi g dx)) ∧
  ∀ g : Matrix (Fin 4) (Fin 4) ℝ, g.det ≠ 0 →
    (∀ ξ : Fin 4 → ℝ, ∃ dx : Fin 4 → ℝ, dxi g dx = ξ) ∧
    ∀ dx : Fin 4 → ℝ, quad g dx = quad (gup g) (dxi g dx)

/-- p. 787, "folgt aus den Ergebnissen des vorigen Paragraphen": the symmetric-form theorem of p. 786 at contravariant
character. For det J ≠ 0, with A and A′ symmetric, if A′^{στ} ξ′_σ ξ′_τ = A^{μν} ξ_μ ξ_ν for every four-vector ξ (ξ′ the
law (7) of ξ), then A′ is the law (9) of A. -/
def Eq787ContraSymmetricForm : Prop := ∀ J : Matrix (Fin 4) (Fin 4) ℝ, J.det ≠ 0 →
  ∀ A A' : Matrix (Fin 4) (Fin 4) ℝ, (∀ μ ν, A μ ν = A ν μ) → (∀ σ τ, A' σ τ = A' τ σ) →
    (∀ ξ : Fin 4 → ℝ, quad A' (cov1 J ξ) = quad A ξ) → ∀ σ τ, A' σ τ = contra2 J A σ τ

/-- p. 787, "Da dies bei beliebiger Wahl des Vektors dξ_σ ein Skalar ist und g^{στ} nach seiner Definition in den
Indizes σ und τ symmetrisch ist, folgt …, daß g^{στ} ein kontravarianter Tensor ist": for det J ≠ 0 and every g, the
g^{στ} of the transformed g are the law (9) of the g^{μν}; and for g ≠ 0, g^{στ} dξ_σ dξ_τ has the same value in both
systems for every dx. -/
def Eq787ContravariantFundamental : Prop := ∀ J : Matrix (Fin 4) (Fin 4) ℝ, J.det ≠ 0 →
  (∀ (g : Matrix (Fin 4) (Fin 4) ℝ) (σ τ : Fin 4), gup (cov2 J g) σ τ = contra2 J (gup g) σ τ) ∧
  ∀ g : Matrix (Fin 4) (Fin 4) ℝ, g.det ≠ 0 → ∀ dx : Fin 4 → ℝ,
    quad (gup (cov2 J g)) (dxi (cov2 J g) (contra1 J dx)) = quad (gup g) (dxi g dx)

/-- p. 787, "Aus (16) folgt noch, daß auch δ_μ^ν ein Tensor ist, den wir den gemischten Fundamentaltensor nennen
können": for det J ≠ 0 the law (13) leaves δ_μ^ν unchanged, and for every g it carries the 16 sums g_{μσ} g^{νσ} to
the same sums formed from the transformed g. -/
def Eq787MixedFundamental : Prop := ∀ J : Matrix (Fin 4) (Fin 4) ℝ, J.det ≠ 0 →
  (∀ σ τ, mixed2 J delta σ τ = delta σ τ) ∧
  ∀ (g : Matrix (Fin 4) (Fin 4) ℝ) (σ τ : Fin 4),
    mixed2 J (Matrix.of fun μ ν => ∑ ρ, g μ ρ * gup g ν ρ) σ τ = ∑ ρ, cov2 J g σ ρ * gup (cov2 J g) τ ρ

/-- p. 788, "Determinante des Fundamentaltensors. Nach dem Multiplikationssatz der Determinanten ist
|g_{μα} g^{αν}| = |g_{μα}| |g^{αν}|. Andererseits ist |g_{μα} g^{αν}| = |δ_μ^ν| = 1. Also folgt (17) |g_{μν}| |g^{μν}| = 1":
the product rule for every g; |δ_μ^ν| = 1; the 16 products g_{μα} g^{αν} are δ_μ^ν for symmetric g with g ≠ 0; their
determinant is 1 for every g with g ≠ 0; and (17) for every g with g ≠ 0. -/
def Eq17 : Prop :=
  (∀ g : Matrix (Fin 4) (Fin 4) ℝ,
    (Matrix.of fun μ ν => ∑ α, g μ α * gup g α ν).det = g.det * (gup g).det) ∧
  delta.det = 1 ∧
  (∀ g : Matrix (Fin 4) (Fin 4) ℝ, (∀ μ ν, g μ ν = g ν μ) → g.det ≠ 0 →
    ∀ μ ν, ∑ α, g μ α * gup g α ν = delta μ ν) ∧
  (∀ g : Matrix (Fin 4) (Fin 4) ℝ, g.det ≠ 0 → (Matrix.of fun μ ν => ∑ α, g μ α * gup g α ν).det = 1) ∧
  ∀ g : Matrix (Fin 4) (Fin 4) ℝ, g.det ≠ 0 → g.det * (gup g).det = 1

/-- p. 788, the middle display read as an equality of the 16 products: without the symmetry of g it fails for some g
with g ≠ 0. -/
def Eq788MiddleStepControl : Prop := ∃ g : Matrix (Fin 4) (Fin 4) ℝ, g.det ≠ 0 ∧
  ∃ μ ν, ∑ α, g μ α * gup g α ν ≠ delta μ ν

/-- p. 788, "Invariante des Volumens. Wir suchen zuerst das Transformationsgesetz der Determinante g = |g_{μν}|. Gemäß
(11) ist g′ = |(∂x_μ/∂x′_σ)(∂x_ν/∂x′_τ) g_{μν}|. Hieraus folgt durch zweimalige Anwendung des Multiplikationssatzes der
Determinanten g′ = |∂x_μ/∂x′_σ| |∂x_ν/∂x′_τ| |g_{μν}| = |∂x_μ/∂x′_σ|² g": for every J and g. -/
def Eq788DetLaw : Prop := ∀ J g : Matrix (Fin 4) (Fin 4) ℝ,
  (Matrix.of (cov2 J g)).det = J⁻¹.det * J⁻¹.det * g.det ∧ (Matrix.of (cov2 J g)).det = J⁻¹.det ^ 2 * g.det

/-- p. 788, "oder √g′ = |∂x_μ/∂x′_σ| √g": with real square roots, for every J and g, the factor is the absolute value of
the functional determinant, for √g and for √−g; with the signed determinant the display fails for a J with det J ≠ 0
and a g with g > 0. -/
def Eq788SqrtLaw : Prop :=
  (∀ J g : Matrix (Fin 4) (Fin 4) ℝ,
    Real.sqrt (Matrix.of (cov2 J g)).det = |J⁻¹.det| * Real.sqrt g.det ∧
    Real.sqrt (-(Matrix.of (cov2 J g)).det) = |J⁻¹.det| * Real.sqrt (-g.det)) ∧
  ∃ J g : Matrix (Fin 4) (Fin 4) ℝ, J.det ≠ 0 ∧ 0 < g.det ∧
    Real.sqrt (Matrix.of (cov2 J g)).det ≠ J⁻¹.det * Real.sqrt g.det

/-- p. 788, "Andererseits ist das Gesetz der Transformation des Volumelementes dτ = ∫dx₁ dx₂ dx₃ dx₄ nach dem bekannten
Jakobischen Satze dτ′ = |∂x′_σ/∂x_μ| dτ": the volume of the image of a region under the linear map J is |det J| times
its volume; for a substitution φ differentiable at every point of a measurable region s and injective on s, the
volume of φ(s) is the integral over s of |det ∂x′_σ/∂x_μ|. -/
def Eq788Jacobi : Prop :=
  (∀ (J : Matrix (Fin 4) (Fin 4) ℝ) (s : Set Pt),
    volume (Matrix.toLin' J '' s) = ENNReal.ofReal |J.det| * volume s) ∧
  ∀ (φ : Pt → Pt) (s : Set Pt), MeasurableSet s → (∀ x ∈ s, DifferentiableAt ℝ φ x) → Set.InjOn φ s →
    volume (φ '' s) = ∫⁻ x in s, ENNReal.ofReal |(jac φ x).det|

/-- (18), p. 788, "Durch Multiplikation der beiden letzten Gleichungen erhält man √g′ dτ′ = √g dτ", and "Statt √g wird
im folgenden die Größe √−g eingeführt": at a point, for det J ≠ 0 and every g, √g′ |det J| = √g and √−g′ |det J| = √−g;
over a region, for a substitution φ differentiable at every point of a measurable region s, injective on s, with det jac
φ ≠ 0 on s, and the metric g′ of the new coordinates given at φ(x) by (11) from g at x, ∫_{φ(s)} √−g′ dτ′ = ∫_s √−g dτ,
as Bochner integrals (the equality of the invariant volumes where the densities are integrable, `eq18_integrableOn_iff`;
the extended-valued form is `eq18_lintegral`). -/
def Eq18 : Prop :=
  (∀ J g : Matrix (Fin 4) (Fin 4) ℝ, J.det ≠ 0 →
    Real.sqrt (Matrix.of (cov2 J g)).det * |J.det| = Real.sqrt g.det ∧
    Real.sqrt (-(Matrix.of (cov2 J g)).det) * |J.det| = Real.sqrt (-g.det)) ∧
  ∀ (φ : Pt → Pt) (s : Set Pt) (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ), MeasurableSet s →
    (∀ x ∈ s, DifferentiableAt ℝ φ x) → Set.InjOn φ s → (∀ x ∈ s, (jac φ x).det ≠ 0) →
    (∀ x ∈ s, ∀ σ τ, g' (φ x) σ τ = cov2 (jac φ x) (g x) σ τ) →
    ∫ x' in φ '' s, Real.sqrt (-(g' x').det) = ∫ x in s, Real.sqrt (-(g x).det)

/-- (18a), pp. 788–789, "Unsere Voraussetzung, daß im unendlich Kleinen stets die spezielle Relativitätstheorie gelte,
bringt es mit sich, daß sich ds² immer gemäß (1) durch die reellen Größen dX₁ … dX₄ ausdrücken läßt. Nennen wir dτ₀ das
'natürliche' Volumelement dX₁ dX₂ dX₃ dX₄, so ist also dτ₀ = √−g dτ"; with "√−g …, welche wegen des hyperbolischen
Charakters des zeiträumlichen Kontinuums stets einen reellen Wert hat" (p. 788) and "Soll an einer Stelle des
vierdimensionalen Kontinuums √−g verschwinden, so bedeutet dies, daß hier einem endlichen Koordinatenvolumen ein
unendlich kleines 'natürliches' Volumen entspreche" (p. 789): for dX = a dx and the coefficients g3 a of (3), −g ≥ 0,
√−g = |det a|, the natural volume of the image of every region is √−g times its coordinate volume, and where g = 0
every region has natural volume 0. -/
def Eq18a : Prop := ∀ a : Matrix (Fin 4) (Fin 4) ℝ,
  0 ≤ -(g3 a).det ∧ Real.sqrt (-(g3 a).det) = |a.det| ∧
  (∀ s : Set Pt, volume (Matrix.toLin' a '' s) = ENNReal.ofReal (Real.sqrt (-(g3 a).det)) * volume s) ∧
  ((g3 a).det = 0 → ∀ s : Set Pt, volume (Matrix.toLin' a '' s) = 0)

/-- p. 789, "Dies möge nirgends der Fall sein. Dann kann g sein Vorzeichen nicht ändern": on a connected region where
the g_{μν} are continuous and g never vanishes, g is everywhere positive or everywhere negative. -/
def Eq789SignConstant : Prop := ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsPreconnected U →
  (∀ μ ν, ContinuousOn (fun y => g y μ ν) U) → (∀ y ∈ U, (g y).det ≠ 0) →
    (∀ y ∈ U, 0 < (g y).det) ∨ (∀ y ∈ U, (g y).det < 0)

/-- (19), p. 789, "Ist aber −g stets positiv und endlich, so liegt es nahe, die Koordinatenwahl a posteriori so zu
treffen, daß diese Größe gleich 1 wird. … An Stelle von (18) tritt dann einfach dτ′ = dτ, woraus mit Rücksicht auf
Jakobis Satz folgt |∂x′_σ/∂x_μ| = 1. Bei dieser Koordinatenwahl sind also nur Substitutionen der Koordinaten von der
Determinante 1 zulässig": for det J ≠ 0 and −g = 1, −g′ = 1 exactly when det J = 1 or det J = −1; and J keeps the
volume of every region exactly when |det J| = 1. -/
def Eq19 : Prop :=
  (∀ J g : Matrix (Fin 4) (Fin 4) ℝ, J.det ≠ 0 → g.det = -1 →
    ((Matrix.of (cov2 J g)).det = -1 ↔ J.det = 1 ∨ J.det = -1)) ∧
  ∀ J : Matrix (Fin 4) (Fin 4) ℝ, (∀ s : Set Pt, volume (Matrix.toLin' J '' s) = volume s) ↔ |J.det| = 1

/-- p. 789, "nur Substitutionen der Koordinaten von der Determinante 1": a substitution with det J = −1 keeps −g = 1 and
the volume of every region. -/
def Eq19Reflection : Prop := ∃ J g : Matrix (Fin 4) (Fin 4) ℝ, J.det = -1 ∧ g.det = -1 ∧
  (Matrix.of (cov2 J g)).det = -1 ∧ ∀ s : Set Pt, volume (Matrix.toLin' J '' s) = volume s

/-- pp. 789–790, "Bildung neuer Tensoren vermittelst des Fundamentaltensors. Durch innere, äußere und gemischte
Multiplikation eines Tensors mit dem Fundamentaltensor entstehen Tensoren anderen Charakters und Ranges. Beispiele:
A^μ = g^{μσ} A_σ": for det J ≠ 0 and every g, A^μ formed from the transformed g and A_σ is the law (5a) of A^μ. -/
def Eq790Examples : Prop := ∀ J : Matrix (Fin 4) (Fin 4) ℝ, J.det ≠ 0 →
  ∀ (g : Matrix (Fin 4) (Fin 4) ℝ) (A : Fin 4 → ℝ), up1 (cov2 J g) (cov1 J A) = contra1 J (up1 g A)

/-- p. 790, "Besonders sei auf folgende Bildungen hingewiesen: A^{μν} = g^{μα} g^{νβ} A_{αβ}, A_{μν} = g_{μα} g_{νβ} A^{αβ}
('Ergänzung' des kovarianten bzw. kontravarianten Tensors)": for det J ≠ 0 and every g, the Ergänzung of a covariant
array transforms by (9), that of a contravariant array by (11). -/
def Eq790Complement : Prop := ∀ J : Matrix (Fin 4) (Fin 4) ℝ, J.det ≠ 0 → ∀ g : Matrix (Fin 4) (Fin 4) ℝ,
  (∀ (A : Matrix (Fin 4) (Fin 4) ℝ) (σ τ : Fin 4), up2 (cov2 J g) (cov2 J A) σ τ = contra2 J (up2 g A) σ τ) ∧
  ∀ (A : Matrix (Fin 4) (Fin 4) ℝ) (σ τ : Fin 4), down2 (cov2 J g) (contra2 J A) σ τ = cov2 J (down2 g A) σ τ

/-- p. 790, "und B_{μν} = g_{μν} g^{αβ} A_{αβ}. Wir nennen B_{μν} den zu A_{μν} gehörigen reduzierten Tensor. Analog
B^{μν} = g^{μν} g_{αβ} A^{αβ}": for det J ≠ 0 and every g, the reduced tensor of a covariant array transforms by (11),
that of a contravariant array by (9). -/
def Eq790Reduced : Prop := ∀ J : Matrix (Fin 4) (Fin 4) ℝ, J.det ≠ 0 → ∀ g : Matrix (Fin 4) (Fin 4) ℝ,
  (∀ (A : Matrix (Fin 4) (Fin 4) ℝ) (σ τ : Fin 4), red (cov2 J g) (cov2 J A) σ τ = cov2 J (red g A) σ τ) ∧
  ∀ (A : Matrix (Fin 4) (Fin 4) ℝ) (σ τ : Fin 4), redUp (cov2 J g) (contra2 J A) σ τ = contra2 J (redUp g A) σ τ

/-- p. 790, "Es sei bemerkt, daß g^{μν} nichts anderes ist als die Ergänzung von g_{μν}. Denn man hat
g^{μα} g^{νβ} g_{αβ} = g^{μα} δ_α^ν = g^{μν}": for every g with g ≠ 0, both equalities of the display, and the Ergänzung
of g is g^{μν}. -/
def Eq790GupComplement : Prop := ∀ g : Matrix (Fin 4) (Fin 4) ℝ, g.det ≠ 0 →
  (∀ μ ν, ∑ α, ∑ β, gup g μ α * gup g ν β * g α β = ∑ α, gup g μ α * delta α ν) ∧
  (∀ μ ν, ∑ α, gup g μ α * delta α ν = gup g μ ν) ∧
  ∀ μ ν, up2 g g μ ν = gup g μ ν

end Einstein1916.Grundlage
