import EinsteinFormal.Grundlage1916.Defs25

/-!
# Statements: *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 9, pp. 790–792, leg 25

A. Einstein, Annalen der Physik 49 (1916), 769–822. § 9 "Gleichung der geodätischen Linie (bzw. der Punktbewegung)":
(20) of p. 790; (20a), the δw display, δ(dx_ν/dλ) = dδx_ν/dλ, (20b), (20c), the unnumbered display after (20c), (20d)
and (21) of p. 791; (22) and (23) of p. 792, as printed (pp. 790–792), with the sentences of pp. 790–792 quoted in the
docstrings. The rest of p. 792 begins § 10 and is leg 26.

Readings, stated once:
* A curve is a map λ ↦ x(λ) on ℝ. "Es sei λ eine Funktion der Koordinaten x_ν; diese definiert eine Schar von Flächen,
  welche die gesuchte geodätische Linie sowie alle ihr unendlich benachbarten … Linien schneiden" (p. 790) is read as a
  common parameter λ for the line and its neighbours; the surfaces themselves are not formalized.
* δ is ∂/∂ε at ε = 0 in a family of curves X ε, (ε, λ) ↦ X ε λ, with X 0 the line: "der Übergang … zu demjenigen
  Punkte einer benachbarten Kurve, welcher zu dem nämlichen λ gehört" (pp. 790–791). (20) is `Stationary`: for every
  family jointly C² on ℝ × ℝ with fixed endpoints, ∫ds has derivative 0 at ε = 0.
* Regularity, carried inline: U is an open set of points; each g_{μν} is C¹ on U; where the computation of p. 791 uses
  g_{μν} = g_{νμ}, g is symmetric on U; the curve x is C² on ℝ; x(λ) ∈ U and w² > 0 for λ in [λ₁, λ₂]. w² > 0 is the
  sign of a timelike line in the signature (4) of p. 778 (+ in x₄). The case w² = 0 is the one the print excludes ("Ist
  … nicht ds = 0", p. 791; `EqNullNotStationary`). The statements that need less say so: `EqDeltaW` needs
  differentiability and symmetry of g only at the point; `Eq20a`, `Eq20b`, `EqArcKappa` need no symmetry; `Eq20d` and
  `EqChr23` are pointwise algebra, `EqChr23` with the symmetry of g, which it and `EqDeltaW` need (`chr23_needs_symm`,
  `deltaW_needs_symm`); with {μν, τ} built from `gup` the four (20d) and the four (22) are equivalent wherever det g ≠
  0, with no symmetry (`multiply_gup_det`), while `Eq22` carries the symmetry; `EqW1` needs only continuous g_{μν} and a
  C¹ curve; `EqLenInv` and `EqCoordInv` need no regularity of g; `EqGeodesic` and `EqGeodesicArc` derive w² > 0 from w =
  1.
* (20b) and the unnumbered display after (20c) are printed with g_{μν} in their first terms, ν free against the σ of
  κ_σ and of the last term. The partial integration of the δw term gives g_{μσ}; `kappa` and `EqArcKappa` use g_{μσ},
  and ∂g_{μσ}/∂x_ν dx_ν/dλ dx_μ/dλ in the second term of the display after (20c). The bracket of κ_σ is printed with
  dx_μ/∂λ and is read as dx_μ/dλ.
* (20b) is printed as ∫dλ κ_σ δx_σ = 0. The identity behind it (`Eq20b`) is ∫ δw dλ = −∫ κ_σ δx_σ dλ for δx vanishing
  at λ₁ and λ₂; the sign and the δw form of the left side are ours.
* "die freie Wählbarkeit der δx_σ" (p. 791): the δx_σ range over smooth maps with support inside (λ₁, λ₂) (`Eq20c`).
* "so können wir als Parameter λ die … „Bogenlänge“ s wählen. Dann wird w = 1" (p. 791): the arc length exists for
  every C² line with w² > 0 on [λ₁, λ₂] (`EqArcExists`); λ = s gives w = 1 (`EqW1`); a change of parameter multiplies
  κ_σ by the derivative of the old parameter by the new (`EqReparam`), so (20) holds in one parameter iff in the
  other (`EqReparamStationary`).
* (22) is stated with the symbol (23) built from `gup` of leg 24; for symmetric g it equals `Einstein1915.Nov4.chr` of
  the 4 November 1915 paper (`EqChr23`). "Multipliziert man endlich (20d) mit g^{στ}" uses det g ≠ 0 (`Eq22`).
* "eine von der Koordinatenwahl unabhängige Bedeutung" (p. 790): a change of coordinates is a C² bijection e of the
  whole coordinate space with C² inverse, the field transforming by (11) of p. 782 (`cov2` with J = `jac e`).

Not formalized here: "Extremum" (p. 790; a stationary line need not give an extremum); lines with w² < 0; the surfaces
λ = const; coordinate changes defined only on a region; "(bzw. der Punktbewegung)", the reading of (22) as the law of
motion of a point (§ 13); "in bekannter Weise" beyond the computation printed on p. 791.
-/

namespace Einstein1916.Grundlage

open Matrix Finset MeasureTheory
open Einstein1915.Nov4 (Pt pd br)
open scoped ContDiff

/-- p. 791, "Da aber δw = 1/w {½ ∂g_{μν}/∂x_σ dx_μ/dλ dx_ν/dλ δx_σ + g_{μν} dx_μ/dλ δ(dx_ν/dλ)}": for any family X and
any λ, with δx_σ = `dx σ` the ε-derivative of X ε λ at 0 and δ(dx_ν/dλ) = `dv ν` that of dX ε/dλ, each g_{μν}
differentiable at the point X 0 λ, g symmetric there and w² > 0 there, ε ↦ w has derivative δw at 0. The ½ and the
single g_{μν} term use g_{μν} = g_{νμ} at the point. -/
def EqDeltaW : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (X : ℝ → ℝ → Pt) (l : ℝ) (dx dv : Pt),
  HasDerivAt (fun ε => X ε l) dx 0 → HasDerivAt (fun ε => deriv (X ε) l) dv 0 →
  (∀ μ ν, DifferentiableAt ℝ (fun y => g y μ ν) (X 0 l)) → (∀ μ ν, g (X 0 l) μ ν = g (X 0 l) ν μ) →
  0 < wsq g (X 0) l →
  HasDerivAt (fun ε => dsdl g (X ε) l)
    (1 / dsdl g (X 0) l * (1 / 2 * ∑ σ, ∑ μ, ∑ ν, pd (fun y => g y μ ν) σ (X 0 l) * deriv (X 0) l μ
        * deriv (X 0) l ν * dx σ + ∑ μ, ∑ ν, g (X 0 l) μ ν * deriv (X 0) l μ * dv ν)) 0

/-- p. 791, "δ(dx_ν/dλ) = dδx_ν/dλ": for a family jointly C² on ℝ × ℝ, the ε-derivative at 0 of dX_ν/dλ at λ is the
λ-derivative at λ of δx_ν, the ε-derivative of X_ν at 0 (the symmetry of the second derivative). -/
def EqDeltaComm : Prop := ∀ X : ℝ → ℝ → Pt, ContDiff ℝ 2 (fun p : ℝ × ℝ => X p.1 p.2) → ∀ (l : ℝ) (ν : Fin 4),
  HasDerivAt (fun ε => deriv (X ε) l ν) (deriv (fun l' => deriv (fun ε => X ε l' ν) 0) l) 0

/-- (20a), p. 791, first row, "Dann läßt sich (20) durch ∫_{λ₁}^{λ₂} δw dλ = 0 ersetzen": δ∫ = ∫δ. For U open, each
g_{μν} C¹ on U, a family X jointly C² on ℝ × ℝ, λ₁ ≤ λ₂, and the curve X 0 in U with w² > 0 on [λ₁, λ₂], the map
ε ↦ ∫ds along X ε has at ε = 0 the derivative ∫_{λ₁}^{λ₂} δw dλ, δw the ε-derivative of w at 0. No symmetry of g. -/
def Eq20a : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (X : ℝ → ℝ → Pt) (l1 l2 : ℝ), IsOpen U →
  (∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) → ContDiff ℝ 2 (fun p : ℝ × ℝ => X p.1 p.2) → l1 ≤ l2 →
  (∀ l ∈ Set.Icc l1 l2, X 0 l ∈ U) → (∀ l ∈ Set.Icc l1 l2, 0 < wsq g (X 0) l) →
  HasDerivAt (fun ε => len g (X ε) l1 l2) (∫ l in l1..l2, deriv (fun ε => dsdl g (X ε) l) 0) 0

/-- (20b), p. 791, "so erhält man nach Einsetzen von δw in (20a) mit Rücksicht darauf, daß δ(dx_ν/dλ) = dδx_ν/dλ, nach
partieller Integration ∫ dλ κ_σ δx_σ = 0": for U open, each g_{μν} C¹ on U, x C², λ₁ ≤ λ₂, x(λ) ∈ U and w² > 0 on
[λ₁, λ₂], and any C¹ δx = η with η(λ₁) = η(λ₂) = 0, the integral of the δw expression with δ(dx_ν/dλ) = dη_ν/dλ is
−∫ κ_σ η_σ dλ. No symmetry of g. -/
def Eq20b : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (x : ℝ → Pt) (l1 l2 : ℝ), IsOpen U →
  (∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) → ContDiff ℝ 2 x → l1 ≤ l2 →
  (∀ l ∈ Set.Icc l1 l2, x l ∈ U) → (∀ l ∈ Set.Icc l1 l2, 0 < wsq g x l) →
  ∀ η : ℝ → Pt, ContDiff ℝ 1 η → η l1 = 0 → η l2 = 0 →
    ∫ l in l1..l2, 1 / dsdl g x l * (1 / 2 * ∑ σ, ∑ μ, ∑ ν, pd (fun y => g y μ ν) σ (x l) * deriv x l μ
        * deriv x l ν * η l σ + ∑ μ, ∑ ν, g (x l) μ ν * deriv x l μ * deriv η l ν)
      = -∫ l in l1..l2, ∑ σ, kappa g x σ l * η l σ

/-- (20c), p. 791, "Hieraus folgt wegen der freien Wählbarkeit der δx_σ das Verschwinden der κ_σ": under the
regularity of `Eq20b` with λ₁ < λ₂, if ∫ κ_σ δx_σ dλ = 0 for every smooth δx with support inside (λ₁, λ₂), then
κ_σ = 0 for each σ on [λ₁, λ₂]. -/
def Eq20c : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (x : ℝ → Pt) (l1 l2 : ℝ), IsOpen U →
  (∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) → ContDiff ℝ 2 x → l1 < l2 →
  (∀ l ∈ Set.Icc l1 l2, x l ∈ U) → (∀ l ∈ Set.Icc l1 l2, 0 < wsq g x l) →
  (∀ η : ℝ → Pt, ContDiff ℝ ∞ η → tsupport η ⊆ Set.Ioo l1 l2 →
    ∫ l in l1..l2, ∑ σ, kappa g x σ l * η l σ = 0) →
  ∀ σ, ∀ l ∈ Set.Icc l1 l2, kappa g x σ l = 0

/-- (20) ⟺ (20c), pp. 790–791, "Also sind κ_σ = 0 die Gleichungen der geodätischen Linie": for U open, each g_{μν}
C¹ and g symmetric on U, x C², λ₁ < λ₂, x(λ) ∈ U and w² > 0 on [λ₁, λ₂], x is stationary between λ₁ and λ₂ iff
κ_σ = 0 for each σ on [λ₁, λ₂]. -/
def Eq20 : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (x : ℝ → Pt) (l1 l2 : ℝ), IsOpen U →
  (∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) → (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) → ContDiff ℝ 2 x →
  l1 < l2 → (∀ l ∈ Set.Icc l1 l2, x l ∈ U) → (∀ l ∈ Set.Icc l1 l2, 0 < wsq g x l) →
  (Stationary g x l1 l2 ↔ ∀ σ, ∀ l ∈ Set.Icc l1 l2, kappa g x σ l = 0)

/-- p. 791, "Ist auf der betrachteten geodätischen Linie nicht ds = 0", a control. In the constant field (4)
(`flatMetric`) the line `nullLine` has w² = 0 at every λ, and d²x_τ/dλ² + {μν, τ} dx_μ/dλ dx_ν/dλ = 0 holds with λ as
the parameter (both terms vanish); s is constant along it, so it has no arc-length parameter. It is not stationary:
along `nullFamily`, which keeps its points at λ = 0 and λ = 1, ∫ds ≥ √ε/4 for ε > 0, so ε ↦ ∫ds does not have derivative
0 at ε = 0. The exclusion of ds = 0 thus matters for (20) itself, not only for the choice λ = s, for the real root `len`
over every jointly C² family keeping the ends (this family is spacelike on (½, 1) for 0 < ε ≤ 2); over families of
causal, future-directed curves every member has ∫ds = 0 (`len_causal_null`, `nullLine_causal_family`). -/
def EqNullNotStationary : Prop :=
  (∀ l, wsq flatMetric nullLine l = 0) ∧
  (∀ l τ, deriv (deriv nullLine) l τ
    + ∑ μ, ∑ ν, chr23 flatMetric μ ν τ (nullLine l) * deriv nullLine l μ * deriv nullLine l ν = 0) ∧
  (∀ ε, 0 < ε → Real.sqrt ε / 4 ≤ len flatMetric (nullFamily ε) 0 1) ∧
  ¬ Stationary flatMetric nullLine 0 1

/-- p. 791, "so können wir als Parameter λ die auf der geodätischen Linie gemessene „Bogenlänge“ s wählen. Dann wird
w = 1": if λ is the arc length from P₁ (∫ds from λ₁ to λ is λ − λ₁ for every λ in [λ₁, λ₂]), then w = 1 on
[λ₁, λ₂]. U open, each g_{μν} continuous on U, x C¹, x(λ) ∈ U on [λ₁, λ₂], λ₁ < λ₂. -/
def EqW1 : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (x : ℝ → Pt) (l1 l2 : ℝ), IsOpen U →
  (∀ μ ν, ContinuousOn (fun y => g y μ ν) U) → ContDiff ℝ 1 x → l1 < l2 → (∀ l ∈ Set.Icc l1 l2, x l ∈ U) →
  (∀ l ∈ Set.Icc l1 l2, len g x l1 l = l - l1) → ∀ l ∈ Set.Icc l1 l2, dsdl g x l = 1

/-- p. 791, the parameter is free. For a new parameter t with λ = φ(t): ds = w dλ does not depend on it, w of x ∘ φ
being |dφ/dt| times w of x, for every g and for x, φ differentiable at the points used; and for φ C¹ with
dφ/dt > 0 at t, U open, each g_{μν} C¹ on U, x C², x(φ(t)) ∈ U and w² > 0 there, κ_σ of x ∘ φ at t is dφ/dt times
κ_σ of x at φ(t). -/
def EqReparam : Prop :=
  (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : ℝ → Pt) (φ : ℝ → ℝ) (t : ℝ), DifferentiableAt ℝ x (φ t) →
    DifferentiableAt ℝ φ t → dsdl g (x ∘ φ) t = |deriv φ t| * dsdl g x (φ t)) ∧
  ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (x : ℝ → Pt) (φ : ℝ → ℝ) (t : ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) → ContDiff ℝ 2 x → ContDiff ℝ 1 φ → 0 < deriv φ t →
    x (φ t) ∈ U → 0 < wsq g x (φ t) → ∀ σ, kappa g (x ∘ φ) σ t = deriv φ t * kappa g x σ (φ t)

/-- p. 791, the choice of parameter: with the regularity of `Eq20` on [λ₁, λ₂] and a C² change of parameter φ with
dφ/dt > 0 on [t₁, t₂] (t₁ < t₂), φ(t₁) = λ₁ and φ(t₂) = λ₂, x is stationary between λ₁ and λ₂ iff x ∘ φ is stationary
between t₁ and t₂. -/
def EqReparamStationary : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (x : ℝ → Pt) (l1 l2 t1 t2 : ℝ)
  (φ : ℝ → ℝ), IsOpen U → (∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) → (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
  ContDiff ℝ 2 x → l1 < l2 → (∀ l ∈ Set.Icc l1 l2, x l ∈ U) → (∀ l ∈ Set.Icc l1 l2, 0 < wsq g x l) →
  ContDiff ℝ 2 φ → t1 < t2 → (∀ t ∈ Set.Icc t1 t2, 0 < deriv φ t) → φ t1 = l1 → φ t2 = l2 →
  (Stationary g x l1 l2 ↔ Stationary g (x ∘ φ) t1 t2)

/-- p. 791, "so können wir als Parameter λ die auf der geodätischen Linie gemessene „Bogenlänge“ s wählen": for U open,
each g_{μν} C¹ on U, x C², λ₁ < λ₂, x(λ) ∈ U and w² > 0 on [λ₁, λ₂], there are L > 0 and a change of parameter φ with
φ(0) = λ₁ and φ(L) = λ₂ such that on [0, L] the curve x ∘ φ has w = 1 and ∫ds from 0 to s is s (s is the arc length
from P₁). φ is constructed on all of ℝ, C², strictly increasing, with dφ/ds > 0 everywhere: more than the print
needs. -/
def EqArcExists : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (x : ℝ → Pt) (l1 l2 : ℝ), IsOpen U →
  (∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) → ContDiff ℝ 2 x → l1 < l2 → (∀ l ∈ Set.Icc l1 l2, x l ∈ U) →
  (∀ l ∈ Set.Icc l1 l2, 0 < wsq g x l) →
  ∃ φ : ℝ → ℝ, ∃ L, 0 < L ∧ ContDiff ℝ 2 φ ∧ StrictMono φ ∧ (∀ t, 0 < deriv φ t) ∧ φ 0 = l1 ∧ φ L = l2 ∧
    ∀ t ∈ Set.Icc 0 L, dsdl g (x ∘ φ) t = 1 ∧ len g (x ∘ φ) 0 t = t

/-- The display after (20c), p. 791, "Dann wird w = 1, und man erhält an Stelle von (20c)", with g_{μσ} in the first two
terms (the print has g_{μν}; see the header): if w = 1 on [λ₁, λ₂], then there
κ_σ = g_{μσ} d²x_μ/ds² + ∂g_{μσ}/∂x_ν dx_ν/ds dx_μ/ds − ½ ∂g_{μν}/∂x_σ dx_μ/ds dx_ν/ds. U open, each g_{μν} C¹ on U,
x C², λ₁ < λ₂, x(λ) ∈ U on [λ₁, λ₂]; no symmetry of g. -/
def EqArcKappa : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (x : ℝ → Pt) (l1 l2 : ℝ), IsOpen U →
  (∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) → ContDiff ℝ 2 x → l1 < l2 → (∀ l ∈ Set.Icc l1 l2, x l ∈ U) →
  (∀ l ∈ Set.Icc l1 l2, dsdl g x l = 1) →
  ∀ σ, ∀ l ∈ Set.Icc l1 l2, kappa g x σ l = ∑ μ, g (x l) μ σ * deriv (deriv x) l μ
    + ∑ μ, ∑ ν, pd (fun y => g y μ σ) ν (x l) * deriv x l ν * deriv x l μ
    - 1 / 2 * ∑ μ, ∑ ν, pd (fun y => g y μ ν) σ (x l) * deriv x l μ * deriv x l ν

/-- (20d), p. 791, "oder durch bloße Änderung der Bezeichnungsweise g_{ασ} d²x_α/ds² + [μν, σ] dx_μ/ds dx_ν/ds = 0", with
(21): pointwise, for every g, point y, σ and vectors u (for dx/ds) and a (for d²x/ds²), the left side of the display
after (20c) in its g_{μσ} form equals g_{ασ} a_α + [μν, σ] u_μ u_ν. No symmetry of g. -/
def Eq20d : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (σ : Fin 4) (u a : Pt),
  ∑ μ, g y μ σ * a μ + ∑ μ, ∑ ν, pd (fun z => g z μ σ) ν y * u ν * u μ
      - 1 / 2 * ∑ μ, ∑ ν, pd (fun z => g z μ ν) σ y * u μ * u ν
    = ∑ α, g y α σ * a α + ∑ μ, ∑ ν, br g μ ν σ y * u μ * u ν

/-- (22), p. 792, with the sentence before it on p. 791, "Multipliziert man endlich (20d) mit g^{στ} (äußere
Multiplikation bezüglich τ, innere bezüglich σ), so erhält man schließlich als endgültige Form der Gleichung der
geodätischen Linie": at a point y with g symmetric and det g ≠ 0, for all u and a, the four equations (20d) hold iff the
four a_τ + {μν, τ} u_μ u_ν = 0 hold. -/
def Eq22 : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt), (∀ μ ν, g y μ ν = g y ν μ) → (g y).det ≠ 0 →
  ∀ u a : Pt, (∀ σ, ∑ α, g y α σ * a α + ∑ μ, ∑ ν, br g μ ν σ y * u μ * u ν = 0)
    ↔ ∀ τ, a τ + ∑ μ, ∑ ν, chr23 g μ ν τ y * u μ * u ν = 0

/-- (23), p. 792, against the 4 November 1915 paper: for g symmetric at y, {μν, τ} = g^{τα} [μν, α] of (23) equals
`Einstein1915.Nov4.chr g μ ν τ y` = Σ_α (g⁻¹)_{τα} [μν, α]. -/
def EqChr23 : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt), (∀ μ ν, g y μ ν = g y ν μ) →
  ∀ μ ν τ, chr23 g μ ν τ y = Einstein1915.Nov4.chr g μ ν τ y

/-- (22), p. 792: for U open, each g_{μν} C¹, g symmetric and det g ≠ 0 on U, x C², λ₁ < λ₂, x(λ) ∈ U and w = 1 on [λ₁,
λ₂] (λ = s), x is stationary between λ₁ and λ₂ iff d²x_τ/ds² + {μν, τ} dx_μ/ds dx_ν/ds = 0 for each τ on [λ₁, λ₂]. w² >
0 follows from w = 1. -/
def EqGeodesic : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (x : ℝ → Pt) (l1 l2 : ℝ), IsOpen U →
  (∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) → (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
  (∀ y ∈ U, (g y).det ≠ 0) → ContDiff ℝ 2 x → l1 < l2 → (∀ l ∈ Set.Icc l1 l2, x l ∈ U) →
  (∀ l ∈ Set.Icc l1 l2, dsdl g x l = 1) →
  (Stationary g x l1 l2 ↔ ∀ l ∈ Set.Icc l1 l2, ∀ τ,
    deriv (deriv x) l τ + ∑ μ, ∑ ν, chr23 g μ ν τ (x l) * deriv x l μ * deriv x l ν = 0)

/-- § 9 as a whole, pp. 790–792: for U open, each g_{μν} C¹, g symmetric and det g ≠ 0 on U, x C², λ₁ < λ₂, x(λ) ∈ U
on [λ₁, λ₂], and any arc-length parameter φ (φ C², dφ/ds > 0 on [0, L], L > 0, φ(0) = λ₁, φ(L) = λ₂, w = 1 for x ∘ φ on
[0, L]; `EqArcExists` gives one when w² > 0 on [λ₁, λ₂]), x is stationary between λ₁ and λ₂ iff x ∘ φ satisfies (22)
on [0, L]. w² > 0 on [λ₁, λ₂] follows from w = 1 for x ∘ φ. -/
def EqGeodesicArc : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (x : ℝ → Pt) (l1 l2 L : ℝ)
  (φ : ℝ → ℝ), IsOpen U → (∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) → (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
  (∀ y ∈ U, (g y).det ≠ 0) → ContDiff ℝ 2 x → l1 < l2 → (∀ l ∈ Set.Icc l1 l2, x l ∈ U) →
  ContDiff ℝ 2 φ → 0 < L → (∀ t ∈ Set.Icc 0 L, 0 < deriv φ t) → φ 0 = l1 → φ L = l2 →
  (∀ t ∈ Set.Icc 0 L, dsdl g (x ∘ φ) t = 1) →
  (Stationary g x l1 l2 ↔ ∀ t ∈ Set.Icc 0 L, ∀ τ, deriv (deriv (x ∘ φ)) t τ
    + ∑ μ, ∑ ν, chr23 g μ ν τ ((x ∘ φ) t) * deriv (x ∘ φ) t μ * deriv (x ∘ φ) t ν = 0)

/-- p. 790, "Da das „Linienelement“ ds eine unabhängig vom Koordinatensystem definierte Größe ist": ∫ds does not depend on
the coordinates. For a map e of the coordinates and fields g, g′ with g′ at e(c(λ)) the law (11) of g at c(λ)
(J = `jac e`), at each λ between λ₁ and λ₂ where c and e are differentiable and det J ≠ 0, ∫ds along e ∘ c in g′ equals
∫ds along c in g. No regularity of g. -/
def EqLenInv : Prop := ∀ (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (e : Pt → Pt) (c : ℝ → Pt) (l1 l2 : ℝ),
  (∀ l ∈ Set.uIcc l1 l2, DifferentiableAt ℝ c l ∧ DifferentiableAt ℝ e (c l) ∧ (jac e (c l)).det ≠ 0
    ∧ g' (e (c l)) = Matrix.of (cov2 (jac e (c l)) (g (c l)))) →
  len g' (e ∘ c) l1 l2 = len g c l1 l2

/-- p. 790, "hat auch die … Linie, für welche ∫ds ein Extremum ist (geodätische Linie), eine von der Koordinatenwahl
unabhängige Bedeutung": for a C² bijection e of the coordinates with C² inverse and g′(e(y)) the law (11) of g(y) at
every y, x is stationary between λ₁ and λ₂ in g iff e ∘ x is stationary in g′. No regularity of g: ∫ds agrees curve by
curve. -/
def EqCoordInv : Prop := ∀ (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (e : Pt ≃ Pt), ContDiff ℝ 2 e →
  ContDiff ℝ 2 e.symm → (∀ y, g' (e y) = Matrix.of (cov2 (jac e y) (g y))) →
  ∀ (x : ℝ → Pt) (l1 l2 : ℝ), Stationary g x l1 l2 ↔ Stationary g' (e ∘ x) l1 l2

end Einstein1916.Grundlage
