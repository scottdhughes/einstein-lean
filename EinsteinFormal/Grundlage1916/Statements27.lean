import EinsteinFormal.Grundlage1916.Defs27

/-!
# Statements: *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 11, pp. 795–799, leg 27

A. Einstein, Annalen der Physik 49 (1916), 769–822. § 11 "Einige Spezialfälle von besonderer Bedeutung": the
"Hilfssätze" (28)–(34), (29a) and the two unnumbered rows of p. 796 (after (28) and after (29)); the divergence of a
contravariant four-vector (the two rows before (35), A^ν = g^{μν} A_μ, (35)), the "Rotation" (36) and the antisymmetric
extension (37) on p. 797; on p. 798 the first term of (27) rewritten (its first row), the Erweiterung (38) of a
contravariant and (39) of a mixed tensor of rank 2, and the divergence of a six-vector (the contracted row, (40)); the
divergence of the mixed tensor ((41), the three rows after it, (41a), (41b)) on p. 799, as printed, with the sentences
of pp. 795–799 quoted in the docstrings.

Readings, stated once:
* g is the determinant |g_{μν}| of the array g_{μν} at the point and g^{μν} is leg 24's `gup` (the signed minor
  divided by g). It equals the transpose of the inverse array wherever g ≠ 0 and is symmetric where g_{μν} is.
* "d" (dg, dg_{μν}, dg^{μν}) is the differential at a point y along an arbitrary direction v, `fderiv ℝ f y v`; the
  rows with ∂/∂x_σ are the directions of the coordinate axes (`pd`).
* "lg" is the natural logarithm. √−g is `sqrtg`, the real square root of −g (0 where g ≥ 0). The Props that
  differentiate √−g or lg(−g), or divide by √−g, assume g < 0 at y; in `Eq41Bracket`, `Eq41Sym` and `Eq41Lower` √−g
  is a common factor and no sign of g is assumed.
* Regularity and symmetry are carried inline, each Prop's docstring stating its hypotheses. These assume g_{μν}
  symmetric on an open set containing y: `Eq31`, `Eq32`, `Eq33`, `Eq34`, `Eq29a`, `EqDivLastTerm`, `Eq35`,
  `EqDivScalar`, `Eq36`, `Eq37`, `Eq38`, `Eq38Tensor`, `Eq39`, `Eq39Tensor`, the second part of `EqContract38`,
  `Eq40`, `Eq41`, `EqContract39`, `Eq41Sym`, `Eq41Lower`, `Eq41ab`; `Eq41Bracket` assumes g_{μν} symmetric at y.
* A change of coordinates is as in legs 25 and 26: a C² bijection e with C² inverse, J = `jac e y`, g′ the law (11)
  of g at every point. A contravariant four-vector field transforms by (5a) (`contra1`), a covariant one by (7)
  (`cov1`), a covariant field of rank 2 by (11), a contravariant one by (9) (`contra2`), a mixed one by (13)
  (`mixed2`). "ein Tensor" for a formation is the law at the point (legs 22 and 26: `covN`, `mixedN`).
* p. 797, the first row: the print has ∂g^{μα}/∂x_ν where the bracket [μν, α] of (21) has ∂g_{μα}/∂x_ν (control
  `EqDivFormPrinted`); the second row ends g^{μν} A_τ where the row before gives g^{τα} A_τ (`EqDivLastTerm`
  states the row with g^{τα}). (34) is printed with ∂g_{μν}/∂x_σ on the left where the second row of (31), whose right
  side it rewrites, has ∂g^{μν}/∂x_σ (control `Eq34Printed`). (41) is printed with ∂z_σ for ∂x_σ.
* (38) is stated for A^{αβ} = g^{μα} g^{νβ} A_{μν} with the raising of leg 24 (`up2`), (39) for
  A_μ^α = g^{να} A_{μν}; their tensor laws are stated for a given contravariant, resp. mixed, field.

Not formalized here: "der sich entsprechend auch für kontravariante Tensoren höheren und niedrigeren Ranges bilden
läßt" (p. 798; no formula is printed); the count "ein siebengliedriger Ausdruck, von dem sich vier Glieder wegheben"
(p. 798), whose result is (38); the row "∂g^{νβ}/∂x_σ und ∂g^{μα}/∂x_σ" (p. 798), which names the two derivatives
to be replaced by (34) and asserts nothing.
-/

namespace Einstein1916.Grundlage

open Matrix Finset
open Einstein1915.Nov4 (Pt pd pd2 br)

/-- (28), p. 796, "Nach der Regel von der Differentiation der Determinanten ist dg = g^{μν} g dg_{μν}
= −g_{μν} g dg^{μν}": for each g_{μν} differentiable at y, g ≠ 0 at y and every direction v. -/
def Eq28 : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y v : Pt), (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) →
  (g y).det ≠ 0 →
  fderiv ℝ (fun z => (g z).det) y v = ∑ μ, ∑ ν, gup (g y) μ ν * (g y).det * fderiv ℝ (fun z => g z μ ν) y v ∧
  fderiv ℝ (fun z => (g z).det) y v = -∑ μ, ∑ ν, g y μ ν * (g y).det * fderiv ℝ (fun z => gup (g z) μ ν) y v

/-- p. 796, "Die letzte Form rechtfertigt sich durch die vorletzte, wenn man bedenkt, daß g_{μν} g^{μ′ν} = δ_μ^{μ′},
daß also g_{μν} g^{μν} = 4, folglich g_{μν} dg^{μν} + g^{μν} dg_{μν} = 0": the first two for every array with g ≠ 0;
the third for each g_{μν} differentiable at y, g ≠ 0 at y and every direction v. -/
def EqDeltaTrace : Prop :=
  (∀ G : Matrix (Fin 4) (Fin 4) ℝ, G.det ≠ 0 →
    (∀ μ μ', ∑ ν, G μ ν * gup G μ' ν = delta μ μ') ∧ ∑ μ, ∑ ν, G μ ν * gup G μ ν = 4) ∧
  ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y v : Pt), (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) →
    (g y).det ≠ 0 → ∑ μ, ∑ ν, g y μ ν * fderiv ℝ (fun z => gup (g z) μ ν) y v
      + ∑ μ, ∑ ν, gup (g y) μ ν * fderiv ℝ (fun z => g z μ ν) y v = 0

/-- (29), p. 796, "Aus (28) folgt (1/√−g) ∂√−g/∂x_σ = ½ ∂lg(−g)/∂x_σ = ½ g^{μν} ∂g_{μν}/∂x_σ
= −½ g_{μν} ∂g^{μν}/∂x_σ": for each g_{μν} differentiable at y and g < 0 at y. -/
def Eq29 : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt), (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) →
  (g y).det < 0 → ∀ σ,
    (sqrtg g y)⁻¹ * pd (sqrtg g) σ y = 1 / 2 * pd (fun z => Real.log (-(g z).det)) σ y ∧
    1 / 2 * pd (fun z => Real.log (-(g z).det)) σ y = 1 / 2 * ∑ μ, ∑ ν, gup (g y) μ ν * pd (fun z => g z μ ν) σ y ∧
    1 / 2 * ∑ μ, ∑ ν, gup (g y) μ ν * pd (fun z => g z μ ν) σ y
      = -(1 / 2) * ∑ μ, ∑ ν, g y μ ν * pd (fun z => gup (g z) μ ν) σ y

/-- (30), p. 796, "Aus g_{μσ} g^{νσ} = δ_μ^ν folgt ferner durch Differentiation g_{μσ} dg^{νσ} = −g^{νσ} dg_{μσ} bzw.
g_{μσ} ∂g^{νσ}/∂x_λ = −g^{νσ} ∂g_{μσ}/∂x_λ": the first for every array with g ≠ 0; the rows of (30) for each g_{μν}
differentiable at y, g ≠ 0 at y, every direction v and every λ. -/
def Eq30 : Prop :=
  (∀ G : Matrix (Fin 4) (Fin 4) ℝ, G.det ≠ 0 → ∀ μ ν, ∑ σ, G μ σ * gup G ν σ = delta μ ν) ∧
  ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt), (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) →
    (g y).det ≠ 0 → ∀ μ ν,
      (∀ v, ∑ σ, g y μ σ * fderiv ℝ (fun z => gup (g z) ν σ) y v
        = -∑ σ, gup (g y) ν σ * fderiv ℝ (fun z => g z μ σ) y v) ∧
      ∀ l, ∑ σ, g y μ σ * pd (fun z => gup (g z) ν σ) l y = -∑ σ, gup (g y) ν σ * pd (fun z => g z μ σ) l y

/-- (31), p. 796, "Durch gemischte Multiplikation mit g^{στ} bzw. g_{νλ} erhält man hieraus (bei geänderter
Bezeichnungsweise der Indizes) dg^{μν} = −g^{μα} g^{νβ} dg_{αβ}, ∂g^{μν}/∂x_σ = −g^{μα} g^{νβ} ∂g_{αβ}/∂x_σ": for
g_{μν} symmetric on an open set U containing y, each g_{μν} differentiable at y and g ≠ 0 at y. -/
def Eq31 : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt), IsOpen U → y ∈ U →
  (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) → (g y).det ≠ 0 →
  ∀ μ ν, (∀ v, fderiv ℝ (fun z => gup (g z) μ ν) y v
      = -∑ α, ∑ β, gup (g y) μ α * gup (g y) ν β * fderiv ℝ (fun z => g z α β) y v) ∧
    ∀ σ, pd (fun z => gup (g z) μ ν) σ y = -∑ α, ∑ β, gup (g y) μ α * gup (g y) ν β * pd (fun z => g z α β) σ y

/-- (32), p. 796, "bzw. dg_{μν} = −g_{μα} g_{νβ} dg^{αβ}, ∂g_{μν}/∂x_σ = −g_{μα} g_{νβ} ∂g^{αβ}/∂x_σ": for g_{μν}
symmetric on an open set U containing y, each g_{μν} differentiable at y and g ≠ 0 at y. -/
def Eq32 : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt), IsOpen U → y ∈ U →
  (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) → (g y).det ≠ 0 →
  ∀ μ ν, (∀ v, fderiv ℝ (fun z => g z μ ν) y v
      = -∑ α, ∑ β, g y μ α * g y ν β * fderiv ℝ (fun z => gup (g z) α β) y v) ∧
    ∀ σ, pd (fun z => g z μ ν) σ y = -∑ α, ∑ β, g y μ α * g y ν β * pd (fun z => gup (g z) α β) σ y

/-- (33), p. 796, "Die Beziehung (31) erlaubt eine Umformung, von der wir ebenfalls öfter Gebrauch zu machen haben.
Gemäß (21) ist ∂g_{αβ}/∂x_σ = [ασ, β] + [βσ, α]": for g_{μν} symmetric on an open set U containing y. -/
def Eq33 : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt), IsOpen U → y ∈ U →
  (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → ∀ α β σ, pd (fun z => g z α β) σ y = br g α σ β y + br g β σ α y

/-- (34), p. 796, "Setzt man dies in die zweite der Formeln (31) ein, so erhält man mit Rücksicht auf (23)
∂g^{μν}/∂x_σ = −(g^{μτ} {τσ, ν} + g^{ντ} {τσ, μ})", the left side as in the second row of (31) (the print has
∂g_{μν}/∂x_σ): for g_{μν} symmetric on an open set U containing y, each g_{μν} differentiable at y and g ≠ 0 at y. -/
def Eq34 : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt), IsOpen U → y ∈ U →
  (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) → (g y).det ≠ 0 →
  ∀ μ ν σ, pd (fun z => gup (g z) μ ν) σ y
    = -(∑ τ, gup (g y) μ τ * chr23 g τ σ ν y + ∑ τ, gup (g y) ν τ * chr23 g τ σ μ y)

/-- (34) as printed, ∂g_{μν}/∂x_σ = −(g^{μτ} {τσ, ν} + g^{ντ} {τσ, μ}), a control: the field `dField`
(diag(−(1 + x₁), −1, −1, 1)) is symmetric and differentiable with g < 0 at the origin, and there, for μ = ν = σ = 1
(Lean's 0), the printed left side is −1 and the right side +1. -/
def Eq34Printed : Prop :=
  (∀ z μ ν, dField z μ ν = dField z ν μ) ∧ (∀ μ ν, DifferentiableAt ℝ (fun z => dField z μ ν) 0) ∧
  (dField 0).det < 0 ∧ pd (fun z => dField z 0 0) 0 0 = -1 ∧
  -(∑ τ, gup (dField 0) 0 τ * chr23 dField τ 0 0 0 + ∑ τ, gup (dField 0) 0 τ * chr23 dField τ 0 0 0) = 1

/-- (29a), p. 796, "Durch Substitution der rechten Seite von (34) in (29) ergibt sich (1/√−g) ∂√−g/∂x_σ
= {μσ, μ}": for g_{μν} symmetric on an open set U containing y, each g_{μν} differentiable at y and g < 0 at y. -/
def Eq29a : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt), IsOpen U → y ∈ U →
  (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) → (g y).det < 0 →
  ∀ σ, (sqrtg g y)⁻¹ * pd (sqrtg g) σ y = ∑ μ, chr23 g μ σ μ y

/-- p. 797, "Multipliziert man (26) mit dem kontravarianten Fundamentaltensor g^{μν} (innere Multiplikation), so nimmt
die rechte Seite nach Umformung des ersten Gliedes zunächst die Form an ∂/∂x_ν(g^{μν} A_μ) − A_μ ∂g^{μν}/∂x_ν
− ½ g^{τα} (∂g_{μα}/∂x_ν + ∂g_{να}/∂x_μ − ∂g_{μν}/∂x_α) g^{μν} A_τ", the first derivative in the parenthesis as in
the bracket [μν, α] of (21) (the print has ∂g^{μα}/∂x_ν): for each g_{μν} differentiable at y, g ≠ 0 at y and a
covariant field A differentiable at y. -/
def EqDivForm : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (A : Pt → Fin 4 → ℝ) (y : Pt),
  (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) → (g y).det ≠ 0 → (∀ μ, DifferentiableAt ℝ (fun z => A z μ) y) →
  ∑ μ, ∑ ν, gup (g y) μ ν * ext1 g A y μ ν
    = ∑ ν, pd (fun z => ∑ μ, gup (g z) μ ν * A z μ) ν y - ∑ μ, ∑ ν, A y μ * pd (fun z => gup (g z) μ ν) ν y
      - 1 / 2 * ∑ τ, ∑ α, ∑ μ, ∑ ν, gup (g y) τ α * (pd (fun z => g z μ α) ν y + pd (fun z => g z ν α) μ y
        - pd (fun z => g z μ ν) α y) * gup (g y) μ ν * A y τ

/-- The first row of p. 797 as printed, with ∂g^{μα}/∂x_ν in the parenthesis, a control: for the field `dField` and the
constant covariant vector A = (1, 0, 0, 0), at the origin g^{μν} A_{μν} of (26) is ½ and the printed row is −½. -/
def EqDivFormPrinted : Prop :=
  ∑ μ, ∑ ν, gup (dField 0) μ ν * ext1 dField (fun _ => Pi.single 0 1) 0 μ ν = 1 / 2 ∧
  ∑ ν, pd (fun z => ∑ μ, gup (dField z) μ ν * (Pi.single 0 1 : Fin 4 → ℝ) μ) ν 0
    - ∑ μ, ∑ ν, (Pi.single 0 1 : Fin 4 → ℝ) μ * pd (fun z => gup (dField z) μ ν) ν 0
    - 1 / 2 * ∑ τ, ∑ α, ∑ μ, ∑ ν, gup (dField 0) τ α * (pd (fun z => gup (dField z) μ α) ν 0
      + pd (fun z => dField z ν α) μ 0 - pd (fun z => dField z μ ν) α 0) * gup (dField 0) μ ν
      * (Pi.single 0 1 : Fin 4 → ℝ) τ = -(1 / 2)

/-- p. 797, "Das letzte Glied dieses Ausdruckes kann gemäß (31) und (29) in die Form ½ ∂g^{τν}/∂x_ν A_τ
+ ½ ∂g^{τμ}/∂x_μ A_τ + (1/√−g) ∂√−g/∂x_α g^{μν} A_τ gebracht werden", the last term with g^{τα} A_τ (the print has
g^{μν} A_τ): for g_{μν} symmetric on an open set U containing y, each g_{μν} differentiable at y, g < 0 at y and every
vector A at y. -/
def EqDivLastTerm : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt) (A : Fin 4 → ℝ), IsOpen U →
  y ∈ U → (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) →
  (g y).det < 0 →
  -(1 / 2) * ∑ τ, ∑ α, ∑ μ, ∑ ν, gup (g y) τ α * (pd (fun z => g z μ α) ν y + pd (fun z => g z ν α) μ y
      - pd (fun z => g z μ ν) α y) * gup (g y) μ ν * A τ
    = 1 / 2 * ∑ τ, ∑ ν, pd (fun z => gup (g z) τ ν) ν y * A τ + 1 / 2 * ∑ τ, ∑ μ, pd (fun z => gup (g z) τ μ) μ y * A τ
      + ∑ α, ∑ τ, (sqrtg g y)⁻¹ * pd (sqrtg g) α y * gup (g y) τ α * A τ

/-- p. 797, "Da es auf die Benennung der Summationsindizes nicht ankommt, heben sich die beiden ersten Glieder dieses
Ausdruckes gegen das zweite des obigen weg; das letzte läßt sich mit dem ersten des obigen Ausdruckes vereinigen": the
cancellation for every g, A and y; and the union, ∂/∂x_ν(g^{μν} A_μ) + (1/√−g) ∂√−g/∂x_α g^{τα} A_τ
= (1/√−g) ∂/∂x_ν(√−g g^{μν} A_μ), for each g_{μν} differentiable at y, g < 0 at y and A differentiable at y. -/
def EqDivCancel : Prop :=
  (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (A : Fin 4 → ℝ) (y : Pt),
    -∑ μ, ∑ ν, A μ * pd (fun z => gup (g z) μ ν) ν y
      + (1 / 2 * ∑ τ, ∑ ν, pd (fun z => gup (g z) τ ν) ν y * A τ
        + 1 / 2 * ∑ τ, ∑ μ, pd (fun z => gup (g z) τ μ) μ y * A τ) = 0) ∧
  ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (A : Pt → Fin 4 → ℝ) (y : Pt),
    (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) → (g y).det < 0 → (∀ μ, DifferentiableAt ℝ (fun z => A z μ) y) →
    ∑ ν, pd (fun z => ∑ μ, gup (g z) μ ν * A z μ) ν y
      + ∑ α, ∑ τ, (sqrtg g y)⁻¹ * pd (sqrtg g) α y * gup (g y) τ α * A y τ
      = div35 g (fun z ν => ∑ μ, gup (g z) μ ν * A z μ) y

/-- (35), p. 797, "Setzt man noch g^{μν} A_μ = A^ν, wobei A^ν ebenso wie A_μ ein frei wählbarer Vektor ist, so erhält
man endlich Φ = (1/√−g) ∂/∂x_ν(√−g A^ν)": for g_{μν} symmetric on an open set U containing y, each g_{μν}
differentiable at y and g < 0 at y. First, for a covariant field A differentiable at y, g^{μν} times (26) of A is (35)
of A^ν = g^{μν} A_μ. Second, for a contravariant field A differentiable at y, g^{μν} times (26) of A_μ = g_{μλ} A^λ
is (35) of A. -/
def Eq35 : Prop :=
  (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt) (A : Pt → Fin 4 → ℝ), IsOpen U → y ∈ U →
    (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) → (g y).det < 0 →
    (∀ μ, DifferentiableAt ℝ (fun z => A z μ) y) →
    ∑ μ, ∑ ν, gup (g y) μ ν * ext1 g A y μ ν = div35 g (fun z ν => ∑ μ, gup (g z) μ ν * A z μ) y) ∧
  ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt) (A : Pt → Fin 4 → ℝ), IsOpen U → y ∈ U →
    (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) → (g y).det < 0 →
    (∀ ν, DifferentiableAt ℝ (fun z => A z ν) y) →
    ∑ μ, ∑ ν, gup (g y) μ ν * ext1 g (fun z μ => ∑ l, g z μ l * A z l) y μ ν = div35 g A y

/-- p. 797, "Dieser Skalar ist die Divergenz des kontravarianten Vierervektors A^ν": for a change of coordinates e,
g′ the law (11) of g, A′ the law (5a) of a contravariant field A differentiable at y, g_{μν} symmetric on an open set U
containing y, each g_{μν} differentiable at y and g < 0 at y, (35) of g′, A′ at e(y) is (35) of g, A at y. -/
def EqDivScalar : Prop := ∀ (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (e : Pt ≃ Pt) (A A' : Pt → Fin 4 → ℝ) (U : Set Pt)
  (y : Pt), ContDiff ℝ 2 e → ContDiff ℝ 2 e.symm → (∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z))) →
  (∀ z, A' (e z) = contra1 (jac e z) (A z)) → IsOpen U → y ∈ U → (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) →
  (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) → (g y).det < 0 → (∀ ν, DifferentiableAt ℝ (fun z => A z ν) y) →
  div35 g' A' (e y) = div35 g A y

/-- (36), p. 797, "„Rotation“ des (kovarianten) Vierervektors. Das zweite Glied in (26) ist in den Indizes μ und ν
symmetrisch. Es ist deshalb A_{μν} − A_{νμ} ein besonders einfach gebauter (antisymmetrischer) Tensor. Man erhält
B_{μν} = ∂A_μ/∂x_ν − ∂A_ν/∂x_μ": for g_{μν} symmetric on an open set U containing y and every field A. -/
def Eq36 : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt) (A : Pt → Fin 4 → ℝ), IsOpen U →
  y ∈ U → (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → ∀ μ ν,
    ∑ τ, chr23 g μ ν τ y * A y τ = ∑ τ, chr23 g ν μ τ y * A y τ ∧ ext1 g A y μ ν - ext1 g A y ν μ = rot36 A y μ ν

/-- p. 797, (36) "ein … (antisymmetrischer) Tensor": for a change of coordinates e and A′ the law (7) of a covariant
field A differentiable at y, (36) of A′ at e(y) is the law (11) of (36) of A at y, and (36) is antisymmetric. -/
def EqRotTensor : Prop := ∀ (e : Pt ≃ Pt) (A A' : Pt → Fin 4 → ℝ) (y : Pt), ContDiff ℝ 2 e → ContDiff ℝ 2 e.symm →
  (∀ z, A' (e z) = cov1 (jac e z) (A z)) → (∀ μ, DifferentiableAt ℝ (fun z => A z μ) y) →
  ∀ σ τ, rot36 A' (e y) σ τ = cov2 (jac e y) (rot36 A y) σ τ ∧ rot36 A y σ τ = -rot36 A y τ σ

/-- (37), p. 797, "Antisymmetrische Erweiterung eines Sechservektors. Wendet man (27) auf einen antisymmetrischen
Tensor zweiten Ranges A_{μν} an, bildet hierzu die beiden durch zyklische Vertauschung der Indizes μ, ν, σ
entstehenden Gleichungen und addiert diese drei Gleichungen, so erhält man den Tensor dritten Ranges
B_{μνσ} = A_{μνσ} + A_{νσμ} + A_{σμν} = ∂A_{μν}/∂x_σ + ∂A_{νσ}/∂x_μ + ∂A_{σμ}/∂x_ν": for g_{μν} symmetric on an open
set U containing y and A antisymmetric at y. -/
def Eq37 : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt) (A : Pt → Matrix (Fin 4) (Fin 4) ℝ),
  IsOpen U → y ∈ U → (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (∀ μ ν, A y μ ν = -A y ν μ) →
  ∀ μ ν σ, ext2 g A y μ ν σ + ext2 g A y ν σ μ + ext2 g A y σ μ ν = B37 A y μ ν σ

/-- p. 797, "von welchem leicht zu beweisen ist, daß er antisymmetrisch ist": for A antisymmetric on an open set U
containing y, (37) is antisymmetric (leg 22's `Antisym` at rank 3). -/
def Eq37Antisym : Prop := ∀ (A : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt), IsOpen U → y ∈ U →
  (∀ z ∈ U, ∀ μ ν, A z μ ν = -A z ν μ) → Antisym (fun i : Fin 3 → Fin 4 => B37 A y (i 0) (i 1) (i 2))

/-- p. 797, (37) "den Tensor dritten Ranges": for a change of coordinates e and A′ the law (11) of a field A
differentiable at y and antisymmetric at y, (37) of A′ at e(y) is the law of rank 3 of (37) of A at y. -/
def Eq37Tensor : Prop := ∀ (e : Pt ≃ Pt) (A A' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt), ContDiff ℝ 2 e →
  ContDiff ℝ 2 e.symm → (∀ z, A' (e z) = Matrix.of (cov2 (jac e z) (A z))) →
  (∀ μ ν, DifferentiableAt ℝ (fun z => A z μ ν) y) → (∀ μ ν, A y μ ν = -A y ν μ) →
  ∀ μ ν σ, B37 A' (e y) μ ν σ = covN (jac e y) (fun i => B37 A y (i 0) (i 1) (i 2)) ![μ, ν, σ]

/-- p. 798, "Das erste Glied der rechten Seite von (27) kann man in der Form ∂/∂x_σ(g^{μα} g^{νβ} A_{μν})
− g^{μα} ∂g^{νβ}/∂x_σ A_{μν} − g^{νβ} ∂g^{μα}/∂x_σ A_{μν} schreiben", the first term of (27) multiplied by
g^{μα} g^{νβ}: for each g_{μν} differentiable at y, g ≠ 0 at y and a field A differentiable at y. -/
def Eq38Form : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (A : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt),
  (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) → (g y).det ≠ 0 →
  (∀ μ ν, DifferentiableAt ℝ (fun z => A z μ ν) y) → ∀ α β σ,
    ∑ μ, ∑ ν, gup (g y) μ α * gup (g y) ν β * pd (fun z => A z μ ν) σ y
      = pd (fun z => ∑ μ, ∑ ν, gup (g z) μ α * gup (g z) ν β * A z μ ν) σ y
        - ∑ μ, ∑ ν, gup (g y) μ α * pd (fun z => gup (g z) ν β) σ y * A y μ ν
        - ∑ μ, ∑ ν, gup (g y) ν β * pd (fun z => gup (g z) μ α) σ y * A y μ ν

/-- (38), p. 798, with the quotation from pp. 797–798, "Divergenz des Sechservektors. Multipliziert man (27) mit g^{μα}
g^{νβ} (gemischte Multiplikation) … Ersetzt man g^{μα} g^{νβ} A_{μνσ} durch A_σ^{αβ}, g^{μα} g^{νβ} A_{μν} durch A^{αβ}
und ersetzt man in dem umgeformten ersten Gliede ∂g^{νβ}/∂x_σ und ∂g^{μα}/∂x_σ vermittelst (34), so entsteht aus der
rechten Seite von (27) ein siebengliedriger Ausdruck, von dem sich vier Glieder wegheben. Es bleibt übrig (38)": for
g_{μν} symmetric on an open set U containing y, each g_{μν} differentiable at y, g ≠ 0 at y and a field A differentiable
at y, g^{μα} g^{νβ} times (27) of A at y is (38) of A^{αβ} = `up2` of A. -/
def Eq38 : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt) (A : Pt → Matrix (Fin 4) (Fin 4) ℝ),
  IsOpen U → y ∈ U → (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) →
  (g y).det ≠ 0 → (∀ μ ν, DifferentiableAt ℝ (fun z => A z μ ν) y) → ∀ α β σ,
    ∑ μ, ∑ ν, gup (g y) μ α * gup (g y) ν β * ext2 g A y μ ν σ = ext38 g (fun z => up2 (g z) (A z)) y α β σ

/-- pp. 797–798, "so erhält man ebenfalls einen Tensor … Es ist dies der Ausdruck für die Erweiterung eines
kontravarianten Tensors zweiten Ranges": for a change of coordinates e, g′ the law (11) of g, A′ the law (9) of a
contravariant field A differentiable at y, g_{μν} symmetric on an open set U containing y, each g_{μν} differentiable at
y and g ≠ 0 at y, (38) of g′, A′ at e(y) is the mixed law (σ covariant, α, β contravariant) of (38) of g, A at y. -/
def Eq38Tensor : Prop := ∀ (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (e : Pt ≃ Pt) (A A' : Pt → Matrix (Fin 4) (Fin 4) ℝ)
  (U : Set Pt) (y : Pt), ContDiff ℝ 2 e → ContDiff ℝ 2 e.symm → (∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z))) →
  (∀ z, A' (e z) = Matrix.of (contra2 (jac e z) (A z))) → IsOpen U → y ∈ U → (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) →
  (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) → (g y).det ≠ 0 →
  (∀ α β, DifferentiableAt ℝ (fun z => A z α β) y) →
  ∀ α β σ, ext38 g' A' (e y) α β σ = mixedN (jac e y) (fun i i' => ext38 g A y (i' 0) (i' 1) (i 0)) ![σ] ![α, β]

/-- (39), p. 798, "Wir merken an, daß sich auf analogem Wege auch die Erweiterung eines gemischten Tensors A_μ^α
bilden läßt": for g_{μν} symmetric on an open set U containing y, each g_{μν} differentiable at y, g ≠ 0 at y and a
field A differentiable at y, g^{να} times (27) of A at y is (39) of A_μ^α = g^{να} A_{μν}. -/
def Eq39 : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt) (A : Pt → Matrix (Fin 4) (Fin 4) ℝ),
  IsOpen U → y ∈ U → (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) →
  (g y).det ≠ 0 → (∀ μ ν, DifferentiableAt ℝ (fun z => A z μ ν) y) → ∀ μ α σ,
    ∑ ν, gup (g y) ν α * ext2 g A y μ ν σ
      = ext39 g (fun z => Matrix.of fun μ α => ∑ ν, gup (g z) ν α * A z μ ν) y μ α σ

/-- p. 798, (39) "die Erweiterung eines gemischten Tensors": for a change of coordinates e, g′ the law (11) of g, M′
the law (13) of a mixed field M differentiable at y, g_{μν} symmetric on an open set U containing y, each g_{μν}
differentiable at y and g ≠ 0 at y, (39) of g′, M′ at e(y) is the mixed law (μ, σ covariant, α contravariant) of (39)
of g, M at y. -/
def Eq39Tensor : Prop := ∀ (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (e : Pt ≃ Pt) (M M' : Pt → Matrix (Fin 4) (Fin 4) ℝ)
  (U : Set Pt) (y : Pt), ContDiff ℝ 2 e → ContDiff ℝ 2 e.symm → (∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z))) →
  (∀ z, M' (e z) = Matrix.of (mixed2 (jac e z) (M z))) → IsOpen U → y ∈ U → (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) →
  (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) → (g y).det ≠ 0 →
  (∀ μ α, DifferentiableAt ℝ (fun z => M z μ α) y) →
  ∀ μ α σ, ext39 g' M' (e y) μ α σ = mixedN (jac e y) (fun i i' => ext39 g M y (i 0) (i' 0) (i 1)) ![μ, σ] ![α]

/-- p. 798, "Durch Verjüngung von (38) bezüglich der Indizes β und σ (innere Multiplikation mit δ_β^σ) erhält man den
kontravarianten Vierervektor A^α = ∂A^{αβ}/∂x_β + {βϰ, β} A^{αϰ} + {βϰ, α} A^{ϰβ}": the contraction is the printed
row for every g, A and y; and, under the hypotheses of `Eq38Tensor`, it transforms by (5a). -/
def EqContract38 : Prop :=
  (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (A : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (α : Fin 4),
    ∑ β, ext38 g A y α β β = ∑ β, pd (fun z => A z α β) β y + ∑ β, ∑ κ, chr23 g β κ β y * A y α κ
      + ∑ β, ∑ κ, chr23 g β κ α y * A y κ β) ∧
  ∀ (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (e : Pt ≃ Pt) (A A' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt),
    ContDiff ℝ 2 e → ContDiff ℝ 2 e.symm → (∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z))) →
    (∀ z, A' (e z) = Matrix.of (contra2 (jac e z) (A z))) → IsOpen U → y ∈ U → (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) →
    (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) → (g y).det ≠ 0 →
    (∀ α β, DifferentiableAt ℝ (fun z => A z α β) y) →
    ∀ α, ∑ β, ext38 g' A' (e y) α β β = contra1 (jac e y) (fun α => ∑ β, ext38 g A y α β β) α

/-- (40), p. 798, "Wegen der Symmetrie von {βϰ, α} bezüglich der Indizes β und ϰ verschwindet das dritte Glied der
rechten Seite, falls A^{αβ} ein antisymmetrischer Tensor ist, was wir annehmen wollen; das zweite Glied läßt sich
gemäß (29a) umformen. Man erhält also A^α = (1/√−g) ∂(√−g A^{αβ})/∂x_β": for g_{μν} symmetric on an open set U
containing y, each g_{μν} differentiable at y, g < 0 at y and a contravariant field A differentiable at y and
antisymmetric at y. -/
def Eq40 : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt) (A : Pt → Matrix (Fin 4) (Fin 4) ℝ),
  IsOpen U → y ∈ U → (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) →
  (g y).det < 0 → (∀ α β, DifferentiableAt ℝ (fun z => A z α β) y) → (∀ α β, A y α β = -A y β α) → ∀ α,
    ∑ β, ∑ κ, chr23 g β κ α y * A y κ β = 0 ∧
    ∑ β, ext38 g A y α β β = (sqrtg g y)⁻¹ * ∑ β, pd (fun z => sqrtg g z * A z α β) β y

/-- (41), p. 799, with the quotation from pp. 798–799, "Divergenz des gemischten Tensors zweiten Ranges. Bilden wir die
Verjüngung von (39) bezüglich der Indizes α und σ, so erhalten wir mit Rücksicht auf (29a) √−g A_μ = ∂(√−g A_μ^σ)/∂x_σ −
{σμ, τ} √−g A_τ^σ" (the print has ∂z_σ): for g_{μν} symmetric on an open set U containing y, each g_{μν} differentiable
at y, g < 0 at y and a mixed field M differentiable at y (`M z μ σ` = A_μ^σ), with A_μ the contraction of (39). -/
def Eq41 : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt) (M : Pt → Matrix (Fin 4) (Fin 4) ℝ),
  IsOpen U → y ∈ U → (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) →
  (g y).det < 0 → (∀ μ α, DifferentiableAt ℝ (fun z => M z μ α) y) → ∀ μ,
    sqrtg g y * ∑ σ, ext39 g M y μ σ σ
      = ∑ σ, pd (fun z => sqrtg g z * M z μ σ) σ y - ∑ σ, ∑ τ, chr23 g σ μ τ y * sqrtg g y * M y τ σ

/-- pp. 798–799, the contraction A_μ of (39), "Divergenz des gemischten Tensors": under the hypotheses of `Eq39Tensor`
it transforms by (7). -/
def EqContract39 : Prop := ∀ (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (e : Pt ≃ Pt) (M M' : Pt → Matrix (Fin 4) (Fin 4) ℝ)
  (U : Set Pt) (y : Pt), ContDiff ℝ 2 e → ContDiff ℝ 2 e.symm → (∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z))) →
  (∀ z, M' (e z) = Matrix.of (mixed2 (jac e z) (M z))) → IsOpen U → y ∈ U → (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) →
  (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) → (g y).det ≠ 0 →
  (∀ μ α, DifferentiableAt ℝ (fun z => M z μ α) y) →
  ∀ μ, ∑ σ, ext39 g' M' (e y) μ σ σ = cov1 (jac e y) (fun μ => ∑ σ, ext39 g M y μ σ σ) μ

/-- p. 799, "Führt man im letzten Gliede den kontravarianten Tensor A^{ϱσ} = g^{ϱτ} A_τ^σ ein, so nimmt es die Form an
−[σμ, ϱ] √−g A^{ϱσ}": for g_{μν} symmetric at y and every array M (M τ σ = A_τ^σ at y). -/
def Eq41Bracket : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (M : Matrix (Fin 4) (Fin 4) ℝ),
  (∀ μ ν, g y μ ν = g y ν μ) → ∀ μ,
    -∑ σ, ∑ τ, chr23 g σ μ τ y * sqrtg g y * M τ σ = -∑ σ, ∑ ρ, br g σ μ ρ y * sqrtg g y * ∑ τ, gup (g y) ρ τ * M τ σ

/-- p. 799, "Ist ferner der Tensor A^{ϱσ} ein symmetrischer, so reduziert sich dies auf −½ √−g ∂g_{ϱσ}/∂x_μ A^{ϱσ}":
for g_{μν} symmetric on an open set U containing y and a symmetric array A (A ρ σ = A^{ϱσ} at y). -/
def Eq41Sym : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt) (A : Matrix (Fin 4) (Fin 4) ℝ),
  IsOpen U → y ∈ U → (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (∀ ρ σ, A ρ σ = A σ ρ) → ∀ μ,
    -∑ σ, ∑ ρ, br g σ μ ρ y * sqrtg g y * A ρ σ = -(1 / 2) * ∑ ρ, ∑ σ, sqrtg g y * pd (fun z => g z ρ σ) μ y * A ρ σ

/-- p. 799, "Hätte man statt A^{ϱσ} den ebenfalls symmetrischen kovarianten Tensor A_{ϱσ} = g_{ϱα} g_{σβ} A^{αβ}
eingeführt, so würde das letzte Glied vermöge (31) die Form ½ √−g ∂g^{ϱσ}/∂x_μ A_{ϱσ} annehmen": for g_{μν}
symmetric on an open set U containing y, each g_{μν} differentiable at y, g ≠ 0 at y and every array A (A^{ϱσ} at y),
with A_{ϱσ} = `down2` of A. -/
def Eq41Lower : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt) (A : Matrix (Fin 4) (Fin 4) ℝ),
  IsOpen U → y ∈ U → (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) →
  (g y).det ≠ 0 → ∀ μ,
    -(1 / 2) * ∑ ρ, ∑ σ, sqrtg g y * pd (fun z => g z ρ σ) μ y * A ρ σ
      = 1 / 2 * ∑ ρ, ∑ σ, sqrtg g y * pd (fun z => gup (g z) ρ σ) μ y * down2 (g y) A ρ σ

/-- (41a), (41b), p. 799, "In dem betrachteten Symmetriefalle kann also (41) auch durch die beiden Formen
√−g A_μ = ∂(√−g A_μ^σ)/∂x_σ − ½ ∂g_{ϱσ}/∂x_μ √−g A^{ϱσ} und √−g A_μ = ∂(√−g A_μ^σ)/∂x_σ
+ ½ ∂g^{ϱσ}/∂x_μ √−g A_{σϱ} ersetzt werden": under the hypotheses of `Eq41`, with A^{ϱσ} = g^{ϱτ} A_τ^σ at y
symmetric, and A_{σϱ} = `down2` of it (σ first, as printed). -/
def Eq41ab : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt) (M : Pt → Matrix (Fin 4) (Fin 4) ℝ),
  IsOpen U → y ∈ U → (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) y) →
  (g y).det < 0 → (∀ μ α, DifferentiableAt ℝ (fun z => M z μ α) y) →
  (∀ ρ σ, ∑ τ, gup (g y) ρ τ * M y τ σ = ∑ τ, gup (g y) σ τ * M y τ ρ) → ∀ μ,
    sqrtg g y * ∑ σ, ext39 g M y μ σ σ = ∑ σ, pd (fun z => sqrtg g z * M z μ σ) σ y
      - 1 / 2 * ∑ ρ, ∑ σ, pd (fun z => g z ρ σ) μ y * sqrtg g y * ∑ τ, gup (g y) ρ τ * M y τ σ ∧
    sqrtg g y * ∑ σ, ext39 g M y μ σ σ = ∑ σ, pd (fun z => sqrtg g z * M z μ σ) σ y
      + 1 / 2 * ∑ ρ, ∑ σ, pd (fun z => gup (g z) ρ σ) μ y * sqrtg g y
        * down2 (g y) (Matrix.of fun ρ σ => ∑ τ, gup (g y) ρ τ * M y τ σ) σ ρ

end Einstein1916.Grundlage
