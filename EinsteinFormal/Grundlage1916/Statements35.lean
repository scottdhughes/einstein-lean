import EinsteinFormal.Grundlage1916.Defs35

/-!
# Statements: *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 19, pp. 811–812, leg 35

A. Einstein, Annalen der Physik 49 (1916), 769–822. § 19 "Eulersche Gleichungen für reibungslose adiabatische
Flüssigkeiten", the first section of part D "Die „materiellen“ Vorgänge": every display of p. 811, (58), (58a), (58b),
the normalization g_{αβ} dx_α/ds dx_β/ds = 1 and the list of the six unknowns, as printed (p. 811), with the sentences
of § 19 between them and after them, its footnote 1) on p. 811 and the prose of p. 812 to the end of § 19 quoted, in
whole or in part, in the docstrings or below among what is not formalized. The list of the six unknowns is the arguments
p, ϱ and dx/ds of the Props. § 20 opens on p. 812 (leg 36).

Readings, stated once:
* Indices and layer as in legs 31–34: Lean's 0, 1, 2, 3 are Einstein's 1, 2, 3, 4. Γ^τ_{μν} is leg 29's
  `Gam45 g μ ν τ y`, g^{μν} leg 24's `gup`, √−g leg 27's `sqrtg`; T_{μν} and T^{αβ} of a mixed array T^α_σ (the upper
  index first) are leg 32's `Tlow` and `Tup` (footnote 1) of p. 807), T = T^μ_μ its `laue`; the left side of the first
  row of (53) is leg 30's `row47`, its right side leg 32's `rhs53`; ∂T_σ^α/∂x_α and the right side of (57a) are leg
  34's `divT` and `rhs57a`.
* "Es seien p und ϱ zwei Skalare": p and ϱ are functions on the space, dx_α/ds an array of four functions (the
  unknowns of p. 811); their characters as scalars and vectors (§§ 5–8, legs 21–24) are not restated.
* The summation convention of p. 781 is written out: in (58) α and β are free; in (58b) α and σ are free and β is
  summed; in the normalization α and β are summed.
* (58a) as printed has g_{μβ} as its second factor: T_{μν} = −g_{μν} p + g_{μα} dx_α/ds g_{μβ} dx_β/ds ϱ. There μ is
  free on the left and occurs twice in the second term, where p. 781's convention sums it: no well-formed component
  equation (the category of the g_{στ} of footnote 1) of p. 807, leg 32). The sentence before it, "Zu ihm gehört der
  kovariante Tensor", names the covariant tensor that belongs to (58): its lowering g_{μα} g_{νβ} T^{αβ}, which is
  −g_{μν} p + g_{μα} dx_α/ds g_{νβ} dx_β/ds ϱ (`Eq58a`), the second factor g_{νβ}. The contrast, μ held fixed and not
  summed (`T58aFix`), is shown in `Eq58a` not to be that lowering; it is no printed-form control, the printed form
  having no reading as an equation under the convention of p. 781.
* Footnote 1) of p. 811 reads "ist die Energiedichte T_4^4 gleich ϱ ∸ p": the operator is a horizontal bar with a short
  stroke below its middle only, transcribed ∸, which the glyph alone does not settle as + or −; the print's own (58b),
  with (4) and the normalization, settles the value. `EqFootnote811` proves what (58b) gives, ϱ − p, and that ϱ + p
  holds there only where p = 0. "Für einen mitbewegten Beobachter, der im unendlich Kleinen ein Bezugssystem im Sinne
  der speziellen Relativitätstheorie benutzt" is read at a point x: g is (4) at x and dx₁/ds = dx₂/ds = dx₃/ds = 0
  there.
* "Setzt man die rechte Seite von (58b) in (57a) ein" is (57a) for the array T^α_σ of (58b); the "Eulerschen
  hydrodynamischen Gleichungen" are these four equations, which where √−g = 1 on an open set are `fluidR` = 0
  (`EqEuler811`; a value at the point is not enough). Unprinted, they split under the normalization into the energy
  equation `fluidC` = 0 and the four equations `fluidE` = 0, which satisfy one identity (`EqEulerSplit`).
* "daß die Gleichungen (57a) in den Gleichungen (53) bereits enthalten sind" is leg 34's `Eq57` with its `Eq57a`;
  "11 Gleichungen zur Bestimmung der 10 Funktionen g_{μν}" is the first row of (53) at the ten pairs μ ≤ ν (leg 30's
  `EqTenEquations` counts them) with √−g = 1 (`EqContained812`).
* Regularity, carried inline where a clause needs it, and nothing on p, ϱ or dx/ds unless a clause says so. `Eq58` takes
  g symmetric at the point; the first clause of `Eq58a` det g ≠ 0 at the point, its second g symmetric at the point; the
  first clause of `Eq58b` det g ≠ 0 at the point, its second det g ≠ 0 and g symmetric at the point, its third no
  hypothesis (its second part the normalization at the point); `EqFootnote811` g = (4), dx₁/ds = dx₂/ds = dx₃/ds = 0 and
  the normalization, all at the point only. The first clause of `EqEuler811` takes each g_{μν}, p, ϱ and each dx_α/ds
  differentiable at the point (no symmetry, no condition on det g), its second g C¹ and symmetric with √−g = 1 on an
  open set U and p, ϱ, dx_α/ds differentiable at the point. The first clause of `EqEulerSplit` takes each g_{μν}, ϱ and
  each dx_α/ds differentiable at the point (nothing on p); its second g symmetric at the point with det g ≠ 0 there,
  each g_{μν} and dx_α/ds differentiable at the point and the normalization on an open set containing it (nothing on p
  or ϱ); its third the hypotheses of the second clause of `EqEuler811` with the normalization on U. The first clause of
  `EqContained812` takes g C³ and symmetric with √−g = 1 on U, κ ≠ 0 and the first row of (53) for (58b) on U, nothing
  on p, ϱ or dx/ds; its second g symmetric on U only, any κ. Sufficient, not shown necessary; two of them cannot be
  dropped without replacement: the choice √−g = 1 (`EqEuler811`, leg 33's `gE`; any coordinates with Γ^α_{σα} p = 0 give
  the Euler form, a constant √−g among them) and the normalization near the point, not only at it (`EqEulerSplit`,
  `uLin`). The fields (4) and `gE` are C^∞ (leg 33's `Eq55` for `gE`), and `gF` is C^∞ (stated in `EqContained812`). The
  control clauses take no hypotheses: the third clause of `Eq58a` (the flat metric with p = 0, ϱ = 1 and `uBoost`), the
  third of `EqEuler811` (`gE` with p = −1, ϱ = 0, for every dx/ds) and the two `uLin` conjuncts of `EqEulerSplit`; the
  third clause of `EqContained812` takes κ ≠ 0 (the fluid of `gF`).

Not formalized here: part D's two opening paragraphs (pp. 810–811, programmatic: what the theory of matter may require);
"Druck", "Dichte", "reibungslose", "adiabatische" and "zwischen ihnen bestehe eine Gleichung" (the Props hold for every
p and ϱ; the equation of state is not used); "kontravariant", "kovariant", "gemischt" as tensor characters; "Diese lösen
das Bewegungsproblem im Prinzip vollständig" and "genügen bei gegebenen g_{αβ} zur Bestimmung der 6 Unbekannten" (the
determinacy of a system of partial differential equations, not the count 4 + 1 + 1); "so daß diese überbestimmt
scheinen", "so daß letztere nur mehr 7 unabhöngige Gleichungen repräsentieren" (so printed, for "unabhängige"), "daß
drei der Raumfunktionen beliebig gewählt werden können" and footnote 1) of p. 812 (counts of independent equations and
of free functions; the changes of coordinates that keep √−g = 1 are those with |det J| = 1, leg 24's (19), the print's
"Determinante 1" being too narrow); "Es ist also ϱ nicht konstant für eine inkompressible Flüssigkeit" (a physical
remark on the definition of ϱ).
-/

namespace Einstein1916.Grundlage

open Matrix Finset
open Einstein1915.Nov4 (Pt pd)
open scoped ContDiff

/-- p. 811, "Es seien p und ϱ zwei Skalare, von denen wir ersteren als den „Druck“, letzteren als die „Dichte“ einer
Flüssigkeit bezeichnen; zwischen ihnen bestehe eine Gleichung. Der kontravariante symmetrische Tensor
T^{αβ} = −g^{αβ} p + ϱ dx_α/ds dx_β/ds (58) sei der kontravariante Energietensor der Flüssigkeit": for every p, ϱ and
dx/ds, where g is symmetric at x, T^{αβ} of (58) is symmetric at x. -/
def Eq58 : Prop :=
  ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p ρ : Pt → ℝ) (u : Fin 4 → Pt → ℝ) (x : Pt),
    (∀ μ ν, g x μ ν = g x ν μ) → ∀ α β, T58 g p ρ u α β x = T58 g p ρ u β α x

/-- (58a), p. 811, "Zu ihm gehört der kovariante Tensor T_{μν} = −g_{μν} p + g_{μα} dx_α/ds g_{μβ} dx_β/ds ϱ", read as
the lowering of (58) (see the header): for every p, ϱ and dx/ds, where det g ≠ 0 at x, g_{μα} g_{νβ} T^{αβ} =
−g_{μν} p + g_{μα} dx_α/ds g_{νβ} dx_β/ds ϱ at x for all μ, ν (no symmetry of g); where g is symmetric at x,
g_{μα} g_{νβ} T^{αβ} is symmetric at x. Unprinted, the reading with μ held fixed is not the lowering: in the field (4)
with p = 0, ϱ = 1 and the constant dx/ds = (¾, 0, 0, 5/4) (`uBoost`), for which g_{αβ} dx_α/ds dx_β/ds = 1, it gives
T_{12} = 9/16 and T_{21} = 0 at every point, while g_{1α} g_{2β} T^{αβ} = 0 there. -/
def Eq58a : Prop :=
  (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p ρ : Pt → ℝ) (u : Fin 4 → Pt → ℝ) (x : Pt), (g x).det ≠ 0 →
    ∀ μ ν, low58 g p ρ u μ ν x = -g x μ ν * p x + ulow g u μ x * ulow g u ν x * ρ x)
  ∧ (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p ρ : Pt → ℝ) (u : Fin 4 → Pt → ℝ) (x : Pt),
    (∀ μ ν, g x μ ν = g x ν μ) → ∀ μ ν, low58 g p ρ u μ ν x = low58 g p ρ u ν μ x)
  ∧ ∀ z, norm58 flatMetric uBoost z = 1
    ∧ T58aFix flatMetric (fun _ => 0) (fun _ => 1) uBoost 0 1 z = 9 / 16
    ∧ T58aFix flatMetric (fun _ => 0) (fun _ => 1) uBoost 1 0 z = 0
    ∧ low58 flatMetric (fun _ => 0) (fun _ => 1) uBoost 0 1 z = 0

/-- (58b), p. 811, "sowie der gemischte Tensor T_σ^α = −δ_σ^α p + g_{σβ} dx_β/ds dx_α/ds ϱ", with footnote 1) of
p. 807 (T^{αβ} = g^{σβ} T_σ^α and T_{στ} = g_{ατ} T_σ^α, leg 32's `Tup` and `Tlow`): for every p, ϱ and dx/ds, where
det g ≠ 0 at x, T^{αβ} of (58b) is (58) at x (no symmetry of g); where moreover g is symmetric at x, T_{μν} of (58b) is
g_{μα} g_{νβ} T^{αβ} of (58) at x. Unprinted, its Laue scalar T = T_μ^μ is ϱ g_{αβ} dx_α/ds dx_β/ds − 4p at every point
(no hypothesis), so ϱ − 4p where the normalization of p. 811 holds. -/
def Eq58b : Prop :=
  (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p ρ : Pt → ℝ) (u : Fin 4 → Pt → ℝ) (x : Pt), (g x).det ≠ 0 →
    ∀ α β, Tup g (Tfl g p ρ u) α β x = T58 g p ρ u α β x)
  ∧ (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p ρ : Pt → ℝ) (u : Fin 4 → Pt → ℝ) (x : Pt), (g x).det ≠ 0 →
    (∀ μ ν, g x μ ν = g x ν μ) → ∀ μ ν, Tlow g (Tfl g p ρ u) μ ν x = low58 g p ρ u μ ν x)
  ∧ ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p ρ : Pt → ℝ) (u : Fin 4 → Pt → ℝ) (x : Pt),
    laue (Tfl g p ρ u) x = ρ x * norm58 g u x - 4 * p x
    ∧ (norm58 g u x = 1 → laue (Tfl g p ρ u) x = ρ x - 4 * p x)

/-- Footnote 1) of p. 811, "Für einen mitbewegten Beobachter, der im unendlich Kleinen ein Bezugssystem im Sinne der
speziellen Relativitätstheorie benutzt, ist die Energiedichte T_4^4 gleich ϱ ∸ p. Hierin liegt die Definition von ϱ"
(the operator as transcribed, see the header): for every p, ϱ and dx/ds, at a point x where g is (4),
dx₁/ds = dx₂/ds = dx₃/ds = 0 and g_{αβ} dx_α/ds dx_β/ds = 1, T_4^4 of (58b) is ϱ − p, so ϱ = T_4^4 + p; and
T_4^4 = ϱ + p there if and only if p = 0. -/
def EqFootnote811 : Prop :=
  ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p ρ : Pt → ℝ) (u : Fin 4 → Pt → ℝ) (x : Pt),
    g x = Matrix.diagonal ![-1, -1, -1, 1] → u 0 x = 0 → u 1 x = 0 → u 2 x = 0 → norm58 g u x = 1 →
    Tfl g p ρ u 3 3 x = ρ x - p x ∧ ρ x = Tfl g p ρ u 3 3 x + p x ∧ (Tfl g p ρ u 3 3 x = ρ x + p x ↔ p x = 0)

/-- p. 811, "Setzt man die rechte Seite von (58b) in (57a) ein, so erhält man die Eulerschen hydrodynamischen
Gleichungen der allgemeinen Relativitätstheorie": where each g_{μν}, p, ϱ and each dx_α/ds is differentiable at x, for
(58b) ∂T_σ^α/∂x_α − (−Γ^α_{σβ} T_α^β) = `fluidR` − Γ^α_{σα} p at x for every σ (no symmetry of g, no condition on its
determinant); where g is C¹ and symmetric with √−g = 1 on an open set U, at every x ∈ U where p, ϱ and the dx_α/ds are
differentiable, (57a) holds for (58b) at x for σ if and only if `fluidR` = 0 there. Unprinted, the choice of coordinates
cannot be dropped without replacement: for leg 33's `gE` (g = −e^{x₄}) with p = −1, ϱ = 0 and any dx/ds, (58b) is δ^α_σ
(leg 34's `Tid`), `fluidR` = 0 at every point for every σ, and ∂T_σ^α/∂x_α + Γ^α_{σβ} T_α^β = −½ at σ = 4 at every
point. -/
def EqEuler811 : Prop :=
  (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p ρ : Pt → ℝ) (u : Fin 4 → Pt → ℝ) (x : Pt),
    (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) x) → DifferentiableAt ℝ p x → DifferentiableAt ℝ ρ x →
    (∀ α, DifferentiableAt ℝ (u α) x) →
    ∀ σ, divT (Tfl g p ρ u) σ x - rhs57a g (Tfl g p ρ u) σ x = fluidR g p ρ u σ x - (∑ α, Gam45 g σ α α x) * p x)
  ∧ (∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p ρ : Pt → ℝ) (u : Fin 4 → Pt → ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) → (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) → (∀ y ∈ U, sqrtg g y = 1) →
    ∀ x ∈ U, DifferentiableAt ℝ p x → DifferentiableAt ℝ ρ x → (∀ α, DifferentiableAt ℝ (u α) x) →
    ∀ σ, (divT (Tfl g p ρ u) σ x = rhs57a g (Tfl g p ρ u) σ x ↔ fluidR g p ρ u σ x = 0))
  ∧ ∀ u : Fin 4 → Pt → ℝ, (∀ α σ z, Tfl gE (fun _ => -1) (fun _ => 0) u α σ z = Tid α σ z)
    ∧ (∀ σ z, fluidR gE (fun _ => -1) (fun _ => 0) u σ z = 0)
    ∧ ∀ z, divT (Tfl gE (fun _ => -1) (fun _ => 0) u) 3 z
        - rhs57a gE (Tfl gE (fun _ => -1) (fun _ => 0) u) 3 z = -1 / 2

/-- Unprinted, the equations of p. 811 written out: where each g_{μν}, ϱ and each dx_α/ds is differentiable at x,
`fluidR` = g_{σβ} dx_β/ds `fluidC` + `fluidE` at x for every σ (nothing on p, no symmetry of g); where g is symmetric
at x with det g ≠ 0 there, each g_{μν} and each dx_α/ds is differentiable at x, and g_{αβ} dx_α/ds dx_β/ds = 1 on an
open set U containing x, dx_σ/ds `fluidE` = 0 at x, summed over σ, for every p and ϱ; so, where g is C¹ and symmetric
with √−g = 1 and g_{αβ} dx_α/ds dx_β/ds = 1 on an open set U, at every x ∈ U where p, ϱ and the dx_α/ds are
differentiable, (57a) holds for (58b) at x for every σ if and only if `fluidC` = 0 (the energy equation) and
`fluidE` = 0 for every σ at x. The normalization at x alone does not give dx_σ/ds `fluidE` = 0: in the field (4)
with p = 0, ϱ = 1 and dx/ds = (0, 0, 0, 1 + x₄) (`uLin`), g_{αβ} dx_α/ds dx_β/ds = 1 at the origin and
dx_σ/ds `fluidE`, summed over σ, is 1 there. -/
def EqEulerSplit : Prop :=
  (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p ρ : Pt → ℝ) (u : Fin 4 → Pt → ℝ) (x : Pt),
    (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) x) → DifferentiableAt ℝ ρ x → (∀ α, DifferentiableAt ℝ (u α) x) →
    ∀ σ, fluidR g p ρ u σ x = ulow g u σ x * fluidC p ρ u x + fluidE g p ρ u σ x)
  ∧ (∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p ρ : Pt → ℝ) (u : Fin 4 → Pt → ℝ) (x : Pt), IsOpen U →
    x ∈ U → (∀ μ ν, g x μ ν = g x ν μ) → (g x).det ≠ 0 → (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) x) →
    (∀ α, DifferentiableAt ℝ (u α) x) → (∀ y ∈ U, norm58 g u y = 1) → ∑ σ, u σ x * fluidE g p ρ u σ x = 0)
  ∧ (∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p ρ : Pt → ℝ) (u : Fin 4 → Pt → ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) → (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) → (∀ y ∈ U, sqrtg g y = 1) →
    (∀ y ∈ U, norm58 g u y = 1) → ∀ x ∈ U, DifferentiableAt ℝ p x → DifferentiableAt ℝ ρ x →
    (∀ α, DifferentiableAt ℝ (u α) x) →
    ((∀ σ, divT (Tfl g p ρ u) σ x = rhs57a g (Tfl g p ρ u) σ x) ↔
      fluidC p ρ u x = 0 ∧ ∀ σ, fluidE g p ρ u σ x = 0))
  ∧ norm58 flatMetric uLin 0 = 1 ∧ ∑ σ, uLin σ 0 * fluidE flatMetric (fun _ => 0) (fun _ => 1) uLin σ 0 = 1

/-- p. 812, "Sind auch die g_{μν} unbekannt, so kommen hierzu noch die Gleichungen (53). Dies sind 11 Gleichungen zur
Bestimmung der 10 Funktionen g_{μν}, so daß diese überbestimmt scheinen. Es ist indessen zu beachten, daß die
Gleichungen (57a) in den Gleichungen (53) bereits enthalten sind": where g is C³ and symmetric with √−g = 1 on an open
set U and κ ≠ 0, for every p, ϱ and dx/ds for which the first row of (53) holds for (58b) at every point of U, (57a)
holds for (58b) at every point of U for every σ (through leg 34's `Eq57` and `Eq57a`); where g is symmetric on an open
set U, for every κ, p, ϱ and dx/ds, at every point of U the first row of (53) for (58b) holds for all μ, ν if and only
if it holds for μ ≤ ν (the ten pairs of leg 30's `EqTenEquations`, which with √−g = 1 are the print's 11). Unprinted,
the hypotheses of the first clause are met with p and ϱ nowhere 0: for κ ≠ 0 the field `gF` = diag(−e^{2x₄}, −e^{2x₄},
−e^{2x₄}, e^{−6x₄}) is C^∞ and symmetric with √−g = 1 everywhere, and with dx/ds = (0, 0, 0, e^{3x₄}) (`uF`), p = −9
e^{6x₄}/κ and ϱ = −6 e^{6x₄}/κ the normalization and the first row of (53) for (58b) hold at every point, where `fluidC`
and every `fluidE` are 0. For κ > 0 this p and ϱ are negative, for κ < 0 positive: a witness that the hypotheses can
hold together. -/
def EqContained812 : Prop :=
  (∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U → (∀ μ ν, ContDiffOn ℝ 3 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) → (∀ y ∈ U, sqrtg g y = 1) → ∀ κ : ℝ, κ ≠ 0 →
    ∀ (p ρ : Pt → ℝ) (u : Fin 4 → Pt → ℝ), (∀ y ∈ U, ∀ μ ν, row47 g y μ ν = rhs53 g κ (Tfl g p ρ u) μ ν y) →
      ∀ x ∈ U, ∀ σ, divT (Tfl g p ρ u) σ x = rhs57a g (Tfl g p ρ u) σ x)
  ∧ (∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U → (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) →
    ∀ (κ : ℝ) (p ρ : Pt → ℝ) (u : Fin 4 → Pt → ℝ), ∀ y ∈ U,
      ((∀ μ ν, row47 g y μ ν = rhs53 g κ (Tfl g p ρ u) μ ν y) ↔
        ∀ μ ν, μ ≤ ν → row47 g y μ ν = rhs53 g κ (Tfl g p ρ u) μ ν y))
  ∧ ∀ κ : ℝ, κ ≠ 0 →
    (∀ μ ν, ContDiff ℝ ∞ (fun z => gF z μ ν)) ∧ (∀ z μ ν, gF z μ ν = gF z ν μ) ∧ (∀ z, sqrtg gF z = 1)
    ∧ (∀ z, norm58 gF uF z = 1) ∧ (∀ z μ ν, row47 gF z μ ν = rhs53 gF κ (Tfl gF (pF κ) (rhoF κ) uF) μ ν z)
    ∧ ∀ z, pF κ z ≠ 0 ∧ rhoF κ z ≠ 0 ∧ fluidC (pF κ) (rhoF κ) uF z = 0
      ∧ ∀ σ, fluidE gF (pF κ) (rhoF κ) uF σ z = 0

end Einstein1916.Grundlage
