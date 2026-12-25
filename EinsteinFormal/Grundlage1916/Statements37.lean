import EinsteinFormal.Grundlage1916.Defs37

/-!
# Statements: *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 21, pp. 816–818, leg 37

A. Einstein, Annalen der Physik 49 (1916), 769–822. § 21 "Newtons Theorie als erste Näherung", the first section of part
E: every display of pp. 816–818, the two rows of components dx_i/ds and the speed v (p. 816), the Γ row, the two bracket
rows, (67) and T_44 = ϱ = T (p. 817), the bracket row, the Δ row, (68), (68a), Newton's row and (69) (p. 818), as
printed (pp. 816–818), with the sentences between them quoted, in whole or in part, in the docstrings or below among
what is not formalized. § 22 opens on p. 818 (leg 38).

Readings, stated once:
* Indices and layer as in legs 31–36: Lean's 0, 1, 2, 3 are Einstein's 1, 2, 3, 4; x₄ = t. The values (4) are leg
  25's `flatMetric`; g^{μν} is leg 24's `gup`.
* "erste Näherung", "Glieder niedrigster Ordnung", "erster Ordnung": the reading chosen for this leg before its design,
  as in legs 7 and 8 (4 November, 18 November): a first approximation is a derivative at ε = 0 along a family. "daß die
  g_{μν} von den Werten (4) nur um (gegen 1) kleine Größen abweichen, wobei wir kleine Größen zweiten und höheren Grades
  vernachlässigen. (Erster Gesichtspunkt der Approximation.)" is the family `gfam h ε`, g = (4) + ε h, for an arbitrary
  field h; the first-order part of an expression is its derivative at ε = 0 (`HasDerivAt … 0`). Where a step is exact,
  it is stated exactly.
* "zweiter Gesichtspunkt der Approximation": dx₁/ds, dx₂/ds, dx₃/ds "als kleine Größen zu behandeln", dx₄/ds "bis auf
  Größen zweiter Ordnung gleich 1": the velocities are scaled with the same ε, the vector `slowU w ε` = (εw, u₄) with
  u₄ = √(1 + ε²|w|²) the positive root of g_{μν} u_μ u_ν = 1 in the field (4). One parameter for both points of view;
  in this scaling Γ is of order ε, Γ^τ_{4i} dx_i/ds of order ε² and Γ^τ_{ij} dx_i/ds dx_j/ds of order ε³ (not stated
  separately; `EqGam817` states the consequence).
* "wobei ds = dx₄ = dt gesetzt ist": the left sides d²x_τ/dt² of p. 817 are read as the right side of (46), d²x_τ/ds²,
  along the family; for τ = 1, 2, 3 the two differ in second order; for τ = 4 the left side read with ds = dt is 0,
  while the right side's first-order part is −½ ∂h_44/∂x₄ (`eq67_temporal_not_dt`). dx₄/ds = 1 + O(ε²) holds for `slowU`
  in (4); a velocity normalized in (4) + ε h has dx₄/ds = 1 − ε h_44/2 + O(ε²) (`quad_slowU_gfam`), which changes no
  retained term. Not stated separately.
* "quasi statisches … so kann man auf der rechten Seite Ableitungen nach der Zeit neben solchen nach den örtlichen
  Koordinaten vernachlässigen": the time derivatives the print drops are the ∂/∂x₄ of the components of h. (67) and
  `EqOnlyG44` take ∂h_{4τ}/∂x₄ = 0 at the point; the Δ row and (68) take ∂h_{μν}/∂x₄ = 0 everywhere, in the sense of
  Lean's `pd` (0 where a component is not differentiable): sufficient, not necessary (static identities near the point
  suffice; at the point alone they do not, `eqDelta818_needs_static_near`). The exact first-order values without the
  hypothesis are stated too (`EqBr817`, `EqBr818`), so what is dropped is visible.
* The energy tensor of § 21 is that of (58b) (leg 35's `Tfl`), "fast ausschließlich durch die Dichte ϱ der Materie im
  engeren Sinne bestimmt … d. h. durch das zweite Glied der rechten Seite von (58)": along the family the density is
  ερ (the matter is the source of a first-order field), the pressure ε²p (of higher order), and the matter moves
  slowly ("die das Gravitationsfeld erzeugende Materie nur langsam … bewegt"), with the velocities `slowField w ε`.
* (68a), "−ϰ/8π ∫ϱ dτ/r": the integral is not formalized in this leg. `Eq68a` states the
  potential g₄₄/2 of (67) with (68), and for a homogeneous sphere, whose integral has the classical closed form
  `ballPot`, that Δ of the closed form is κϱ/2 inside exactly when the prefactor is κ/8π. The closed form is an input,
  not derived from the integral; leg 38b derives it (`EqBallPotIntegral`). Other sources are not treated.
* (69): the page states K = 6,7 · 10⁻⁸ and not c; `Eq69` takes c between 2,997 · 10¹⁰ and 3 · 10¹⁰ (cm/sec).
* The row of p. 816 as printed reads "v = √(dx₁²/dx₄ + dx₂²/dx₄ + dx₃²/dx₄)", each denominator dx₄ unsquared: the
  radicand is of degree 1 in the differentials, not a square of a speed. The Props use the squared ratios (`vSpeed`);
  `EqVPrinted816` is the printed row (`vPrinted`), which scales with √λ when the differentials scale with λ > 0.
* The Poisson equation of p. 807 (§ 16, leg 32), "Δφ = 4πκϱ", was left to this leg: with the κ of (69), and φ the
  Newtonian potential, it is not Newton's (`EqPoisson807`, the algebra under that identification); with Newton's K in
  place of κ it is.
* Regularity, carried inline where a clause needs it. The first-order clauses of pp. 816–817 and `EqT817` take no
  regularity: along the family, ∂/∂x_c of (4) + ε h is ε ∂h/∂x_c (`pd` is 0 where a component is not differentiable, on
  both sides). The bracket row, the Δ row and (68) take each h_{μν} C² at the point (`ContDiffAt`; they differentiate
  the brackets there). The two quasi-static hypotheses are those above. Sufficient, not shown necessary; the controls
  show that a hypothesis is used (a witness where dropping it changes the value), not that it is needed.

Not formalized here: "die spezielle Relativitätstheorie als Spezialfall der allgemeinen dadurch charakterisiert, daß die
g_{μν} die konstanten Werte (4) haben" and "eine völlige Vernachlässigung der Gravitationswirkungen" (prose, earlier
legs); "daß in dem betrachteten zeiträumlichen Gebiete die g_{μν} im räumlich Unendlichen bei passender Wahl der
Koordinaten den Werten (4) zustreben" (a boundary condition; no statement uses it); "Man könnte annehmen, daß diese
Vernachlässigungen auf Newtons Theorie hinführen müßten" (prose); "Dies ist die Bewegungsgleichung des materiellen
Punktes nach Newtons Theorie" and "Die Gleichungen (67) und (68) zusammen sind äquivalent dem Newtonschen
Gravitationsgesetz" (the two halves are `Eq67` and `Eq68`; the inverse-square law itself only through the comparison of
(68a) and Newton's row); the 4 November § 4 claim that its (16b) contains Newton's law (that paper's field equations
have no trace term; it stays under Not formalized).
-/

namespace Einstein1916.Grundlage

open Matrix Finset
open Einstein1915.Nov4 (Pt pd pd2 br)
open Einstein1915.Nov18 (rr)

/-- p. 816, "Im Falle der speziellen Relativitätstheorie können die Komponenten dx₁/ds, dx₂/ds, dx₃/ds beliebige
Werte annehmen; dies bedeutet, daß beliebige Geschwindigkeiten v = … auftreten können, die kleiner sind als die
Vakuumlichtgeschwindigkeit (v < 1)", the first row of components and the speed with the squared ratios: in the field
(4), (i) for every w the vector `slowU w 1` = (w, √(1 + |w|²)) has g_{μν} u_μ u_ν = 1 and u₄ > 0, it is the only such
vector with the space components w, and its speed is < 1; (ii) every V with |V| < 1 is (dx_i/dx₄) of exactly one w. -/
def EqComp816 : Prop :=
  ∀ y : Pt,
    (∀ w : Fin 3 → ℝ,
      quad (flatMetric y) (slowU w 1) = 1 ∧ 0 < slowU w 1 3
      ∧ (∀ u : Pt, u 0 = w 0 → u 1 = w 1 → u 2 = w 2 → 0 < u 3 → quad (flatMetric y) u = 1 → u = slowU w 1)
      ∧ vSpeed (slowU w 1) < 1)
    ∧ ∀ V : Fin 3 → ℝ, V 0 ^ 2 + V 1 ^ 2 + V 2 ^ 2 < 1 →
      ∃! w : Fin 3 → ℝ, ∀ i : Fin 3, slowU w 1 i.castSucc / slowU w 1 3 = V i

/-- p. 816, the speed as printed, "v = √(dx₁²/dx₄ + dx₂²/dx₄ + dx₃²/dx₄)": (i) the speed with the squared ratios does
not change when the differentials are multiplied by λ ≠ 0; (ii) the printed row is multiplied by √λ for λ > 0 (with
(iii), at λ = 4, it changes while the ratios dx_i/dx₄ do not); (iii) at dx = (1, 0, 0, 2) the printed row is √(1/2), the
speed 1/2. -/
def EqVPrinted816 : Prop :=
  (∀ (dx : Pt) (l : ℝ), l ≠ 0 → vSpeed (l • dx) = vSpeed dx)
  ∧ (∀ (dx : Pt) (l : ℝ), 0 < l → vPrinted (l • dx) = Real.sqrt l * vPrinted dx)
  ∧ vPrinted ![1, 0, 0, 2] = Real.sqrt (1 / 2) ∧ vSpeed ![1, 0, 0, 2] = 1 / 2

/-- p. 816, the second row of components, "Will man sich auf den … Fall beschränken, daß v gegen die
Lichtgeschwindigkeit klein ist, so bedeutet dies, daß die Komponenten dx₁/ds, dx₂/ds, dx₃/ds als kleine Größen zu
behandeln sind, während dx₄/ds bis auf Größen zweiter Ordnung gleich 1 ist (zweiter Gesichtspunkt der Approximation)":
along `slowU w ε`, dx₄/ds is 1 at ε = 0 with first-order part 0, and 0 ≤ dx₄/ds − 1 ≤ ε²|w|²/2 exactly; the space
components have the first-order parts w_i. -/
def EqSecond816 : Prop :=
  ∀ w : Fin 3 → ℝ,
    u4 w 0 = 1 ∧ HasDerivAt (u4 w) 0 0
    ∧ (∀ ε : ℝ, 1 ≤ u4 w ε ∧ u4 w ε - 1 ≤ ε ^ 2 * (w 0 ^ 2 + w 1 ^ 2 + w 2 ^ 2) / 2)
    ∧ ∀ i : Fin 3, HasDerivAt (fun ε => slowU w ε i.castSucc) (w i) 0

/-- p. 817, "Nun beachten wir, daß nach dem ersten Gesichtspunkte der Approximation die Größen Γ^τ_{μν} alle kleine
Größen mindestens erster Ordnung sind. Ein Blick auf (46) lehrt also, daß in dieser Gleichung nach dem zweiten
Gesichtspunkt der Approximation nur Glieder zu berücksichtigen sind, für welche μ = ν = 4 ist. Bei Beschränkung auf
Glieder niedrigster Ordnung erhält man an Stelle von (46) zunächst die Gleichungen d²x_τ/dt² = Γ^τ_44": (i) every
Γ^τ_{μν} is 0 in the field (4); (ii) along (`gfam h`, `slowU w`), for every h, w and τ, the right side of (46) and
Γ^τ_44 have the same first-order part, −g^{τα} [44, α] of h with g^{τα} that of (4); (iii) the control: with the
velocities not scaled (u = `slowU (1, 0, 0) 1` for every ε) and h = `hX` at the origin, the right side of (46) for
τ = 1 has first-order part ½, Γ^1_44 has 0: the second point of view is used. -/
def EqGam817 : Prop :=
  (∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (μ ν τ : Fin 4) (y : Pt), Gam45 (gfam h 0) μ ν τ y = 0)
  ∧ (∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (w : Fin 3 → ℝ) (τ : Fin 4),
      HasDerivAt (fun ε => rhs46 (gfam h ε) y (slowU w ε) τ)
        (-∑ α, gup (flatMetric y) τ α * br h 3 3 α y) 0
      ∧ HasDerivAt (fun ε => Gam45 (gfam h ε) 3 3 τ y) (-∑ α, gup (flatMetric y) τ α * br h 3 3 α y) 0)
  ∧ HasDerivAt (fun ε => rhs46 (gfam hX ε) 0 (slowU ![1, 0, 0] 1) 0) (1 / 2) 0
  ∧ HasDerivAt (fun ε => Gam45 (gfam hX ε) 3 3 0 0) 0 0

/-- p. 817, the two bracket rows, "oder unter Beschränkung auf Glieder, die nach dem ersten Gesichtspunkte der
Approximation erster Ordnung sind: d²x_τ/dt² = [44, τ] (τ = 1, 2, 3), d²x₄/dt² = −[44, 4]": along (`gfam h`,
`slowU w`), for every h and w, the right side of (46) has the first-order part [44, τ] of h for τ = 1, 2, 3 and
−[44, 4] of h for τ = 4. -/
def EqBr817 : Prop :=
  ∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (w : Fin 3 → ℝ),
    (∀ τ : Fin 4, τ ≠ 3 → HasDerivAt (fun ε => rhs46 (gfam h ε) y (slowU w ε) τ) (br h 3 3 τ y) 0)
    ∧ HasDerivAt (fun ε => rhs46 (gfam h ε) y (slowU w ε) 3) (-br h 3 3 3 y) 0

/-- p. 817, (67), "Setzt man außerdem voraus, daß das Gravitationsfeld ein quasi statisches sei, … so kann man auf
der rechten Seite Ableitungen nach der Zeit neben solchen nach den örtlichen Koordinaten vernachlässigen, so daß man
erhält d²x_τ/dt² = −½ ∂g_44/∂x_τ (τ = 1, 2, 3)": (i) exactly, [44, τ] = ∂g_{4τ}/∂x₄ − ½ ∂g_44/∂x_τ for every field
and τ; (ii) where ∂h_{4τ}/∂x₄ = 0 at the point (τ = 1, 2, 3), the right side of (46) along (`gfam h`, `slowU w`) and
−½ ∂g_44/∂x_τ along `gfam h` have the same first-order part, −½ ∂h_44/∂x_τ; (iii) for τ = 4 the first-order part is
−½ ∂h_44/∂x₄, with no hypothesis. -/
def Eq67 : Prop :=
  (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (τ : Fin 4) (y : Pt),
    br g 3 3 τ y = pd (fun z => g z 3 τ) 3 y - 1 / 2 * pd (fun z => g z 3 3) τ y)
  ∧ (∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (w : Fin 3 → ℝ) (τ : Fin 4), τ ≠ 3 →
      pd (fun z => h z 3 τ) 3 y = 0 →
      HasDerivAt (fun ε => rhs46 (gfam h ε) y (slowU w ε) τ) (-(1 / 2) * pd (fun z => h z 3 3) τ y) 0
      ∧ HasDerivAt (fun ε => -(1 / 2) * pd (fun z => gfam h ε z 3 3) τ y)
          (-(1 / 2) * pd (fun z => h z 3 3) τ y) 0)
  ∧ ∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (w : Fin 3 → ℝ),
      HasDerivAt (fun ε => rhs46 (gfam h ε) y (slowU w ε) 3) (-(1 / 2) * pd (fun z => h z 3 3) 3 y) 0

/-- p. 817, "Das Merkwürdige an diesem Resultat ist, daß nur die Komponente g_44 des Fundamentaltensors allein in
erster Näherung die Bewegung des materiellen Punktes bestimmt": (i) two fields h, h′ with the same h_44 near the point
and ∂h_{4τ}/∂x₄ = ∂h′_{4τ}/∂x₄ = 0 there give the right side of (46) the same first-order part, τ = 1, 2, 3; (ii) the
control: `hT` (h_14 = h_41 = x₄, so ∂h_41/∂x₄ = 1) and the zero field both have h_44 = 0, and at the origin they give
the right side of (46) for τ = 1 the first-order parts 1 and 0: the quasi-static hypothesis is used. -/
def EqOnlyG44 : Prop :=
  (∀ (h h' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (w : Fin 3 → ℝ) (τ : Fin 4), τ ≠ 3 →
    (∀ᶠ z in nhds y, h z 3 3 = h' z 3 3) →
    pd (fun z => h z 3 τ) 3 y = 0 → pd (fun z => h' z 3 τ) 3 y = 0 →
    ∃ D, HasDerivAt (fun ε => rhs46 (gfam h ε) y (slowU w ε) τ) D 0
      ∧ HasDerivAt (fun ε => rhs46 (gfam h' ε) y (slowU w ε) τ) D 0)
  ∧ (∀ z, hT z 3 3 = 0) ∧ HasDerivAt (fun ε => rhs46 (gfam hT ε) 0 (slowU ![0, 0, 0] ε) 0) 1 0
  ∧ HasDerivAt (fun ε => rhs46 (gfam (fun _ => 0) ε) 0 (slowU ![0, 0, 0] ε) 0) 0 0

/-- p. 817, "Dabei ist zu berücksichtigen, daß der Energietensor der „Materie“ fast ausschließlich durch die Dichte ϱ
der Materie im engeren Sinne bestimmt wird, d. h. durch das zweite Glied der rechten Seite von (58) [bzw. (58a) oder
(58b)]. Bildet man die uns interessierende Näherung, so verschwinden alle Komponenten bis auf die Komponente
T_44 = ϱ = T": along the family `Tfam h p ρ w` ((58b) with the density ερ, the pressure ε²p and the velocities
`slowField w ε` in the field `gfam h ε`), the first-order part of T^α_σ is ρ for α = σ = 4 and 0 otherwise, so is that
of T_{στ}, and that of T = T^α_α is ρ. -/
def EqT817 : Prop :=
  ∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p ρ : Pt → ℝ) (w : Pt → Fin 3 → ℝ) (y : Pt),
    (∀ α σ : Fin 4, HasDerivAt (fun ε => Tfam h p ρ w ε α σ y) (Tdust ρ α σ y) 0)
    ∧ (∀ σ τ : Fin 4, HasDerivAt (fun ε => Tlow (gfam h ε) (Tfam h p ρ w ε) σ τ y) (Tdust ρ σ τ y) 0)
    ∧ HasDerivAt (fun ε => laue (Tfam h p ρ w ε) y) (ρ y) 0

/-- p. 818, the bracket row, "Auf der linken Seite von (53) ist das zweite Glied klein von zweiter Ordnung; das erste
liefert in der uns interessierenden Näherung +∂/∂x₁ [μν, 1] + ∂/∂x₂ [μν, 2] + ∂/∂x₃ [μν, 3] − ∂/∂x₄ [μν, 4]": for h with
each h_{μν} C² at the point, along `gfam h`, the left side of (53) (leg 30's `row47`) has that first-order part, with
the brackets of h, and its second term Γ^α_{μβ} Γ^β_{να} has first-order part 0. -/
def EqBr818 : Prop :=
  ∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt), (∀ a b, ContDiffAt ℝ 2 (fun z => h z a b) y) → ∀ μ ν : Fin 4,
    HasDerivAt (fun ε => row47 (gfam h ε) y μ ν)
      (pd (fun z => br h μ ν 0 z) 0 y + pd (fun z => br h μ ν 1 z) 1 y + pd (fun z => br h μ ν 2 z) 2 y
        - pd (fun z => br h μ ν 3 z) 3 y) 0
    ∧ HasDerivAt (fun ε => ∑ α, ∑ β, Gam45 (gfam h ε) μ β α y * Gam45 (gfam h ε) ν α β y) 0 0

/-- p. 818, the Δ row, "Dies liefert für μ = ν = 4 bei Weglassung von nach der Zeit differenzierten Gliedern
−½(∂²g_44/∂x₁² + ∂²g_44/∂x₂² + ∂²g_44/∂x₃²) = −½ Δg_44": for h with each h_{μν} C² at the point and no x₄-dependence
(∂h_{μν}/∂x₄ = 0 everywhere, in the sense of `pd`), along `gfam h`, the left side of (53) for μ = ν = 4 and −½ Δg_44
have the same first-order part, −½ Δh_44. -/
def EqDelta818 : Prop :=
  ∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt), (∀ a b, ContDiffAt ℝ 2 (fun z => h z a b) y) →
    (∀ (a b : Fin 4) (z : Pt), pd (fun z => h z a b) 3 z = 0) →
    HasDerivAt (fun ε => row47 (gfam h ε) y 3 3) (-(1 / 2) * lap3 (fun z => h z 3 3) y) 0
    ∧ HasDerivAt (fun ε => -(1 / 2) * lap3 (fun z => gfam h ε z 3 3) y) (-(1 / 2) * lap3 (fun z => h z 3 3) y) 0

/-- p. 818, (68), "Die letzte der Gleichungen (53) liefert also Δg_44 = ϰϱ": for h with each h_{μν} C² at the point and
no x₄-dependence (∂h_{μν}/∂x₄ = 0 everywhere, in the sense of `pd`), and the energy tensor `Tfam h p ρ w` of `EqT817`,
the row μ = ν = 4 of (53) holds in first order (its two sides, leg 30's `row47` and leg 32's `rhs53`, have the same
first-order part) exactly when Δh_44 = κρ at y. -/
def Eq68 : Prop :=
  ∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (p ρ : Pt → ℝ) (w : Pt → Fin 3 → ℝ) (κ : ℝ) (y : Pt),
    (∀ a b, ContDiffAt ℝ 2 (fun z => h z a b) y) → (∀ (a b : Fin 4) (z : Pt), pd (fun z => h z a b) 3 z = 0) →
    ((∃ D, HasDerivAt (fun ε => row47 (gfam h ε) y 3 3) D 0
        ∧ HasDerivAt (fun ε => rhs53 (gfam h ε) κ (Tfam h p ρ w ε) 3 3 y) D 0)
      ↔ lap3 (fun z => h z 3 3) y = κ * ρ y)

/-- p. 818, (68a), "Für das Gravitationspotential ergibt sich nach (67) und (68) der Ausdruck −ϰ/8π ∫ϱ dτ/r": (i) the
potential g_44/2 of (67), in first order h_44/2, satisfies Δ(h_44/2) = κρ/2 where (68) holds; (ii) for the closed
form `ballPot C ρ₀ R` of −C ∫ϱ dτ/r for a homogeneous sphere (ρ₀ ≠ 0), Δ of it is κρ₀/2 inside the sphere exactly when
C = κ/8π; (iii) outside the sphere Δ of it is 0; (iv) its two pieces agree on the surface r = R. -/
def Eq68a : Prop :=
  (∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ρ : Pt → ℝ) (κ : ℝ) (y : Pt),
    lap3 (fun z => h z 3 3) y = κ * ρ y → lap3 (fun z => h z 3 3 / 2) y = κ / 2 * ρ y)
  ∧ (∀ (C ρ₀ R κ : ℝ) (x : Pt), ρ₀ ≠ 0 → rr x < R →
      (lap3 (ballPot C ρ₀ R) x = κ / 2 * ρ₀ ↔ C = κ / (8 * Real.pi)))
  ∧ (∀ (C ρ₀ R : ℝ) (x : Pt), 0 ≤ R → R < rr x → lap3 (ballPot C ρ₀ R) x = 0)
  ∧ ∀ (C ρ₀ R : ℝ) (x : Pt), rr x = R →
      -C * (2 * Real.pi * ρ₀ * (R ^ 2 - rr x ^ 2 / 3)) = -C * (4 * Real.pi / 3 * ρ₀ * R ^ 3 / rr x)

/-- p. 818, Newton's row and (69), "während Newtons Theorie bei der von uns gewählten Zeiteinheit −K/c² ∫ϱ dτ/r
ergibt, wobei K die gewöhnlich als Gravitationskonstante bezeichnete Konstante 6,7 · 10⁻⁸ bedeutet. Durch Vergleich
ergibt sich ϰ = 8πK/c² = 1,87 · 10⁻²⁷": (i) for c ≠ 0, the prefactors of (68a) and of Newton's row agree for every value
of the integral exactly when κ = 8πK/c²; (ii) with K = 6,7 · 10⁻⁸ and 2,997 · 10¹⁰ ≤ c ≤ 3 · 10¹⁰,
1,865 · 10⁻²⁷ ≤ 8πK/c² < 1,875 · 10⁻²⁷, the printed 1,87 · 10⁻²⁷ to its figures. -/
def Eq69 : Prop :=
  (∀ κ K c : ℝ, c ≠ 0 →
    ((∀ I : ℝ, -(κ / (8 * Real.pi)) * I = -(K / c ^ 2) * I) ↔ κ = 8 * Real.pi * K / c ^ 2))
  ∧ ∀ c : ℝ, 2997 * 10 ^ 7 ≤ c → c ≤ 3 * 10 ^ 10 →
      1865 / 10 ^ 30 ≤ 8 * Real.pi * (67 / 10 ^ 9) / c ^ 2 ∧ 8 * Real.pi * (67 / 10 ^ 9) / c ^ 2 < 1875 / 10 ^ 30

/-- p. 807 (§ 16, leg 32), "der Poissonschen Gleichung Δφ = 4πκϱ", left to this leg: with κ = 8πK/c² of (69),
K ≠ 0 and c ≠ 0, the printed factor 4πκ is Newton's 4πK exactly when c² = 8π, and it is never Newton's factor in the
time unit of (68a), 4πK/c². (With Newton's K in place of κ the printed factor is 4πK by definition: no clause.) -/
def EqPoisson807 : Prop :=
  ∀ κ K c : ℝ, K ≠ 0 → c ≠ 0 → κ = 8 * Real.pi * K / c ^ 2 →
    (4 * Real.pi * κ = 4 * Real.pi * K ↔ c ^ 2 = 8 * Real.pi) ∧ 4 * Real.pi * κ ≠ 4 * Real.pi * (K / c ^ 2)

end Einstein1916.Grundlage
