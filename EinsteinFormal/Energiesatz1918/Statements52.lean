import EinsteinFormal.Energiesatz1918.Defs52

/-!
# Statements: *Der Energiesatz in der allgemeinen Relativitätstheorie* (1918), § 4 and the Nachtrag, leg 52

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1918, 448–459 (session of 16 May
1918). § 4 "Die Energie der sphärischen Welt", pp. 455–457: the row of 𝔗^ν_σ, (16)–(20), the two integrals of p. 457,
J₄, √−g, the row λ/ϰ = ρ₀/2 = 1/(R²ϰ) and (21); the "Nachtrag zur Korrektur", pp. 458–459: the line element, the two
substitutions, the rows J′_i = −J_i, the divergence row and the last sentence; as printed, with the sentences between
them quoted, in whole or in part, in the docstrings or below among what is not formalized.

* (17) and the row before it (`Eq17`), (16), (18) and the split of (19) (`Eq18`), (19a) (`Eq19a`), (20) (`Eq20`), the
  opening of p. 457 with (9) and the two integrals (`Eq9_457`), J₄ and (21) (`Eq21`).
* The Nachtrag: its line element as the sphere of radius R (`EqDs459`), the substitutions and the rows J′_i = −J_i
  (`EqSub459`), for the surface integral, the vanishing of the divergence and of its integral over every ball
  (`EqFlux459`), the energy of the world in its chart (`EqNachE459`, `EqBall459`) and the last sentence, "Auch bei
  dieser Koordinatenwahl trägt das Gravitationsfeld in diesem Falle nichts zur Energie der Welt bei", false in the
  Nachtrag's chart, with J₄ the integral of 𝔘⁴₄ over that chart (`NachLast459`).

The premises are the paper's: ϰ > 0, R > 0, and for the energy the row of p. 457, λ/ϰ = ρ₀/2 = 1/(R²ϰ) (with
footnote 1 there: (14) of the 1917 paper); for the conservation law, λR² = 1 (the same row). Every energy value of the
Nachtrag chart is stated with integrability over ℝ³, so that no value is the Bochner integral's 0 for a non-integrable
function.

Not formalized: "hauptsächlich um zu prüfen, ob wenigstens in diesem einfachsten Falle die Bedingung (9) erfüllt ist"
(an aim); "Beträchtlich mühsamer ist die Berechnung der (𝔱^ν_σ)₂" and "wie dies H. A. Lorentz gelegentlich getan hat"
(history); "deren letzte sich leicht aus einer Rechnung folgern läßt, die H. Weyl im § 28 … gegeben hat" (a source);
"Daß dies bei jeder geschlossenen Welt vom Zusammenhangstypus der sphärischen bei Verwendung von Polarkoordinaten der
hier benutzten Art der Fall sei, ist wohl wahrscheinlich, bedürfte aber noch eines besonderen Beweises" (a conjecture);
"Weitere Überlegungen … haben mich zu der Auffassung geführt, daß … Koordinaten vorzuziehen sind" and "Die Formulierung
erscheint natürlicher wegen der Symmetrie in den drei räumlichen Koordinaten" (judgements); footnote 1 of p. 459 (the
quasi-spherical world "wird … zulassen", a prediction). Stated in other legs: the tensor character of the 𝔘^ν_σ for
linear substitutions, on which "wie im Texte" rests (§ 3, p. 454; leg 53's `EqDiag`, leg 55's `EqLin`), and the
equivalence of (19) with (20) of the 1916 paper (leg 51's `Eq1918`).
-/

namespace Einstein1918.Energiesatz

open Matrix Finset MeasureTheory Filter Topology
open Einstein1915.Nov4 (Pt pd)
open Einstein1916.Grundlage (sqrtg)

/-- The row of p. 456 and (17): "Die Formel 𝔗^ν_σ = √−g g_σα (dx_α/ds)(dx_ν/ds) ρ₀ liefert in unserem Falle für die
𝔗^ν_σ die Komponenten" (17), for (7) and for the line element of the Nachtrag, matter at rest; and dx/ds = (0, 0, 0, 1)
is the unit velocity of rest there, g_μν u^μ u^ν = 1. -/
def Eq17 : Prop :=
  (∀ (R ρ₀ : ℝ) (x : Pt) (σ ν : Fin 4), Tfr (gPol R) uRest ρ₀ ν σ x = arr17 ρ₀ (sqrtg (gPol R) x) σ ν) ∧
  (∀ (R ρ₀ : ℝ) (x : Pt) (σ ν : Fin 4), Tfr (gNach R) uRest ρ₀ ν σ x = arr17 ρ₀ (sqrtg (gNach R) x) σ ν) ∧
  (∀ (R : ℝ) (x : Pt), ∑ μ, ∑ ν, gPol R x μ ν * uRest μ * uRest ν = 1) ∧
  (∀ (R : ℝ) (x : Pt), ∑ μ, ∑ ν, gNach R x μ ν * uRest μ * uRest ν = 1)

/-- (18), p. 456, "ϰ(𝔱^ν_σ)₁ = " the array λ√−g δ^ν_σ, for every field; and (19) splits as (16) says, 𝔱^ν_σ =
(𝔱^ν_σ)₁ + (𝔱^ν_σ)₂. -/
def Eq18 : Prop :=
  (∀ (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (σ ν : Fin 4), κ ≠ 0 →
    κ * t1 κ lam g ν σ y = arr18 lam (sqrtg g y) σ ν) ∧
  (∀ (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (ν σ : Fin 4),
    t19 κ lam g ν σ y = t1 κ lam g ν σ y + t2 κ g ν σ y)

/-- (19a), p. 456, "∂𝔊*/∂𝔤^{μν}_α = (1/2ϰ)({μβ, β} δ^α_ν + {νβ, β} δ^α_μ) − (1/ϰ){μν, α}": (A) 𝔊* as a function of the
𝔤^{μν} and the 𝔤^{μν}_α has, for ϰ ≠ 0, at every jet with 𝔤^{μν} symmetric, |𝔤^{μν}| < 0 and the 𝔤^{μν}_α symmetric in
μ, ν, as its derivative along every symmetric variation E of the 𝔤^{μν}_α the right side contracted with E; (B) along a
field (C¹ entries, symmetric, g < 0 on an open set) that function and the right side are 𝔊* and (19a)'s right side at
the field, so that (19) with (19a) substituted (`t19`) is (19). -/
def Eq19a : Prop :=
  (∀ (κ lam : ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ) (B E : Fin 4 → Fin 4 → Fin 4 → ℝ), κ ≠ 0 → A.det < 0 →
    (∀ μ ν, A μ ν = A ν μ) → (∀ α μ ν, B α μ ν = B α ν μ) → (∀ α μ ν, E α μ ν = E α ν μ) →
    HasDerivAt (fun ε : ℝ => GsJ κ lam A (fun α μ ν => B α μ ν + ε * E α μ ν))
      (∑ α, ∑ μ, ∑ ν, rhs19aJ κ A B μ ν α * E α μ ν) 0) ∧
  (∀ (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt), IsOpen U → y ∈ U →
    (∀ μ ν, ContDiffOn ℝ 1 (fun z => g z μ ν) U) → (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) →
    (∀ z ∈ U, (g z).det < 0) →
    (∀ μ ν, gfM g y μ ν = gfM g y ν μ) ∧ (gfM g y).det < 0 ∧ (∀ α μ ν, gfdJ g y α μ ν = gfdJ g y α ν μ) ∧
    GsJ κ lam (gfM g y) (gfdJ g y) = Gstar κ lam g y ∧
    ∀ μ ν α, rhs19aJ κ (gfM g y) (gfdJ g y) μ ν α = dG19a κ g y μ ν α)

/-- (20), p. 456, for (7) on the open coordinate region of (8): "(ϰ/R)(𝔱^ν_σ)₂ = " the array, "wobei jede Kolonne zu
einem Wert von ν, jede Zeile zu einem Wert von σ gehört", all sixteen entries; with √−g = R³ sin²ϑ₁ sin ϑ₂ (p. 457),
and the 𝔘^ν_σ of (16) the arrays (17), (18), (20) assembled, "Aus (17), (18) und (20) folgen mit Rücksicht auf (16)
die Energiekomponenten 𝔘^ν_σ". -/
def Eq20 : Prop :=
  ∀ (κ lam ρ₀ R : ℝ) (x : Pt), 0 < R → κ ≠ 0 → 0 < x 0 → x 0 < Real.pi → 0 < x 1 → x 1 < Real.pi →
    sqrtg (gPol R) x = sgPol R x ∧
    (∀ σ ν, κ / R * t2 κ (gPol R) ν σ x = arr20 x σ ν) ∧
    (∀ σ ν, U16 κ lam ρ₀ (gPol R) uRest ν σ x = Upol κ lam ρ₀ R x σ ν)

/-- The opening of p. 457: "Die Bedingungen (9) sind für alle Komponenten außer für die Komponente 𝔘¹₁ erfüllt; diese
Ausnahme liegt darin, daß (𝔱¹₁)₂ für ϑ₁ = 0 und ϑ₁ = π nicht verschwindet. Trotzdem verschwindet, wie man sieht, das
Integral ∫_{ϑ₁=0}^{ϑ₁=π} ∂𝔘¹₁/∂ϑ₁ dϑ₁, weil cos²ϑ₁ sin ϑ₂ für ϑ₁ = 0 und ϑ₁ = π denselben Wert hat. In dem von uns
betrachteten speziellen Falle verschwindet also in der Tat die Integrale ∫(∂𝔘¹_σ/∂x₁ + ∂𝔘²_σ/∂x₂ + ∂𝔘³_σ/∂x₃)
dx₁dx₂dx₃". (9) is read on the arrays (17), (18), (20), the values at the boundary of (8) (where g = 0) of the
𝔘^ν_σ of the open region (`Eq20`); the integrals are those of the field, over (8), the first with its integrand
integrable; the special case has λR² = 1 (the row of p. 457). There the spatial divergence and ∂𝔘^ν_σ/∂x_ν vanish at
every point of the open region, so the second integral is that of a function vanishing almost everywhere. -/
def Eq9_457 : Prop :=
  ∀ (κ lam ρ₀ R : ℝ), 0 < R → κ ≠ 0 →
    (∀ x : Pt, (x 0 = 0 ∨ x 0 = Real.pi) → ∀ σ : Fin 4, σ ≠ 0 → Upol κ lam ρ₀ R x σ 0 = 0) ∧
    (∀ x : Pt, (x 1 = 0 ∨ x 1 = Real.pi) → ∀ σ : Fin 4, Upol κ lam ρ₀ R x σ 1 = 0) ∧
    (∀ x : Pt, (x 0 = 0 ∨ x 0 = Real.pi) → R / κ * arr20 x 0 0 = R * Real.sin (x 1) / κ ∧
      Upol κ lam ρ₀ R x 0 0 = R * Real.sin (x 1) / κ ∧ (0 < x 1 → x 1 < Real.pi → Upol κ lam ρ₀ R x 0 0 ≠ 0)) ∧
    (∀ b : ℝ, Real.cos 0 ^ 2 * Real.sin b = Real.cos Real.pi ^ 2 * Real.sin b) ∧
    (∀ b c t : ℝ, 0 < b → b < Real.pi →
      IntervalIntegrable (fun a => pd (fun z => U16 κ lam ρ₀ (gPol R) uRest 0 0 z) 0 ![a, b, c, t]) volume 0 Real.pi ∧
      ∫ a in (0 : ℝ)..Real.pi, pd (fun z => U16 κ lam ρ₀ (gPol R) uRest 0 0 z) 0 ![a, b, c, t] = 0) ∧
    (lam * R ^ 2 = 1 →
      (∀ (x : Pt) (σ : Fin 4), 0 < x 0 → x 0 < Real.pi → 0 < x 1 → x 1 < Real.pi →
        ∑ ν, pd (fun z => U16 κ lam ρ₀ (gPol R) uRest ν σ z) ν x = 0 ∧
        pd (fun z => U16 κ lam ρ₀ (gPol R) uRest 0 σ z) 0 x + pd (fun z => U16 κ lam ρ₀ (gPol R) uRest 1 σ z) 1 x
          + pd (fun z => U16 κ lam ρ₀ (gPol R) uRest 2 σ z) 2 x = 0) ∧
      ∀ (σ : Fin 4) (t : ℝ),
        Ipol (fun z => pd (fun z' => U16 κ lam ρ₀ (gPol R) uRest 0 σ z') 0 z
          + pd (fun z' => U16 κ lam ρ₀ (gPol R) uRest 1 σ z') 1 z
          + pd (fun z' => U16 κ lam ρ₀ (gPol R) uRest 2 σ z') 2 z) t = 0)

/-- J₄ and (21), p. 457: "Die Gesamtenergie J₄ der von uns betrachteten statischen Welt ist J₄ = ∫(ρ₀√−g + (λ/ϰ)√−g −
(R/ϰ) cos²ϑ₁ sin ϑ₂) dϑ₁dϑ₂dϑ₃. Dabei ist √−g = R³ sin²ϑ₁ sin ϑ₂ und λ/ϰ = ρ₀/2 = 1/(R²ϰ). Ist V = 2π²R³ das Volumen der
sphärischen Welt, so ergibt sich also J₄ = ρ₀V. Die Gravitation liefert also in diesem Falle zu der Gesamtenergie
keinen Beitrag." The integrand of the field is the printed one on the open region of (8); with the row, J₄ = ρ₀V, the
matter gives ρ₀V, 𝔱⁴₄ (the λ-term counted with the field, as in (16)) gives 0, and (𝔱⁴₄)₂ alone gives −½ρ₀V: the
last sentence holds when "Gravitation" includes the λ-term. -/
def Eq21 : Prop :=
  ∀ (κ lam ρ₀ R t : ℝ), 0 < R → 0 < κ →
    (∀ x : Pt, 0 < x 0 → x 0 < Real.pi → 0 < x 1 → x 1 < Real.pi →
      U16 κ lam ρ₀ (gPol R) uRest 3 3 x
        = ρ₀ * sqrtg (gPol R) x + lam / κ * sqrtg (gPol R) x - R / κ * Real.cos (x 0) ^ 2 * Real.sin (x 1)) ∧
    J4pol κ lam ρ₀ R t
      = Ipol (fun x => ρ₀ * sgPol R x + lam / κ * sgPol R x - R / κ * Real.cos (x 0) ^ 2 * Real.sin (x 1)) t ∧
    (lam / κ = ρ₀ / 2 → ρ₀ / 2 = 1 / (R ^ 2 * κ) →
      J4pol κ lam ρ₀ R t = ρ₀ * (2 * Real.pi ^ 2 * R ^ 3) ∧
      Ipol (Tfr (gPol R) uRest ρ₀ 3 3) t = ρ₀ * (2 * Real.pi ^ 2 * R ^ 3) ∧
      Ipol (t19 κ lam (gPol R) 3 3) t = 0 ∧
      Ipol (t2 κ (gPol R) 3 3) t = -(1 / 2) * (ρ₀ * (2 * Real.pi ^ 2 * R ^ 3)))

/-- The line element of the Nachtrag, p. 459: "Koordinaten …, welche man durch stereographische Projektion der Sphäre
auf eine (dreidimensionale) Hyperebene erhält … Die scheinbare, der Koordinatenwahl zuzuschreibende Singularität ist
dann ins Räumlich-Unendliche verlegt." The map `stPhi R` takes ℝ³ one-to-one onto the sphere of radius R of (7) without
the centre of projection, which it approaches at infinity; the length it induces is that of the line element,
(dx₁² + dx₂² + dx₃²)/[1 + (x₁² + x₂² + x₃²)/4R²]²; and that line element is regular (|g_μν| ≠ 0) at every point. -/
def EqDs459 : Prop :=
  ∀ R : ℝ, 0 < R →
    (∀ ξ, sq4 (stPhi R ξ) = R ^ 2) ∧ (∀ ξ, stPhi R ξ ≠ pole R) ∧ Function.Injective (stPhi R) ∧
    (∀ u : Fin 4 → ℝ, sq4 u = R ^ 2 → u ≠ pole R → ∃ ξ, stPhi R ξ = u) ∧
    Tendsto (stPhi R) (cocompact (Fin 3 → ℝ)) (𝓝 (pole R)) ∧
    (∀ ξ v : Fin 3 → ℝ, sq4 (fderiv ℝ (stPhi R) ξ v) = (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) / wN R (pt3 ξ 0) ^ 2) ∧
    (∀ x : Pt, (gNach R x).det ≠ 0)

/-- The substitutions of p. 459 and the rows after them: "da man unmittelbar sieht, daß die räumlichen Substitutionen
x′₁ = −x₁, x′₂ = −x₂, x′₃ = x₃ und x′₁ = x₁, x′₂ = −x₂, x′₃ = −x₃ durch stetige Koordinatenänderung (Drehung des
Koordinatensystems) zu erzielen sind, woraus wie im Texte die Gleichungen J′₁ = −J₁, J′₂ = −J₂, J′₃ = −J₃ folgen."
Each substitution ends a continuous path of rotations from the identity, and each rotation carries the line element of
the Nachtrag into itself (g′ = Mᵀ g(Mx′) M = g). For uniform matter at rest 𝔘⁴_i = 0 (i = 1, 2, 3) at every point, so
J_i = 0, and J′_i = −J_i holds; the general route "wie im Texte" (the tensor character of the 𝔘^ν_σ) is § 3's. -/
def EqSub459 : Prop :=
  (rotA 1 = subA ∧ rotB 1 = subB ∧ rotA 0 = 1 ∧ rotB 0 = 1 ∧ Continuous rotA ∧ Continuous rotB) ∧
  (∀ t : ℝ, (rotA t)ᵀ * rotA t = 1 ∧ (rotB t)ᵀ * rotB t = 1) ∧
  (∀ (R t : ℝ) (x : Pt), (ext4 (rotA t))ᵀ * gNach R (ext4 (rotA t) *ᵥ x) * ext4 (rotA t) = gNach R x) ∧
  (∀ (R t : ℝ) (x : Pt), (ext4 (rotB t))ᵀ * gNach R (ext4 (rotB t) *ᵥ x) * ext4 (rotB t) = gNach R x) ∧
  (∀ (κ lam ρ₀ R : ℝ) (x : Pt) (i : Fin 4), 0 < R → i ≠ 3 → U16 κ lam ρ₀ (gNach R) uRest 3 i x = 0) ∧
  (∀ (κ lam ρ₀ R t : ℝ) (i : Fin 4), 0 < R → i ≠ 3 → JN Set.univ (U16 κ lam ρ₀ (gNach R) uRest 3 i) t = 0)

/-- The surface integral of the Nachtrag, p. 459: "Durch Ausrechnung der 𝔘^ν_σ habe ich mich überzeugt, daß das
Flächenintegral über eine den Koordinatenursprung einschließende »unendlich ferne« Kugel, welches bei der räumlichen
Integration der ersten drei Glieder des Ausdruckes ∂𝔘¹_σ/∂x₁ + ∂𝔘²_σ/∂x₂ + ∂𝔘³_σ/∂x₃ + ∂𝔘⁴_σ/∂x₄ auftritt, verschwindet
(wenigstens in dem Spezialfall gleichmäßig verteilter Materie)." For the line element of the Nachtrag with λR² = 1:
∂𝔘^ν_σ/∂x_ν = 0 and the sum of the first three terms vanishes at every point, so its integral over every ball is 0; that
this integral is the surface integral over the ball's boundary (the divergence theorem) is not stated. -/
def EqFlux459 : Prop :=
  ∀ (κ lam ρ₀ R : ℝ), 0 < R → κ ≠ 0 → lam * R ^ 2 = 1 →
    (∀ (x : Pt) (σ : Fin 4), ∑ ν, pd (fun z => U16 κ lam ρ₀ (gNach R) uRest ν σ z) ν x = 0) ∧
    (∀ (x : Pt) (σ : Fin 4),
      pd (fun z => U16 κ lam ρ₀ (gNach R) uRest 0 σ z) 0 x + pd (fun z => U16 κ lam ρ₀ (gNach R) uRest 1 σ z) 1 x
        + pd (fun z => U16 κ lam ρ₀ (gNach R) uRest 2 σ z) 2 x = 0) ∧
    (∀ (σ : Fin 4) (r t : ℝ), 0 < r →
      JN (ball3 r) (fun z => pd (fun z' => U16 κ lam ρ₀ (gNach R) uRest 0 σ z') 0 z
        + pd (fun z' => U16 κ lam ρ₀ (gNach R) uRest 1 σ z') 1 z
        + pd (fun z' => U16 κ lam ρ₀ (gNach R) uRest 2 σ z') 2 z) t = 0)

/-- The energy of the world in the chart of the Nachtrag (not printed; computed with the paper's own 𝔊*, (16), (19)
and the row of p. 457): every part of 𝔘⁴₄ is integrable over ℝ³, and the matter gives ρ₀V, the λ-term ½ρ₀V, the
(𝔱⁴₄)₂ −(3/2)ρ₀V, so J₄ = 0. -/
def EqNachE459 : Prop :=
  ∀ (κ lam ρ₀ R t : ℝ), 0 < R → 0 < κ → lam / κ = ρ₀ / 2 → ρ₀ / 2 = 1 / (R ^ 2 * κ) →
    Integrable (fun ξ => Tfr (gNach R) uRest ρ₀ 3 3 (pt3 ξ t)) ∧
    JN Set.univ (Tfr (gNach R) uRest ρ₀ 3 3) t = ρ₀ * (2 * Real.pi ^ 2 * R ^ 3) ∧
    Integrable (fun ξ => t1 κ lam (gNach R) 3 3 (pt3 ξ t)) ∧
    JN Set.univ (t1 κ lam (gNach R) 3 3) t = 1 / 2 * (ρ₀ * (2 * Real.pi ^ 2 * R ^ 3)) ∧
    Integrable (fun ξ => t2 κ (gNach R) 3 3 (pt3 ξ t)) ∧
    JN Set.univ (t2 κ (gNach R) 3 3) t = -(3 / 2) * (ρ₀ * (2 * Real.pi ^ 2 * R ^ 3)) ∧
    Integrable (fun ξ => U16 κ lam ρ₀ (gNach R) uRest 3 3 (pt3 ξ t)) ∧
    JN Set.univ (U16 κ lam ρ₀ (gNach R) uRest 3 3) t = 0

/-- The energy inside the ball x₁² + x₂² + x₃² < r² in the chart of the Nachtrag (not printed): 64πR²r³/(ϰ(4R² + r²)²),
which tends to 0 as the ball grows to the "unendlich ferne Kugel". -/
def EqBall459 : Prop :=
  ∀ (κ lam ρ₀ R t : ℝ), 0 < R → 0 < κ → lam / κ = ρ₀ / 2 → ρ₀ / 2 = 1 / (R ^ 2 * κ) →
    (∀ r : ℝ, 0 < r →
      JN (ball3 r) (U16 κ lam ρ₀ (gNach R) uRest 3 3) t = 64 * Real.pi * R ^ 2 * r ^ 3 / (κ * (4 * R ^ 2 + r ^ 2) ^ 2)) ∧
    Tendsto (fun r => JN (ball3 r) (U16 κ lam ρ₀ (gNach R) uRest 3 3) t) atTop (𝓝 0)

/-- The last sentence of the Nachtrag, p. 459, false in the Nachtrag's chart, with J₄ the integral of 𝔘⁴₄ over that
chart: "Auch bei dieser Koordinatenwahl trägt das Gravitationsfeld in diesem Falle nichts zur Energie der Welt bei." In
the chart of the Nachtrag, with the paper's premises, ρ₀V > 0; the field's part of J₄, ∫𝔱⁴₄ with the λ-term counted in 𝔱
as in (16) and (21), is −ρ₀V ≠ 0; the part of the (𝔱⁴₄)₂ alone is not 0 (its value, −(3/2)ρ₀V, is in `EqNachE459`); so
J₄ ≠ ρ₀V. Each integrand is integrable over ℝ³. The reading J₄ = ρ₀V independent of the chart, by p. 455, is not covered
by this Prop; `two_charts` puts the two charts side by side for it. -/
def NachLast459 : Prop :=
  ∀ (κ lam ρ₀ R t : ℝ), 0 < R → 0 < κ → lam / κ = ρ₀ / 2 → ρ₀ / 2 = 1 / (R ^ 2 * κ) →
    0 < ρ₀ * (2 * Real.pi ^ 2 * R ^ 3) ∧
    Integrable (fun ξ => t19 κ lam (gNach R) 3 3 (pt3 ξ t)) ∧
    JN Set.univ (t19 κ lam (gNach R) 3 3) t = -(ρ₀ * (2 * Real.pi ^ 2 * R ^ 3)) ∧
    JN Set.univ (t19 κ lam (gNach R) 3 3) t ≠ 0 ∧
    Integrable (fun ξ => t2 κ (gNach R) 3 3 (pt3 ξ t)) ∧
    JN Set.univ (t2 κ (gNach R) 3 3) t ≠ 0 ∧
    Integrable (fun ξ => U16 κ lam ρ₀ (gNach R) uRest 3 3 (pt3 ξ t)) ∧
    JN Set.univ (U16 κ lam ρ₀ (gNach R) uRest 3 3) t ≠ ρ₀ * (2 * Real.pi ^ 2 * R ^ 3)

end Einstein1918.Energiesatz
