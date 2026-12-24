import EinsteinFormal.Energiesatz1918.Defs53

/-!
# Statements: *Der Energiesatz in der allgemeinen Relativitätstheorie* (1918), §§ 2–3, leg 53

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1918, 448–459 (session of 16 May
1918). § 2 "Inwiefern sind Energie und Impuls von der Wahl der Koordinaten unabhängig?", pp. 450–452: (3), (4), the row
(J′_σ)₁ = (J′_σ)₂, (5) and the sentence after it; § 3 "Der Integralsatz für die geschlossene Welt", pp. 452–455: the
»Randbedingung«, the theorem of p. 453 with its footnote 2, (10), the rows 𝔘⁴′₁ = −𝔘⁴₁, 𝔘⁴′₂ = −𝔘⁴₂, (11), (12), (10a),
the sphere, (13)–(15) and the last sentence of § 3; as printed.

* The integral law: (3) from (1) and the »Randbedingung« (`Eq3`, with § 2's route to that condition, "Da an den
  Grenzen dieses Bereiches alle 𝔘^ν_σ verschwinden"), (4) (`Eq4`), the transition K″ with (5) (`Eq5`), on the level
  of the complexes; what "ohne Verletzung der Stetigkeit … zusammenfällt" gives for the 𝔱 (`EqLocal`); footnote 2 of
  p. 453 on the level of the fields (`EqFn453`).
* The momentum: the tensor character "für lineare Substitutionen", **narrowed** to the substitutions x′_μ = ε_μ x_μ +
  b_μ with ε_μ = ±1, which cover (10), (10a) and the substitutions of the Nachtrag (`EqDiag`); general linear
  substitutions, and so § 2's Lorentz group and (6), are in leg 55 (`EqLin`, `EqVec451`, `Eq6`); the rows after (10) and
  (11) (`Eq11`); the sphere, (13)–(15) and the rotations (`EqSph454`); J₁ = J₂ = J₃ = 0 as the print derives it,
  conditional on a transition chart meeting the »Randbedingung«, and for the exact sphere directly (`EqMom455`).
* The **deviation**: the last sentence of § 3, p. 455, "der Wert der Gesamtenergie ist von der Zeit und von der
  Koordinatenwahl unabhängig", which carries no footnote, **read as a property of each chart separately**, every chart
  that meets the »Randbedingung« giving the same J_σ: the chart (7) and the chart of the Nachtrag, charts of one world,
  both meet `IntLaw` with every integrability conjunct, and give J₄ = ρ₀V and J₄ = 0 (`Eq453main`). The main text of p.
  453, "Für eine geschlossene Welt vom sphärischen Zusammenhangstypus sind die J_σ unabhängig von der besonderen
  Koordinatenwahl, wenn nur die »Randbedingung« gewahrt bleibt", carries the mark of footnote 2 ("gewahrt bleibt²"),
  whose "Exakt liefert hier …" gives its exact form, a single transition chart that meets the condition: `EqFn453`,
  which holds. Its each-chart reading, refuted by the same Prop, is one the paper itself sets aside. The footnote is
  stated on one spatial domain Ω; the two charts live on different domains (the box (8), all of ℝ³), so these statements
  say nothing about a transition between those two charts.

The hypotheses of the integral law are one predicate, `IntLaw` (Defs53): (1) at every point of Ω × I, the
»Randbedingung« with its integrand integrable, and the integrability and domination that differentiation under the
integral needs. For a C¹ complex vanishing outside a bounded region B (§ 2's systems) and a bounded I the last holds;
that is a remark, not a declaration: `IntLaw` carries the conditions as hypotheses.

Not formalized in this leg (where a leg is named, it states the item under its own hypotheses, or cases of it): (1)
for every solution of the field equations, the premise of § 2 ("Der im folgenden gegebene Beweis beruht im
wesentlichen nur darauf, daß die Gleichung (1) für jede beliebige Wahl der Koordinaten gilt"; leg 51's `Eq1918`, for ϰ
≠ 0 and C³ fields with (7) of the 1916 Hamilton paper; leg 52, for the two charts); (2) (leg 51); the unnumbered row
of p. 449 and "deren linke Seite eine Divergenz im Sinne des absoluten Differentialkalküls ist" (the *Grundlage*'s
(57a) times √−g, leg 34); the coordinates of § 2 ("alle Linienelemente (0, 0, 0, dx₄) zeitartig", the galilean region
outside B), which enter only through `IntLaw` on a fixed Ω; "Bezüglich dieser Gruppe haben die 𝔘^ν_σ Tensorcharakter,
und es läßt sich nach den Methoden der speziellen Relativitätstheorie dartun, daß (J_σ) ein Vierervektor ist" and (6)
(general linear substitutions and a four-dimensional divergence theorem; leg 55's `EqLin`, `EqVec451`, `Eq6`); the
empty B of pp. 451–452 ("die verschiedensten Energieverteilungen …, die allerdings alle das Integral 0 liefern"; leg
54's `EqEmpty451`); "So kommen wir … dazu, einem Integral mehr Realitätswert zuzumessen als seinen Differentialen" (a
judgement); § 3's prose on the quasi-spherical and quasi-elliptic worlds and its footnote 2 of p. 452 (judgements),
except "Aber es gibt kein Koordinatensystem, das sich überall regulär verhält" (leg 53c, for the sphere) and that with
the λ-term "kann ein materiefreier Teil der Welt sich nicht »galileisch« verhalten" (`Eq13a` of leg 50, its last
clause); p. 448, that in special relativity the differential law is "jenen aus der Erfahrung abstrahierten
Integralsätzen gleichwertig" (`Eq3` has one direction, under `IntLaw`); p. 449, that no integral equations correspond
to the covariant divergence equation, with the examples of the planets and of the centre of gravity; p. 450, that the
densities vanish outside B in general "nur dann" if the g_μν are constant there, that inside B "gibt es kein
»Galileisches Koordinatensystem«", and that continuous joining is the only restriction inside B; "Wie oben, läßt sich
auch hier beweisen, daß die J_σ für alle Koordinatensysteme den gleichen Wert haben, welche durch stetige Deformation
aus dem zuerst benutzten zu gewinnen sind" as a path of charts (its exact form is footnote 2); the »Randbedingung« for
the rotating transition of (10), (10a), which the print leaves open ("abgesehen vom Nachweis für die Erfüllung der
»Randbedingung«", p. 455). -/

namespace Einstein1918.Energiesatz

open Matrix Finset MeasureTheory Filter Topology
open Einstein1915.Nov4 (Pt pd)
open Einstein1916.Grundlage (sqrtg)

/-- (3), p. 450, "Die Integralsätze der Erhaltung des Impulses und der Energie ergeben sich aus (1) durch Integration
dieser Gleichung nach x₁, x₂, x₃ über den Bereich B. Da an den Grenzen dieses Bereiches alle 𝔘^ν_σ verschwinden, erhält
man d/dx₄[∫𝔘⁴_σ dx₁dx₂dx₃] = 0": (i) under `IntLaw` on Ω × I (Ω measurable, I open), J_σ has derivative 0 at every time
of I; (ii) the »Randbedingung« on all of ℝ³ at the time t, for 𝔘ⁱ_σ (i = 1, 2, 3) differentiable on the slice, whose
slice functions and ∂𝔘ⁱ_σ/∂xᵢ are integrable (as for a C¹ 𝔘 vanishing outside a bounded B). -/
def Eq3 : Prop :=
  (∀ (U : Fin 4 → Fin 4 → Pt → ℝ) (Ω : Set (Fin 3 → ℝ)) (I : Set ℝ) (σ : Fin 4), MeasurableSet Ω → IsOpen I →
    IntLaw U Ω I σ → ∀ t ∈ I, HasDerivAt (Jsig U Ω σ) 0 t) ∧
  (∀ (U : Fin 4 → Fin 4 → Pt → ℝ) (σ : Fin 4) (t : ℝ),
    (∀ (i : Fin 3) (ξ : Fin 3 → ℝ), DifferentiableAt ℝ (U (Fin.castSucc i) σ) (pt3 ξ t)) →
    (∀ i : Fin 3, Integrable (fun ξ => U (Fin.castSucc i) σ (pt3 ξ t))) →
    (∀ i : Fin 3, Integrable (fun ξ => pd (U (Fin.castSucc i) σ) (Fin.castSucc i) (pt3 ξ t))) →
    Rand U Set.univ σ t)

/-- (4), p. 451, "Durch Integration von (3) zwischen x₄ = t₁ und x₄ = t₂ erhält man zunächst für ein Koordinatensystem
K: (J_σ)₁ = (J_σ)₂": under `IntLaw` on Ω × I with I open and preconnected, J_σ takes one value at all times of I. -/
def Eq4 : Prop :=
  ∀ (U : Fin 4 → Fin 4 → Pt → ℝ) (Ω : Set (Fin 3 → ℝ)) (I : Set ℝ) (σ : Fin 4), MeasurableSet Ω → IsOpen I →
    IsPreconnected I → IntLaw U Ω I σ → ∀ t₁ ∈ I, ∀ t₂ ∈ I, Jsig U Ω σ t₁ = Jsig U Ω σ t₂

/-- The row (J′_σ)₁ = (J′_σ)₂, (5) and the sentence after it, p. 451: "Wir konstruieren nun ein drittes
Koordinatensystem K″ von der betrachteten Art, welches ohne Verletzung der Stetigkeit in der Umgebung des Schnittes x₄ =
t₁ mit K und in der Umgebung des Schnittes x′₄ = t′₂ mit K′ zusammenfällt. Die Integration von (3) zwischen diesen
Schnitten liefert dann (J_σ)₁ = (J′_σ)₂. Aus den drei Beziehungen folgt, daß J_σ von der Koordinatenwahl innerhalb B
unabhängig ist", for the complexes: (i) if U″ meets `IntLaw` on Ω × I″ (I″ open, preconnected, containing t₁ and t′₂)
and its 𝔘⁴_σ equals U's on the slice t₁ and U′'s on the slice t′₂, then J_σ(U, t₁) = J_σ(U′, t′₂); (ii) with U and U′
meeting `IntLaw` on their own intervals, J_σ(U, t) = J_σ(U′, t′) for all their times. -/
def Eq5 : Prop :=
  (∀ (U U' U'' : Fin 4 → Fin 4 → Pt → ℝ) (Ω : Set (Fin 3 → ℝ)) (I'' : Set ℝ) (σ : Fin 4) (t₁ t₂' : ℝ),
    MeasurableSet Ω → IsOpen I'' → IsPreconnected I'' → t₁ ∈ I'' → t₂' ∈ I'' → IntLaw U'' Ω I'' σ →
    (∀ ξ ∈ Ω, U'' 3 σ (pt3 ξ t₁) = U 3 σ (pt3 ξ t₁)) → (∀ ξ ∈ Ω, U'' 3 σ (pt3 ξ t₂') = U' 3 σ (pt3 ξ t₂')) →
    Jsig U Ω σ t₁ = Jsig U' Ω σ t₂') ∧
  (∀ (U U' U'' : Fin 4 → Fin 4 → Pt → ℝ) (Ω : Set (Fin 3 → ℝ)) (I I' I'' : Set ℝ) (σ : Fin 4) (t₁ t₂' : ℝ),
    MeasurableSet Ω → IsOpen I → IsPreconnected I → IsOpen I' → IsPreconnected I' → IsOpen I'' →
    IsPreconnected I'' → t₁ ∈ I → t₂' ∈ I' → t₁ ∈ I'' → t₂' ∈ I'' →
    IntLaw U Ω I σ → IntLaw U' Ω I' σ → IntLaw U'' Ω I'' σ →
    (∀ ξ ∈ Ω, U'' 3 σ (pt3 ξ t₁) = U 3 σ (pt3 ξ t₁)) → (∀ ξ ∈ Ω, U'' 3 σ (pt3 ξ t₂') = U' 3 σ (pt3 ξ t₂')) →
    ∀ t ∈ I, ∀ t' ∈ I', Jsig U Ω σ t = Jsig U' Ω σ t')

/-- What "ohne Verletzung der Stetigkeit in der Umgebung des Schnittes … mit K … zusammenfällt" (p. 451) gives: the
(𝔱^ν_σ)₁ and (𝔱^ν_σ)₂ of a field at y depend only on the field near y, and so does 𝔗^ν_σ of (17)'s row (by its
definition it depends only on the field's value at y; that is not stated). -/
def EqLocal : Prop :=
  ∀ (κ lam : ℝ) (g g'' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt), g'' =ᶠ[𝓝 y] g → ∀ ν σ : Fin 4,
    t1 κ lam g'' ν σ y = t1 κ lam g ν σ y ∧ t2 κ g'' ν σ y = t2 κ g ν σ y ∧
    ∀ (u : Fin 4 → ℝ) (ρ₀ : ℝ), Tfr g'' u ρ₀ ν σ y = Tfr g u ρ₀ ν σ y

/-- Footnote 2 of p. 453: "Exakt liefert hier die Überlegung des § 2 folgendes Ergebnis. Sind K und K′ zwei
Koordinatensysteme, x₄ = konst. und x′₄ = konst. zwei zu diesen gehörige räumliche Schnitte, J_σ und J′_σ die zu
diesen gehörigen Werte von J_σ, so sind J_σ und J′_σ stets einander gleich, wenn es zwischen K und K′ einen die
»Randbedingung« wahrenden stetigen Übergang gibt." For fields g, g′ with matter densities T, T′ on the spatial domain
Ω and a transition field g″ with T″: if g″ = g near every point of the slice t₁ over Ω and T″ = T on it, g″ = g′ near
every point of the slice t′₂ and T″ = T′ on it, and the complex of g″ meets `IntLaw` on Ω × I″ (I″ open, preconnected,
containing t₁ and t′₂), then J_σ = J′_σ. -/
def EqFn453 : Prop :=
  ∀ (κ lam : ℝ) (g g' g'' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T T' T'' : Fin 4 → Fin 4 → Pt → ℝ)
    (Ω : Set (Fin 3 → ℝ)) (I'' : Set ℝ) (σ : Fin 4) (t₁ t₂' : ℝ),
    MeasurableSet Ω → IsOpen I'' → IsPreconnected I'' → t₁ ∈ I'' → t₂' ∈ I'' →
    (∀ ξ ∈ Ω, g'' =ᶠ[𝓝 (pt3 ξ t₁)] g ∧ T'' 3 σ (pt3 ξ t₁) = T 3 σ (pt3 ξ t₁)) →
    (∀ ξ ∈ Ω, g'' =ᶠ[𝓝 (pt3 ξ t₂')] g' ∧ T'' 3 σ (pt3 ξ t₂') = T' 3 σ (pt3 ξ t₂')) →
    IntLaw (Ucx κ lam g'' T'') Ω I'' σ →
    Jsig (Ucx κ lam g T) Ω σ t₁ = Jsig (Ucx κ lam g' T') Ω σ t₂'

/-- "Da die 𝔘^ν_σ für lineare Substitutionen Tensorcharakter haben" (p. 454), for the substitutions x′_μ = ε_μ x_μ +
b_μ with ε_μ = ±1 only (which include (10), (10a) and the substitutions of p. 459): for every field g, every matter
array T and every velocity u, √−g′ = √−g, and (𝔱^ν_σ)₁, (𝔱^ν_σ)₂, 𝔗^ν_σ of (17)'s row (with dx′/ds = ε dx/ds), the
complexes `Ucx` and `U16` take the factor ε_ν ε_σ at corresponding points. -/
def EqDiag : Prop :=
  ∀ (κ lam ρ₀ : ℝ) (ε b : Fin 4 → ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ)
    (u : Fin 4 → ℝ) (x : Pt), SignVec ε →
    sqrtg (gTr ε b g) (affE ε b x) = sqrtg g x ∧
    ∀ ν σ : Fin 4,
      t1 κ lam (gTr ε b g) ν σ (affE ε b x) = ε ν * ε σ * t1 κ lam g ν σ x ∧
      t2 κ (gTr ε b g) ν σ (affE ε b x) = ε ν * ε σ * t2 κ g ν σ x ∧
      Tfr (gTr ε b g) (uTr ε u) ρ₀ ν σ (affE ε b x) = ε ν * ε σ * Tfr g u ρ₀ ν σ x ∧
      Ucx κ lam (gTr ε b g) (TTr ε b T) ν σ (affE ε b x) = ε ν * ε σ * Ucx κ lam g T ν σ x ∧
      U16 κ lam ρ₀ (gTr ε b g) (uTr ε u) ν σ (affE ε b x) = ε ν * ε σ * U16 κ lam ρ₀ g u ν σ x

/-- The rows after (10) and (11), p. 454: "so folgt aus (10), daß überall gilt 𝔘⁴′₁ = −𝔘⁴₁, 𝔘⁴′₂ = −𝔘⁴₂. Hieraus folgt
unmittelbar, daß auch J′₁ = −J₁, J′₂ = −J₂", and for (10a) "das Verschwinden von J₁ und J₃": (10) and (10a) map the
open region of (8) one to one onto itself, and for every field and matter array on it J′_σ = ε_σ J_σ at every time. -/
def Eq11 : Prop :=
  Set.BijOn (aff3 eps10 b10) boxPol boxPol ∧ Set.BijOn (aff3 eps10a b10a) boxPol boxPol ∧
  (∀ (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (x : Pt),
    Ucx κ lam (gTr eps10 b10 g) (TTr eps10 b10 T) 3 0 (affE eps10 b10 x) = -Ucx κ lam g T 3 0 x ∧
    Ucx κ lam (gTr eps10 b10 g) (TTr eps10 b10 T) 3 1 (affE eps10 b10 x) = -Ucx κ lam g T 3 1 x) ∧
  (∀ (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (σ : Fin 4) (t : ℝ),
    Jsig (Ucx κ lam (gTr eps10 b10 g) (TTr eps10 b10 T)) boxPol σ t = eps10 σ * Jsig (Ucx κ lam g T) boxPol σ t ∧
    Jsig (Ucx κ lam (gTr eps10a b10a g) (TTr eps10a b10a T)) boxPol σ t
      = eps10a σ * Jsig (Ucx κ lam g T) boxPol σ t) ∧
  (∀ (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (t : ℝ),
    Jsig (Ucx κ lam (gTr eps10 b10 g) (TTr eps10 b10 T)) boxPol 0 t = -Jsig (Ucx κ lam g T) boxPol 0 t ∧
    Jsig (Ucx κ lam (gTr eps10 b10 g) (TTr eps10 b10 T)) boxPol 1 t = -Jsig (Ucx κ lam g T) boxPol 1 t ∧
    Jsig (Ucx κ lam (gTr eps10a b10a g) (TTr eps10a b10a T)) boxPol 0 t = -Jsig (Ucx κ lam g T) boxPol 0 t ∧
    Jsig (Ucx κ lam (gTr eps10a b10a g) (TTr eps10a b10a T)) boxPol 2 t = -Jsig (Ucx κ lam g T) boxPol 2 t)

/-- The sphere and (13)–(15), pp. 454–455: "In einem vierdimensionalen euklidischen Raume der u_ν genüge die
betrachtete Sphäre der Gleichung u₁² + u₂² + u₃² + u₄² = R²", (13), "Drehen wir das u_ν-System um den Mittelpunkt der
Sphäre, so dreht sich das ϑ_ν-System mit, und es gelten die Beziehungen (13) auch für die Systeme in der gedrehten Lage.
… Unter diesen Drehungen sind solche um den Winkel π ausgezeichnet, welchen Substitutionen vom Typus (14) entsprechen.
Eine solche ist auch die Substitution (15). (14) bzw. (15) liefern mit Rücksicht auf (13) und die entsprechenden
Gleichungen für das gestrichene System unmittelbar die Substitutionen (10) bzw. (10a), welche demnach durch stetige
Änderungen des ϑ_ν-Systems erzeugt werden können." (13) maps into the sphere with the spatial line element of (7); (14)
and (15) end continuous paths of rotations from the identity; every rotated system again lies on the sphere with the
line element of (7); and (13) carries (10), (10a) into (14), (15). -/
def EqSph454 : Prop :=
  ∀ R : ℝ, 0 < R →
    (∀ ϑ, sq4 (polMap R ϑ) = R ^ 2) ∧
    (∀ ϑ v : Fin 3 → ℝ, sq4 (fderiv ℝ (polMap R) ϑ v) = dsPol R ϑ v) ∧
    (∀ (ϑ v : Fin 3 → ℝ) (t : ℝ),
      dsPol R ϑ v = -∑ i : Fin 3, ∑ j : Fin 3, gPol R (pt3 ϑ t) (Fin.castSucc i) (Fin.castSucc j) * v i * v j) ∧
    (rot12 1 = M14 ∧ rot14 1 = M15 ∧ rot12 0 = 1 ∧ rot14 0 = 1 ∧ Continuous rot12 ∧ Continuous rot14) ∧
    (∀ s : ℝ, (rot12 s)ᵀ * rot12 s = 1 ∧ (rot14 s)ᵀ * rot14 s = 1) ∧
    (∀ (s : ℝ) (ϑ v : Fin 3 → ℝ),
      sq4 (rot12 s *ᵥ polMap R ϑ) = R ^ 2 ∧ sq4 (fderiv ℝ (fun θ => rot12 s *ᵥ polMap R θ) ϑ v) = dsPol R ϑ v ∧
      sq4 (rot14 s *ᵥ polMap R ϑ) = R ^ 2 ∧ sq4 (fderiv ℝ (fun θ => rot14 s *ᵥ polMap R θ) ϑ v) = dsPol R ϑ v) ∧
    (∀ ϑ, polMap R (aff3 eps10 b10 ϑ) = M14 *ᵥ polMap R ϑ) ∧
    (∀ ϑ, polMap R (aff3 eps10a b10a ϑ) = M15 *ᵥ polMap R ϑ)

/-- p. 453, "Es läßt sich dann beweisen, daß die »Impuls-Komponenten« J₁, J₂, J₃ für eine derartige geschlossene Welt
notwendig verschwinden", with (12), p. 454, "Anderseits muß aber, weil K in K′ durch stetige Änderung übergeführt werden
kann, auf Grund unseres allgemeinen Invarianzsatzes für die J_σ gelten J′₁ = J₁, J′₂ = J₂. Aus (11) und (12) folgt das
Verschwinden von J₁ und J₂": (a) for every field and matter array on the region of (8) that meet `IntLaw` on I: if a
transition complex meeting `IntLaw` on I equals theirs on the slice t₁ and that of their image K′ under (10), resp.
(10a), on the slice t₂, then J_σ = 0 at every time of I for each σ with ε_σ = −1 (J₁, J₂, resp. J₁, J₃); (b) for the
exact sphere (10) and (10a) carry (7) and the matter at rest into themselves (K′ = K, so (12) holds with no transition);
(c) there 𝔘⁴_i = 0 (i = 1, 2, 3) on the open region and J₁ = J₂ = J₃ = 0. -/
def EqMom455 : Prop :=
  (∀ (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (U'' : Fin 4 → Fin 4 → Pt → ℝ)
    (I : Set ℝ) (ε b : Fin 4 → ℝ) (σ : Fin 4) (t₁ t₂ : ℝ),
    ((ε = eps10 ∧ b = b10) ∨ (ε = eps10a ∧ b = b10a)) → ε σ = -1 →
    IsOpen I → IsPreconnected I → t₁ ∈ I → t₂ ∈ I →
    IntLaw (Ucx κ lam g T) boxPol I σ → IntLaw U'' boxPol I σ →
    (∀ ξ ∈ boxPol, U'' 3 σ (pt3 ξ t₁) = Ucx κ lam g T 3 σ (pt3 ξ t₁)) →
    (∀ ξ ∈ boxPol, U'' 3 σ (pt3 ξ t₂) = Ucx κ lam (gTr ε b g) (TTr ε b T) 3 σ (pt3 ξ t₂)) →
    ∀ t ∈ I, Jsig (Ucx κ lam g T) boxPol σ t = 0) ∧
  (∀ R : ℝ, gTr eps10 b10 (gPol R) = gPol R ∧ gTr eps10a b10a (gPol R) = gPol R ∧
    uTr eps10 uRest = uRest ∧ uTr eps10a uRest = uRest) ∧
  (∀ (κ lam ρ₀ R : ℝ), 0 < R → κ ≠ 0 →
    (∀ x : Pt, 0 < x 0 → x 0 < Real.pi → 0 < x 1 → x 1 < Real.pi → ∀ i : Fin 4, i ≠ 3 →
      U16 κ lam ρ₀ (gPol R) uRest 3 i x = 0) ∧
    ∀ (i : Fin 4) (t : ℝ), i ≠ 3 → Jsig (U16 κ lam ρ₀ (gPol R) uRest) boxPol i t = 0)

/-- The deviation: p. 455, the last sentence of § 3, "der Wert der Gesamtenergie ist von der Zeit und von der
Koordinatenwahl unabhängig", which carries no footnote, read as a property of each chart separately. For the world of §
4 (the row of p. 457), the chart (7) on the open region of (8) and the chart of the Nachtrag on ℝ³ both meet `IntLaw`
for every σ at all times, every integrability conjunct included, and J₄ is ρ₀V in the first and 0 in the second,
ρ₀V > 0. The sentence of p. 453, "Für eine geschlossene Welt vom sphärischen Zusammenhangstypus sind die J_σ unabhängig
von der besonderen Koordinatenwahl, wenn nur die »Randbedingung« gewahrt bleibt", carries the mark of footnote 2, whose
"Exakt liefert hier …" gives its exact form, a single transition chart that meets the condition: `EqFn453`. Its
each-chart reading, refuted by the same Prop, is one the paper itself sets aside.
-/
def Eq453main : Prop :=
  ∀ (κ lam ρ₀ R : ℝ), 0 < R → 0 < κ → lam / κ = ρ₀ / 2 → ρ₀ / 2 = 1 / (R ^ 2 * κ) →
    (∀ σ : Fin 4, IntLaw (U16 κ lam ρ₀ (gPol R) uRest) boxPol Set.univ σ) ∧
    (∀ σ : Fin 4, IntLaw (U16 κ lam ρ₀ (gNach R) uRest) Set.univ Set.univ σ) ∧
    (∀ t : ℝ, Jsig (U16 κ lam ρ₀ (gPol R) uRest) boxPol 3 t = ρ₀ * (2 * Real.pi ^ 2 * R ^ 3)) ∧
    (∀ t : ℝ, Jsig (U16 κ lam ρ₀ (gNach R) uRest) Set.univ 3 t = 0) ∧
    0 < ρ₀ * (2 * Real.pi ^ 2 * R ^ 3)

end Einstein1918.Energiesatz
