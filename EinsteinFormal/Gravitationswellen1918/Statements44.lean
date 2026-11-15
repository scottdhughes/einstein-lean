import EinsteinFormal.Gravitationswellen1918.Defs44

/-!
# Statements: *Über Gravitationswellen* (1918), § 6, pp. 166–167, leg 44

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1918, 154–167 (Gesamtsitzung of 14
February 1918, communicated 31 January). § 6 "Antwort auf einen von Hrn. Levi-Civita herrührenden Einwand", the paper's
last section: every display, (35) and (36) of p. 166 and (37) of p. 167, as printed, with the sentences between them,
quoted, in whole or in part, in the docstrings or below among what is not formalized. The last term of (36) is printed
𝔱^3_{43}; an array with one lower and one upper index has no component with two lower indices, and the inline "(𝔱₄¹,
𝔱₄², 𝔱₄³)" just below and the integration of (35) at σ = 4 give 𝔱₄³: it is read 𝔱₄³.

Readings, stated once (those of legs 39–43 hold):
* 𝔗_σ^ν (`Tm σ ν`) and 𝔱_σ^ν (`tm σ ν`) are complex fields on `Pt`, the lower index first, with x₄ = it (`pdx`). "die
  𝔱_σ^ν Funktionen der g_μν und ihrer ersten Ableitungen": 𝔱 is an arbitrary array (§ 6 gives 𝔱 nowhere; p. 159 prints
  it exactly where |g| = 1, leg 40's `Eq159`, and with √−g = 1 it is t of (50) of 1916, leg 31). The matter equation is
  leg 43's `matEq`.
* "Wir denken uns eine ruhende Fläche S, welche das ganze materielle System umschließt": S is the surface of a box
  [a, b] in space, at rest; n is its outward normal (with −d/dx₄ on the left of (36), the outward normal is the one
  for which (36) holds; the print does not name it); ∫_S … dσ is `flux36`, and "durch Integration der vierten
  Gleichung über den von S umschlossenen Raum" is `boxE`. "ein räumlich begrenztes materielles System …, außerhalb
  dessen materielle Dichten und elektromagnetische Feldstärken verschwinden": every 𝔗_μ^ν is 0 at the points of space
  outside the open box (so on S).
* "Wenn das Raumintegral von 𝔱₄⁴ klein ist gegenüber demjenigen von der »materiellen« Energiedichte 𝔗₄⁴": the box
  integrals E_f of 𝔱₄⁴ and E_m of 𝔗₄⁴ with ‖E_f‖ ≤ η‖E_m‖; "stellt die rechte Seite sicherlich den Verlust an
  materieller Energie des Systems dar": the right side of (36) integrated over x₄ (i ∫ … dt) from s₀ to s₁, against
  E_m(s₀) − E_m(s₁).
* "weil die 𝔱_σ^ν keinen Tensor bilden. Letzteres ist zuzugeben": in the approximation of the paper 𝔱_ϱ^σ is −t_ϱσ of
  (9) (p. 157); the real layer of legs 39–40 (`t9`, `prime3`, `div5`, `box6`, `gshift`). Space without gravitation in
  Galilean coordinates (γ = 0), then in the coordinates x′ of x = x′ + εξ(x′) with ξ = `xiNT` (leg 39's `Eq5` (i):
  the new g_μν are −δ_μν + ε gshift 0 ξ in the first order); the components of a tensor in the new system are a
  linear function of its components in the old one.
* (37): T_im and A_im are two complex arrays on `Pt`; "Gesamtenergiekomponenten" are T_im + A_im and the
  "Gesamtenergie" is the integral of T₄₄ + A₄₄ over space (`vint`) or over a box.
* "daß ein materielles System sich vollständig in das Nichts auflöse, ohne eine Spur zu hinterlassen": every 𝔗₄^ν + 𝔱₄^ν
  is 0 outside the open box throughout [s₀, s₁] (no total energy density or current outside S, so none crosses S) and
  𝔗₄⁴ + 𝔱₄⁴ is 0 in the box at s₁.

Not formalized here: "bei beliebiger Wahl des Bezugssystems gültige Vierergleichung" and "Nötig ist nur, daß die
Gleichungssysteme für jede Wahl des Bezugssystems gelten, was für das Gleichungssystem (35) zutrifft" (the validity of
(35) in every system of reference; where √−g = 1, (35) is (56) of 1916, leg 33, derived there from the field equations);
"Es ist allgemein zugegeben" and "nicht bestrittene Gleichung"; the attributions and the history ("In einer Serie
interessanter Untersuchungen hat Hr. Levi-Civita …", the footnote, "durch Briefwechsel", "und vor ihm mit weniger
Nachdruck schon H. A. Lorentz", "und mit ihm auch andere Fachgenossen"); "Diese Meinungsverschiedenheit halte ich für
unerheblich, für eine bloße Wortfrage", "Erleichterungen der Übersicht" and "warum nur solchen Größen eine physikalische
Bedeutung zugeschrieben werden soll" (judgements); "Dies allein ist es, was in der vorstehenden und in meiner früheren
Abhandlung über Gravitationswellen benutzt ist" (a claim about the two papers); "A_im ein kovarianter Tensor …, der von
den g_μν und ihren beiden ersten Ableitungen nach den Koordinaten abhängt" (A is an arbitrary array) and "Ein logischer
Einwand gegen eine derartige Benennung kann natürlich nicht erhoben werden"; "die Erhaltung dieses Energiewertes
verlangt nicht die Fortexistenz des Systems in irgendeiner Form" beyond `EqNichts167`; the 𝔱_σ^ν as functions of the
g_μν (a reading); the names ("Niemand kann … gezwungen werden, … zu bezeichnen", "Die A_im werden als die
Energiekomponenten … bezeichnet"); (37) as the field equations ("Er schreibt die Feldgleichungen der Gravitation in der
Form"); "stellt … dar" read as a rate; "Aber es bestehen Meinungsverschiedenheiten darüber, …".
-/

namespace Einstein1918.Gravitationswellen

open MeasureTheory
open Einstein1915.Nov4 (Pt)

/-- p. 166, "eine bei beliebiger Wahl des Bezugssystems gültige Vierergleichung von der Form
Σ_ν ∂(𝔗_σ^ν + 𝔱_σ^ν)/∂x_ν = 0 (σ = 1, 2, 3, 4) (35) existiert, wobei die 𝔗_σ^ν die Energiekomponenten der Materie,
die 𝔱_σ^ν Funktionen der g_μν und ihrer ersten Ableitungen sind", with p. 157 (the third row follows from the two rows
of the general theory) and p. 166, "Dies sei an der vierten Gleichung (σ = 4) erläutert, welche ich als
Energiegleichung zu bezeichnen pflege": (i) for 𝔗_σ^ν and 𝔱_σ^ν differentiable at y, where the matter equation holds
at σ, (35) at σ holds exactly when Σ_ν ∂𝔱_σ^ν/∂x_ν = ½ Σ_ϱμ ∂g^ϱμ/∂x_σ 𝔗_ϱμ; (ii) (35) at σ = 4 holds exactly when
∂(𝔗₄⁴ + 𝔱₄⁴)/∂t = −i Σ_k ∂(𝔗₄^k + 𝔱₄^k)/∂x_k (k = 1, 2, 3), the real time t. -/
def Eq35 : Prop :=
  (∀ (Tm tm Tl : Fin 4 → Fin 4 → Pt → ℂ) (gup : Pt → Matrix (Fin 4) (Fin 4) ℂ) (σ : Fin 4) (y : Pt),
    (∀ ν, DifferentiableAt ℝ (Tm σ ν) y ∧ DifferentiableAt ℝ (tm σ ν) y) → matEq Tm gup Tl σ y = 0 →
    (lhs35 Tm tm σ y = 0 ↔ divT tm σ y = 1 / 2 * ∑ ϱ, ∑ μ, pdx (fun z => gup z ϱ μ) σ y * Tl ϱ μ y))
  ∧ ∀ (Tm tm : Fin 4 → Fin 4 → Pt → ℂ) (y : Pt),
    lhs35 Tm tm 3 y = 0 ↔ pdc (fun z => Tm 3 3 z + tm 3 3 z) 3 y
      = -Complex.I * ∑ k : Fin 3, pdc (fun z => Tm 3 k.castSucc z + tm 3 k.castSucc z) k.castSucc y

/-- p. 166, "Es liege ein räumlich begrenztes materielles System vor, außerhalb dessen materielle Dichten und
elektromagnetische Feldstärken verschwinden. Wir denken uns eine ruhende Fläche S, welche das ganze materielle System
umschließt. Dann erhält man durch Integration der vierten Gleichung über den von S umschlossenen Raum:
−d/dx₄ {∫(𝔗₄⁴ + 𝔱₄⁴) dV} = ∫_S (𝔱₄¹ cos(nx₁) + 𝔱₄² cos(nx₂) + 𝔱₄³ cos(nx₃)) dσ (36)" (the last term printed 𝔱^3_{43}):
for 𝔗₄^ν and 𝔱₄^ν C¹ on an open W containing the box [a, b] at every time of [s₀ − r, s₀ + r], with (35) at σ = 4
in the box at the time s₀, (i) ∫(𝔗₄⁴ + 𝔱₄⁴) dV over the box is differentiable at s₀, and −d/dx₄ of it is the flux of
𝔗₄^k + 𝔱₄^k through S with the outward normal; (ii) where every 𝔗_μ^ν is 0 outside the open box at the time s₀, it is
the flux of 𝔱₄^k alone, (36); and the control: (iii) with the inward normal the equation fails, for fields that are C¹
everywhere with (35) for every σ. -/
def Eq36 : Prop :=
  (∀ (Tm tm : Fin 4 → Fin 4 → Pt → ℂ) (W : Set Pt) (a b : Fin 3 → ℝ) (s₀ r : ℝ), a ≤ b → 0 < r → IsOpen W →
    (∀ ν, ContDiffOn ℝ 1 (Tm 3 ν) W ∧ ContDiffOn ℝ 1 (tm 3 ν) W) →
    (∀ y ∈ Set.Icc a b, ∀ s ∈ Set.Icc (s₀ - r) (s₀ + r), (Fin.snoc y s : Pt) ∈ W) →
    (∀ y ∈ Set.Icc a b, lhs35 Tm tm 3 (Fin.snoc y s₀ : Pt) = 0) →
      DifferentiableAt ℝ (boxE (fun z => Tm 3 3 z + tm 3 3 z) a b) s₀
      ∧ -dx4 (boxE (fun z => Tm 3 3 z + tm 3 3 z) a b) s₀
          = flux36 (fun k z => Tm 3 k.castSucc z + tm 3 k.castSucc z) a b s₀
      ∧ ((∀ μ ν (y : Fin 3 → ℝ), y ∉ Set.univ.pi (fun i => Set.Ioo (a i) (b i)) →
            Tm μ ν (Fin.snoc y s₀ : Pt) = 0) →
          -dx4 (boxE (fun z => Tm 3 3 z + tm 3 3 z) a b) s₀ = flux36 (fun k => tm 3 k.castSucc) a b s₀))
  ∧ ∃ (Tm tm : Fin 4 → Fin 4 → Pt → ℂ) (a b : Fin 3 → ℝ), a ≤ b
      ∧ (∀ μ ν, ContDiff ℝ 1 (Tm μ ν) ∧ ContDiff ℝ 1 (tm μ ν)) ∧ (∀ σ y, lhs35 Tm tm σ y = 0)
      ∧ -dx4 (boxE (fun z => Tm 3 3 z + tm 3 3 z) a b) 0
          ≠ -flux36 (fun k z => Tm 3 k.castSucc z + tm 3 k.castSucc z) a b 0

/-- p. 167, "Aber man kann folgendes behaupten: Wenn das Raumintegral von 𝔱₄⁴ klein ist gegenüber demjenigen von der
»materiellen« Energiedichte 𝔗₄⁴, stellt die rechte Seite sicherlich den Verlust an materieller Energie des Systems dar":
for 𝔗₄^ν and 𝔱₄^ν C¹ with (35) at σ = 4 in the box [a, b] at every time of [s₀, s₁] and every 𝔗_μ^ν 0 outside the open
box at those times, E_m and E_f the integrals of 𝔗₄⁴ and 𝔱₄⁴ over the box, (i) the right side of (36), integrated over
x₄ from s₀ to s₁ (i ∫ … dt), is (E_m(s₀) − E_m(s₁)) + (E_f(s₀) − E_f(s₁)); (ii) where ‖E_f‖ ≤ η‖E_m‖ at s₀ and at s₁, it
differs from the loss of material energy E_m(s₀) − E_m(s₁) by at most η(‖E_m(s₀)‖ + ‖E_m(s₁)‖); and, beyond the print, a
check of the stated hypothesis alone: (iii) for the rate at a time, the smallness of E_f, even at every time, does not
suffice: for every η > 0 and every L there are fields C¹ everywhere with (35) for every σ, every 𝔗_μ^ν 0 outside the
open box (−3, 3)³, E_m ≠ 0 and ‖E_f‖ ≤ η‖E_m‖ at every time, for which the right side of (36) and −d/dx₄ E_m differ by
at least L at the time 0. -/
def EqLoss167 : Prop :=
  (∀ (Tm tm : Fin 4 → Fin 4 → Pt → ℂ) (a b : Fin 3 → ℝ) (s₀ s₁ : ℝ), a ≤ b → s₀ ≤ s₁ →
    (∀ ν, ContDiff ℝ 1 (Tm 3 ν) ∧ ContDiff ℝ 1 (tm 3 ν)) →
    (∀ y ∈ Set.Icc a b, ∀ s ∈ Set.Icc s₀ s₁, lhs35 Tm tm 3 (Fin.snoc y s : Pt) = 0) →
    (∀ μ ν (y : Fin 3 → ℝ) (s : ℝ), s ∈ Set.Icc s₀ s₁ → y ∉ Set.univ.pi (fun i => Set.Ioo (a i) (b i)) →
      Tm μ ν (Fin.snoc y s : Pt) = 0) →
      Complex.I * ∫ s in s₀..s₁, flux36 (fun k => tm 3 k.castSucc) a b s
          = (boxE (Tm 3 3) a b s₀ - boxE (Tm 3 3) a b s₁) + (boxE (tm 3 3) a b s₀ - boxE (tm 3 3) a b s₁)
      ∧ ∀ η : ℝ, ‖boxE (tm 3 3) a b s₀‖ ≤ η * ‖boxE (Tm 3 3) a b s₀‖ →
          ‖boxE (tm 3 3) a b s₁‖ ≤ η * ‖boxE (Tm 3 3) a b s₁‖ →
          ‖Complex.I * (∫ s in s₀..s₁, flux36 (fun k => tm 3 k.castSucc) a b s)
              - (boxE (Tm 3 3) a b s₀ - boxE (Tm 3 3) a b s₁)‖
            ≤ η * (‖boxE (Tm 3 3) a b s₀‖ + ‖boxE (Tm 3 3) a b s₁‖))
  ∧ ∀ η : ℝ, 0 < η → ∀ L : ℝ, ∃ Tm tm : Fin 4 → Fin 4 → Pt → ℂ,
      (∀ μ ν, ContDiff ℝ 1 (Tm μ ν) ∧ ContDiff ℝ 1 (tm μ ν)) ∧ (∀ σ y, lhs35 Tm tm σ y = 0)
      ∧ (∀ μ ν (y : Fin 3 → ℝ) (s : ℝ), y ∉ Set.univ.pi (fun _ => Set.Ioo (-3) 3) → Tm μ ν (Fin.snoc y s : Pt) = 0)
      ∧ (∀ s, boxE (Tm 3 3) (fun _ => -3) (fun _ => 3) s ≠ 0
          ∧ ‖boxE (tm 3 3) (fun _ => -3) (fun _ => 3) s‖ ≤ η * ‖boxE (Tm 3 3) (fun _ => -3) (fun _ => 3) s‖)
      ∧ L ≤ ‖flux36 (fun k => tm 3 k.castSucc) (fun _ => -3) (fun _ => 3) 0
          - -dx4 (boxE (Tm 3 3) (fun _ => -3) (fun _ => 3)) 0‖

/-- p. 167, "Er (und mit ihm auch andere Fachgenossen) ist gegen eine Betonung der Gleichungen (35) und gegen die obige
Interpretation, weil die 𝔱_σ^ν keinen Tensor bilden. Letzteres ist zuzugeben", with p. 157, "Statt 𝔱_μ^σ führen wir
ferner die zu den T_ϱσ bezüglich des Charakters der Indizes analogen Größen t_ϱσ ein, welche sich dem Werte nach bei dem
hier erstrebten Grade der Annäherung von den 𝔱_ϱ^σ nur durch das Vorzeichen unterscheiden": in space without
gravitation, (i) under x = x′ + εξ(x′) with ξ = (x₁x₂, 0, 0, 0) the g_μν of the new system are −δ_μν at ε = 0 and have
the first-order part −∂ξ_μ/∂x_ν − ∂ξ_ν/∂x_μ (leg 39's `Eq5` (i) for γ = 0); (ii) the γ′ of the first-order part
satisfies (5) and (6) with T = 0; (iii) the t of (9) of the first-order part is diag(0, 0, −1/2ϰ, −1/2ϰ) (t₃₃ = t₄₄ =
−1/2ϰ); (iv) for γ = 0, t of (9) is 0; (v) t of (9) for εγ′ is ε² times that for γ′, for every γ′; (vi) so for ε ≠ 0 and
ϰ ≠ 0 no linear map of arrays carries t of γ = 0 at any point to t of the new field at any point. -/
def EqTensor167 : Prop :=
  (∀ y : Pt, Einstein1915.Nov11.gpull (gamFam (fun _ => 0) 0) (shiftMap xiNT 0) y = -1
    ∧ ∀ a b : Fin 4, HasDerivAt (fun ε => Einstein1915.Nov11.gpull (gamFam (fun _ => 0) ε) (shiftMap xiNT ε) y a b)
        (gshift (fun _ => 0) xiNT y a b) 0)
  ∧ (∀ y : Pt, (∀ μ, div5 (prime3 (gshift (fun _ => 0) xiNT)) μ y = 0)
      ∧ ∀ μ ν, box6 (prime3 (gshift (fun _ => 0) xiNT)) μ ν y = 0)
  ∧ (∀ (κ : ℝ) (y : Pt) (μ σ : Fin 4), t9 (prime3 (gshift (fun _ => 0) xiNT)) κ μ σ y
      = if (μ = 2 ∧ σ = 2) ∨ (μ = 3 ∧ σ = 3) then -1 / (2 * κ) else 0)
  ∧ (∀ (κ : ℝ) (y : Pt) (μ σ : Fin 4), t9 (prime3 (fun _ => 0)) κ μ σ y = 0)
  ∧ (∀ (γ' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ε κ : ℝ) (y : Pt) (μ σ : Fin 4),
      t9 (fun z => ε • γ' z) κ μ σ y = ε ^ 2 * t9 γ' κ μ σ y)
  ∧ ∀ (Λ : (Fin 4 → Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → Fin 4 → ℝ)) (y y' : Pt) (ε κ : ℝ), ε ≠ 0 → κ ≠ 0 →
      Λ (fun μ σ => t9 (prime3 (fun _ => 0)) κ μ σ y')
        ≠ fun μ σ => t9 (prime3 (fun z => ε • gshift (fun _ => 0) xiNT z)) κ μ σ y

/-- p. 167, "Hr. Levi-Civita (und vor ihm mit weniger Nachdruck schon H. A. Lorentz) hat eine von (35) abweichende
Formulierung der Erhaltungssätze vorgeschlagen. … Levi-Civita schlägt folgende Formulierung des Energie-Impuls-Satzes
vor. Er schreibt die Feldgleichungen der Gravitation in der Form T_im + A_im = 0, (37) wobei T_im der Energietensor der
Materie und A_im ein kovarianter Tensor ist, der von den g_μν und ihren beiden ersten Ableitungen nach den Koordinaten
abhängt. Die A_im werden als die Energiekomponenten des Gravitationsfeldes bezeichnet. … Aber ich finde, daß aus
Gleichung (37) nicht derartige Folgerungen gezogen werden können, wie wir sie aus den Erhaltungssätzen zu ziehen gewohnt
sind. Es hängt dies damit zusammen, daß nach (37) die Gesamtenergiekomponenten überall verschwinden": (i) where (37)
holds everywhere, the total energy, ∫(T₄₄ + A₄₄) dV over space or over any box, is 0 at every time; (ii) for every T, A
= −T satisfies (37), so (37) places no condition on T when A is any array; with A the tensor of the field equations it
forces the divergence of T to vanish (`eq37_field`). -/
def Eq37 : Prop :=
  (∀ T A : Fin 4 → Fin 4 → Pt → ℂ, (∀ i m y, T i m y + A i m y = 0) →
    ∀ t : ℝ, vint (fun y => T 3 3 y + A 3 3 y) t = 0
      ∧ ∀ a b : Fin 3 → ℝ, boxE (fun y => T 3 3 y + A 3 3 y) a b t = 0)
  ∧ ∀ (T : Fin 4 → Fin 4 → Pt → ℂ) (i m : Fin 4) (y : Pt), T i m y + -T i m y = 0

/-- p. 167, "Die Gleichungen (37) schließen es beispielsweise (im Gegensatz zu den Gleichungen (35)) nicht aus, daß ein
materielles System sich vollständig in das Nichts auflöse, ohne eine Spur zu hinterlassen. Denn seine Gesamtenergie ist
nach (37) (nicht aber nach (35)) von Anfang an gleich null": (i) for 𝔗₄^ν and 𝔱₄^ν C¹ with (35) at σ = 4 in the box [a,
b] at every time of [s₀, s₁], if every 𝔗₄^ν + 𝔱₄^ν is 0 outside the open box at those times and 𝔗₄⁴ + 𝔱₄⁴ is 0 in the
box at s₁, the total energy ∫(𝔗₄⁴ + 𝔱₄⁴) dV over the box is 0 at s₀; (ii) under (37) read as a relation between two
arrays, an array T with T₄₄ ≠ 0 can vanish: there are C¹ arrays T and A with (37) everywhere, T₄₄ ≠ 0 at a point at the
time 0, T and A 0 from the time 1 on, and total energy 0 at every time; (iii) under (35) the total energy need not be 0:
there are fields C¹ everywhere with (35) for every σ and every 𝔗_μ^ν 0 outside the open box (−3, 3)³, whose total energy
over the box is not 0 at any time. -/
def EqNichts167 : Prop :=
  (∀ (Tm tm : Fin 4 → Fin 4 → Pt → ℂ) (a b : Fin 3 → ℝ) (s₀ s₁ : ℝ), a ≤ b → s₀ ≤ s₁ →
    (∀ ν, ContDiff ℝ 1 (Tm 3 ν) ∧ ContDiff ℝ 1 (tm 3 ν)) →
    (∀ y ∈ Set.Icc a b, ∀ s ∈ Set.Icc s₀ s₁, lhs35 Tm tm 3 (Fin.snoc y s : Pt) = 0) →
    (∀ ν (y : Fin 3 → ℝ) (s : ℝ), s ∈ Set.Icc s₀ s₁ → y ∉ Set.univ.pi (fun i => Set.Ioo (a i) (b i)) →
      Tm 3 ν (Fin.snoc y s : Pt) + tm 3 ν (Fin.snoc y s : Pt) = 0) →
    (∀ y ∈ Set.Icc a b, Tm 3 3 (Fin.snoc y s₁ : Pt) + tm 3 3 (Fin.snoc y s₁ : Pt) = 0) →
      boxE (fun z => Tm 3 3 z + tm 3 3 z) a b s₀ = 0)
  ∧ (∃ T A : Fin 4 → Fin 4 → Pt → ℂ, (∀ i m, ContDiff ℝ 1 (T i m) ∧ ContDiff ℝ 1 (A i m))
      ∧ (∀ i m y, T i m y + A i m y = 0) ∧ (∃ y : Pt, y 3 = 0 ∧ T 3 3 y ≠ 0)
      ∧ (∀ i m (y : Pt), 1 ≤ y 3 → T i m y = 0 ∧ A i m y = 0)
      ∧ ∀ t : ℝ, vint (fun y => T 3 3 y + A 3 3 y) t = 0)
  ∧ ∃ Tm tm : Fin 4 → Fin 4 → Pt → ℂ,
      (∀ μ ν, ContDiff ℝ 1 (Tm μ ν) ∧ ContDiff ℝ 1 (tm μ ν)) ∧ (∀ σ y, lhs35 Tm tm σ y = 0)
      ∧ (∀ μ ν (y : Fin 3 → ℝ) (s : ℝ), y ∉ Set.univ.pi (fun _ => Set.Ioo (-3) 3) → Tm μ ν (Fin.snoc y s : Pt) = 0)
      ∧ ∀ s, boxE (fun z => Tm 3 3 z + tm 3 3 z) (fun _ => -3) (fun _ => 3) s ≠ 0

end Einstein1918.Gravitationswellen
