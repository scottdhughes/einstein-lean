import EinsteinFormal.Grundlage1916.Defs34

/-!
# Statements: *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 18, pp. 809–810, leg 34

A. Einstein, Annalen der Physik 49 (1916), 769–822. § 18 "Der Impulsenergiesatz für die Materie als Folge der
Feldgleichungen": every display of pp. 809–810 from g_{μν} ∂g^{μν}/∂x_σ to (57a), as printed (pp. 809, 810), with the
sentences between them and after them quoted in the docstrings, except the last, which is quoted below among what is not
formalized. § 18 opens on p. 809 after § 17's last paragraph and ends on p. 810, where part D "Die „materiellen“
Vorgänge" opens.

Readings, stated once:
* Indices and layer as in legs 31–33: Lean's 0, 1, 2, 3 are Einstein's 1, 2, 3, 4. Γ^τ_{μν} is leg 29's
  `Gam45 g μ ν τ y`; g^{μν} is `gup` and ∂g^{μν}/∂x_σ leg 31's `gdu g σ y μ ν`; √−g is `sqrtg`; t^α_σ is leg 31's
  `t49 g κ α σ y` and T^α_σ any array `T α σ y` (the upper index first, both); T_{μν} and T^{αβ} are leg 32's `Tlow`
  and `Tup`, T = T^μ_μ its `laue`. The left side of the first row of (53) is leg 30's `row47`, its right side leg 32's
  `rhs53`.
* The summation convention of p. 781 is written out: in every row of § 18 σ is free, and α, β, μ, ν are summed where
  they occur.
* "(53)" at a point x is its first row at x for all μ, ν (`row47 g x μ ν = rhs53 g κ T μ ν x`); "bei der getroffenen
  Wahl für das Koordinatensystem" is √−g = 1 on an open set U, the second row of (52) and (53). Leg 32's `Eq53` gives
  (52) ⟺ (53) at each point of an open set on which g is C², symmetric and of nonzero determinant, for κ ≠ 0.
* "auf dem in § 15 eingeschlagenen Wege" is leg 31's `Eq49`: the divergence of t^α_σ is −(1/2κ) g^{μν}_σ times the
  left side of the first row of (47), which (53) replaces by its right side.
* "die Feldstärken der Gravitation" (p. 810) are the Γ^τ_{μν}, which § 13 names "die Komponenten des Gravitationsfeldes"
  (p. 802).
* Regularity, carried inline where a clause needs it. The first clause of `EqVanish809` takes each g_{μν} differentiable
  at the point with det g ≠ 0 there, no symmetry, its second clause g C¹ with √−g = 1 on an open set U; `EqRow809` takes
  g C² and symmetric with det g ≠ 0 on U and κ ≠ 0, its last clause √−g = 1 on U as well; `Eq57` takes g C³ and
  symmetric with √−g = 1 on U and κ ≠ 0; the first clauses of `Eq57Div` and `Eq57a` take g C¹ and symmetric with √−g = 1
  on U; the second clause of `Eq57a` and the first of `EqOnlyConst810` take g symmetric on U, differentiable at the
  point, with det g ≠ 0 there. T has no regularity assumed anywhere (in `Eq57` its C¹ is a conclusion); its symmetry,
  T^{αβ} = T^{βα} at the point, is assumed in the first clause of `Eq57Div` and the second of `Eq57a`, and T_{μν} =
  T_{νμ} at the point quantifies the first clause of `EqOnlyConst810`. The fields `gE`, `gW` and `gN` are C^∞ on the
  whole space (stated in Lean for `gW` and `gN`; for `gE` in leg 33's `Eq55`). `EqRow809Printed` and the last clause of
  `EqOnlyConst810` take κ ≠ 0 as their only hypothesis; the third clause of `EqVanish809` and the clauses of `Eq57Div`
  after its first and of `Eq57a` after its second, on the fixed fields `gE` with `Tid` and `gN` with `TA`, take none.

Not formalized here: "noch klarer" (a judgement); the physical names in "Erhaltungssätze des Impulses und der Energie im
eigentlichen Sinne", "ein Ausdruck für Impuls bzw. Energie, welche pro Volumen und Zeiteinheit vom Gravitationsfelde auf
die Materie übertragen werden" and "die energetische Einwirkung des Gravitationsfeldes auf die Materie" (their
mathematical content, that the second term is the divergence of t^α_σ and minus that of T^α_σ, is in `Eq57`); "Sie
liefern die Gleichungen des materiellen Vorganges vollständig, wenn letzterer durch vier voneinander unabhängige
Differentialgleichungen charakterisierbar ist" (a claim about the theories of matter, which § 19 exemplifies); the
footnote's reference to Hilbert; the opening paragraphs of part D on p. 810 (leg 35).
-/

namespace Einstein1916.Grundlage

open Matrix Finset
open Einstein1915.Nov4 (Pt pd)
open scoped ContDiff

/-- p. 809, "mit Rücksicht auf das Verschwinden von g_{μν} ∂g^{μν}/∂x_σ": where each g_{μν} is differentiable at x and
det g ≠ 0 there, g · g_{μν} ∂g^{μν}/∂x_σ = −∂g/∂x_σ at x for every σ (Jacobi's formula; no symmetry of g); where g is
C¹ with √−g = 1 on an open set U, g_{μν} ∂g^{μν}/∂x_σ = 0 at every point of U for every σ; for `gE` (g = −e^{x₄}) it
is −1 at σ = 4 at every point. -/
def EqVanish809 : Prop :=
  (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt), (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) x) →
      (g x).det ≠ 0 → ∀ σ, (g x).det * gdg g σ x = -pd (fun z => (g z).det) σ x)
  ∧ (∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U → (∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) →
      (∀ y ∈ U, sqrtg g y = 1) → ∀ x ∈ U, ∀ σ, gdg g σ x = 0)
  ∧ ∀ z, gdg gE 3 z = -1

/-- The unnumbered row of p. 809, "Multipliziert man (53) mit ∂g^{μν}/∂x_σ, so erhält man auf dem in § 15
eingeschlagenen Wege mit Rücksicht auf das Verschwinden von g_{μν} ∂g^{μν}/∂x_σ die Gleichung
∂t_σ^α/∂x_α + ½ ∂g^{μν}/∂x_σ T_{μν} = 0": where g is C² and symmetric with det g ≠ 0 on an open set U and κ ≠ 0, for
every T, at each x ∈ U where the first row of (53) holds for all μ, ν, the route of § 15 gives
∂t_σ^α/∂x_α = ½ ∂g^{μν}/∂x_σ T_{μν} − ¼ T g_{μν} ∂g^{μν}/∂x_σ for every σ; where moreover √−g = 1 on U,
∂t_σ^α/∂x_α = ½ ∂g^{μν}/∂x_σ T_{μν}, and the row as printed holds at x for σ if and only if
∂g^{μν}/∂x_σ T_{μν} = 0 there. -/
def EqRow809 : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U → (∀ μ ν, ContDiffOn ℝ 2 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) → (∀ y ∈ U, (g y).det ≠ 0) → ∀ κ : ℝ, κ ≠ 0 →
    ∀ (T : Fin 4 → Fin 4 → Pt → ℝ), ∀ x ∈ U, (∀ μ ν, row47 g x μ ν = rhs53 g κ T μ ν x) →
      (∀ σ, ∑ α, pd (t49 g κ α σ) α x = 1 / 2 * dgT g T σ x - 1 / 4 * laue T x * gdg g σ x)
      ∧ ((∀ y ∈ U, sqrtg g y = 1) → ∀ σ, ∑ α, pd (t49 g κ α σ) α x = 1 / 2 * dgT g T σ x
          ∧ (∑ α, pd (t49 g κ α σ) α x + 1 / 2 * dgT g T σ x = 0 ↔ dgT g T σ x = 0))

/-- Unprinted: the row of p. 809 as printed fails for a solution of (53). For κ ≠ 0 the field `gW` = diag(−e^{x₁},
−e^{x₁}, −e^{−2x₁}, 1) is C^∞ and symmetric with √−g = 1 everywhere, and with the matter `TW κ` the first row of (53)
holds at every point. There, at σ = 1: ∂g^{μν}/∂x_σ T_{μν} = e^{−x₁}/κ; the left side of the row as printed,
∂t_σ^α/∂x_α + ½ ∂g^{μν}/∂x_σ T_{μν}, is e^{−x₁}/κ; ∂T_σ^α/∂x_α = −e^{−x₁}/(2κ); and
∂T_σ^α/∂x_α − ½ ∂g^{μν}/∂x_σ T_{μν} = 0, what the row as printed yields when (56) is applied to it where the print
obtains (57), has left side −e^{−x₁}/κ. None of them is 0 at any point. -/
def EqRow809Printed : Prop :=
  ∀ κ : ℝ, κ ≠ 0 →
    (∀ μ ν, ContDiff ℝ ∞ (fun z => gW z μ ν)) ∧ (∀ z μ ν, gW z μ ν = gW z ν μ) ∧ (∀ z, sqrtg gW z = 1)
    ∧ (∀ z μ ν, row47 gW z μ ν = rhs53 gW κ (TW κ) μ ν z)
    ∧ ∀ z, dgT gW (TW κ) 0 z = Real.exp (-z 0) / κ
      ∧ ∑ α, pd (t49 gW κ α 0) α z + 1 / 2 * dgT gW (TW κ) 0 z = Real.exp (-z 0) / κ
      ∧ divT (TW κ) 0 z = -Real.exp (-z 0) / (2 * κ)
      ∧ divT (TW κ) 0 z - 1 / 2 * dgT gW (TW κ) 0 z = -Real.exp (-z 0) / κ

/-- (57), p. 809, "oder mit Rücksicht auf (56) ∂T_σ^α/∂x_α + ½ ∂g^{μν}/∂x_σ T_{μν} = 0", with p. 810, "Dies zweite
Glied ist ein Ausdruck für Impuls bzw. Energie, welche pro Volumen und Zeiteinheit vom Gravitationsfelde auf die
Materie übertragen werden" and "Die Feldgleichungen der Gravitation enthalten also gleichzeitig vier Bedingungen,
welchen der materielle Vorgang zu genügen hat": where g is C³ and symmetric with √−g = 1 on an open set U, κ ≠ 0 and
the first row of (53) holds at every point of U, for every T: T is C¹ on U, and at every x ∈ U, for each of the four
σ, (57) holds, and its second term ½ ∂g^{μν}/∂x_σ T_{μν} is ∂t_σ^α/∂x_α. -/
def Eq57 : Prop :=
  ∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ), IsOpen U → (∀ μ ν, ContDiffOn ℝ 3 (fun y => g y μ ν) U) →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) → (∀ y ∈ U, sqrtg g y = 1) → ∀ κ : ℝ, κ ≠ 0 →
    ∀ (T : Fin 4 → Fin 4 → Pt → ℝ), (∀ y ∈ U, ∀ μ ν, row47 g y μ ν = rhs53 g κ T μ ν y) →
      (∀ α σ, ContDiffOn ℝ 1 (T α σ) U)
      ∧ ∀ x ∈ U, ∀ σ, divT T σ x + 1 / 2 * dgT g T σ x = 0 ∧ 1 / 2 * dgT g T σ x = ∑ α, pd (t49 g κ α σ) α x

/-- pp. 809–810, "Ein Vergleich mit (41b) zeigt, daß diese Gleichung bei der getroffenen Wahl für das Koordinatensystem
nichts anderes aussagt als das Verschwinden der Divergenz des Tensors der Energiekomponenten der Materie": where g is C¹
and symmetric with √−g = 1 on an open set U, at x ∈ U, for every T with T^{αβ} symmetric at x, the left side of (57) at
x is the divergence A_σ of (41) of the mixed tensor A_σ^α = T^α_σ, so (57) holds at x for σ if and only if A_σ = 0 there
("Vergleich mit (41b)": with √−g = 1 the right side of (41b) is the left side of (57)). Unprinted, the choice of
coordinates is needed: for `gE` (g = −e^{x₄}) and T^α_σ = δ^α_σ (`Tid`), with T^{αβ} symmetric, the divergence (41) is 0
at every point for every σ while the left side of (57) at σ = 4 is −½. -/
def Eq57Div : Prop :=
  (∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) → (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) → (∀ y ∈ U, sqrtg g y = 1) →
    ∀ x ∈ U, (∀ α β, Tup g T α β x = Tup g T β α x) →
      ∀ σ, div41T g T σ x = divT T σ x + 1 / 2 * dgT g T σ x)
  ∧ (∀ z α β, Tup gE Tid α β z = Tup gE Tid β α z) ∧ (∀ z σ, div41T gE Tid σ z = 0)
  ∧ ∀ z, divT Tid 3 z + 1 / 2 * dgT gE Tid 3 z = -1 / 2

/-- (57a), p. 810, "Dies tritt noch klarer hervor, wenn man statt (57) im Sinne von (41) schreibt
∂T_σ^α/∂x_α = −Γ^α_{σβ} T_α^β. Die rechte Seite drückt die energetische Einwirkung des Gravitationsfeldes auf die
Materie aus": where g is C¹ and symmetric with √−g = 1 on an open set U, at x ∈ U, for every T, the divergence A_σ of
(41) of the mixed tensor A_σ^α = T^α_σ is ∂T_σ^α/∂x_α + Γ^α_{σβ} T_α^β ("im Sinne von (41)"), so (57a) holds at x for σ
if and only if A_σ = 0 there; where g is symmetric on an open set containing x, differentiable at x with det g ≠ 0
there, for every T with T^{αβ} symmetric at x, ½ ∂g^{μν}/∂x_σ T_{μν} = Γ^α_{σβ} T_α^β at x, so (57) holds at x for σ if
and only if (57a) does. Unprinted, the symmetry of T^{αβ} is needed: for `gN` and the constant array `TA` (T^1_2 = 1,
T^{12} ≠ T^{21} at every point), the left side of (57) at σ = 2 is 0 at every point, while ∂T_σ^α/∂x_α = 0 and the right
side of (57a) is −½ there. -/
def Eq57a : Prop :=
  (∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ), IsOpen U →
    (∀ μ ν, ContDiffOn ℝ 1 (fun y => g y μ ν) U) → (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) → (∀ y ∈ U, sqrtg g y = 1) →
    ∀ x ∈ U, ∀ σ, div41T g T σ x = divT T σ x - rhs57a g T σ x)
  ∧ (∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (T : Fin 4 → Fin 4 → Pt → ℝ) (x : Pt), IsOpen U → x ∈ U →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) → (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) x) → (g x).det ≠ 0 →
    (∀ α β, Tup g T α β x = Tup g T β α x) → ∀ σ, 1 / 2 * dgT g T σ x = -rhs57a g T σ x)
  ∧ (∀ z, Tup gN TA 0 1 z ≠ Tup gN TA 1 0 z)
  ∧ ∀ z, divT TA 1 z + 1 / 2 * dgT gN TA 1 z = 0 ∧ divT TA 1 z = 0 ∧ rhs57a gN TA 1 z = -1 / 2

/-- p. 810, "Physikalisch zeigt das Auftreten des zweiten Gliedes der linken Seite, daß für die Materie allein
Erhaltungssätze des Impulses und der Energie im eigentlichen Sinne nicht, bzw. nur dann gelten, wenn die g^{μν} konstant
sind, d. h. wenn die Feldstärken der Gravitation verschwinden": where g is symmetric on an open set U containing x,
differentiable at x with det g ≠ 0 there, the second term without its factor ½, ∂g^{μν}/∂x_σ T_{μν}, vanishes at x for
every σ and every T with T_{μν} symmetric at x if and only if every ∂g^{μν}/∂x_σ is 0 at x, and that holds if and only
if every Γ^τ_{μν} is 0 at x; where every ∂g^{μν}/∂x_σ is 0 at x for one σ, the left side of (57) at x for that σ is
∂T_σ^α/∂x_α. Unprinted, "nur dann" fails for a single solution: for κ ≠ 0 the field `gN` = diag(−e^{x₁}, −e^{−x₁}, −1,
1), C^∞ and symmetric, with the matter `TN κ` satisfies the first row of (53) and √−g = 1 at every point, while
∂g^{11}/∂x₁ = e^{−x₁} and T^4_4 = −e^{−x₁}/(2κ) are nowhere 0 and ∂T_σ^α/∂x_α = 0 at every point for every σ. The
"nicht" of the sentence, a solution whose matter alone is not conserved, is `EqRow809Printed` (∂T_σ^α/∂x_α at σ = 1 is
−e^{−x₁}/(2κ) there). -/
def EqOnlyConst810 : Prop :=
  (∀ (U : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt), IsOpen U → x ∈ U →
    (∀ y ∈ U, ∀ μ ν, g y μ ν = g y ν μ) → (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) x) → (g x).det ≠ 0 →
      ((∀ σ (T : Fin 4 → Fin 4 → Pt → ℝ), (∀ μ ν, Tlow g T μ ν x = Tlow g T ν μ x) → dgT g T σ x = 0)
          ↔ ∀ σ μ ν, gdu g σ x μ ν = 0)
      ∧ ((∀ σ μ ν, gdu g σ x μ ν = 0) ↔ ∀ μ ν τ, Gam45 g μ ν τ x = 0)
      ∧ ∀ σ, (∀ μ ν, gdu g σ x μ ν = 0) → ∀ (T : Fin 4 → Fin 4 → Pt → ℝ),
          divT T σ x + 1 / 2 * dgT g T σ x = divT T σ x)
  ∧ ∀ κ : ℝ, κ ≠ 0 →
    (∀ μ ν, ContDiff ℝ ∞ (fun z => gN z μ ν)) ∧ (∀ z μ ν, gN z μ ν = gN z ν μ)
    ∧ (∀ z μ ν, row47 gN z μ ν = rhs53 gN κ (TN κ) μ ν z) ∧ (∀ z, sqrtg gN z = 1)
    ∧ (∀ z, gdu gN 0 z 0 0 = Real.exp (-z 0)) ∧ (∀ z, TN κ 3 3 z = -Real.exp (-z 0) / (2 * κ))
    ∧ ∀ z σ, divT (TN κ) σ z = 0

end Einstein1916.Grundlage
