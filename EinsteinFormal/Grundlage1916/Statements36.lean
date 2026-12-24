import EinsteinFormal.Grundlage1916.Defs36

/-!
# Statements: *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 20, pp. 812–815, leg 36

A. Einstein, Annalen der Physik 49 (1916), 769–822. § 20 "Maxwellsche elektromagnetische Feldgleichungen für das
Vakuum", the last section of part D: every display of pp. 812–815, (59), (60), (60a), (61), (60b), (62), (63), (64), the
row J¹ = 𝔦_x, …, J⁴ = ϱ, (63a), (65), (65a), the five unnumbered rows of p. 814, the unnumbered row of p. 815, (66) and
(66a), as printed (pp. 812–815), with the sentences between them quoted, in whole or in part, in the docstrings or below
among what is not formalized. Part E (§ 21) opens on p. 816 (leg 37).

Readings, stated once:
* Indices and layer as in legs 31–35: Lean's 0, 1, 2, 3 are Einstein's 1, 2, 3, 4; x₄ = t. g^{μν} is leg 24's `gup`,
  √−g leg 27's `sqrtg`; (59) is leg 27's `rot36` of φ ((36)); the left side of (60) with ∂x_σ in its third term is the
  last member of (37), leg 27's `B37 F y ϱ σ τ`; the divergence of a contravariant six-vector of (40) is leg 27's sum
  of `ext38`; T_{μν}, T^{αβ} of a mixed array are leg 32's `Tlow`, `Tup`; ∂T_σ^α/∂x_α, ∂g^{μν}/∂x_σ T_{μν} and the right
  side of (57a) are leg 34's `divT`, `dgT`, `rhs57a`. The field (4) at a point is g = diag(−1, −1, −1, 1) there;
  everywhere it is leg 25's `flatMetric`.
* The summation convention of p. 781 is written out. (60) as printed has ∂x_ϱ in its third term, ∂F_{ϱσ}/∂x_τ +
  ∂F_{στ}/∂x_ϱ + ∂F_{τϱ}/∂x_ϱ: ϱ occurs twice in that term, where the convention sums it, and the printed form is no
  rank-three tensor equation under it (with the repeated ϱ summed it is a family of equations that (59) does not give,
  `printed60_sum_false`); (60a) writes out the third term with ∂x_σ. The Props use ∂x_σ (`B37`). `P60`, with ϱ, σ, τ
  held fixed, is a contrast, not a reading: `Eq60` shows it fails for a potential where (60) holds.
* (62) as printed reads "g^{μα} q^{νβ} F_{αβ}", an italic q for the second g, an undefined symbol; the Props use
  g^{νβ} (`up62`). No printed-form control.
* "welche Größen im Spezialfall der speziellen Relativitätstheorie den Größen h_x …. 𝔢_z gleich sind": the print sets an
  italic h_x where (61) has 𝔥_x, the quantities of (61); read 𝔥_x (`Eq63a`).
* The unnumbered row of p. 815 as printed reads "− ½ F^{μτ} F_{μν} g^{νϱ} ∂g_{στ}/∂x_σ". Under the convention of
  p. 781 it is summed over σ with ϱ free, a vector in ϱ, while the term it evaluates, the second term of the row that
  splits the bracket on p. 814, has the free index σ of ∂/∂x_σ. The Props use ∂g_{ϱτ}/∂x_σ (`row815`); `row815P` is the
  printed row under the convention, and `Eq66Rows` shows it is not that second term (leg 27's `dField`, `F1424`).
* "ϰ_σ" of (65) takes J^μ as given; in the rows of p. 814 J^μ is replaced by the left side of (63) ("Aus (63) und (65)
  ergibt sich zunächst"), so there ϰ_σ is `kap65 F (div63 (up62 g F)) y σ`.
* "Nimmt man alle drei berechneten Glieder zusammen, so erhält man die Relation (66)": the three terms give ϰ_σ =
  ∂T_σ^ν/∂x_ν − (the second term of the split row of p. 814, `X66`) in every system of coordinates; (66) follows from it
  where F_{αβ} F^{αβ} g^{μν} ∂g_{μν}/∂x_σ = 0, which holds where √−g = 1 on an open set, the choice of coordinates (§§ 8
  and 12; the second row of (47) in § 14) (`Eq66`).
* "Mit Hilfe von (61) und (64) zeigt man leicht, daß diese Energiekomponenten … im Falle der speziellen
  Relativitätstheorie die wohlbekannten Maxwell-Pointingschen Ausdrücke ergeben" ("Pointingschen" so printed): the
  expressions are unprinted; `EqPoynting815` states them (the energy density ½(𝔢² + 𝔥²), the vector 𝔢 × 𝔥, the
  stresses 𝔢_j𝔢_k + 𝔥_j𝔥_k − ½ δ_{jk}(𝔢² + 𝔥²)).
* Regularity, carried inline where a clause needs it. `Eq60` takes each φ_ν C² at the point for (60), nothing for the
  antisymmetry clauses. The second clause of `Eq60a`, `Eq60b`, the first clause of `Eq63a` and `EqMaxwell813` take the
  array antisymmetric on an open set U containing the point (the rows differentiate its components), no
  differentiability (`pd` is 0 where a component is not differentiable, and the identities hold componentwise). The
  first clause of `Eq63` takes F antisymmetric at the point, any g; its second g symmetric with √−g = 1 on U, each
  g_{μν} and F_{αβ} differentiable at the point and F antisymmetric there. `Eq65a` and `EqPoynting815` are algebra at a
  point (F antisymmetric there; g = (4) there for `EqPoynting815` and the second clause of `Eq63a`). `Eq66Rows`, `Eq66`
  and the third clause of `Eq66Equiv` take g symmetric on U, each g_{μν} differentiable at the point with det g ≠ 0
  there, F antisymmetric on U with each F_{αβ} differentiable at the point, and (60) at the point (all 64 components);
  the clause of (66) and that third clause add √−g = 1 on U. The first clause of `Eq66Equiv` takes only the hypotheses
  on g, for every F; its second only g symmetric at the point. The contrast and control clauses (the fourth of `Eq60`,
  `phiC`; the third of `Eq63` and the second of `Eq66`, `gE` with `F14`; the three control conjuncts of `Eq66Rows`,
  `dField` with `F1424`; the first clause of `Eq60a`, for every F) take no hypothesis. Sufficient, not shown necessary;
  the choice √−g = 1 for (63) and for (66) cannot be dropped without replacement (leg 33's `gE` with `F14`): a constant
  √−g of any positive value serves (`eq63_eq66_const_volume`), and for (66) the exact condition is F_{αβ} F^{αβ} g^{μν}
  ∂g_{μν}/∂x_σ = 0.

Not formalized here: φ_ν "des Vierervektors des elektromagnetischen Potentials", F_{ϱσ} "des kovarianten
Sechservektors des elektromagnetischen Feldes", F^{μν} "kontravarianten Sechservektor", J^μ "kontravarianten
Vierervektor", ϰ_σ "kovarianter Vierervektor" as tensor characters (§§ 5–8, legs 21–24, and leg 27's `Eq37Tensor` for
(37); the antisymmetry of F_{ϱσ}, F^{μν} and the left side of (60) is stated); "Dieses Gleichungssystem entspricht dem
zweiten Gleichungssystem Maxwells" and "Das erste Maxwellsche System erhalten wir durch Verallgemeinerung der von
Minkowski angegebenen Form" beyond (60b), (63a) and `EqMaxwell813` (the identification with Maxwell's systems as
physics, and the history); "gegenüber beliebigen Substitutionen von der Determinante 1 … invariante" as a law of
transformation (the transformation of (40) is leg 27's; the substitutions of determinant 1 keep √−g = 1, and those
that keep it are the ones with |det| = 1, leg 24); "der elektrischen Vakuumstromdichte"; "dessen Komponenten gleich
sind dem negativen Impuls bzw. der Energie, welche pro Zeit- und Volumeinheit auf das elektromagnetische Feld von den
elektrischen Massen übertragen werden" and "Sind die elektrischen Massen frei … so wird der kovariante Vierervektor
ϰ_σ verschwinden" (physics); "Es sind also die T_σ^ν die Energiekomponenten des elektromagnetischen Feldes" (the
reading of (57), leg 34); the two paragraphs that close § 20 and part D, "Wir haben nun die allgemeinsten Gesetze
abgeleitet, welchen das Gravitationsfeld und die Materie genügen, indem wir uns konsequent eines Koordinatensystems
bedienten, für welches √−g = 1 wird …" (methodological; legs 33–36 state where √−g = 1 is used) and "Immerhin ist die
Frage nicht ohne formales Interesse, ob … auch ohne Spezialisierung des Koordinatensystems Erhaltungssätze von der
Gestalt der Gleichung (56) sowie Feldgleichungen der Gravitation von der Art der Gleichungen (52) bzw. (52a) gelten …
Ich habe gefunden, daß beides in der Tat der Fall ist" (a claim stated without its derivation, "da doch etwas sachlich
Neues dabei nicht herauskommt"; such equations are (18) and (21) of the Hamilton paper of 1916, `Eq18` and `Eq21` of
leg 51). -/

namespace Einstein1916.Grundlage

open Matrix Finset
open Einstein1915.Nov4 (Pt pd)

/-- (59) and (60), p. 812, "Aus ihnen bilden wir gemäß (36) die Komponenten F_{ϱσ} des kovarianten Sechservektors des
elektromagnetischen Feldes gemäß dem Gleichungssystem (59) … Aus (59) folgt, daß das Gleichungssystem (60) erfüllt
ist, dessen linke Seite gemäß (37) ein antisymmetrischer Tensor dritten Ranges ist", (60) with ∂x_σ in its third term
(the print has ∂x_ϱ): F_{ϱσ} of (59) is antisymmetric at every point for every φ; where each φ_ν is C² at x, (60) holds
at x for all ϱ, σ, τ; for every φ the left side of (60) is antisymmetric at every point (leg 22's `Antisym` at rank 3).
Unprinted, a contrast with the printed third denominator ∂x_ϱ (ϱ, σ, τ held fixed): for φ = (0, 0, x₁²/2, 0)
(`phiC`), at every point the printed form at (ϱ, σ, τ) = (1, 2, 3) is 1, while (60) there is 0. -/
def Eq60 : Prop :=
  (∀ (φ : Pt → Fin 4 → ℝ) (y : Pt) (μ ν : Fin 4), rot36 φ y μ ν = -rot36 φ y ν μ)
  ∧ (∀ (φ : Pt → Fin 4 → ℝ) (x : Pt), (∀ ν, ContDiffAt ℝ 2 (fun z => φ z ν) x) →
      ∀ ρ σ τ, B37 (rot36 φ) x ρ σ τ = 0)
  ∧ (∀ (φ : Pt → Fin 4 → ℝ) (y : Pt), Antisym (fun i : Fin 3 → Fin 4 => B37 (rot36 φ) y (i 0) (i 1) (i 2)))
  ∧ ∀ y, P60 (rot36 phiC) y 0 1 2 = 1 ∧ B37 (rot36 phiC) y 0 1 2 = 0

/-- (60a), p. 812, "Das System (60) enthält also im wesentlichen 4 Gleichungen, die ausgeschrieben wie folgt lauten":
the four rows of (60a) are the left side of (60) at (ϱ, σ, τ) = (2, 3, 4), (3, 4, 1), (4, 1, 2), (1, 2, 3), at every
point for every F; where F is antisymmetric on an open set U containing x, (60) holds at x for all 64 (ϱ, σ, τ) if
and only if the four rows of (60a) vanish at x. -/
def Eq60a : Prop :=
  (∀ (F : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt),
    row60a F y = ![B37 F y 1 2 3, B37 F y 2 3 0, B37 F y 3 0 1, B37 F y 0 1 2])
  ∧ ∀ (F : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (x : Pt), IsOpen U → x ∈ U →
    (∀ z ∈ U, ∀ μ ν, F z μ ν = -F z ν μ) → ((∀ ρ σ τ, B37 F x ρ σ τ = 0) ↔ ∀ k, row60a F x k = 0)

/-- (61) and (60b), p. 813, "Dieses Gleichungssystem entspricht dem zweiten Gleichungssystem Maxwells. Man erkennt dies
sofort, indem man setzt (61). Dann kann man statt (60a) in üblicher Schreibweise der dreidimensionalen Vektoranalyse
setzen (60b)", x₄ = t: where F is antisymmetric on an open set U containing x, with 𝔥, 𝔢 of (61), the four rows of
(60a) at x are the x-component of ∂𝔥/∂t + rot 𝔢, its y-component with the opposite sign, its z-component and div 𝔥;
so (60a) holds at x if and only if (60b) does. -/
def Eq60b : Prop := ∀ (F : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (x : Pt), IsOpen U → x ∈ U →
  (∀ z ∈ U, ∀ μ ν, F z μ ν = -F z ν μ) →
    row60a F x 0 = dt3 (h61 F) x 0 + rot3 (e61 F) x 0 ∧ row60a F x 1 = -(dt3 (h61 F) x 1 + rot3 (e61 F) x 1)
    ∧ row60a F x 2 = dt3 (h61 F) x 2 + rot3 (e61 F) x 2 ∧ row60a F x 3 = div3 (h61 F) x
    ∧ ((∀ k, row60a F x k = 0) ↔ (∀ k, dt3 (h61 F) x k + rot3 (e61 F) x k = 0) ∧ div3 (h61 F) x = 0)

/-- (62) and (63), p. 813, "Wir führen den zu F_{αβ} gehörigen kontravarianten Sechservektor (62) ein … dann kann man
das mit Rücksicht auf (40) gegenüber beliebigen Substitutionen von der Determinante 1 (gemäß der von uns getroffenen
Koordinatenwahl) invariante Gleichungssystem ansetzen: (63)", (62) with g^{νβ} (the print has q^{νβ}): F^{μν} of (62) is
antisymmetric at y where F_{αβ} is, for every g; where g is symmetric with √−g = 1 on an open set U containing x, each
g_{μν} and each F_{αβ} differentiable at x and F antisymmetric at x, the left side of (63) at x is the divergence of
(40) of the contravariant six-vector F^{μν} (leg 27's sum of `ext38`). Unprinted, the choice of coordinates cannot be
dropped without replacement: for `gE` (g = −e^{x₄}) and F_{14} = 1 (`F14`), at every point the left side of (63) at μ =
1 is e^{−x₄} and the divergence of (40) is ½ e^{−x₄}. -/
def Eq63 : Prop :=
  (∀ (g F : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt), (∀ α β, F y α β = -F y β α) →
    ∀ μ ν, up62 g F y μ ν = -up62 g F y ν μ)
  ∧ (∀ (g F : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (x : Pt), IsOpen U → x ∈ U →
      (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (∀ z ∈ U, sqrtg g z = 1) →
      (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) x) → (∀ α β, DifferentiableAt ℝ (fun z => F z α β) x) →
      (∀ α β, F x α β = -F x β α) → ∀ μ, div63 (up62 g F) x μ = ∑ β, ext38 g (up62 g F) x μ β β)
  ∧ ∀ y, div63 (up62 gE F14) y 0 = Real.exp (-y 3) ∧ ∑ β, ext38 gE (up62 gE F14) y 0 β β = Real.exp (-y 3) / 2

/-- (64), the row of J and (63a), p. 813, "Setzt man nämlich (64), welche Größen im Spezialfall der speziellen
Relativitätstheorie den Größen h_x …. 𝔢_z gleich sind, und außerdem J¹ = 𝔦_x, J² = 𝔦_y, J³ = 𝔦_z, J⁴ = ϱ, so erhält man
an Stelle von (63) (63a)" (the print's italic h_x read 𝔥_x, the quantity of (61)): for a contravariant array G
antisymmetric on an open set U containing x, with 𝔥′, 𝔢′ of (64), the four rows of the left side of (63) at x are the
x-, y-, z-components of rot 𝔥′ − ∂𝔢′/∂t and div 𝔢′, so (63) holds at x for J if and only if (63a) does, with 𝔦 = (J¹,
J², J³) and ϱ = J⁴; where g is (4) at y and F_{αβ} is antisymmetric at y, 𝔥′ and 𝔢′ of F^{μν} of (62) at y are 𝔥 and 𝔢
of (61). -/
def Eq63a : Prop :=
  (∀ (G : Pt → Matrix (Fin 4) (Fin 4) ℝ) (J : Pt → Fin 4 → ℝ) (U : Set Pt) (x : Pt), IsOpen U → x ∈ U →
    (∀ z ∈ U, ∀ μ ν, G z μ ν = -G z ν μ) →
      div63 G x 0 = rot3 (h64 G) x 0 - dt3 (e64 G) x 0 ∧ div63 G x 1 = rot3 (h64 G) x 1 - dt3 (e64 G) x 1
      ∧ div63 G x 2 = rot3 (h64 G) x 2 - dt3 (e64 G) x 2 ∧ div63 G x 3 = div3 (e64 G) x
      ∧ ((∀ μ, div63 G x μ = J x μ) ↔
          (∀ k, rot3 (h64 G) x k - dt3 (e64 G) x k = i65 J x k) ∧ div3 (e64 G) x = J x 3))
  ∧ ∀ (g F : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt), g y = Matrix.diagonal ![-1, -1, -1, 1] →
    (∀ α β, F y α β = -F y β α) → h64 (up62 g F) y = h61 F y ∧ e64 (up62 g F) y = e61 F y

/-- pp. 813–814, "Die Gleichungen (60), (62) und (63) bilden also die Verallgemeinerung der Maxwellschen
Feldgleichungen des Vakuums bei der von uns bezüglich der Koordinatenwahl getroffenen Festsetzung": in the field (4)
(`flatMetric`), where F is antisymmetric on an open set U containing x, (60) at x for all ϱ, σ, τ and (63) at x for J,
with F^{μν} of (62), hold if and only if Maxwell's equations ∂𝔥/∂t + rot 𝔢 = 0, div 𝔥 = 0, rot 𝔥 − ∂𝔢/∂t = 𝔦,
div 𝔢 = ϱ hold at x, with 𝔥, 𝔢 of (61), 𝔦 = (J¹, J², J³) and ϱ = J⁴. -/
def EqMaxwell813 : Prop := ∀ (F : Pt → Matrix (Fin 4) (Fin 4) ℝ) (J : Pt → Fin 4 → ℝ) (U : Set Pt) (x : Pt),
  IsOpen U → x ∈ U → (∀ z ∈ U, ∀ μ ν, F z μ ν = -F z ν μ) →
    (((∀ ρ σ τ, B37 F x ρ σ τ = 0) ∧ ∀ μ, div63 (up62 flatMetric F) x μ = J x μ) ↔
      (∀ k, dt3 (h61 F) x k + rot3 (e61 F) x k = 0) ∧ div3 (h61 F) x = 0
      ∧ (∀ k, rot3 (h61 F) x k - dt3 (e61 F) x k = i65 J x k) ∧ div3 (e61 F) x = J x 3)

/-- (65) and (65a), p. 814, "Wir bilden das innere Produkt (65). Seine Komponenten lauten gemäß (61) in
dreidimensionaler Schreibweise (65a)": where F is antisymmetric at y, with 𝔥, 𝔢 of (61), 𝔦 = (J¹, J², J³) and ϱ = J⁴,
"ϰ_1 = ϱ𝔢_x + [𝔦, 𝔥]_x" and "ϰ_4 = −(𝔦, 𝔢)", [𝔦, 𝔥] the vector product and (𝔦, 𝔢) the scalar product; unprinted, the
two dotted rows: ϰ_2 = ϱ𝔢_y + [𝔦, 𝔥]_y and ϰ_3 = ϱ𝔢_z + [𝔦, 𝔥]_z. -/
def Eq65a : Prop := ∀ (F : Pt → Matrix (Fin 4) (Fin 4) ℝ) (J : Pt → Fin 4 → ℝ) (y : Pt),
  (∀ μ ν, F y μ ν = -F y ν μ) →
    (∀ k : Fin 3, kap65 F J y k.castSucc = J y 3 * e61 F y k + crossProduct (i65 J y) (h61 F y) k)
    ∧ kap65 F J y 3 = -(i65 J y ⬝ᵥ e61 F y)

/-- The rows of pp. 814–815, "Aus (63) und (65) ergibt sich zunächst ϰ_σ = F_{σμ} ∂F^{μν}/∂x_ν = ∂/∂x_ν(F_{σμ} F^{μν})
− F^{μν} ∂F_{σμ}/∂x_ν. Das zweite Glied der rechten Seite gestattet vermöge (60) die Umformung F^{μν} ∂F_{σμ}/∂x_ν
= − ½ F^{μν} ∂F_{μν}/∂x_σ = − ½ g^{μα} g^{νβ} F_{αβ} ∂F_{μν}/∂x_σ, welch letzterer Ausdruck aus Symmetriegründen auch
in der Form − ¼ [g^{μα} g^{νβ} F_{αβ} ∂F_{μν}/∂x_σ + g^{μα} g^{νβ} ∂F_{αβ}/∂x_σ F_{μν}] geschrieben werden kann. Dafür
aber läßt sich setzen − ¼ ∂/∂x_σ(g^{μα} g^{νβ} F_{αβ} F_{μν}) + ¼ F_{αβ} F_{μν} ∂/∂x_σ(g^{μα} g^{νβ}). Das erste dieser
Glieder lautet in kürzerer Schreibweise − ¼ ∂/∂x_σ(F^{μν} F_{μν}), das zweite ergibt nach Ausführung der
Differentiation nach einiger Umformung − ½ F^{μτ} F_{μν} g^{νϱ} ∂g_{στ}/∂x_σ", the last with ∂g_{ϱτ} (`row815`): where
g is symmetric on an open set U containing x, each g_{μν} differentiable at x with det g ≠ 0 there, F antisymmetric on
U with each F_{αβ} differentiable at x, and (60) holds at x for all ϱ, σ, τ, with J^μ the left side of (63), each row
holds at x for every σ. Unprinted, a contrast with the printed row under the convention of p. 781 (σ summed, ϱ free):
for leg 27's `dField` and F_{14} = F_{24} = 1 (`F1424`, for which (60) holds), at the origin the printed row at ϱ = 2
is ½ while the row with ∂g_{ϱτ} at σ = 2 is 0. -/
def Eq66Rows : Prop :=
  (∀ (g F : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (x : Pt), IsOpen U → x ∈ U →
    (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) x) → (g x).det ≠ 0 →
    (∀ z ∈ U, ∀ μ ν, F z μ ν = -F z ν μ) → (∀ α β, DifferentiableAt ℝ (fun z => F z α β) x) →
    (∀ ρ σ τ, B37 F x ρ σ τ = 0) → ∀ σ,
      kap65 F (div63 (up62 g F)) x σ
        = ∑ ν, pd (fun z => ∑ μ, F z σ μ * up62 g F z μ ν) ν x
          - ∑ μ, ∑ ν, up62 g F x μ ν * pd (fun z => F z σ μ) ν x
      ∧ ∑ μ, ∑ ν, up62 g F x μ ν * pd (fun z => F z σ μ) ν x
          = -(1 / 2) * ∑ μ, ∑ ν, up62 g F x μ ν * pd (fun z => F z μ ν) σ x
      ∧ -(1 / 2) * ∑ μ, ∑ ν, up62 g F x μ ν * pd (fun z => F z μ ν) σ x
          = -(1 / 2) * ∑ μ, ∑ ν, ∑ α, ∑ β, gup (g x) μ α * gup (g x) ν β * F x α β * pd (fun z => F z μ ν) σ x
      ∧ -(1 / 2) * ∑ μ, ∑ ν, ∑ α, ∑ β, gup (g x) μ α * gup (g x) ν β * F x α β * pd (fun z => F z μ ν) σ x
          = -(1 / 4) * (∑ μ, ∑ ν, ∑ α, ∑ β, gup (g x) μ α * gup (g x) ν β * F x α β * pd (fun z => F z μ ν) σ x
            + ∑ μ, ∑ ν, ∑ α, ∑ β, gup (g x) μ α * gup (g x) ν β * pd (fun z => F z α β) σ x * F x μ ν)
      ∧ -(1 / 4) * (∑ μ, ∑ ν, ∑ α, ∑ β, gup (g x) μ α * gup (g x) ν β * F x α β * pd (fun z => F z μ ν) σ x
            + ∑ μ, ∑ ν, ∑ α, ∑ β, gup (g x) μ α * gup (g x) ν β * pd (fun z => F z α β) σ x * F x μ ν)
          = -(1 / 4) * pd (fun z => ∑ μ, ∑ ν, ∑ α, ∑ β, gup (g z) μ α * gup (g z) ν β * F z α β * F z μ ν) σ x
            + X66 g F σ x
      ∧ -(1 / 4) * pd (fun z => ∑ μ, ∑ ν, ∑ α, ∑ β, gup (g z) μ α * gup (g z) ν β * F z α β * F z μ ν) σ x
          = -(1 / 4) * pd (fun z => ∑ μ, ∑ ν, up62 g F z μ ν * F z μ ν) σ x
      ∧ X66 g F σ x = row815 g F σ x)
  ∧ row815P dField F1424 1 0 = 1 / 2 ∧ row815 dField F1424 1 0 = 0 ∧ ∀ ρ σ τ, B37 F1424 0 ρ σ τ = 0

/-- (66) and (66a), p. 815, "Nimmt man alle drei berechneten Glieder zusammen, so erhält man die Relation (66) wobei
(66a)": under the hypotheses of `Eq66Rows`, at x for every σ, ϰ_σ − (∂T_σ^ν/∂x_ν + the second term of (66)) = ⅛ F_{αβ}
F^{αβ} g^{μν} ∂g_{μν}/∂x_σ, and the second term of (66) is −(the second term of the split row) − ⅛ F_{αβ} F^{αβ} g^{μν}
∂g_{μν}/∂x_σ; where moreover √−g = 1 on U, (66) holds at x. Unprinted, the choice of coordinates cannot be dropped
without replacement: for `gE` and F_{14} = 1 (`F14`), for which (60) holds, at every point ϰ_4 − (the right side of
(66)) = −¼ e^{−x₄}. -/
def Eq66 : Prop :=
  (∀ (g F : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (x : Pt), IsOpen U → x ∈ U →
    (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) x) → (g x).det ≠ 0 →
    (∀ z ∈ U, ∀ μ ν, F z μ ν = -F z ν μ) → (∀ α β, DifferentiableAt ℝ (fun z => F z α β) x) →
    (∀ ρ σ τ, B37 F x ρ σ τ = 0) →
      (∀ σ, kap65 F (div63 (up62 g F)) x σ - (divT (T66 g F) σ x + t66 g F σ x)
          = 1 / 8 * ff g F x * ∑ μ, ∑ ν, gup (g x) μ ν * pd (fun z => g z μ ν) σ x
        ∧ t66 g F σ x = -X66 g F σ x - 1 / 8 * ff g F x * ∑ μ, ∑ ν, gup (g x) μ ν * pd (fun z => g z μ ν) σ x)
      ∧ ((∀ z ∈ U, sqrtg g z = 1) → ∀ σ, kap65 F (div63 (up62 g F)) x σ = divT (T66 g F) σ x + t66 g F σ x))
  ∧ ∀ y, (∀ ρ σ τ, B37 F14 y ρ σ τ = 0)
    ∧ kap65 F14 (div63 (up62 gE F14)) y 3 - (divT (T66 gE F14) 3 y + t66 gE F14 3 y) = -(1 / 4) * Real.exp (-y 3)

/-- p. 815, "Die Gleichung (66) ist für verschwindendes ϰ_σ wegen (30) mit (57) bzw. (57a) gleichwertig": where g is
symmetric on an open set U containing x, each g_{μν} differentiable at x with det g ≠ 0 there, the second term of (66)
at x is ½ ∂g^{μν}/∂x_σ T_{μν}, the second term of (57), for every F; where g is symmetric at x, T^{αβ} of (66a) is
symmetric at x, for every F; under the hypotheses of `Eq66Rows` with √−g = 1 on U, ϰ_σ = 0 at x for every σ if
and only if (57) holds at x for (66a) for every σ, and if and only if (57a) does. -/
def Eq66Equiv : Prop :=
  (∀ (g F : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (x : Pt), IsOpen U → x ∈ U →
    (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) x) → (g x).det ≠ 0 →
    ∀ σ, t66 g F σ x = 1 / 2 * dgT g (T66 g F) σ x)
  ∧ (∀ (g F : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt), (∀ μ ν, g x μ ν = g x ν μ) →
    ∀ α β, Tup g (T66 g F) α β x = Tup g (T66 g F) β α x)
  ∧ ∀ (g F : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (x : Pt), IsOpen U → x ∈ U →
    (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (∀ μ ν, DifferentiableAt ℝ (fun z => g z μ ν) x) → (g x).det ≠ 0 →
    (∀ z ∈ U, ∀ μ ν, F z μ ν = -F z ν μ) → (∀ α β, DifferentiableAt ℝ (fun z => F z α β) x) →
    (∀ ρ σ τ, B37 F x ρ σ τ = 0) → (∀ z ∈ U, sqrtg g z = 1) →
      ((∀ σ, kap65 F (div63 (up62 g F)) x σ = 0) ↔ ∀ σ, divT (T66 g F) σ x + 1 / 2 * dgT g (T66 g F) σ x = 0)
      ∧ ((∀ σ, kap65 F (div63 (up62 g F)) x σ = 0) ↔ ∀ σ, divT (T66 g F) σ x = rhs57a g (T66 g F) σ x)

/-- p. 815, "Mit Hilfe von (61) und (64) zeigt man leicht, daß diese Energiekomponenten des elektromagnetischen Feldes
im Falle der speziellen Relativitätstheorie die wohlbekannten Maxwell-Pointingschen Ausdrücke ergeben" (so printed):
where g is (4) at y and F is antisymmetric at y, with 𝔥, 𝔢 of (61), T_4^4 = ½(𝔢 · 𝔢 + 𝔥 · 𝔥), T_4^k = (𝔢 × 𝔥)_k,
T_k^4 = −(𝔢 × 𝔥)_k and T_j^k = 𝔢_j 𝔢_k + 𝔥_j 𝔥_k − δ_{jk} ½(𝔢 · 𝔢 + 𝔥 · 𝔥) for j, k = 1, 2, 3 (unprinted: the
expressions). -/
def EqPoynting815 : Prop := ∀ (g F : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt),
  g y = Matrix.diagonal ![-1, -1, -1, 1] → (∀ μ ν, F y μ ν = -F y ν μ) →
    T66 g F 3 3 y = (e61 F y ⬝ᵥ e61 F y + h61 F y ⬝ᵥ h61 F y) / 2
    ∧ (∀ k : Fin 3, T66 g F k.castSucc 3 y = crossProduct (e61 F y) (h61 F y) k)
    ∧ (∀ k : Fin 3, T66 g F 3 k.castSucc y = -crossProduct (e61 F y) (h61 F y) k)
    ∧ ∀ j k : Fin 3, T66 g F k.castSucc j.castSucc y
        = e61 F y j * e61 F y k + h61 F y j * h61 F y k
          - (if j = k then (e61 F y ⬝ᵥ e61 F y + h61 F y ⬝ᵥ h61 F y) / 2 else 0)

end Einstein1916.Grundlage
