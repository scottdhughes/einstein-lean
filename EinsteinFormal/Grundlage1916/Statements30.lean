import EinsteinFormal.Grundlage1916.Defs30

/-!
# Statements: *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 14, pp. 802–804, leg 30

A. Einstein, Annalen der Physik 49 (1916), 769–822. § 14 "Die Feldgleichungen der Gravitation bei Abwesenheit von
Materie": (47) of p. 803, as printed (p. 803), with the sentences of pp. 803–804 and footnote 1) of p. 804 quoted in the
docstrings. § 14 opens at the foot of p. 802 and ends at the top of p. 804 before § 15.

Readings, stated once:
* Indices: Lean's 0, 1, 2, 3 are Einstein's 1, 2, 3, 4. B^ϱ_{μστ} is leg 28's `B43` (the contravariant index first),
  B_{μν} its `B44`, (43) contracted over τ and ϱ; Γ^τ_{μν} is leg 29's `Gam45 g μ ν τ y` = −{μν, τ}; √−g is `sqrtg`
  (√ of −det g); g alone is the determinant of the g_{μν}, as in the print (g ≠ 0, g < 0, g = −1); g^{αβ} is `gup`; a
  change of coordinates is a bijection e of the whole coordinate space, J = `jac e y`, g′ the law (11) (`cov2`) of g at
  every point, as in legs 25–28.
* The first row of (47) is `row47`, Σ_α ∂Γ^α_{μν}/∂x_α + Σ_α Σ_β Γ^α_{μβ} Γ^β_{να}, the summation convention of p. 781
  written out. With `Gam45` = −{μν, τ} and α, β renamed in the product, it is R_{μν} of (44) (unprinted; with the
  proofs). "bei der von uns getroffenen Wahl für das Koordinatensystem" is the choice √−g = 1 of p. 801 (leg 28's
  `EqCoordChoice`), on an open set.
* "in einem gewissen endlichen Gebiete": an open set U of the coordinate space (bounded or not) on which g is constant.
  "auch bezüglich
  jedes anderen Koordinatensystems … für das betrachtete Gebiet": at the images e(y), y ∈ U, under every change of
  coordinates e, C³ with C³ inverse, with g C² on the whole space, symmetric and g ≠ 0 everywhere (the hypotheses of
  leg 28's `EqRiemTensor`; sufficient, none shown necessary).
* "eine zu weitgehende": B^ϱ_{μστ} = 0 at a point gives B_{μν} = 0 there, and B_{μν} = 0 does not give B^ϱ_{μστ} = 0.
  The field of a mass point is physics and is not formalized; `ppG` stands in for it: B_{μν} = 0 and (47) at every
  point, B¹_{331} = −1 at every point. "durch keine Wahl des Koordinatensystems „wegtransformiert“, d. h. auf den Fall
  konstanter g_{μν} transformiert": whenever a change of coordinates e carries a field g to `ppG` by the law (11) (`ppG`
  in the system x′ = e(x), g in the system x), g is constant on no nonempty open set; g and e are assumed as in
  `EqRiemTensor`.
* "symmetrischen Tensors B_{μν}": `EqBSymm`, under the hypotheses of leg 28's `Eq44` (C² at y, symmetric on an open set
  around y, g < 0 at y), through which the proof goes; sufficient, not shown necessary.
* "10 Gleichungen für die 10 Größen g_{μν}": the index pairs μ ≤ ν number 10; a symmetric array is fixed by its
  entries at those pairs; where B_{μν} is symmetric, B_{μν} = 0 for all μ, ν iff at those pairs. The print does not
  claim the ten equations independent, and nothing here does.
* Footnote 1) of p. 804: λ is any real constant. Of its first sentence, the presupposition that B_{μν} + λ g_{μν}
  (g^{αβ} B_{αβ}) is a tensor (the law (11), for every λ) is formalized; its assertion, the footnote's proposed
  correction of the classification, is not (next bullet; the footnote's family omits c g_{μν}, `EqCosmoTerm`). Its
  second sentence holds for λ ≠ −¼, pointwise and with g ≠ 0 at the point as the only hypothesis (in Lean even that one
  is idle, `eqFootnoteLam_det_idle`; in the print g ≠ 0 gives g^{αβ} its meaning), and fails for λ = −¼ (the field
  `dsG`); `EqFootnoteLam` states both, so the sentence is read for λ ≠ −¼.
* "Denn es gibt außer B_{μν} keinen Tensor zweiten Ranges, der aus den g_{μν} und deren Ableitungen gebildet ist, keine
  höheren als zweite Ableitungen enthält und in letzteren linear ist": the classification is not formalized.
  `EqCosmoTerm` is the counterexample of its literal reading, in which "linear" means affine in the second derivatives
  (as B_{μν} itself is, through its products of first derivatives).
* Regularity, carried inline. `EqSpecial`, the first part of `EqVanishRegion` and of `EqTooStrong`, and the second part
  of `EqFootnoteLam` are pointwise or need no differentiability; `Eq47` takes g symmetric on an open set around y and g
  C² at y, and √−g = 1 as a premise of its first part (in its second part, with g symmetric on an open set and C² at
  each of its points, √−g = 1 is on both sides of the equivalence); the tensor laws (`EqVanishRegion`, `EqFootnoteLam`,
  `EqCosmoTerm`) and the last part of `EqTooStrong` take the hypotheses of leg 28's `EqRiemTensor` and `Eq44Tensor`.
  `EqBSymm` and the third part of `EqTenEquations` state their hypotheses in their own bullet, and the clauses on the
  fixed fields `ppG` and `dsG` take none.

Not formalized here: "Wir unterscheiden im folgenden zwischen „Gravitationsfeld“ und „Materie“" and the rest of that
paragraph (terminology); "Dabei verwenden wir wieder dieselbe Methode wie im vorigen Paragraphen" (a method); the
field of a mass point (leg 30b, for Schwarzschild's exterior field) and "es ist klar"; "Deshalb liegt es nahe … zu
verlangen" (a choice); the classification behind "ein Minimum von Willkür"; p. 804, "in erster Näherung das Newtonsche
Attraktionsgesetz, in zweiter Näherung die Erklärung der von Leverrier entdeckten … Perihelbewegung des Merkur
liefern" (§§ 21–22 of the paper, and the 18 November legs); "muß nach meiner Ansicht von der physikalischen
Richtigkeit der Theorie überzeugen" (a judgement); "aus der Forderung der allgemeinen Relativität auf rein
mathematischem Wege fließenden" (p. 804, a claim of derivability: no Prop states that general covariance alone yields
the equations); changes of coordinates defined only on a region, and fields g regular and nondegenerate only near the
region for the second part of `EqVanishRegion`, the last part of `EqTooStrong` and the tensor laws (every change of
coordinates here is a bijection of the whole space, and the hypotheses are global; for regions, `EqRiemTensorRegion` of
leg 28c is the law of B^ϱ_{μστ}, whose contraction is that of B_{μν}, and `CovG800` of leg 80b the law of the
corresponding G_{μν} of 1915). -/

namespace Einstein1916.Grundlage

open Matrix Finset
open Einstein1915.Nov4 (Pt pd br)
open scoped ContDiff

/-- p. 803, "Ein Spezialfall, in welchem die gesuchten Feldgleichungen jedenfalls erfüllt sein müssen, ist der der
ursprünglichen Relativitätstheorie, in dem die g_{μν} gewisse konstante Werte haben": for every constant field,
B_{μν} = 0 and the first row of (47) hold at every point; the constant field (4) (`flatMetric`) satisfies both rows of
(47) at every point. -/
def EqSpecial : Prop :=
  (∀ (G : Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (μ ν : Fin 4), B44 (fun _ => G) y μ ν = 0) ∧
  (∀ (G : Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (μ ν : Fin 4), row47 (fun _ => G) y μ ν = 0) ∧
  ∀ y : Pt, (∀ μ ν, row47 flatMetric y μ ν = 0) ∧ sqrtg flatMetric y = 1

/-- p. 803, "Dies sei der Fall in einem gewissen endlichen Gebiete in bezug auf ein bestimmtes Koordinatensystem K₀.
In bezug auf dies System verschwinden sämtliche Komponenten B^ϱ_{μστ} des Riemannschen Tensors [Gleichung (43)].
Diese verschwinden dann für das betrachtete Gebiet auch bezüglich jedes anderen Koordinatensystems": where g is
constant on an open set U, every B^ϱ_{μστ} vanishes at every point of U (no other hypothesis); for a change of
coordinates e (C³ both ways), g′ the law (11) of g, the g_{μν} C² on the whole space, symmetric and g ≠ 0 everywhere,
every B^ϱ_{μστ} of g′ vanishes at e(y) for every y in U. -/
def EqVanishRegion : Prop :=
  (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (G : Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt), IsOpen U →
    (∀ z ∈ U, g z = G) → ∀ y ∈ U, ∀ ρ μ σ τ, B43 g y ρ μ σ τ = 0) ∧
  ∀ (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (G : Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (e : Pt ≃ Pt), IsOpen U →
    (∀ z ∈ U, g z = G) → ContDiff ℝ 3 e → ContDiff ℝ 3 e.symm →
    (∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z))) → (∀ μ ν, ContDiff ℝ 2 (fun z => g z μ ν)) →
    (∀ z μ ν, g z μ ν = g z ν μ) → (∀ z, (g z).det ≠ 0) → ∀ y ∈ U, ∀ ρ μ σ τ, B43 g' (e y) ρ μ σ τ = 0

/-- p. 803, "Die gesuchten Gleichungen des materiefreien Gravitationsfeldes müssen also jedenfalls erfüllt sein, wenn
alle B^ϱ_{μστ} verschwinden. Aber diese Bedingung ist jedenfalls eine zu weitgehende. Denn es ist klar, daß z. B. das
von einem Massenpunkte in seiner Umgebung erzeugte Gravitationsfeld sicherlich durch keine Wahl des
Koordinatensystems „wegtransformiert“, d. h. auf den Fall konstanter g_{μν} transformiert werden kann", with "welche im
speziellen erfüllt sind, wenn sämtliche B^ϱ_{μστ} verschwinden": B^ϱ_{μστ} = 0 at a point gives B_{μν} = 0 there (no
hypothesis); and not conversely: the field `ppG` (C^∞, symmetric, g = −1 everywhere) has B_{μν} = 0 and satisfies
both rows of (47) at every point, has B¹_{331} (Lean's `B43 ppG y 0 2 2 0`) = −1 at every point, and whenever a change
of coordinates e (C³ both ways) carries a field g (C² on the whole space, symmetric, g ≠ 0 everywhere) to `ppG` by the
law (11), g is constant on no nonempty open set. -/
def EqTooStrong : Prop :=
  (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt), (∀ ρ μ σ τ, B43 g y ρ μ σ τ = 0) → ∀ μ ν, B44 g y μ ν = 0) ∧
  (∀ μ ν, ContDiff ℝ ∞ (fun z => ppG z μ ν)) ∧ (∀ z μ ν, ppG z μ ν = ppG z ν μ) ∧ (∀ z, (ppG z).det = -1) ∧
  (∀ y, (∀ μ ν, B44 ppG y μ ν = 0) ∧ (∀ μ ν, row47 ppG y μ ν = 0) ∧ sqrtg ppG y = 1) ∧
  (∀ y, B43 ppG y 0 2 2 0 = -1) ∧
  ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (e : Pt ≃ Pt) (G : Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt),
    ContDiff ℝ 3 e → ContDiff ℝ 3 e.symm → (∀ z, ppG (e z) = Matrix.of (cov2 (jac e z) (g z))) →
    (∀ μ ν, ContDiff ℝ 2 (fun z => g z μ ν)) → (∀ z μ ν, g z μ ν = g z ν μ) → (∀ z, (g z).det ≠ 0) →
    IsOpen U → (∀ z ∈ U, g z = G) → U = ∅

/-- p. 803, "Deshalb liegt es nahe, für das materiefreie Gravitationsfeld das Verschwinden des aus dem Tensor
B^ϱ_{μστ} abgeleiteten symmetrischen Tensors B_{μν} zu verlangen": B_{μν} is symmetric at y for the g_{μν} C² at y,
symmetric on an open set U containing y, and g < 0 at y. -/
def EqBSymm : Prop := ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt), IsOpen U → y ∈ U →
  (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) y) → (g y).det < 0 →
  ∀ μ ν, B44 g y μ ν = B44 g y ν μ

/-- p. 803, "Man erhält so 10 Gleichungen für die 10 Größen g_{μν}": the index pairs μ ≤ ν number 10; two symmetric
arrays that agree at those pairs are equal; and under the hypotheses of `EqBSymm`, B_{μν} = 0 for all μ, ν iff
B_{μν} = 0 for μ ≤ ν. -/
def EqTenEquations : Prop :=
  (Finset.univ.filter (fun p : Fin 4 × Fin 4 => p.1 ≤ p.2)).card = 10 ∧
  (∀ A B : Matrix (Fin 4) (Fin 4) ℝ, (∀ μ ν, A μ ν = A ν μ) → (∀ μ ν, B μ ν = B ν μ) →
    (∀ μ ν, μ ≤ ν → A μ ν = B μ ν) → A = B) ∧
  ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt), IsOpen U → y ∈ U →
    (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) y) → (g y).det < 0 →
    ((∀ μ ν, B44 g y μ ν = 0) ↔ ∀ μ ν, μ ≤ ν → B44 g y μ ν = 0)

/-- (47), p. 803, "Diese Gleichungen lauten mit Rücksicht auf (44) bei der von uns getroffenen Wahl für das
Koordinatensystem für das materiefreie Feld ∂Γ^α_{μν}/∂x_α + Γ^α_{μβ} Γ^β_{να} = 0, √−g = 1": where √−g = 1 on an open
set U containing y, with the g_{μν} symmetric on U and C² at y, B_{μν} at y is the left side of the first row of (47)
(`row47`); so, for the g_{μν} symmetric on an open set U and C² at every point of U, both rows of (47) hold at every
point of U iff B_{μν} = 0 and √−g = 1 at every point of U. -/
def Eq47 : Prop :=
  (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt), IsOpen U → y ∈ U → (∀ z ∈ U, sqrtg g z = 1) →
    (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) → (∀ μ ν, ContDiffAt ℝ 2 (fun z => g z μ ν) y) →
    ∀ μ ν, B44 g y μ ν = row47 g y μ ν) ∧
  ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt), IsOpen U → (∀ z ∈ U, ∀ μ ν, g z μ ν = g z ν μ) →
    (∀ z ∈ U, ∀ μ ν, ContDiffAt ℝ 2 (fun w => g w μ ν) z) →
    ((∀ z ∈ U, (∀ μ ν, row47 g z μ ν = 0) ∧ sqrtg g z = 1) ↔
      (∀ z ∈ U, (∀ μ ν, B44 g z μ ν = 0) ∧ sqrtg g z = 1))

/-- Footnote 1) of p. 804, "Eigentlich läßt sich dies nur von dem Tensor B_{μν} + λ g_{μν} (g^{αβ} B_{αβ}) behaupten,
wobei λ eine Konstante ist. Setzt man jedoch diesen = 0, so kommt man wieder zu den Gleichungen B_{μν} = 0" (`Blam`):
for every constant λ the array obeys the law (11) under the hypotheses of leg 28's `Eq44Tensor`; for λ ≠ −¼ its
vanishing at a point where g ≠ 0 gives B_{μν} = 0 there (no other hypothesis); for λ = −¼ this fails: the field `dsG`
(C^∞, symmetric, g < 0 everywhere) has B_{μν} − ¼ g_{μν} (g^{αβ} B_{αβ}) = 0 at every point and B₄₄ (Lean's
`B44 dsG y 3 3`) = 3 at every point. -/
def EqFootnoteLam : Prop :=
  (∀ (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (e : Pt ≃ Pt) (y : Pt) (lam : ℝ),
    ContDiff ℝ 3 e → ContDiff ℝ 3 e.symm → (∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z))) →
    (∀ μ ν, ContDiff ℝ 2 (fun z => g z μ ν)) → (∀ z μ ν, g z μ ν = g z ν μ) → (∀ z, (g z).det ≠ 0) →
    ∀ μ ν, Blam g' lam (e y) μ ν = cov2 (jac e y) (Matrix.of (Blam g lam y)) μ ν) ∧
  (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) (lam : ℝ), lam ≠ -1 / 4 → (g y).det ≠ 0 →
    (∀ μ ν, Blam g lam y μ ν = 0) → ∀ μ ν, B44 g y μ ν = 0) ∧
  (∀ μ ν, ContDiff ℝ ∞ (fun z => dsG z μ ν)) ∧ (∀ z μ ν, dsG z μ ν = dsG z ν μ) ∧ (∀ z, (dsG z).det < 0) ∧
  ∀ y, (∀ μ ν, Blam dsG (-1 / 4) y μ ν = 0) ∧ B44 dsG y 3 3 = 3

/-- The counterexample of the literal reading of pp. 803–804, "Es muß darauf hingewiesen werden, daß der Wahl dieser
Gleichungen ein Minimum von Willkür anhaftet. Denn es gibt außer B_{μν} keinen Tensor zweiten Ranges, der aus den
g_{μν} und deren Ableitungen gebildet ist, keine höheren als zweite Ableitungen enthält und in letzteren linear ist",
with footnote 1) of p. 804: the term c g_{μν}, which neither the sentence nor the footnote names. Not the print's claim;
the classification itself is not formalized. For every constant c, B_{μν} + c g_{μν} obeys the law (11) under the
hypotheses of leg 28's `Eq44Tensor`; for c = −3 the field `dsG` satisfies B_{μν} + c g_{μν} = 0 at every point and not
B_{μν} = 0; the constant field (4) satisfies B_{μν} = 0 at every point and, for every c ≠ 0, not
B_{μν} + c g_{μν} = 0, nor is B_{μν} + c g_{μν} there a multiple of the footnote's tensor for any λ. -/
def EqCosmoTerm : Prop :=
  (∀ (g g' : Pt → Matrix (Fin 4) (Fin 4) ℝ) (e : Pt ≃ Pt) (y : Pt) (c : ℝ),
    ContDiff ℝ 3 e → ContDiff ℝ 3 e.symm → (∀ z, g' (e z) = Matrix.of (cov2 (jac e z) (g z))) →
    (∀ μ ν, ContDiff ℝ 2 (fun z => g z μ ν)) → (∀ z μ ν, g z μ ν = g z ν μ) → (∀ z, (g z).det ≠ 0) →
    ∀ μ ν, B44 g' (e y) μ ν + c * g' (e y) μ ν
      = cov2 (jac e y) (Matrix.of fun a b => B44 g y a b + c * g y a b) μ ν) ∧
  (∀ y μ ν, B44 dsG y μ ν + (-3) * dsG y μ ν = 0) ∧ (∀ y, B44 dsG y 3 3 ≠ 0) ∧
  (∀ y μ ν, B44 flatMetric y μ ν = 0) ∧
  ∀ c : ℝ, c ≠ 0 → ∀ y, B44 flatMetric y 3 3 + c * flatMetric y 3 3 ≠ 0 ∧
    ∀ a lam : ℝ, ¬ ∀ μ ν, B44 flatMetric y μ ν + c * flatMetric y μ ν = a * Blam flatMetric lam y μ ν

end Einstein1916.Grundlage
