import EinsteinFormal.Grundlage1916.Defs22

/-!
# Statements: *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 6, pp. 782–784, leg 22

A. Einstein, Annalen der Physik 49 (1916), 769–822. § 6 "Tensoren zweiten und höheren Ranges": the displays (8)–(15a)
and the unnumbered symmetry chain of p. 783, as printed (pp. 782–784), with the sentences of pp. 782–784 quoted in the
docstrings. The three displays of § 7 at the foot of p. 784 (T_{μνσ}, T^{αβγδ}, T_{αβ}^{γδ}) are leg 23.

Readings, stated once:
* As in leg 21, a component array is given at a point for one substitution with Jacobian matrix J; the laws are the
  functions of `Defs22.lean`. No statement of this file assumes `J.det ≠ 0`: each is an identity between laws, or a
  statement about arrays alone, and holds for every J (for a singular J the covariant laws are the zero maps at every
  positive rank, `covN_singular`; at rank 0 `covN J` is the identity, `EqRank0`).
* A "Tensor zweiten Ranges" is a 16-array `Matrix (Fin 4) (Fin 4) ℝ` with the laws (9), (11), (13); a "Tensor n-ten
  Ranges" is a `Tensor n` with the laws `contraN`, `covN`, `mixedN` written "entsprechend (8) und (9)". `Eq9Rank1`
  ties the two forms together at ranks 1 and 2.
* "16 beliebig gegebene A^{μν} darstellen lassen als die Summe der A^μ B^ν von vier geeignet gewählten Paaren" is
  read as: for every 16-array there are four pairs of four-vectors whose products sum to it.
* "Vertauschung irgend zweier Indizes" is the composition of the index tuple with the transposition of two positions
  (`Sym`, `Antisym`); "für jede Kombination der Indizes" and "stets" are "for all μ, ν".
* "numerisch verschiedene Komponenten" (p. 784) is read as the components that determine an antisymmetric array and
  can be prescribed freely: the 6 with μ < ν at rank 2, the 4 with strictly increasing indices at rank 3, the one
  component A^{1234} at rank 4 (every other component being 0 or ± it).
* The last sentence of p. 784, "Symmetrische Tensoren höheren als vierten Ranges gibt es in einem Kontinuum von vier
  Dimensionen nicht", is stated for antisymmetric tensors (`Eq15HigherRank`): read literally it is false (a constant
  array is symmetric at every rank), and the paragraph it closes is about antisymmetric tensors.

Not formalized here: a tensor as "ein Ding, das bezüglich eines jeden Bezugssystems durch 16 Größen beschrieben wird"
(the statements see one J); "beinahe alle Sätze … für spezielle Tensoren vom Typus (8)" beyond the representation by
four pairs (the additivity of the laws that the remark relies on is a further lemma); the tensor character of the
products T of § 7 (leg 23).
-/

namespace Einstein1916.Grundlage

/-- p. 782, (8) and (9): "so erfüllt A^{μν} gemäß (8) und (5a) das Transformationsgesetz (9)": the 16 products of the
transformed components (5a) of A and B are the law (9) applied to the 16 products of the original components. -/
def Eq8To9 : Prop := ∀ (J : Matrix (Fin 4) (Fin 4) ℝ) (A B : Fin 4 → ℝ) (σ τ : Fin 4),
  contra1 J A σ * contra1 J B τ = contra2 J (prod2 A B) σ τ

/-- p. 782, "sämtliche 16 Produkte", "durch 16 Größen (Funktionen) beschrieben", "Tensoren dritten und höheren Ranges
… mit 4³ usw. Komponenten": a component array of rank n has 4^n components, 16 at rank 2 and 4³ = 64 at rank 3. -/
def Eq9Count : Prop := (∀ n : ℕ, Fintype.card (Fin n → Fin 4) = 4 ^ n) ∧
  Fintype.card (Fin 2 → Fin 4) = 16 ∧ Fintype.card (Fin 3 → Fin 4) = 64

/-- p. 782, "Nicht jeder solcher Tensor läßt sich gemäß (8) aus zwei Vierervektoren bilden": some 16-array is the
product (8) of no pair of four-vectors. -/
def Eq8NotAll : Prop := ∃ A : Matrix (Fin 4) (Fin 4) ℝ, ∀ a b : Fin 4 → ℝ, A ≠ prod2 a b

/-- p. 782, "es ist leicht zu beweisen, daß sich 16 beliebig gegebene A^{μν} darstellen lassen als die Summe der
A^μ B^ν von vier geeignet gewählten Paaren von Vierervektoren": for every 16-array A there are four-vectors a₁, …, a₄
and b₁, …, b₄ with A^{μν} = Σ_k a_k^μ b_k^ν. -/
def Eq8Sum4 : Prop := ∀ A : Matrix (Fin 4) (Fin 4) ℝ, ∃ a b : Fin 4 → Fin 4 → ℝ,
  ∀ μ ν, A μ ν = ∑ k, a k μ * b k ν

/-- p. 782, "Ebenso erhellt aus (8) und (9), daß man in diesem Sinne den kontravarianten Vierervektor als
kontravarianten Tensor ersten Ranges auffassen kann", and p. 783, "Alle Bemerkungen, welche vorher über die
kontravarianten Tensoren gemacht wurden, gelten auch für die kovarianten Tensoren": the laws of rank n at n = 1 are
(5a) and (7), at n = 2 they are (9) and (11); the rank-1 array of a four-vector A is i ↦ A (i 0), the rank-2 array of
a 16-array is i ↦ A (i 0) (i 1). -/
def Eq9Rank1 : Prop := ∀ J : Matrix (Fin 4) (Fin 4) ℝ,
  (∀ (A : Fin 4 → ℝ) (σ : Fin 4), contraN J (fun i => A (i 0)) ![σ] = contra1 J A σ ∧
    covN J (fun i => A (i 0)) ![σ] = cov1 J A σ) ∧
  ∀ (A : Matrix (Fin 4) (Fin 4) ℝ) (σ τ : Fin 4), contraN J (fun i => A (i 0) (i 1)) ![σ, τ] = contra2 J A σ τ ∧
    covN J (fun i => A (i 0) (i 1)) ![σ, τ] = cov2 J A σ τ

/-- p. 782, (10) and (11): "Bildet man andererseits die 16 Produkte A_{μν} der Komponenten zweier kovarianter
Vierervektoren A_μ und B_ν, so gilt für diese das Transformationsgesetz (11)": the products of the transformed
components (7) of A and B are the law (11) applied to the products. -/
def Eq10To11 : Prop := ∀ (J : Matrix (Fin 4) (Fin 4) ℝ) (A B : Fin 4 → ℝ) (σ τ : Fin 4),
  cov1 J A σ * cov1 J B τ = cov2 J (prod2 A B) σ τ

/-- p. 783, (12) and (13): the tensor "vom Typus A_μ^ν = A_μ B^ν …, der bezüglich des Index μ kovariant, bezüglich
des Index ν kontravariant ist. Sein Transformationsgesetz ist (13)": the products of the transformed components (7)
of A and (5a) of B are the law (13) applied to the products. -/
def Eq12To13 : Prop := ∀ (J : Matrix (Fin 4) (Fin 4) ℝ) (A B : Fin 4 → ℝ) (σ τ : Fin 4),
  cov1 J A σ * contra1 J B τ = mixed2 J (prod2 A B) σ τ

/-- p. 783, "Bemerkung. Es ist bequem, den Skalar (Invariante) sowohl als kontravarianten wie als kovarianten Tensor
vom Range Null zu behandeln": at rank 0 both laws are the identity, for every J: the scalar is an invariant. -/
def EqRank0 : Prop := ∀ (J : Matrix (Fin 4) (Fin 4) ℝ) (T : Tensor 0), contraN J T = T ∧ covN J T = T

/-- p. 783, "Natürlich gibt es gemischte Tensoren mit beliebig vielen Indizes kovarianten und beliebig vielen Indizes
kontravarianten Charakters. Der kovariante und der kontravariante Tensor können als spezielle Fälle des gemischten
angesehen werden": the mixed law with (2, 0), (0, 2) and (1, 1) indices is (11), (9) and (13). -/
def EqMixedSpecial : Prop := ∀ (J : Matrix (Fin 4) (Fin 4) ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ) (σ τ : Fin 4),
  mixedN J (p := 2) (q := 0) (fun i _ => A (i 0) (i 1)) ![σ, τ] Fin.elim0 = cov2 J A σ τ ∧
  mixedN J (p := 0) (q := 2) (fun _ i => A (i 0) (i 1)) Fin.elim0 ![σ, τ] = contra2 J A σ τ ∧
  mixedN J (p := 1) (q := 1) (fun i i' => A (i 0) (i' 0)) ![σ] ![τ] = mixed2 J A σ τ

/-- p. 783 and p. 784, "Der Tensor A^{μν} bzw. A_{μν} ist also symmetrisch, wenn für jede Kombination der Indizes (14)
… ist" and "ist also antisymmetrisch, wenn stets (15) … ist": for a rank-2 array the definitions by the interchange
of any two indices are (14) and (15). -/
def Eq14Eq15Def : Prop := ∀ T : Tensor 2,
  (Sym T ↔ ∀ μ ν, T ![μ, ν] = T ![ν, μ]) ∧ (Antisym T ↔ ∀ μ ν, T ![μ, ν] = -T ![ν, μ])

/-- p. 783, "Es muß bewiesen werden, daß die so definierte Symmetrie eine vom Bezugssystem unabhängige Eigenschaft
ist. (Aus (9) folgt in der Tat mit Rücksicht auf (14)) A^{στ'} = … = A^{τσ'}": a symmetric 16-array has a symmetric
image under (9) (the print's chain) and under (11) ("Alle Bemerkungen … gelten auch für die kovarianten Tensoren");
and, the definition being for "zweiten oder höheren Ranges", a symmetric array of any rank has a symmetric image
under the laws of its rank (the print proves rank 2). -/
def Eq14Invariant : Prop :=
  (∀ (J : Matrix (Fin 4) (Fin 4) ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ), (∀ μ ν, A μ ν = A ν μ) →
    ∀ σ τ, contra2 J A σ τ = contra2 J A τ σ ∧ cov2 J A σ τ = cov2 J A τ σ) ∧
  ∀ (n : ℕ) (J : Matrix (Fin 4) (Fin 4) ℝ) (T : Tensor n), Sym T → Sym (contraN J T) ∧ Sym (covN J T)

/-- p. 784, "Von den 16 Komponenten A^{μν} verschwinden die vier Komponenten A^{μμ}; die übrigen sind paarweise
entgegengesetzt gleich, so daß nur 6 numerisch verschiedene Komponenten vorhanden sind (Sechservektor)": for an
antisymmetric 16-array the diagonal vanishes; the pairs μ < ν number 6; the array is determined by its components on
them; and any six values occur. -/
def Eq15Count2 : Prop :=
  (∀ A : Matrix (Fin 4) (Fin 4) ℝ, (∀ μ ν, A μ ν = -A ν μ) → ∀ μ, A μ μ = 0) ∧
  (Finset.univ.filter fun p : Fin 4 × Fin 4 => p.1 < p.2).card = 6 ∧
  (∀ A A' : Matrix (Fin 4) (Fin 4) ℝ, (∀ μ ν, A μ ν = -A ν μ) → (∀ μ ν, A' μ ν = -A' ν μ) →
    (∀ μ ν, μ < ν → A μ ν = A' μ ν) → A = A') ∧
  ∀ f : Fin 4 → Fin 4 → ℝ, ∃ A : Matrix (Fin 4) (Fin 4) ℝ, (∀ μ ν, A μ ν = -A ν μ) ∧ ∀ μ ν, μ < ν → A μ ν = f μ ν

/-- p. 784, "Ebenso sieht man, daß der antisymmetrische Tensor A^{μνσ} (dritten Ranges) nur vier numerisch
verschiedene Komponenten hat": the strictly increasing index triples number 4; an antisymmetric array of rank 3 is
determined by its components on them; and any four values occur. -/
def Eq15Count3 : Prop :=
  (Finset.univ.filter fun g : Fin 3 → Fin 4 => ∀ a b, a < b → g a < g b).card = 4 ∧
  (∀ T T' : Tensor 3, Antisym T → Antisym T' → (∀ g, (∀ a b, a < b → g a < g b) → T g = T' g) → T = T') ∧
  ∀ f : (Fin 3 → Fin 4) → ℝ, ∃ T : Tensor 3, Antisym T ∧ ∀ g, (∀ a b, a < b → g a < g b) → T g = f g

/-- p. 784, "der antisymmetrische Tensor A^{μνστ} nur eine einzige [numerisch verschiedene Komponente]": every
component of an antisymmetric array of rank 4 is 0, A^{1234} or −A^{1234} (`id` is the tuple (1, 2, 3, 4)); the array
is determined by A^{1234}; and any value occurs. -/
def Eq15Count4 : Prop :=
  (∀ T : Tensor 4, Antisym T → ∀ i, T i = 0 ∨ T i = T id ∨ T i = -T id) ∧
  (∀ T T' : Tensor 4, Antisym T → Antisym T' → T id = T' id → T = T') ∧
  ∀ c : ℝ, ∃ T : Tensor 4, Antisym T ∧ T id = c

/-- p. 784, "Symmetrische Tensoren höheren als vierten Ranges gibt es in einem Kontinuum von vier Dimensionen nicht",
stated for the antisymmetric tensors the paragraph is about (the header says why): an antisymmetric array of rank
n ≥ 5 is zero. -/
def Eq15HigherRank : Prop := ∀ n : ℕ, 5 ≤ n → ∀ T : Tensor n, Antisym T → T = 0

end Einstein1916.Grundlage
