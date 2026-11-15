import EinsteinFormal.Grundlage1916.Defs23

/-!
# Statements: *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 7, pp. 784–786, leg 23

A. Einstein, Annalen der Physik 49 (1916), 769–822. § 7 "Multiplikation der Tensoren": the three T displays at the foot
of p. 784, the contraction display of p. 785, the two D displays of p. 785, the theorem of pp. 785–786 with the three
displays of its proof, and the two inner products of p. 786, as printed (pp. 784–786), with the sentences of pp. 784–786
quoted in the docstrings. The display ds² = g_{μν} dx_μ dx_ν of § 8 on p. 786 is leg 24.

Readings, stated once:
* As in legs 21–22, a component array is given at a point for one substitution with Jacobian matrix J; the laws are the
  functions of `Defs22.lean` and the operations those of `Defs23.lean`. Ten of the fifteen statements assume `J.det ≠
  0`: `Eq785ContractTensor`, `Eq785InnerMixedTensor`, `Eq785Theorem`, `Eq786InvOf9`, `Eq786Bracket`, `Eq786General`,
  `Eq786SecondForm`, `Eq786SymmetrizedStep`, `Eq786SymmetricForm`, `Eq786FourthForm`; each of them uses the inverse
  relations J⁻¹ J = 1 and J J⁻¹ = 1 ("Umkehrung von (9)", "Verallgemeinerung von (13)") or the free choice of the primed
  components. The other five hold for every J. Without the hypothesis `Eq785ContractTensor` fails when no covariant
  index survives the contraction, at every input rank q + 2, at J = 0 and at P = diag(1, 0, 0, 0)
  (`contract_singular_fails`), and holds at a singular J when one survives, both sides vanishing
  (`contract_singular_pos`) and `Eq785Theorem` fails at J = 0 (A = 0, A′ ≠ 0).
* "Äußere Multiplikation": the components of the product are all the products of a component of A with a component of B,
  in the order the displays write them (A's indices first, within each variance block for `mouter`); `outer` and
  `mouter` of `Defs23.lean`.
* "Verjüngung": one covariant and one contravariant index set equal and summed over, at any pair of positions
  (`contract a b`); the display of p. 785 contracts the first of each kind, "nach den Indizes ν, σ" on p. 785 the
  second covariant with the first contravariant.
* "Wenn A_{μν} B^{μν} für jede Wahl des Tensors B^{μν} eine Invariante ist": for every 16-array B (its components in the
  new system being those of the law (9)), the two sums A′_{στ} B′^{στ} and A_{μν} B^{μν} are equal, for the one J at
  hand; A′ is an arbitrary 16-array (the components in the new system of a quantity not yet known to be a tensor) and
  "hat Tensorcharakter" is A′ = (11) of A. "Für Tensoren beliebigen Ranges und Charakters" is read with `pairM` and
  `mixedN` at every (p, q), the inner product pairing each index of A with an index of B of the other character.
* The third form (p. 786, "falls man außerdem weiß, daß A_{μν} der Symmetriebedingung genügt") is read with the
  symmetry condition on the components in both systems, A_{μν} = A_{νμ} and A′_{στ} = A′_{τσ}: the print's step divides
  A′_{στ} + A′_{τσ} = 2 A′_{στ} as well as A_{μν} + A_{νμ} = 2 A_{μν}; with the symmetry of A alone the statement fails
  (J = 1, A = 0, A′ antisymmetric and nonzero). The intermediate claim, the tensor character of (A_{μν} + A_{νμ}), is
  its
  own statement with no symmetry hypothesis (`Eq786SymmetrizedStep`).
* The fourth form (p. 786, "die Größen A_{μν} B^ν … einen Tensor ersten Ranges bilden"): the four quantities are
  covariant (D_μ of p. 785), so "einen Tensor ersten Ranges bilden" is: their values in the new system,
  A′_{στ} B′^τ, are the law (7) applied to their values A_{μν} B^ν in the old.

Not formalized here: a tensor as one object with components in every reference system (the statements see one J; `mixedN
J (mixedN K A) = mixedN (J K) A` is a further lemma); "der Beweis ist stets analog zu führen" (the general statement is
proved once, in its own way); the generalizations the print announces without stating them, of the third form "auf den
Fall kovarianter und kontravarianter Tensoren beliebigen Ranges" and of the fourth "auf beliebige Tensoren"; the route
"aus der Tensordarstellung gemäß der Verallgemeinerung von (12) in Verbindung mit (6)" for the tensor character of the
contraction (the other route, "aus der Verallgemeinerung von (13)", is the one proved).
-/

namespace Einstein1916.Grundlage

open Matrix Finset

/-- p. 784, the three displays T_{μνσ} = A_{μν} B_σ, T^{αβγδ} = A^{αβ} B^{γδ}, T_{αβ}^{γδ} = A_{αβ} B^{γδ} as outer products,
and "Der Beweis des Tensorcharakters der T ergibt sich unmittelbar … aus den Transformationsregeln (9), (11), (13)":
for every J the law applied to the product is the product of the laws applied to the factors. -/
def Eq784OuterT : Prop :=
  (∀ (A : Tensor 2) (B : Tensor 1) (μ ν σ : Fin 4), outer A B ![μ, ν, σ] = A ![μ, ν] * B ![σ]) ∧
  (∀ (A B : Tensor 2) (α β γ δ : Fin 4), outer A B ![α, β, γ, δ] = A ![α, β] * B ![γ, δ]) ∧
  (∀ (A : MTensor 2 0) (B : MTensor 0 2) (α β γ δ : Fin 4),
    mouter A B ![α, β] ![γ, δ] = A ![α, β] Fin.elim0 * B Fin.elim0 ![γ, δ]) ∧
  ∀ J : Matrix (Fin 4) (Fin 4) ℝ,
    (∀ (A : Tensor 2) (B : Tensor 1), covN J (outer A B) = outer (covN J A) (covN J B)) ∧
    (∀ (A B : Tensor 2), contraN J (outer A B) = outer (contraN J A) (contraN J B)) ∧
    ∀ (A : MTensor 2 0) (B : MTensor 0 2), mixedN J (mouter A B) = mouter (mixedN J A) (mixedN J B)

/-- p. 784, "Man erhält aus den Komponenten eines Tensors vom Range z und eines solchen vom Range z′ die Komponenten
eines Tensors vom Range z + z′, indem man alle Komponenten des ersten mit allen Komponenten des zweiten paarweise
multipliziert": the product has 4^z · 4^{z′} components, and at every rank each law applied to the product is the
product of the laws applied to the factors; "Die Gleichungen (8), (10), (12) sind selbst Beispiele äußerer
Multiplikation (von Tensoren ersten Ranges)": (8) is the outer product of two rank-1 arrays. -/
def EqOuterGeneral : Prop :=
  (∀ p q : ℕ, Fintype.card (Fin (p + q) → Fin 4) = 4 ^ p * 4 ^ q) ∧
  (∀ (p q : ℕ) (J : Matrix (Fin 4) (Fin 4) ℝ) (A : Tensor p) (B : Tensor q),
    contraN J (outer A B) = outer (contraN J A) (contraN J B) ∧ covN J (outer A B) = outer (covN J A) (covN J B)) ∧
  (∀ (p q p' q' : ℕ) (J : Matrix (Fin 4) (Fin 4) ℝ) (A : MTensor p q) (B : MTensor p' q'),
    mixedN J (mouter A B) = mouter (mixedN J A) (mixedN J B)) ∧
  ∀ (A B : Fin 4 → ℝ) (μ ν : Fin 4),
    prod2 A B μ ν = outer (fun i : Fin 1 → Fin 4 => A (i 0)) (fun i : Fin 1 → Fin 4 => B (i 0)) ![μ, ν]

/-- p. 785, the display A^δ_β = A^{αδ}_{αβ} (= Σ_α A^{αδ}_{αβ}) and "aus diesem, abermals durch Verjüngung, den Tensor
nullten Ranges A = A^β_β = A^{αβ}_{αβ}". -/
def Eq785ContractDisplays : Prop :=
  (∀ (A : MTensor 2 2) (β δ : Fin 4), contract 0 0 A ![β] ![δ] = ∑ α, A ![α, β] ![α, δ]) ∧
  ∀ A : MTensor 2 2, contract 0 0 (contract 0 0 A) Fin.elim0 Fin.elim0 = ∑ β, ∑ α, A ![α, β] ![α, β]

/-- pp. 784–785, "Aus jedem gemischten Tensor kann ein Tensor von einem um zwei kleineren Range gebildet werden …";
p. 785, "Der Beweis dafür, daß das Ergebnis der Verjüngung wirklich Tensorcharakter besitzt, ergibt sich … aus der
Verallgemeinerung von (13)": for det J ≠ 0, at every rank and every pair of positions, the contraction of the
transformed array is the transform of the contraction. -/
def Eq785ContractTensor : Prop := ∀ (p q : ℕ) (J : Matrix (Fin 4) (Fin 4) ℝ), J.det ≠ 0 →
  ∀ (a : Fin (p + 1)) (b : Fin (q + 1)) (A : MTensor (p + 1) (q + 1)),
    contract a b (mixedN J A) = mixedN J (contract a b A)

/-- p. 785, "Innere und gemischte Multiplikation der Tensoren. Diese bestehen in der Kombination der äußeren
Multiplikation mit der Verjüngung", with the examples: D^σ_{μν} = A_{μν} B^σ (the outer product), D_μ = D^ν_{μν} =
A_{μν} B^ν ("durch Verjüngung nach den Indizes ν, σ"), "das innere Produkt A_{μν} B^{μν}" ("durch äußere Multiplikation
und zweimalige Verjüngung"), and D^τ_μ = A_{μν} B^{ντ} ("durch äußere Produktbildung und einmalige Verjüngung"). -/
def Eq785InnerMixedExamples : Prop :=
  (∀ (A : Matrix (Fin 4) (Fin 4) ℝ) (B : Fin 4 → ℝ) (μ ν σ : Fin 4),
    mouter (covM A) (contraM1 B) ![μ, ν] ![σ] = A μ ν * B σ) ∧
  (∀ (A : Matrix (Fin 4) (Fin 4) ℝ) (B : Fin 4 → ℝ) (μ : Fin 4),
    contract 1 0 (mouter (covM A) (contraM1 B) : MTensor (2 + 0) (0 + 1)) ![μ] Fin.elim0 = ∑ ν, A μ ν * B ν) ∧
  (∀ A B : Matrix (Fin 4) (Fin 4) ℝ,
    contract 0 0 (contract 0 0 (mouter (covM A) (contraM B) : MTensor (2 + 0) (0 + 2))) Fin.elim0 Fin.elim0 =
      inner2 A B) ∧
  ∀ (A B : Matrix (Fin 4) (Fin 4) ℝ) (μ τ : Fin 4),
    contract 1 0 (mouter (covM A) (contraM B) : MTensor (2 + 0) (0 + 2)) ![μ] ![τ] = ∑ ν, A μ ν * B ν τ

/-- p. 785: the examples have tensor character, for det J ≠ 0. "Durch Verjüngung nach den Indizes ν, σ entsteht der
kovariante Vierervektor" D_μ: the law (7) applied to A_{μν} B^ν is A′_{στ} B′^τ formed from (11) and (5a);
"Nach dem soeben Dargelegten ist A_{μν} B^{μν} ein Skalar, wenn A_{μν} und B^{στ} Tensoren sind": the inner product of
(11) of A with (9) of B is that of A with B; "den gemischten Tensor zweiten Ranges D^τ_μ = A_{μν} B^{ντ}": the law (13)
applied to it is A′_{σν} B′^{ντ} formed from (11) and (9). -/
def Eq785InnerMixedTensor : Prop := ∀ J : Matrix (Fin 4) (Fin 4) ℝ, J.det ≠ 0 →
  (∀ (A : Matrix (Fin 4) (Fin 4) ℝ) (B : Fin 4 → ℝ),
    cov1 J (fun μ => ∑ ν, A μ ν * B ν) = fun σ => ∑ τ, cov2 J A σ τ * contra1 J B τ) ∧
  (∀ A B : Matrix (Fin 4) (Fin 4) ℝ, inner2 (cov2 J A) (contra2 J B) = inner2 A B) ∧
  ∀ A B : Matrix (Fin 4) (Fin 4) ℝ,
    mixed2 J (fun μ τ => ∑ ν, A μ ν * B ν τ) = fun σ τ' => ∑ ν, cov2 J A σ ν * contra2 J B ν τ'

/-- p. 785, "Wenn A_{μν} B^{μν} für jede Wahl des Tensors B^{μν} eine Invariante ist, so hat A_{μν} Tensorcharakter":
for det J ≠ 0, if A′_{στ} B′^{στ} = A_{μν} B^{μν} for every 16-array B, with B′ the law (9) of B, then A′ is the law (11)
of A. -/
def Eq785Theorem : Prop := ∀ J : Matrix (Fin 4) (Fin 4) ℝ, J.det ≠ 0 →
  ∀ A A' : Matrix (Fin 4) (Fin 4) ℝ, (∀ B, inner2 A' (contra2 J B) = inner2 A B) →
    ∀ σ τ, A' σ τ = cov2 J A σ τ

/-- p. 786, "Nach der Umkehrung von (9) ist aber B^{μν} = (∂x_μ/∂x_σ′)(∂x_ν/∂x_τ′) B^{στ′}": for det J ≠ 0 the
components of B are recovered from those of (9) by the inverse Jacobian. -/
def Eq786InvOf9 : Prop := ∀ J : Matrix (Fin 4) (Fin 4) ℝ, J.det ≠ 0 →
  ∀ (B : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4), B μ ν = ∑ σ, ∑ τ, J⁻¹ μ σ * J⁻¹ ν τ * contra2 J B σ τ

/-- p. 786, "Dies, eingesetzt in obige Gleichung, liefert: (A′_{στ} − (∂x_μ/∂x_σ′)(∂x_ν/∂x_τ′) A_{μν}) B^{στ′} = 0": under
the hypothesis of the theorem, the bracket summed against B′ vanishes for every 16-array B′ (every B′ being the law
(9) of some B when det J ≠ 0). -/
def Eq786Bracket : Prop := ∀ J : Matrix (Fin 4) (Fin 4) ℝ, J.det ≠ 0 →
  ∀ A A' : Matrix (Fin 4) (Fin 4) ℝ, (∀ B, inner2 A' (contra2 J B) = inner2 A B) →
    ∀ B' : Matrix (Fin 4) (Fin 4) ℝ,
      ∑ σ, ∑ τ, (A' σ τ - ∑ μ, ∑ ν, J⁻¹ μ σ * J⁻¹ ν τ * A μ ν) * B' σ τ = 0

/-- p. 786, "Dies kann bei beliebiger Wahl von B^{στ′} nur dann erfüllt sein, wenn die Klammer verschwindet, woraus mit
Rücksicht auf (11) die Behauptung folgt": a 16-array whose sum against every B′ vanishes is 0, and the bracket's
second term is the law (11). -/
def Eq786BracketVanishes : Prop :=
  (∀ C : Matrix (Fin 4) (Fin 4) ℝ, (∀ B' : Matrix (Fin 4) (Fin 4) ℝ, ∑ σ, ∑ τ, C σ τ * B' σ τ = 0) → C = 0) ∧
  ∀ (J A : Matrix (Fin 4) (Fin 4) ℝ) (σ τ : Fin 4), (∑ μ, ∑ ν, J⁻¹ μ σ * J⁻¹ ν τ * A μ ν) = cov2 J A σ τ

/-- p. 786, "Dieser Satz gilt entsprechend für Tensoren beliebigen Ranges und Charakters": for det J ≠ 0 and every
(p, q), the inner product of two arrays of opposite character is invariant when both transform by their laws, and
an array whose inner product with every transformed B of the opposite character is invariant is the transform of A. -/
def Eq786General : Prop := ∀ (p q : ℕ) (J : Matrix (Fin 4) (Fin 4) ℝ), J.det ≠ 0 →
  (∀ (A : MTensor p q) (B : MTensor q p), pairM (mixedN J A) (mixedN J B) = pairM A B) ∧
  ∀ A A' : MTensor p q, (∀ B : MTensor q p, pairM A' (mixedN J B) = pairM A B) → A' = mixedN J A

/-- p. 786, "Sind B^μ und C^ν beliebige Vektoren, und ist bei jeder Wahl derselben das innere Produkt A_{μν} B^μ C^ν ein
Skalar, so ist A_{μν} ein kovarianter Tensor": for det J ≠ 0, if A′_{στ} B′^σ C′^τ = A_{μν} B^μ C^ν for all B, C, with
B′, C′ the law (5a) of B, C, then A′ is the law (11) of A. -/
def Eq786SecondForm : Prop := ∀ J : Matrix (Fin 4) (Fin 4) ℝ, J.det ≠ 0 →
  ∀ A A' : Matrix (Fin 4) (Fin 4) ℝ,
    (∀ B C : Fin 4 → ℝ, ∑ σ, ∑ τ, A' σ τ * contra1 J B σ * contra1 J C τ = ∑ μ, ∑ ν, A μ ν * B μ * C ν) →
    ∀ σ τ, A' σ τ = cov2 J A σ τ

/-- p. 786, "Denn auf dem vorhin angegebenen Wege beweist man den Tensorcharakter von (A_{μν} + A_{νμ})": for det J ≠ 0,
if A′_{στ} B′^σ B′^τ = A_{μν} B^μ B^ν for every four-vector B, then A′_{στ} + A′_{τσ} is the law (11) of A_{μν} + A_{νμ};
no symmetry is assumed. -/
def Eq786SymmetrizedStep : Prop := ∀ J : Matrix (Fin 4) (Fin 4) ℝ, J.det ≠ 0 →
  ∀ A A' : Matrix (Fin 4) (Fin 4) ℝ,
    (∀ B : Fin 4 → ℝ, ∑ σ, ∑ τ, A' σ τ * contra1 J B σ * contra1 J B τ = ∑ μ, ∑ ν, A μ ν * B μ * B ν) →
    ∀ σ τ, A' σ τ + A' τ σ = cov2 J A σ τ + cov2 J A τ σ

/-- p. 786, "Dieser letztere Satz gilt auch dann noch, wenn nur die speziellere Aussage zutrifft, daß bei beliebiger
Wahl des Vierervektors B^μ das skalare Produkt A_{μν} B^μ B^ν ein Skalar ist, falls man außerdem weiß, daß A_{μν} der
Symmetriebedingung A_{μν} = A_{νμ} genügt": for det J ≠ 0, with the symmetry condition on the components in both
systems, the quadratic hypothesis for every four-vector B gives A′ = (11) of A ("woraus dann wegen der
Symmetrieeigenschaft der Tensorcharakter von A_{μν} selbst folgt"). -/
def Eq786SymmetricForm : Prop := ∀ J : Matrix (Fin 4) (Fin 4) ℝ, J.det ≠ 0 →
  ∀ A A' : Matrix (Fin 4) (Fin 4) ℝ, (∀ μ ν, A μ ν = A ν μ) → (∀ σ τ, A' σ τ = A' τ σ) →
    (∀ B : Fin 4 → ℝ, ∑ σ, ∑ τ, A' σ τ * contra1 J B σ * contra1 J B τ = ∑ μ, ∑ ν, A μ ν * B μ * B ν) →
    ∀ σ τ, A' σ τ = cov2 J A σ τ

/-- p. 786, "Wenn die Größen A_{μν} B^ν bei beliebiger Wahl des Vierervektors B^ν einen Tensor ersten Ranges bilden, so
ist A_{μν} ein Tensor zweiten Ranges": for det J ≠ 0, if for every four-vector B the four quantities A′_{στ} B′^τ (B′ the
law (5a) of B) are the law (7) applied to the quantities A_{μν} B^ν, then A′ is the law (11) of A ("Ist nämlich C^μ ein
beliebiger Vierervektor, so ist … das innere Produkt A_{μν} C^μ B^ν … ein Skalar, woraus die Behauptung folgt"). -/
def Eq786FourthForm : Prop := ∀ J : Matrix (Fin 4) (Fin 4) ℝ, J.det ≠ 0 →
  ∀ A A' : Matrix (Fin 4) (Fin 4) ℝ,
    (∀ B : Fin 4 → ℝ, (fun σ => ∑ τ, A' σ τ * contra1 J B τ) = cov1 J (fun μ => ∑ ν, A μ ν * B ν)) →
    ∀ σ τ, A' σ τ = cov2 J A σ τ

end Einstein1916.Grundlage
