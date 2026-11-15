import EinsteinFormal.Grundlage1916.Defs22

/-!
# Definitions for *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 7

A. Einstein, Annalen der Physik 49 (1916), 769–822; § 7 "Multiplikation der Tensoren", pp. 784–786: the three T displays
at the foot of p. 784, the contraction display of p. 785, the two D displays of p. 785, the hypothesis of the theorem of
p. 785 and the two displays of its proof on p. 786, the inner products A_{μν} B^μ C^ν and A_{μν} B^μ B^ν of p. 786, as
printed.

The layer is that of legs 21–22 (`Defs21.lean`, `Defs22.lean`): component arrays at a point, Lean's index 0, 1, 2, 3 for
Einstein's 1, 2, 3, 4, a matrix `J` with `J σ ν` = ∂x'_σ/∂x_ν for the substitution at hand and `J⁻¹ ν σ` = ∂x_ν/∂x'_σ
(Lean's `Matrix.inv`, the zero matrix when det J = 0); the laws `contra1`, `cov1` (rank 1), `contra2`, `cov2`, `mixed2`
(16-arrays), `contraN`, `covN`, `mixedN` (`Tensor n`, `MTensor p q`). The statements of this leg that use the inverse
relations J⁻¹ J = 1 and J J⁻¹ = 1 assume `J.det ≠ 0`; `Statements23.lean` lists them.

* `outer A B` and `mouter A B` are the outer products ("äußere Multiplikation"): the components of the product are all
  the products of a component of A with a component of B, the indices of A first (for `mouter` within each variance
  block: the covariant indices of A, then of B; the contravariant indices of A, then of B; `mouter_blocks`).
  `Fin.castAdd` and `Fin.natAdd` split the index tuple of the product into A's part and B's part.
* `contract a b A` is the "Verjüngung" of a mixed array: the covariant index at position `a` and the contravariant
  index at position `b` are set equal and summed over ("einen Index kovarianten und einen Index kontravarianten
  Charakters gleichsetzt und nach diesem Index summiert"); `ins` (Mathlib's `Fin.insertNth`) puts the summation index
  at that position.
* `pairM A B` is the inner product of a mixed array with one of the opposite character, every covariant index of A
  summed against a contravariant index of B and conversely (A_{μν} B^{μν} and its "beliebigen Ranges und Charakters");
  `inner2 A B` is the 16-array case A_{μν} B^{μν} of p. 785.
* `covM A` and `contraM B` write the 16-arrays of § 6 as mixed arrays of rank (2, 0) and (0, 2), `contraM1 B` a
  four-vector as a mixed array of rank (0, 1): the forms in which the examples of p. 785 are products and contractions.
-/

namespace Einstein1916.Grundlage

open Matrix Finset

/-- p. 784, "Äußere Multiplikation der Tensoren": the components of the product of a rank-p and a rank-q array are the
products of a component of the first with a component of the second; the first p indices are A's, the last q are B's.
T_{μνσ} = A_{μν} B_σ and T^{αβγδ} = A^{αβ} B^{γδ} are `outer A B` at (2, 1) and (2, 2). -/
def outer {p q : ℕ} (A : Tensor p) (B : Tensor q) : Tensor (p + q) :=
  fun i => A (fun k => i (Fin.castAdd q k)) * B (fun k => i (Fin.natAdd p k))

/-- p. 784: the outer product of mixed arrays, the covariant indices of A then of B, the contravariant indices of A
then of B. T_{αβ}^{γδ} = A_{αβ} B^{γδ} is `mouter A B` at (2, 0) and (0, 2). -/
def mouter {p q p' q' : ℕ} (A : MTensor p q) (B : MTensor p' q') : MTensor (p + p') (q + q') :=
  fun i i' => A (fun k => i (Fin.castAdd p' k)) (fun k => i' (Fin.castAdd q' k)) *
    B (fun k => i (Fin.natAdd p k)) (fun k => i' (Fin.natAdd q k))

/-- The index tuple `i` with the index `x` inserted at position `a` (Mathlib's `Fin.insertNth`, the index family fixed). -/
def ins {n : ℕ} (a : Fin (n + 1)) (x : Fin 4) (i : Fin n → Fin 4) : Fin (n + 1) → Fin 4 :=
  Fin.insertNth (α := fun _ => Fin 4) a x i

/-- pp. 784–785, "Verjüngung": the covariant index at position `a` and the contravariant index at position `b` set
equal and summed over. A^δ_β = A^{αδ}_{αβ} = Σ_α A^{αδ}_{αβ} is `contract 0 0 A`. -/
def contract {p q : ℕ} (a : Fin (p + 1)) (b : Fin (q + 1)) (A : MTensor (p + 1) (q + 1)) : MTensor p q :=
  fun i i' => ∑ α : Fin 4, A (ins a α i) (ins b α i')

/-- pp. 785–786, "inneres Produkt" at every rank: every covariant index of A summed against a contravariant index of B
and every contravariant index of A against a covariant index of B. -/
def pairM {p q : ℕ} (A : MTensor p q) (B : MTensor q p) : ℝ := ∑ i, ∑ i', A i i' * B i' i

/-- p. 785, the inner product A_{μν} B^{μν} of two 16-arrays. -/
def inner2 (A B : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := ∑ μ, ∑ ν, A μ ν * B μ ν

/-- A covariant 16-array A_{μν} as a mixed array of rank (2, 0). -/
def covM (A : Matrix (Fin 4) (Fin 4) ℝ) : MTensor 2 0 := fun i _ => A (i 0) (i 1)

/-- A contravariant 16-array B^{στ} as a mixed array of rank (0, 2). -/
def contraM (B : Matrix (Fin 4) (Fin 4) ℝ) : MTensor 0 2 := fun _ i => B (i 0) (i 1)

/-- A contravariant four-vector B^σ as a mixed array of rank (0, 1). -/
def contraM1 (B : Fin 4 → ℝ) : MTensor 0 1 := fun _ i => B (i 0)

end Einstein1916.Grundlage
