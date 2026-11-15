import EinsteinFormal.Grundlage1916.Defs21

/-!
# Definitions for *Die Grundlage der allgemeinen Relativitätstheorie* (1916), § 6

A. Einstein, Annalen der Physik 49 (1916), 769–822; § 6 "Tensoren zweiten und höheren Ranges", pp. 782–784, the displays
(8)–(15a) as printed.

The layer is leg 21's (`Defs21.lean`): component arrays at a point, Lean's index 0, 1, 2, 3 for Einstein's 1, 2, 3, 4, a
matrix `J` with `J σ ν` = ∂x'_σ/∂x_ν for the substitution at hand, `J⁻¹ ν σ` = ∂x_ν/∂x'_σ (Lean's `Matrix.inv`, the zero
matrix when det J = 0). No definition or statement of this leg assumes `J.det ≠ 0`: the statements of § 6 are identities
between the laws, or statements about arrays alone, and hold for every J, the singular ones included (for those `J⁻¹ =
0`, and the covariant laws are the zero maps at every positive rank, `covN_singular`; at rank 0 `covN J` is the
identity, `EqRank0`, and `mixedN` with p = 0 has no inverse factor, `mixedN_contra`).

* `prod2 A B` is the array of the 16 products A^μ B^ν of (8) (and A_μ B_ν of (10), A_μ B^ν of (12)).
* `contra2 J`, `cov2 J`, `mixed2 J` are the laws (9), (11), (13) for a 16-array `Matrix (Fin 4) (Fin 4) ℝ`.
* `Tensor n` is a component array of rank n, indexed by the tuples `Fin n → Fin 4` ("mit 4³ usw. Komponenten"):
  `Tensor 2` is a 16-array in a second form, `Tensor 1` a four-vector, `Tensor 0` a scalar. `contraN J` and `covN J`
  are the laws "entsprechend (8) und (9)" for every rank, `mixedN J` the law for p covariant and q contravariant
  indices.
* `Sym T` and `Antisym T` are the definitions of p. 783 and pp. 783–784: two components that arise from one another by
  the interchange of any two indices are equal, resp. equal and opposite ("Vertauschung irgend zweier Indizes").
-/

namespace Einstein1916.Grundlage

/-- (8), (10), (12), pp. 782–783: the 16 products of the components of two four-vectors, `prod2 A B μ ν` = A^μ B^ν
(A_μ B_ν, A_μ B^ν). -/
def prod2 (A B : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun μ ν => A μ * B ν

/-- (9), p. 782: A^{στ'} = Σ_μν (∂x'_σ/∂x_μ)(∂x'_τ/∂x_ν) A^{μν}, the contravariant law of rank 2. -/
def contra2 (J : Matrix (Fin 4) (Fin 4) ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ) (σ τ : Fin 4) : ℝ :=
  ∑ μ, ∑ ν, J σ μ * J τ ν * A μ ν

/-- (11), p. 782: A'_{στ} = Σ_μν (∂x_μ/∂x'_σ)(∂x_ν/∂x'_τ) A_{μν}, the covariant law of rank 2. -/
noncomputable def cov2 (J : Matrix (Fin 4) (Fin 4) ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ) (σ τ : Fin 4) : ℝ :=
  ∑ μ, ∑ ν, J⁻¹ μ σ * J⁻¹ ν τ * A μ ν

/-- (13), p. 783: A'_σ^τ = Σ_αβ (∂x'_τ/∂x_β)(∂x_α/∂x'_σ) A_α^β, the mixed law; `A α β` is A_α^β, the covariant index
first, as printed. -/
noncomputable def mixed2 (J : Matrix (Fin 4) (Fin 4) ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ) (σ τ : Fin 4) : ℝ :=
  ∑ α, ∑ β, J τ β * J⁻¹ α σ * A α β

/-- A component array of rank n: 4^n real components, one for every index tuple `Fin n → Fin 4`. -/
abbrev Tensor (n : ℕ) := (Fin n → Fin 4) → ℝ

/-- A component array with p covariant and q contravariant indices (`T i i'`, the covariant tuple first). -/
abbrev MTensor (p q : ℕ) := (Fin p → Fin 4) → (Fin q → Fin 4) → ℝ

/-- The contravariant law of rank n, "entsprechend (8) und (9)" (p. 782): T'^{i} = Σ_j Π_k (∂x'_{i_k}/∂x_{j_k}) T^{j},
the sum over all index tuples j. -/
def contraN {n : ℕ} (J : Matrix (Fin 4) (Fin 4) ℝ) (T : Tensor n) (i : Fin n → Fin 4) : ℝ :=
  ∑ j : Fin n → Fin 4, (∏ k, J (i k) (j k)) * T j

/-- The covariant law of rank n, after (11): T'_{i} = Σ_j Π_k (∂x_{j_k}/∂x'_{i_k}) T_{j}. -/
noncomputable def covN {n : ℕ} (J : Matrix (Fin 4) (Fin 4) ℝ) (T : Tensor n) (i : Fin n → Fin 4) : ℝ :=
  ∑ j : Fin n → Fin 4, (∏ k, J⁻¹ (j k) (i k)) * T j

/-- The mixed law for p covariant and q contravariant indices, after (13): the covariant tuple transforms by the
inverse, the contravariant one by J. -/
noncomputable def mixedN {p q : ℕ} (J : Matrix (Fin 4) (Fin 4) ℝ) (T : MTensor p q)
    (i : Fin p → Fin 4) (i' : Fin q → Fin 4) : ℝ :=
  ∑ j : Fin p → Fin 4, ∑ j' : Fin q → Fin 4, (∏ k, J⁻¹ (j k) (i k)) * (∏ k', J (i' k') (j' k')) * T j j'

/-- Symmetric (p. 783): "wenn zwei Komponenten, die durch Vertauschung irgend zweier Indizes auseinander hervorgehen,
gleich sind": T (i ∘ swap a b) = T i for all index positions a, b and all tuples i. -/
def Sym {n : ℕ} (T : Tensor n) : Prop := ∀ (a b : Fin n) (i : Fin n → Fin 4), T (i ∘ Equiv.swap a b) = T i

/-- Antisymmetric (pp. 783–784): "wenn zwei Komponenten, die durch Vertauschung irgend zweier Indizes auseinander
hervorgehen, entgegengesetzt gleich sind": T (i ∘ swap a b) = −T i for all positions a ≠ b and all tuples i. The
print defines it for ranks 2, 3 and 4; at ranks 0 and 1 there are no two positions and the condition is empty. -/
def Antisym {n : ℕ} (T : Tensor n) : Prop :=
  ∀ (a b : Fin n), a ≠ b → ∀ i : Fin n → Fin 4, T (i ∘ Equiv.swap a b) = -T i

end Einstein1916.Grundlage
