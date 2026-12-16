import EinsteinFormal.EPR1935.Defs69b

/-!
# Statements for General Ordered ★-Algebra & Mathlib CHSH Tsirelson Bridge, leg 69b

Strictly proof-isolated statement file (imports only `Defs69b`). Connects `Einstein1935.EPR` to Mathlib's
general noncommutative ordered ★-algebra theorem `tsirelson_inequality` (`Mathlib.Algebra.Star.CHSH`).

The printed counterparts are in Cirel'son (1980), for Hermitian elements with spectra in `[−1, 1]`, the `A`'s commuting
with the `B`'s, of a C*-algebra with a state or of the operators on a Hilbert space (Theorem 1, pp. 93–94). His
`A₁, A₂, B₁, B₂` are `A₁, A₀, B₀, B₁` here, where the squares are 1 (`IsCHSHTuple`). He has the operator bound
`A₁B₁ + A₁B₂ + A₂B₁ − A₂B₂ ≤ 2√2 · 𝟙`, p. 95, and `c₁₁ + c₁₂ + c₂₁ − c₂₂ ≤ 2√2` for the correlations, p. 94; and, for
commuting operators, `|A₁B₁ + A₁B₂ + A₂B₁ − A₂B₂| ≤ |B₁ + B₂| + |B₁ − B₂| ≤ 2`, p. 94. Both quantum bounds are
printed as upper bounds; with `−A₁, −A₂` for `A₁, A₂` they are the lower bounds. The classical bound is printed for the
operators, not for a state.

* `EqGeneralStarAlgebraTsirelson`:
  (1) General noncommutative Tsirelson operator & state bound: for ANY ordered ★-algebra `R` over `ℝ` and ANY
      CHSH tuple `IsCHSHTuple A₀ A₁ B₀ B₁`, `-(2 * √2 • 1) ≤ chshOperator A₀ A₁ B₀ B₁ ≤ 2 * √2 • 1`, and for
      EVERY positive normalized linear functional `ω` (`IsQuantumState ω`), `|ω (chshOperator A₀ A₁ B₀ B₁)| ≤ 2 √2`.
  (2) Commutative classical CHSH bound (via Mathlib's `CHSH_inequality_of_comm`): whenever `R` is
      commutative, `|ω (chshOperator A₀ A₁ B₀ B₁)| ≤ 2`.
* `EqMatrixCHSHTupleAndSingletRecovery`:
  (1) For EVERY unit state `ψ : Fin 4 → ℝ` (`∑ i, ψ i ^ 2 = 1`), `IsQuantumState (vecExpectLinear ψ)` holds in the
      matrix Loewner order `MatrixOrder`, and `vecExpectLinear psiSinglet = singletExpect`.
  (2) For ALL angles `a, a', b, b' : ℝ`, the two-qubit operators
      `(pauliDir a ⊗ I, pauliDir a' ⊗ I, I ⊗ pauliDir b, I ⊗ pauliDir b')` satisfy `IsCHSHTuple` in
      `Matrix (Fin 4) (Fin 4) ℝ`, multiplying cleanly to `kron2 (pauliDir a) (pauliDir b)`.
  (3) bound `≤ 2 √2` for all real unit `ψ ∈ ℝ⁴` (`∑ i, ψ i ^ 2 = 1`) and x–z-plane directions `pauliDir`, and
      explicit recovery of `|chshVal singletCorr a a' b b'| ≤ 2 * √2`.
-/

namespace Einstein1935.EPR

open Matrix Finset
open scoped MatrixOrder

/-- General ordered ★-algebra Tsirelson operator & state inequality via Mathlib's `tsirelson_inequality`, paired with
its commutative classical `≤ 2` corollary via `CHSH_inequality_of_comm`. The upper bounds are Cirel'son's (1980),
p. 95 (operators) and p. 94 (correlations), and with `−A₀, −A₁` for `A₀, A₁` they are the two lower bounds. The
classical bound is his p. 94 display for commuting operators, here taken under a state. His operators are Hermitian
elements of a C*-algebra, or act on a Hilbert space, with spectra in `[−1, 1]`; here the squares are 1, in any ordered
★-algebra over `ℝ`. -/
def EqGeneralStarAlgebraTsirelson : Prop :=
  (∀ (R : Type) [Ring R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
      [Algebra ℝ R] [IsOrderedModule ℝ R] [StarModule ℝ R]
      (A₀ A₁ B₀ B₁ : R),
    IsCHSHTuple A₀ A₁ B₀ B₁ →
    (-((2 * Real.sqrt 2) • (1 : R)) ≤ chshOperator A₀ A₁ B₀ B₁ ∧
      chshOperator A₀ A₁ B₀ B₁ ≤ (2 * Real.sqrt 2) • (1 : R)) ∧
    ∀ ω : R →ₗ[ℝ] ℝ, IsQuantumState ω → |ω (chshOperator A₀ A₁ B₀ B₁)| ≤ 2 * Real.sqrt 2) ∧
  (∀ (R : Type) [CommRing R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
      [Algebra ℝ R] [IsOrderedModule ℝ R]
      (A₀ A₁ B₀ B₁ : R),
    IsCHSHTuple A₀ A₁ B₀ B₁ →
    ∀ ω : R →ₗ[ℝ] ℝ, IsQuantumState ω → |ω (chshOperator A₀ A₁ B₀ B₁)| ≤ 2)

/-- Two-qubit `Matrix (Fin 4) (Fin 4) ℝ` instantiation of Mathlib's `IsCHSHTuple`, Loewner-state positivity of
`vecExpectLinear ψ`, the `2 √2` bound for all real unit `ψ ∈ ℝ⁴` and x–z-plane directions, and recovery of the
singlet bound. In print: the bounds are special cases of Cirel'son's (1980) `c₁₁ + c₁₂ + c₂₁ − c₂₂ ≤ 2√2`, p. 94, for
arbitrary observables (with `−A₁, −A₂` for `A₁, A₂` the lower sides); the tuple facts are how his Theorem 1 (2), (3),
p. 94, and the text after it have the spin components of two particles: Hermitian, each `A_k` commuting with each `B_l`,
with squares `𝟙`, `A_k = A_k⁽¹⁾ ⊗ 𝟙⁽²⁾`, `B_l = 𝟙⁽¹⁾ ⊗ B_l⁽²⁾`; and `vecExpectLinear psiSinglet = singletExpect` is, for
functions of the second spin, how Bohm (1951), p. 619, first display, writes the mean in the singlet state. Unprinted:
that `vecExpectLinear ψ` is a state (Cirel'son's density matrix, p. 94, is one by definition), and the product identity.
-/
def EqMatrixCHSHTupleAndSingletRecovery : Prop :=
  (∀ ψ : Fin 4 → ℝ, (∑ i : Fin 4, ψ i ^ 2 = 1) →
    IsQuantumState (vecExpectLinear ψ)) ∧
  (∀ M : Matrix (Fin 4) (Fin 4) ℝ, vecExpectLinear psiSinglet M = singletExpect M) ∧
  (∀ a a' b b' : ℝ,
    IsCHSHTuple
      (kron2 (pauliDir a) id2)
      (kron2 (pauliDir a') id2)
      (kron2 id2 (pauliDir b))
      (kron2 id2 (pauliDir b'))) ∧
  (∀ a b : ℝ, kron2 (pauliDir a) id2 * kron2 id2 (pauliDir b) = kron2 (pauliDir a) (pauliDir b)) ∧
  (∀ (ψ : Fin 4 → ℝ), (∑ i : Fin 4, ψ i ^ 2 = 1) →
    ∀ a a' b b' : ℝ,
      |chshVal (fun α β => vecExpectLinear ψ (kron2 (pauliDir α) (pauliDir β))) a a' b b'| ≤
        2 * Real.sqrt 2) ∧
  (∀ a a' b b' : ℝ, |chshVal singletCorr a a' b b'| ≤ 2 * Real.sqrt 2)

end Einstein1935.EPR
