import EinsteinFormal.EPR1935.Defs69
import Mathlib.Algebra.Star.CHSH
import Mathlib.Analysis.Matrix.Order

/-!
# Definitions for General Ordered ★-Algebra & Mathlib CHSH Tsirelson Bridge, leg 69b

Connects `Einstein1935.EPR` (`pauliDir`, `kron2`, `psiSinglet`, `singletExpect`, `singletCorr`, `chshVal`) to
Mathlib's general ordered ★-algebra operator bound `tsirelson_inequality` and `IsCHSHTuple` in
`Mathlib.Algebra.Star.CHSH`:

* `chshOperator A₀ A₁ B₀ B₁`: abstract operator CHSH combination `A₀ * B₀ − A₀ * B₁ + A₁ * B₀ + A₁ * B₁` matching
  the convention of `Einstein1935.EPR.chshVal`.
* `IsQuantumState ω`: positive normalized real linear functional `ω : R →ₗ[ℝ] ℝ` (`0 ≤ x → 0 ≤ ω x`, `ω 1 = 1`).
* `vecExpectLinear ψ`: state functional `M ↦ ∑ i j, ψ i * M i j * ψ j` as an `ℝ`-linear map `Matrix n n ℝ →ₗ[ℝ] ℝ`.
-/

namespace Einstein1935.EPR

open Matrix Finset

/-- Abstract algebraic CHSH operator combination matching `Einstein1935.EPR.chshVal`:
`A₀ * B₀ − A₀ * B₁ + A₁ * B₀ + A₁ * B₁`. -/
def chshOperator {R : Type*} [Ring R] (A₀ A₁ B₀ B₁ : R) : R :=
  A₀ * B₀ - A₀ * B₁ + A₁ * B₀ + A₁ * B₁

/-- Positive normalized real linear state functional `ω : R →ₗ[ℝ] ℝ` (`0 ≤ x → 0 ≤ ω x` and `ω 1 = 1`). -/
def IsQuantumState {R : Type*} [Ring R] [PartialOrder R] [Algebra ℝ R] (ω : R →ₗ[ℝ] ℝ) : Prop :=
  (∀ x : R, 0 ≤ x → 0 ≤ ω x) ∧ ω 1 = 1

/-- Vector expectation linear functional `M ↦ ∑ i, ∑ j, ψ i * M i j * ψ j` on real `n × n` matrices. -/
def vecExpectLinear {n : Type*} [Fintype n] (ψ : n → ℝ) : Matrix n n ℝ →ₗ[ℝ] ℝ where
  toFun M := ∑ i : n, ∑ j : n, ψ i * M i j * ψ j
  map_add' M N := by
    simp only [Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  map_smul' c M := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

end Einstein1935.EPR
