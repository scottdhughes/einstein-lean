import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Definitions for Einstein–Podolsky–Rosen (1935), Bell (1964), CHSH (1969), and Tsirelson (1980), leg 69

Primary historical sources:
* A. Einstein, B. Podolsky & N. Rosen, *Can Quantum-Mechanical Description of Physical Reality Be Considered
  Complete?*, Phys. Rev. **47** (1935), 777–780.
* D. Bohm, *Quantum Theory*, Prentice-Hall (1951), Ch. 22 (spin-½ singlet reformulation).
* J. S. Bell, *On the Einstein Podolsky Rosen Paradox*, Physics Physique Fizika **1** (1964), 195–200.
* J. F. Clauser, M. A. Horne, A. Shimony & R. A. Holt, *Proposed Experiment to Test Local Hidden-Variable
  Theories*, Phys. Rev. Lett. **23** (1969), 880–884.
* B. S. Cirel'son (Tsirelson), *Quantum Generalizations of Bell's Inequality*, Lett. Math. Phys. **4** (1980),
  93–100.

Key definitions:
* `pauliDir θ`: directional spin-½ observable `σ(θ) = cos θ σ_z + sin θ σ_x` on `ℝ²` (`2 × 2` real symmetric
  involution `σ(θ)² = I`).
* `kron2 A B`: explicit `4 × 4` Kronecker tensor product `A ⊗ B` acting on the two-qubit state space `ℝ⁴`.
* `psiSinglet`: normalized two-qubit EPR–Bohm spin-singlet state `|ψ⁻⟩ = (1 / √2)(|01⟩ − |10⟩) ∈ ℝ⁴`.
* `singletExpect O`: quantum expectation value `⟨ψ⁻ | O | ψ⁻⟩ = ∑_{ij} ψ_i O_{ij} ψ_j`.
* `singletCorr a b`: quantum spin correlation `E_QM(a, b) = ⟨ψ⁻ | σ(a) ⊗ σ(b) | ψ⁻⟩` (proved equal to `−cos(a − b)`).
* `chshVal E a a' b b'`: CHSH correlation functional `E(a, b) − E(a, b') + E(a', b) + E(a', b')`.
* `lhvCorr μ A B a b`: measure-theoretic local hidden-variable correlation `∫ ω, A a ω * B b ω ∂μ`.
-/

namespace Einstein1935.EPR

open Matrix Finset MeasureTheory

/-- Directional spin-½ Pauli observable `σ(θ) = cos θ σ_z + sin θ σ_x` in the `(x, z)`-plane. -/
noncomputable def pauliDir (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, Real.sin θ;
     Real.sin θ, -Real.cos θ]

/-- `2 × 2` identity matrix on a single qubit. -/
def id2 : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, 0;
     0, 1]

/-- Explicit `4 × 4` Kronecker product `A ⊗ B` of two `2 × 2` matrices in the computational basis
`(|00⟩, |01⟩, |10⟩, |11⟩)`. -/
def kron2 (A B : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![A 0 0 * B 0 0, A 0 0 * B 0 1, A 0 1 * B 0 0, A 0 1 * B 0 1;
     A 0 0 * B 1 0, A 0 0 * B 1 1, A 0 1 * B 1 0, A 0 1 * B 1 1;
     A 1 0 * B 0 0, A 1 0 * B 0 1, A 1 1 * B 0 0, A 1 1 * B 0 1;
     A 1 0 * B 1 0, A 1 0 * B 1 1, A 1 1 * B 1 0, A 1 1 * B 1 1]

/-- Normalized two-qubit EPR–Bohm spin-singlet state `|ψ⁻⟩ = (1 / √2)(|01⟩ − |10⟩)`. -/
noncomputable def psiSinglet : Fin 4 → ℝ :=
  ![0, (Real.sqrt 2)⁻¹, -((Real.sqrt 2)⁻¹), 0]

/-- Quantum expectation value `⟨ψ⁻ | O | ψ⁻⟩` of a `4 × 4` observable `O` in the singlet state. -/
noncomputable def singletExpect (O : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ i : Fin 4, ∑ j : Fin 4, psiSinglet i * O i j * psiSinglet j

/-- Quantum correlation function `E_QM(a, b) = ⟨ψ⁻ | σ(a) ⊗ σ(b) | ψ⁻⟩` of the spin-½ singlet. -/
noncomputable def singletCorr (a b : ℝ) : ℝ :=
  singletExpect (kron2 (pauliDir a) (pauliDir b))

/-- CHSH correlation combination `S(E; a, a', b, b') = E(a, b) − E(a, b') + E(a', b) + E(a', b')`. -/
def chshVal (E : ℝ → ℝ → ℝ) (a a' b b' : ℝ) : ℝ :=
  E a b - E a b' + E a' b + E a' b'

/-- Local hidden-variable correlation `E_LHV(a, b) = ∫ ω, A(a, ω) B(b, ω) dμ(ω)` over a probability space `(Ω, μ)`. -/
noncomputable def lhvCorr {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (A B : ℝ → Ω → ℝ) (a b : ℝ) : ℝ :=
  ∫ ω, A a ω * B b ω ∂μ

end Einstein1935.EPR
