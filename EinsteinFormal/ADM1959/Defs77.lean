import EinsteinFormal.Schwarzschild1916.Defs61
import EinsteinFormal.FLRW1935.Defs74
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Definitions for Arnowitt, Deser, & Misner (1959–1962): 3+1 lapse–shift decomposition, leg 77

Primary historical sources:
* R. Arnowitt, S. Deser, and C. W. Misner, *Dynamical Structure and Definition of Energy in General Relativity*,
  Physical Review **116** (1959), 1322–1330.
* R. Arnowitt, S. Deser, and C. W. Misner, *The Dynamics of General Relativity*, in L. Witten (ed.),
  *Gravitation: An Introduction to Current Research* (Wiley, New York, 1962), pp. 227–265.
* P. Painlevé, *C. R. Acad. Sci. Paris* **173** (1921), 677–680;
  A. Gullstrand, *Ark. Mat. Astron. Fys.* **16** (1922), no. 8, 1–15.

Conventions match `EinsteinFormal.Core.CoordinateGR` (`c = 1`, signature `(−, −, −, +)`, spatial indices
`i, j : Fin 3`, time coordinate index `3 : Fin 4`):

* `SpatialMetric`, `ShiftVec`: spatial 3-metric `γ_{ij}` (entering spacetime as `g_{ij} = −γ_{ij}`) and
  contravariant shift vector `β^i` (`lowerShift γ β i = ∑ k, γ_{ik} β^k`).
* `gADM N β γ`, `gADMInv N β γInv`: complete 4×4 spacetime metric reconstruction from lapse `N`, shift `β^i`,
  and spatial 3-metric `γ_{ij}`, and its explicit 4×4 block inverse (`g^{33} = N⁻²`, `g^{i3} = −β^i N⁻²`,
  `g^{ij} = −γ^{ij} + β^i β^j N⁻²`).
* `admNormal N β`: unit timelike hypersurface normal `n^μ = (−β⁰/N, −β¹/N, −β²/N, 1/N)` (future-directed for `N > 0`).
* `admCongruence β`, `admBlockDiag N γ`: upper-unitriangular block congruence decomposing `gADM N β γ` into
  `Lᵀ · blockDiag(−γ, N²) · L`, immediately yielding `det(gADM) = −N² det(γ)`.
* `meanCurv`, `admMomentum`, `recoverExtrinsicCurv`, `admKineticMomentum`, `admKineticCurv`: ADM canonical
  conjugate momentum density `π^{ij} = √γ (K^{ij} − K γ^{ij})`, its exact algebraic Legendre inverse `K_{ij}`,
  and the DeWitt supermetric kinetic scalar `(1/det γ)(π_{ij}π^{ij} − ½ (tr π)²) = K_{ij}K^{ij} − K²`.
* `gHomog31 N a₁ a₂ a₃`: spatially homogeneous Bianchi I / Kasner `3+1` foliation `diag(−a₁², −a₂², −a₃², N²)`.
* `gPG α`, `γFlatSph`, `βPG α`, `K_PG`: Painlevé–Gullstrand flat-slice horizon-regular foliation of Schwarzschild.
-/

namespace Einstein1959.ADM

open Matrix Finset
open EinsteinFormal.Core
open Einstein1916.Schwarzschild (gSchw)
open Einstein1935.FLRW (gRW rwChart)

/-- Spatial 3-metric `γ_{ij}` on a constant-`t` spatial hypersurface `Σ_t` (positive definiteness is not imposed). -/
abbrev SpatialMetric := Matrix (Fin 3) (Fin 3) ℝ

/-- Contravariant spatial shift vector `β^i` (`i = 0, 1, 2`). -/
abbrev ShiftVec := Fin 3 → ℝ

/-- Covariant shift covector `β_i = ∑_k γ_{ik} β^k` lowered by the spatial 3-metric `γ`. -/
def lowerShift (γ : SpatialMetric) (β : ShiftVec) (i : Fin 3) : ℝ :=
  ∑ k : Fin 3, γ i k * β k

/-- Squared spatial norm `β_k β^k = ∑_{i,j} γ_{ij} β^i β^j` of the shift vector. -/
def shiftNormSq (γ : SpatialMetric) (β : ShiftVec) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, γ i j * β i * β j

/-- Reconstructed 4×4 spacetime metric `g_{μν}` in signature `(−, −, −, +)` from ADM lapse `N`, shift `β^i`,
and spatial 3-metric `γ_{ij}`: `g_{ij} = −γ_{ij}`, `g_{i3} = g_{3i} = −β_i`, `g_{33} = N² − β_k β^k`. -/
def gADM (N : ℝ) (β : ShiftVec) (γ : SpatialMetric) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun μ ν =>
    if hμ : μ.val < 3 then
      if hν : ν.val < 3 then -(γ ⟨μ.val, hμ⟩ ⟨ν.val, hν⟩)
      else -(lowerShift γ β ⟨μ.val, hμ⟩)
    else
      if hν : ν.val < 3 then -(lowerShift γ β ⟨ν.val, hν⟩)
      else N ^ 2 - shiftNormSq γ β

/-- Explicit 4×4 inverse metric `g^{μν}` in signature `(−, −, −, +)`:
`g^{ij} = −γ^{ij} + β^i β^j / N²`, `g^{i3} = g^{3i} = −β^i / N²`, `g^{33} = 1 / N²`. -/
noncomputable def gADMInv (N : ℝ) (β : ShiftVec) (γInv : SpatialMetric) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun μ ν =>
    if hμ : μ.val < 3 then
      if hν : ν.val < 3 then -(γInv ⟨μ.val, hμ⟩ ⟨ν.val, hν⟩) + β ⟨μ.val, hμ⟩ * β ⟨ν.val, hν⟩ / N ^ 2
      else -(β ⟨μ.val, hμ⟩ / N ^ 2)
    else
      if hν : ν.val < 3 then -(β ⟨ν.val, hν⟩ / N ^ 2)
      else 1 / N ^ 2

/-- Unit timelike normal `n^μ = (−β⁰/N, −β¹/N, −β²/N, 1/N)` to the constant-`t` slice `Σ_t` (future-directed for
`N > 0`). -/
noncomputable def admNormal (N : ℝ) (β : ShiftVec) : Point 4 :=
  ![-(β 0) / N, -(β 1) / N, -(β 2) / N, 1 / N]

/-- Block-diagonal `(−γ) ⊕ (N²)` core matrix of the `3+1` ADM Schur/Cholesky factorization. -/
def admBlockDiag (N : ℝ) (γ : SpatialMetric) : Matrix (Fin 4) (Fin 4) ℝ :=
  fun μ ν =>
    if hμ : μ.val < 3 then
      if hν : ν.val < 3 then -(γ ⟨μ.val, hμ⟩ ⟨ν.val, hν⟩)
      else 0
    else
      if ν.val < 3 then 0 else N ^ 2

/-- Upper-unitriangular shift congruence matrix `L` with `Lᵀ * admBlockDiag N γ * L = gADM N β γ` (`det L = 1`). -/
def admCongruence (β : ShiftVec) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, β 0;
     0, 1, 0, β 1;
     0, 0, 1, β 2;
     0, 0, 0, 1]

/-- Mean extrinsic curvature `K = γ^{ij} K_{ij}` on the spatial slice `Σ_t`. -/
def meanCurv (γInv K : SpatialMetric) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, γInv i j * K i j

/-- Doubly contravariant extrinsic curvature `K^{ij} = (γ⁻¹ · K · γ⁻¹)_{ij}`. -/
def raiseCurv (γInv K : SpatialMetric) : SpatialMetric :=
  γInv * K * γInv

/-- ADM canonical conjugate momentum density `π^{ij} = √γ (K^{ij} − K γ^{ij})`. -/
def admMomentum (sqrtDetGamma : ℝ) (γInv K : SpatialMetric) : SpatialMetric :=
  fun i j => sqrtDetGamma * (raiseCurv γInv K i j - meanCurv γInv K * γInv i j)

/-- Momentum trace `tr(π) = ∑_{i,j} γ_{ij} π^{ij}`. -/
def admMomentumTrace (γ π : SpatialMetric) : ℝ :=
  ∑ i : Fin 3, ∑ j : Fin 3, γ i j * π i j

/-- Inverse Legendre relation recovering `K_{ij}` from canonical momentum `π^{ij}`:
`K_{ij} = (1 / √γ) (π_{ij} − ½ (tr π) γ_{ij})`, where `π_{ij} = (γ · π · γ)_{ij}`. -/
noncomputable def recoverExtrinsicCurv (sqrtDetGamma : ℝ) (γ π : SpatialMetric) : SpatialMetric :=
  fun i j => (1 / sqrtDetGamma) * ((γ * π * γ) i j - (1 / 2 : ℝ) * admMomentumTrace γ π * γ i j)

/-- ADM DeWitt supermetric kinetic scalar in momentum variables:
`(1 / det γ) (∑_{i,j,k,l} γ_{ik} γ_{jl} π^{ij} π^{kl} − ½ (tr π)²)`. -/
noncomputable def admKineticMomentum (detGamma : ℝ) (γ π : SpatialMetric) : ℝ :=
  (1 / detGamma) *
    ((∑ i : Fin 3, ∑ j : Fin 3, ∑ k : Fin 3, ∑ l : Fin 3, γ i k * γ j l * π i j * π k l) -
      (1 / 2 : ℝ) * (admMomentumTrace γ π) ^ 2)

/-- Extrinsic curvature kinetic scalar `K_{ij} K^{ij} − K²`. -/
def admKineticCurv (γInv K : SpatialMetric) : ℝ :=
  (∑ i : Fin 3, ∑ j : Fin 3, K i j * raiseCurv γInv K i j) - (meanCurv γInv K) ^ 2

/-- Spatially homogeneous Bianchi I / Kasner `3+1` metric `diag(−a₁(t)², −a₂(t)², −a₃(t)², N(t)²)`
with zero shift on flat `ℝ³`/`T³` spatial slices. -/
noncomputable def gHomog31 (N a₁ a₂ a₃ : ℝ → ℝ) : MetricField 4 :=
  fun x => Matrix.diagonal
    ![-(a₁ (x 3) ^ 2), -(a₂ (x 3) ^ 2), -(a₃ (x 3) ^ 2), N (x 3) ^ 2]

/-- Painlevé–Gullstrand horizon-regular Schwarzschild metric in flat-slice coordinates `(r, θ, φ, T)`:
`ds² = −dr² − 2 √(α/r) dr dT − r² dθ² − r² sin² θ dφ² + (1 − α/r) dT²`. Regular across `r = α`. -/
noncomputable def gPG (α : ℝ) : MetricField 4 :=
  fun x =>
    let ψ := Real.sqrt (α / x 0)
    !![-1, 0, 0, -ψ;
       0, -(x 0 ^ 2), 0, 0;
       0, 0, -(x 0 ^ 2 * Real.sin (x 1) ^ 2), 0;
       -ψ, 0, 0, 1 - α / x 0]

/-- Flat spatial 3-metric in spherical coordinates `diag(1, r², r² sin² θ)`. -/
noncomputable def γFlatSph (x : Point 4) : SpatialMetric :=
  Matrix.diagonal ![1, x 0 ^ 2, x 0 ^ 2 * Real.sin (x 1) ^ 2]

/-- Inverse of `γFlatSph x` (`diag(1, r⁻², (r² sin² θ)⁻¹)`). -/
noncomputable def γFlatSphInv (x : Point 4) : SpatialMetric :=
  Matrix.diagonal ![1, (x 0 ^ 2)⁻¹, (x 0 ^ 2 * Real.sin (x 1) ^ 2)⁻¹]

/-- Painlevé–Gullstrand radial shift vector `β^i = (√(α/r), 0, 0)`. -/
noncomputable def βPG (α : ℝ) (x : Point 4) : ShiftVec :=
  ![Real.sqrt (α / x 0), 0, 0]

/-- Painlevé–Gullstrand flat-slice extrinsic curvature `K_{ij} = diag(−½ √(α/r³), r √(α/r), r sin² θ √(α/r))`. -/
noncomputable def curvPG (α r θ : ℝ) : SpatialMetric :=
  Matrix.diagonal
    ![-((1 / 2 : ℝ) * Real.sqrt (α / r ^ 3)),
      r * Real.sqrt (α / r),
      r * Real.sin θ ^ 2 * Real.sqrt (α / r)]

/-- Spatial 3-metric of arbitrary-curvature FLRW `gRW k a`: `diag(a²/(1 − k r²), a² r², a² r² sin² θ)`. -/
noncomputable def γRW (k : ℝ) (a : ℝ → ℝ) (x : Point 4) : SpatialMetric :=
  Matrix.diagonal
    ![a (x 3) ^ 2 / (1 - k * x 0 ^ 2),
      a (x 3) ^ 2 * x 0 ^ 2,
      a (x 3) ^ 2 * x 0 ^ 2 * Real.sin (x 1) ^ 2]

/-- Inverse of the spatial FLRW 3-metric `γRW k a x`. -/
noncomputable def γRWInv (k : ℝ) (a : ℝ → ℝ) (x : Point 4) : SpatialMetric :=
  Matrix.diagonal
    ![(1 - k * x 0 ^ 2) / a (x 3) ^ 2,
      (a (x 3) ^ 2 * x 0 ^ 2)⁻¹,
      (a (x 3) ^ 2 * x 0 ^ 2 * Real.sin (x 1) ^ 2)⁻¹]

/-- Extrinsic curvature `K_{ij} = −(a'(t)/a(t)) γ_{ij}` of the cosmological FLRW foliation `Σ_t`. -/
noncomputable def curvRW (k : ℝ) (a : ℝ → ℝ) (x : Point 4) : SpatialMetric :=
  fun i j => -(deriv a (x 3) / a (x 3)) * γRW k a x i j

end Einstein1959.ADM
