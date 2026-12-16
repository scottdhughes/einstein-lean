import EinsteinFormal.Schwarzschild1916.Defs61b
import EinsteinFormal.OppenheimerSnyder1939.Defs68
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# Definitions for Raychaudhuri (1955) focusing comparison and trapped round spheres (setting of Penrose 1965), leg 70
(no geodesic incompleteness or singularity theorem is stated)

Primary historical sources:
* A. S. Eddington, *A Comparison of Whitehead's and Einstein's Formulæ*, Nature **113** (1924), 192.
* A. Raychaudhuri, *Relativistic Cosmology. I*, Phys. Rev. **98** (1955), 1123–1126.
* D. Finkelstein, *Past-Future Asymmetry of the Gravitational Field of a Point Particle*, Phys. Rev. **110** (1958),
  965–967.
* R. Sachs, *Gravitational Waves in General Relativity. VI. The Outgoing Radiation Condition*,
  Proc. Roy. Soc. Lond. A **264** (1961), 309–338.
* R. Penrose, *Gravitational Collapse and Space-Time Singularities*,
  Phys. Rev. Lett. **14** (1965), 57–59.
* S. W. Hawking & G. F. R. Ellis, *The Large Scale Structure of Space-Time*,
  Cambridge University Press (1973), Ch. 4 & Ch. 8.

Definitions for the algebraic Raychaudhuri–Sachs decomposition of a real `d × d` matrix, the Riccati focusing
model and its blow-up at a finite parameter, and the null expansions of the round spheres of the
Eddington–Finkelstein form (`Einstein1916.Schwarzschild`), also used at the surface radius of the closed dust ball of
`Einstein1939.OppenheimerSnyder` (not Oppenheimer–Snyder's own model):

* `expansionScalar B`: expansion scalar `θ = tr(B)`.
* `vorticityTensor B`: antisymmetric twist/vorticity tensor `ω = ½ (B − Bᵀ)`.
* `shearTensor B`: symmetric trace-free shear tensor `σ = ½ (B + Bᵀ) − (θ / d) I`.
* `frobNormSq M`: Frobenius norm squared `∑_{i,j} M_{ij}² ≥ 0`.
* `focusingModel d θ₀ λ`: exact shear-free vacuum Riccati solution `θ_exact(λ) = θ₀ / (1 + (θ₀ / d) λ)`.
* `efInner α y u v`: bilinear inner product `∑_{μ,ν} gEF α y μ ν · u μ · v ν`.
* `efNullIn`, `efNullOut α r`: future-directed ingoing (`![-1, 0, 0, 0]`) and outgoing (`![(1 − α/r)/2, 0, 0, 1]`)
  radial null generators orthogonal to the round 2-sphere `S²(r, v)` in ingoing Eddington–Finkelstein coordinates.
* `sphereArea r`: round 2-sphere area `4 π r²`.
* `efNullExpansionIn r`, `efNullExpansionOut α r`: exact ingoing (`θ_- = −2 / r`) and outgoing
  (`θ_+ = (1 − α / r) / r`) null expansions of `S²(r, v)`.
* `IsTrappedSphere α r`: both null expansions of the round sphere of radius `r` negative (`0 < r ∧ θ_- < 0 ∧ θ_+ < 0`).
-/

namespace Einstein1965.Penrose

open Matrix Finset
open EinsteinFormal.Core
open Einstein1916.Schwarzschild (gEF efLineElem efChart)
open Einstein1939.OppenheimerSnyder (osMass osSurfaceRadius osHorizonAngle)

/-- Expansion scalar `θ = tr(B)` of a matrix `B ∈ M_{d×d}(ℝ)` that stands for the projected gradient of the velocity or
ray vector of a congruence. The `θ` of Sachs (1961) is half of it. -/
def expansionScalar {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  B.trace

/-- Antisymmetric vorticity (twist) tensor `ω = ½ (B − Bᵀ)`. -/
noncomputable def vorticityTensor {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / 2 : ℝ) • (B - Bᵀ)

/-- Symmetric trace-free shear tensor `σ = ½ (B + Bᵀ) − (tr(B) / d) I`. -/
noncomputable def shearTensor {d : ℕ} (B : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (1 / 2 : ℝ) • (B + Bᵀ) - (B.trace / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Squared Frobenius norm `∑_{i,j} M_{ij}²` (`σ_{ab} σ^{ab}` or `ω_{ab} ω^{ab}`). -/
def frobNormSq {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, (M i j) ^ 2

/-- Exact shear-free, irrotational, Ricci-flat Riccati focusing solution
`θ(λ) = θ₀ / (1 + (θ₀ / d) λ)`, which diverges to `−∞` at the finite affine parameter `λ_* = −d / θ₀`. -/
noncomputable def focusingModel (d θ₀ s : ℝ) : ℝ :=
  θ₀ / (1 + (θ₀ / d) * s)

/-- Bilinear inner product `gEF(u, v) = ∑_{μ,ν} gEF α y μ ν · u μ · v ν` in ingoing Eddington–Finkelstein coordinates. -/
noncomputable def efInner (α : ℝ) (y u v : Point 4) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, gEF α y μ ν * u μ * v ν

/-- Future-directed ingoing radial null tangent vector `n = −∂_r` (`![-1, 0, 0, 0]`) in ingoing
Eddington–Finkelstein coordinates `(r, θ, φ, v)`. -/
def efNullIn : Point 4 :=
  ![-1, 0, 0, 0]

/-- Future-directed outgoing radial null tangent vector `l = ½ (1 − α/r) ∂_r + ∂_v` in ingoing
Eddington–Finkelstein coordinates `(r, θ, φ, v)`, normalized so that `gEF(n, l) = +1`. -/
noncomputable def efNullOut (α r : ℝ) : Point 4 :=
  ![(1 - α / r) / 2, 0, 0, 1]

/-- Area `A(r) = 4 π r²` of the round 2-sphere `S²(r, v)` of areal radius `r`. -/
noncomputable def sphereArea (r : ℝ) : ℝ :=
  4 * Real.pi * r ^ 2

/-- Ingoing radial null expansion `θ_-(r) = (1/A) dA/dλ_- = −2 / r` of the round 2-sphere `S²(r, v)`. -/
noncomputable def efNullExpansionIn (r : ℝ) : ℝ :=
  -(2 / r)

/-- Outgoing radial null expansion `θ_+(α, r) = (1/A) dA/dλ_+ = (1 − α / r) / r` of the round 2-sphere `S²(r, v)`. -/
noncomputable def efNullExpansionOut (α r : ℝ) : ℝ :=
  (1 - α / r) / r

/-- Trapped round sphere in the sense of Penrose (1965): both supplied radial null expansions are strictly negative. -/
def IsTrappedSphere (α r : ℝ) : Prop :=
  0 < r ∧ efNullExpansionIn r < 0 ∧ efNullExpansionOut α r < 0

end Einstein1965.Penrose
