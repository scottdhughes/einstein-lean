import EinsteinFormal.ADM1959.Defs77

/-!
# Statements for Arnowitt, Deser, & Misner (1959–1962): 3+1 lapse–shift decomposition, leg 77

Strictly proof-isolated statement file (imports only `Defs77`). Each statement is a `Prop`, proved in `Proofs77`.
"Unprinted" means here: not in the sources of `Defs77`, of which Gullstrand (1922) was not compared, nor, for the third
statement, in Schwarzschild (1916), Walker (1937), p. 121, or Robertson (1933), pp. 63–66, 83 and 84.

* `EqADMLapseShiftDecomposition`: proves symmetry, the upper-unitriangular block congruence
  `Lᵀ · admBlockDiag N γ · L = gADM N β γ`, the 4×4 determinant `det(gADM N β γ) = −N² det γ`, and for `N ≠ 0` the
  4×4 block inverse `gADM N β γ * gADMInv N β γ⁻¹ = 1`, the unit timelike normal `g_{μν} n^μ n^ν = 1`, and
  orthogonality `g_{μi} n^μ = 0` to all spatial tangent vectors on `Σ_t`.
* `EqADMExtrinsicCurvatureAndConstraints`: proves the algebra between an array `K_{ij}` and the momentum density
  `π^{ij} = √γ (K^{ij} − K γ^{ij})`, minus that of the 1962 chapter, p. 237, for the same `K_{ij}` (`tr π = −2 √γ K`,
  the inverse formula `recoverExtrinsicCurv`, and `admKineticMomentum = admKineticCurv`), plus the identity
  `−2 G_{μν} n^μ n^ν = (H₁ + H₂ + H₃)² − (H₁² + H₂² + H₃²)`, `H_i = a_i' / (N a_i)` (setting of the Hamiltonian
  constraint; no vacuum assumption) evaluated directly for spatially
  homogeneous `3+1` Bianchi I / Kasner foliations `gHomog31 N a₁ a₂ a₃`.
* `EqADMSchwarzschildAndFLRWFoliations`: specializes the `3+1` ADM dictionary to (1) static exterior
  Schwarzschild `gSchw α`, (2) for `α ≥ 0` the flat-slice form `gPG α` of Schwarzschild, Painlevé's (2), p. 679, with
  the time reversed (`det = −r⁴ sin² θ` for `r > 0`, also at `r = α`; where `sin θ ≠ 0`, the supplied `curvPG` has
  `K_{ij} K^{ij} = K²`),
  and (3) arbitrary-curvature FLRW `gRW k a`, with `6 k / a² − (K_{ij} K^{ij} − K²) = −2 G_{33}` for the supplied
  `curvRW` (the `6 k / a²` term is written in, not computed as `R^{(3)}`).
-/

namespace Einstein1959.ADM

open Matrix
open EinsteinFormal.Core
open Einstein1916.Schwarzschild (gSchw)
open Einstein1935.FLRW (gRW rwChart)

/-- Exact 4×4 ADM `3+1` metric reconstruction, block congruence, determinant `det(gADM) = −N² det(γ)`, and for `N ≠ 0`
the explicit 4×4 block inverse `gADMInv` and the unit timelike normal `n^μ` orthogonal to `Σ_t`. The metric is in the
1962 chapter, (7–3.9a), (7–3.10), p. 235, and the inverse in (7–3.11a), (7–3.11b) there, for `N > 0`; the determinant is
the square of `(−g)^{1/2} = N (³g)^{1/2}` (1959, (3.5), p. 1325; 1962, (7–3.12), p. 235). The two relations for `n^μ`
are the chapter's words, p. 237, that `n_μ = −N δ⁰_μ` is the unit normal to the surface; (7–3.11a) raises its index to
the `n^μ` here. There `N > 0`, here every `N ≠ 0`. Unprinted: the symmetry and the congruence. -/
def EqADMLapseShiftDecomposition : Prop :=
  (∀ (N : ℝ) (β : ShiftVec) (γ : SpatialMetric), γᵀ = γ →
    (gADM N β γ)ᵀ = gADM N β γ ∧
    (admCongruence β)ᵀ * admBlockDiag N γ * admCongruence β = gADM N β γ ∧
    (gADM N β γ).det = -(N ^ 2 * γ.det)) ∧
  (∀ (N : ℝ) (β : ShiftVec) (γ γInv : SpatialMetric),
    N ≠ 0 → γᵀ = γ → γInvᵀ = γInv → γ * γInv = 1 →
    gADM N β γ * gADMInv N β γInv = 1) ∧
  (∀ (N : ℝ) (β : ShiftVec) (γ : SpatialMetric), N ≠ 0 → γᵀ = γ →
    (∑ μ : Fin 4, ∑ ν : Fin 4, gADM N β γ μ ν * admNormal N β μ * admNormal N β ν) = 1 ∧
    ∀ i : Fin 3, (∑ μ : Fin 4, gADM N β γ μ i.castSucc * admNormal N β μ) = 0)

/-- Unprinted: the algebra of `admMomentum` (minus the momentum of the 1962 chapter, p. 237, for the same `K_{ij}`) and
the normal projection `−2 G_{μν} n^μ n^ν` for Bianchi I. The nearest prints are, for (1), the chapter's definition of
`π^ij`, p. 237, its (7–3.14a), p. 235, and (7–3.15a), p. 236; for (2), the 1959 paper's identity (3.8a), p. 1325,
`R_nn − ½ g_nn R ≡ ½ (³R + K² − K_ij K^ij)`, for every metric, with `K_ij` by its (3.6a): (2) is its value for the
diagonal metrics `gHomog31`, whose slices are flat (the Einstein tensor there has the opposite sign). The clauses:
(1) `tr π = −2 √γ K`, `recoverExtrinsicCurv` inverts `admMomentum`, and `admKineticMomentum` equals `admKineticCurv`
    (`(1/det γ)(π_{ij}π^{ij} − ½ (tr π)²) = K_{ij}K^{ij} − K²`);
(2) for any `C²` Bianchi I / Kasner `3+1` foliation `gHomog31 N a₁ a₂ a₃` (`N(t) ≠ 0`, `a_i(t) ≠ 0`),
    the normal Einstein projection `−2 G_{μν} n^μ n^ν` equals
    `(H₁ + H₂ + H₃)² − (H₁² + H₂² + H₃²)` where `H_i = a_i' / (N a_i)` is written in (no `K_{ij}` is computed). -/
def EqADMExtrinsicCurvatureAndConstraints : Prop :=
  (∀ (sqrtDet : ℝ) (γ γInv K : SpatialMetric),
    sqrtDet ≠ 0 → γᵀ = γ → γInvᵀ = γInv → Kᵀ = K → γ * γInv = 1 →
    admMomentumTrace γ (admMomentum sqrtDet γInv K) = -(2 * sqrtDet * meanCurv γInv K) ∧
    recoverExtrinsicCurv sqrtDet γ (admMomentum sqrtDet γInv K) = K ∧
    admKineticMomentum (sqrtDet ^ 2) γ (admMomentum sqrtDet γInv K) = admKineticCurv γInv K) ∧
  (∀ (N a₁ a₂ a₃ : ℝ → ℝ) (x : Point 4),
    ContDiffAt ℝ 2 N (x 3) → ContDiffAt ℝ 2 a₁ (x 3) →
    ContDiffAt ℝ 2 a₂ (x 3) → ContDiffAt ℝ 2 a₃ (x 3) →
    N (x 3) ≠ 0 → a₁ (x 3) ≠ 0 → a₂ (x 3) ≠ 0 → a₃ (x 3) ≠ 0 →
    let H₁ := deriv a₁ (x 3) / (N (x 3) * a₁ (x 3));
    let H₂ := deriv a₂ (x 3) / (N (x 3) * a₂ (x 3));
    let H₃ := deriv a₃ (x 3) / (N (x 3) * a₃ (x 3));
    let n := admNormal (N (x 3)) 0;
    -(2 : ℝ) * (∑ μ : Fin 4, ∑ ν : Fin 4, einsteinTensor (gHomog31 N a₁ a₂ a₃) x μ ν * n μ * n ν) =
      (H₁ + H₂ + H₃) ^ 2 - (H₁ ^ 2 + H₂ ^ 2 + H₃ ^ 2))

/-- The `3+1` form of static Schwarzschild, of its flat-slice form, and of FLRW cosmologies. In print, as line elements
from which `N`, `β^i` and `γ_ij` are read off: Schwarzschild's (1916) (14), p. 194 (also Painlevé's (1), p. 679);
Painlevé's (2), p. 679, with the time reversed, Euclidean for `dt = 0` by his p. 680; and Walker's (1937) (90), p. 121
(also Robertson (1933), (2.1), (2.2), p. 65). The last relation of (3) is, with the one before it, Robertson's (1933)
(3.2), p. 66, the density that his field equations (1.2), p. 63, give for this metric (at `c = 1`); its form in `K_{ij}`
is that of the 1959 paper's identity (3.8a), p. 1325. Unprinted: the determinant of `gPG`, `K_{ij} K^{ij} − K² = 0` for
`curvPG` (the nearest is (3.8a), there set equal to 0 as the constraint of the empty field), and
`−admKineticCurv = 6 (a'/a)²`. The clauses:
(1) static exterior `gSchw α` equals `gADM √(1 − α/r) 0 γ_Schw` on `r > α`;
(2) for `α ≥ 0`, `gPG α` equals `gADM 1 (βPG α x) (γFlatSph x)` for all `r > 0`, has
    determinant `−r⁴ sin² θ` there (including `r = α`), and the supplied `curvPG` satisfies
    `K_{ij} K^{ij} − K² = 0` everywhere on `r > 0, sin θ ≠ 0`;
(3) arbitrary-curvature FLRW `gRW k a` equals `gADM 1 0 (γRW k a x)`, with `−admKineticCurv = 6 (a'/a)²` and
    `6 k / a² − admKineticCurv = −2 G_{33}` (`curvRW` and the `6 k / a²` term are supplied, not derived). -/
def EqADMSchwarzschildAndFLRWFoliations : Prop :=
  (∀ (α : ℝ) (x : Point 4), 0 < α → α < x 0 →
    gSchw α x = gADM (Real.sqrt (1 - α / x 0)) 0
      (Matrix.diagonal ![(1 - α / x 0)⁻¹, x 0 ^ 2, x 0 ^ 2 * Real.sin (x 1) ^ 2])) ∧
  (∀ (α : ℝ) (x : Point 4), 0 ≤ α → 0 < x 0 →
    gPG α x = gADM 1 (βPG α x) (γFlatSph x) ∧
    (gPG α x).det = -(x 0 ^ 4 * Real.sin (x 1) ^ 2) ∧
    (Real.sin (x 1) ≠ 0 →
      admKineticCurv (γFlatSphInv x) (curvPG α (x 0) (x 1)) = 0)) ∧
  (∀ (k : ℝ) (a : ℝ → ℝ) (x : Point 4),
    ContDiffAt ℝ 2 a (x 3) → a (x 3) ≠ 0 → rwChart k x →
    gRW k a x = gADM 1 0 (γRW k a x) ∧
    -(admKineticCurv (γRWInv k a x) (curvRW k a x)) = 6 * (deriv a (x 3) / a (x 3)) ^ 2 ∧
    6 * k / a (x 3) ^ 2 - admKineticCurv (γRWInv k a x) (curvRW k a x) =
      -(2 : ℝ) * einsteinTensor (gRW k a) x 3 3)

end Einstein1959.ADM
