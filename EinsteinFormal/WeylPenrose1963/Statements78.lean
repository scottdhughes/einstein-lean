import EinsteinFormal.WeylPenrose1963.Defs78

/-!
# Statements for Weyl (1918) Conformal Tensor & Penrose (1963–1965) Conformal Infinity, leg 78

Strictly proof-isolated statement file (imports only `Defs78`). Each statement is a `Prop`, proved in `Proofs78`:

* `EqWeylTensorSymmetriesAndTraceFree`: proves antisymmetry in the last index pair, exact trace-freeness of
  `weylLow g x` under `g^{ρν} C_{ρσμν} = 0` and `g^{ρμ} C_{ρσμν} = 0` for EVERY symmetric invertible 4D metric `g` with
  symmetric Ricci tensor, plus the Ricci-flat reduction `ricci = 0 → weylLow = riemannLow` and `weylSq = kretschmann`.
* `EqWeylFLRWFlatAndSchwarzschildTidal`: proves that every arbitrary-curvature FLRW spacetime `gRW k a`
  (`k : ℝ`, `C²` `a(t) ≠ 0`) has vanishing Weyl tensor (`∀ ρ σ μ ν, weylLow (gRW k a) x ρ σ μ ν = 0` and
  `weylSq = 0`), in contrast with exterior Schwarzschild `gSchw α`, whose Weyl component
  `weylLow (gSchw α) x 0 3 0 3 = α / r³` and invariant `weylSq (gSchw α) x = 12 α² / r⁶ ≠ 0` (`α ≠ 0`) are
  non-zero.
* `EqPenroseConformalCompactification`: in the setting of Penrose's (1963/1965) conformal compactification of
  4D Minkowski spacetime into Einstein's 1917 static cylinder, the conformal pullback identity on the open diamond
  (`penroseOmega T χ = cos T + cos χ > 0` on `penroseDiamond`, exact Jacobian `penroseJac`,
  `Jᵀ gMink J = Ω⁻² gEinstein`), on `ℐ⁺` (`T = π − χ`) `Ω = 0, ∂_T Ω = −sin χ ≠ 0` and
  `det(gEinstein) = −sin⁴ χ sin² θ` (zero at `sin θ = 0`; nullness of `ℐ⁺` and `ℐ⁻` are not stated), and outgoing
  null-ray limit
  `t = u + r → ∞` landing at `(T_∞, χ_∞) = (π/2 + arctan u, π/2 − arctan u)` on `ℐ⁺`.
-/

namespace Einstein1963.WeylPenrose

open Matrix Filter Topology
open EinsteinFormal.Core
open Einstein1916.Schwarzschild (gSchw schwChart kretschmann)
open Einstein1935.FLRW (gRW rwChart)

/-- Skew-symmetry in the last index pair, exact trace-freeness (`g^{ρν} C_{ρσμν} = 0` and `g^{ρμ} C_{ρσμν} = 0`)
for every symmetric non-degenerate 4D metric with symmetric Ricci tensor, and Ricci-flat reduction `C = R, C² = K`. -/
def EqWeylTensorSymmetriesAndTraceFree : Prop :=
  (∀ (g : MetricField 4) (x : Point 4) (ρ σ μ ν : Fin 4),
    weylLow g x ρ σ μ ν = -(weylLow g x ρ σ ν μ)) ∧
  (∀ (g : MetricField 4) (x : Point 4),
    (g x)ᵀ = g x → IsUnit (g x).det → (ricci g x)ᵀ = ricci g x →
    (∀ σ μ : Fin 4, (∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * weylLow g x ρ σ μ ν) = 0) ∧
    (∀ σ ν : Fin 4, (∑ ρ : Fin 4, ∑ μ : Fin 4, invMetric g x ρ μ * weylLow g x ρ σ μ ν) = 0)) ∧
  (∀ (g : MetricField 4) (x : Point 4),
    (∀ μ ν : Fin 4, ricci g x μ ν = 0) →
    (∀ ρ σ μ ν : Fin 4, weylLow g x ρ σ μ ν = riemannLow g x ρ σ μ ν) ∧
    ((g x)ᵀ = g x → IsUnit (g x).det → weylSq g x = kretschmann g x))

/-- Unprinted: Weyl conformal dichotomy in GR:
(1) all 256 components of the 4D Weyl tensor vanish identically for EVERY FLRW cosmology `gRW k a` (`k : ℝ`,
    `ContDiffAt ℝ 2 a t`, `a(t) ≠ 0` on `rwChart k x`), i.e. the Weyl tensor vanishes;
(2) exterior Schwarzschild `gSchw α` has non-zero tidal Weyl component `C_{0303} = α / r³` and invariant
    `C_{abcd} C^{abcd} = 12 α² / r⁶ ≠ 0` (`α ≠ 0`). -/
def EqWeylFLRWFlatAndSchwarzschildTidal : Prop :=
  (∀ (k : ℝ) (a : ℝ → ℝ) (x : Point 4),
    ContDiffAt ℝ 2 a (x 3) → a (x 3) ≠ 0 → rwChart k x →
    (∀ ρ σ μ ν : Fin 4, weylLow (gRW k a) x ρ σ μ ν = 0) ∧
    weylSq (gRW k a) x = 0) ∧
  (∀ (α : ℝ) (x : Point 4), schwChart α x →
    weylLow (gSchw α) x 0 3 0 3 = α / x 0 ^ 3 ∧
    weylSq (gSchw α) x = 12 * α ^ 2 / x 0 ^ 6 ∧
    (α ≠ 0 → weylSq (gSchw α) x ≠ 0))

/-- Penrose (1963/1965) conformal compactification setting, 4D Minkowski space and Einstein's static cylinder
(conformal pullback identity on the open diamond; no bijectivity is stated):
(1) `Ω(T, χ) = cos T + cos χ > 0` and `r = penroseToMink y 0 > 0` on `penroseDiamond y`;
(2) `pderiv (penroseToMink · a) μ y = penroseJac y a μ` and exact conformal pullback
    `(penroseJac y)ᵀ * gMinkSpherical (penroseToMink y) * penroseJac y = Ω⁻² • gEinsteinCylinder y`;
(3) boundary `ℐ⁺` (`T = π − χ`, `0 < χ < π`; its nullness is not stated): `Ω = 0`, `∂_T Ω = −sin χ ≠ 0`, and
    `det(gEinsteinCylinder) = −sin⁴ χ sin² θ` (zero at `sin θ = 0`);
(4) every outgoing radial null ray `t = u + r` tends as `r → +∞` to `(T_∞, χ_∞) = (π/2 + arctan u, π/2 − arctan u)`
    on future null infinity `ℐ⁺`. -/
def EqPenroseConformalCompactification : Prop :=
  (∀ T χ : ℝ, penroseOmega T χ = Real.cos T + Real.cos χ) ∧
  (∀ y : Point 4, penroseDiamond y →
    0 < penroseOmega (y 3) (y 0) ∧
    0 < penroseToMink y 0 ∧
    (∀ a μ : Fin 4, pderiv (fun z => penroseToMink z a) μ y = penroseJac y a μ) ∧
    (penroseJac y)ᵀ * gMinkSpherical (penroseToMink y) * penroseJac y =
      ((penroseOmega (y 3) (y 0) ^ 2)⁻¹) • gEinsteinCylinder y) ∧
  (∀ χ θ φ : ℝ, 0 < χ → χ < Real.pi →
    penroseOmega (Real.pi - χ) χ = 0 ∧
    deriv (fun s => penroseOmega s χ) (Real.pi - χ) = -(Real.sin χ) ∧
    -(Real.sin χ) ≠ 0 ∧
    (gEinsteinCylinder ![χ, θ, φ, Real.pi - χ]).det = -(Real.sin χ ^ 4 * Real.sin θ ^ 2)) ∧
  (∀ u : ℝ,
    Tendsto (fun r => minkToPenroseT r (u + r)) atTop (𝓝 (Real.pi / 2 + Real.arctan u)) ∧
    Tendsto (fun r => minkToPenroseChi r (u + r)) atTop (𝓝 (Real.pi / 2 - Real.arctan u)))

end Einstein1963.WeylPenrose
