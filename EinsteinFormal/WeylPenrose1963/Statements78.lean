import EinsteinFormal.WeylPenrose1963.Defs78

/-!
# Statements for Weyl (1918) Conformal Tensor & Penrose (1963–1965) Conformal Infinity, leg 78

Strictly proof-isolated statement file (imports only `Defs78`). Each statement is a `Prop`, proved in `Proofs78`.
"Unprinted" means here: not in Weyl (1918), in Penrose's letter (1963) or on pp. 178–187 of his paper of 1965; the other
pages of that paper were not compared.

* `EqWeylTensorSymmetriesAndTraceFree`: proves antisymmetry in the last index pair, exact trace-freeness of
  `weylLow g x` under `g^{ρν} C_{ρσμν} = 0` and `g^{ρμ} C_{ρσμν} = 0` for EVERY symmetric invertible 4D metric `g` with
  symmetric Ricci tensor, plus the Ricci-flat reduction `ricci = 0 → weylLow = riemannLow` and `weylSq = kretschmann`.
* `EqWeylFLRWFlatAndSchwarzschildTidal`: proves that every arbitrary-curvature FLRW spacetime `gRW k a`
  (`k : ℝ`, `C²` `a(t) ≠ 0`) has vanishing Weyl tensor (`∀ ρ σ μ ν, weylLow (gRW k a) x ρ σ μ ν = 0` and
  `weylSq = 0`), in contrast with Schwarzschild `gSchw α` on `schwChart`, whose Weyl component
  `weylLow (gSchw α) x 0 3 0 3 = α / r³` and invariant `weylSq (gSchw α) x = 12 α² / r⁶` are non-zero for `α ≠ 0`
  (stated for the invariant).
* `EqPenroseConformalCompactification`: in the setting of Penrose's (1965, § 8) conformal compactification of
  4D Minkowski spacetime into Einstein's 1917 static cylinder, the conformal pullback identity on the open diamond
  (`penroseOmega T χ = cos T + cos χ > 0` on `penroseDiamond`, exact Jacobian `penroseJac`,
  `Jᵀ gMink J = Ω⁻² gEinstein`), on `ℐ⁺` (`T = π − χ`) `Ω = 0, ∂_T Ω = −sin χ ≠ 0` and
  `det(gEinstein) = −sin⁴ χ sin² θ` (zero at `sin θ = 0`; nullness of `ℐ⁺` and `ℐ⁻` is in leg 78b), and outgoing
  null-ray limit
  `t = u + r → ∞` equal to `(T_∞, χ_∞) = (π/2 + arctan u, π/2 − arctan u)` (that this lies on `ℐ⁺` is in leg 78b).

The trace identities without the hypothesis on the Ricci tensor, and that the coordinate map is one to one, are in leg 78b.
-/

namespace Einstein1963.WeylPenrose

open Matrix Filter Topology
open EinsteinFormal.Core
open Einstein1916.Schwarzschild (gSchw schwChart kretschmann)
open Einstein1935.FLRW (gRW rwChart)

/-- Skew-symmetry in the last index pair, exact trace-freeness (`g^{ρν} C_{ρσμν} = 0` and `g^{ρμ} C_{ρσμν} = 0`)
for every symmetric non-degenerate 4D metric with symmetric Ricci tensor, and Ricci-flat reduction `C = R, C² = K`.
In print: the skew-symmetry is one of the Riemann symmetries that Penrose (1965), p. 184, states for `C`; the trace over
the first and third indices is his display there, and the other trace is in the words of his letter (1963), p. 67;
`C = R` for `R_{μν} = 0` is on p. 187 (1965). That the Ricci tensor is symmetric is an added hypothesis. Unprinted:
`C² = K`. -/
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

/-- The Weyl tensor of the two families. In print, in words: `C_{0303}`, which is here, up to sign, an eigenvalue of the
Weyl tensor (`g₀₀ g₃₃ = −1`), as Penrose's (1965), p. 181, that the eigenvalues of the Weyl tensor of Schwarzschild's
solution rescaled by `Ω` are proportional to `R⁻³ Ω⁻² M`, here at `Ω = 1`, the factor added. Unprinted: that `C` and
`C²` vanish for the FLRW family (the nearest is Penrose, p. 180, that Einstein's static universe, `k = 1` and `a`
constant, is conformally flat, and Weyl (1918), p. 404, that this requires `C = 0`), and the value of `C²` for
Schwarzschild with its being non-zero. The clauses:
(1) all 256 components of the 4D Weyl tensor vanish identically for EVERY FLRW cosmology `gRW k a` (`k : ℝ`,
    `ContDiffAt ℝ 2 a t`, `a(t) ≠ 0` on `rwChart k x`), i.e. the Weyl tensor vanishes;
(2) Schwarzschild `gSchw α` on `schwChart` has the tidal Weyl component `C_{0303} = α / r³` and the invariant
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

/-- Penrose (1965, § 8) conformal compactification setting, 4D Minkowski space and Einstein's static cylinder
(conformal pullback identity on the open diamond; no bijectivity is stated):
(1) `Ω(T, χ) = cos T + cos χ > 0` and `r = penroseToMink y 0 > 0` on `penroseDiamond y`;
(2) `pderiv (penroseToMink · a) μ y = penroseJac y a μ` and exact conformal pullback
    `(penroseJac y)ᵀ * gMinkSpherical (penroseToMink y) * penroseJac y = Ω⁻² • gEinsteinCylinder y`;
(3) boundary `ℐ⁺` (`T = π − χ`, `0 < χ < π`; its nullness is in leg 78b): `Ω = 0`, `∂_T Ω = −sin χ ≠ 0`, and
    `det(gEinsteinCylinder) = −sin⁴ χ sin² θ` (zero at `sin θ = 0`);
(4) every outgoing radial null ray `t = u + r` tends as `r → +∞` to `(T_∞, χ_∞) = (π/2 + arctan u, π/2 − arctan u)`
    (that this point lies on `ℐ⁺` is in leg 78b).
In print: `r > 0`, as the conditions `w − t ≥ 0`, p. 179, and `p − q ≥ 0`, p. 180, of which it is the case off the axis;
the pullback of (2), as `ds² = Ω² ds̃²` with (8·2)–(8·4), p. 179, where (8·3) is half of `gEinsteinCylinder`; `Ω = 0` on
`ℐ⁺`, p. 180, one part of the boundary there; `∂_T Ω ≠ 0` on it, as `∇_μ Ω ≠ 0` on `ℐ` (1963, p. 66; 1965, condition 3,
p. 182), which p. 183 applies to Minkowski space without the points `I⁻`, `I⁰` and `I⁺`, that it is the `T` component
and its value `−sin χ` added here; and the limits of (4), in words, as the one point in which a null line meets `ℐ⁺`
(1965, p. 181), their values added here (they follow from `t = tan q`, (8·4), p. 179, with `p = π/2` on `ℐ⁺`, p. 180).
Unprinted: `Ω` as a sum (p. 183 has `cos p cos q`, half of it) and that it is positive on the diamond (p. 182 requires
it of a general space), the Jacobian, and the determinant. -/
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
