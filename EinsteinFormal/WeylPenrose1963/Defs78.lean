import EinsteinFormal.Schwarzschild1916.Defs61
import EinsteinFormal.FLRW1935.Defs74
import EinsteinFormal.Friedmann1922.Defs60
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Definitions for Weyl (1918) Conformal Tensor & Penrose (1963–1965) Conformal Infinity, leg 78

Primary historical sources:
* H. Weyl, *Reine Infinitesimalgeometrie*, Mathematische Zeitschrift **2** (1918), 384–411.
* R. Penrose, *Asymptotic Properties of Fields and Space-Times*, Phys. Rev. Lett. **10** (1963), 66–68.
* R. Penrose, *Zero Rest-Mass Fields Including Gravitation: Asymptotic Behaviour*,
  Proc. R. Soc. Lond. A **284** (1965), 159–203.

Conventions match `EinsteinFormal.Core.CoordinateGR`: note that `Core.ricci g x σ μ = ∑ ν, riemann g x ν σ μ ν`
contracts the first (`ρ`) and fourth (`ν`) indices of `riemannLow g x ρ σ μ ν = ∑ λ, g_{ρλ} R^λ_{σμν}`
with `+1` (`riemann` is Einstein's `B^ρ_{μστ}` of *Die Grundlage* (43), which equals MTW's `R^ρ_{μστ}`, MTW
(11.12); contracting its first and fourth indices gives `ricci = −R^{MTW}` and `ricciScalar = −R^{MTW}`, both
computed from the same `g_{μν}`).
Consequently, the trace-free 4D Weyl conformal curvature tensor is:
`C_{ρσμν} = R_{ρσμν} + ½ (g_{ρμ} R_{σν} − g_{ρν} R_{σμ} − g_{σμ} R_{ρν} + g_{σν} R_{ρμ}) − (R/6)(g_{ρμ} g_{σν} − g_{ρν} g_{σμ})`.

* `riemannLow g x ρ σ μ ν`, `weylLow g x ρ σ μ ν`, `weylSq g x`: covariant 4D Riemann and Weyl conformal
  curvature tensors and full Weyl scalar invariant `C_{abcd} C^{abcd}`.
* `gMinkSpherical`, `gEinsteinCylinder`: spherical 4D Minkowski metric (`gRW 0 1`) and Einstein's 1917
  static closed cylinder `ℝ × S³` (`gFLRW 1` in `(χ, θ, φ, T)`).
* `penroseDiamond y`, `penroseOmega T χ`, `penroseToMink y`, `penroseJac y`: conformal map of Penrose (1965), § 8,
  (8·2)–(8·4), p. 179, with his `p, q = (T ± χ)/2` and his lengths divided by `√2`, from the
  open diamond `0 < χ, |T| + χ < π` inside Einstein's static cylinder to 4D Minkowski space (conformal
  pullback identity `Jᵀ gMink J = Ω⁻² gEinstein` on the open diamond, `Ω = cos T + cos χ`); boundary pieces
  `ℐ±` (`T ± χ = ±π`), of which only `ℐ⁺` facts (`Ω = 0`, `∂_T Ω ≠ 0`) are stated in leg 78; leg 78b has
  nullness and the facts on `ℐ⁻`.
* `minkToPenroseChi r t`, `minkToPenroseT r t`: Minkowski-to-cylinder coordinate formulas (that they invert
  the map is in leg 78b) tracking outgoing radial null rays
  `t = u + r → ∞` to `(T_∞, χ_∞) = (π/2 + arctan u, π/2 − arctan u)`.
-/

namespace Einstein1963.WeylPenrose

open Matrix Finset
open EinsteinFormal.Core
open Einstein1916.Schwarzschild (gSchw schwChart kretschmann)
open Einstein1922.Friedmann (gFLRW)
open Einstein1935.FLRW (gRW rwChart)

/-- Fully covariant Riemann curvature tensor `R_{ρσμν} = ∑_λ g_{ρλ} R^λ_{σμν}` from `Core.riemann`. -/
noncomputable def riemannLow (g : MetricField 4) (x : Point 4) (ρ σ μ ν : Fin 4) : ℝ :=
  ∑ lam : Fin 4, g x ρ lam * riemann g x lam σ μ ν

/-- Trace-free 4D Weyl conformal curvature tensor `C_{ρσμν}` matching `Core.CoordinateGR` (`R_{σμ} = g^{ρν} R_{ρσμν}`),
with the opposite sign to the `C` of Penrose (1965), p. 184; the expression of Weyl (1918), p. 404, for `n` dimensions,
formed from `riemannLow`, is for `n = 4` twice this one:
`C_{ρσμν} = R_{ρσμν} + ½ (g_{ρμ} R_{σν} − g_{ρν} R_{σμ} − g_{σμ} R_{ρν} + g_{σν} R_{ρμ}) − (R/6)(g_{ρμ} g_{σν} − g_{ρν} g_{σμ})`. -/
noncomputable def weylLow (g : MetricField 4) (x : Point 4) (ρ σ μ ν : Fin 4) : ℝ :=
  let Rmn := ricci g x
  let R := ricciScalar g x
  let gmn := g x
  riemannLow g x ρ σ μ ν
    + (1 / 2 : ℝ) * (gmn ρ μ * Rmn σ ν - gmn ρ ν * Rmn σ μ - gmn σ μ * Rmn ρ ν + gmn σ ν * Rmn ρ μ)
    - (R / 6) * (gmn ρ μ * gmn σ ν - gmn ρ ν * gmn σ μ)

/-- Full Weyl quadratic curvature scalar `C_{abcd} C^{abcd}`. -/
noncomputable def weylSq (g : MetricField 4) (x : Point 4) : ℝ :=
  ∑ a : Fin 4, ∑ b : Fin 4, ∑ c : Fin 4, ∑ d : Fin 4,
    ∑ p : Fin 4, ∑ q : Fin 4, ∑ r : Fin 4, ∑ s : Fin 4,
      invMetric g x a p * invMetric g x b q * invMetric g x c r * invMetric g x d s *
        weylLow g x a b c d * weylLow g x p q r s

/-- Flat 4D Minkowski metric in spherical coordinates `(r, θ, φ, t)`: `diag(−1, −r², −r² sin² θ, 1)`. -/
noncomputable def gMinkSpherical : MetricField 4 :=
  gRW 0 (fun _ => 1)

/-- Einstein's (1917) static cylinder metric `ℝ × S³` in `(χ, θ, φ, T)`: `diag(−1, −sin² χ, −sin² χ sin² θ, 1)`. -/
noncomputable def gEinsteinCylinder : MetricField 4 :=
  gFLRW (fun _ => 1)

/-- Open conformal diamond `0 < χ` and `|T| + χ < π` inside Einstein's static cylinder `(χ, θ, φ, T)`: the region of
Penrose (1965), pp. 179–180, without its axis `p = q` (`χ = 0`). The letter of 1963 gives no explicit map for its
Minkowski case, p. 67. -/
def penroseDiamond (y : Point 4) : Prop :=
  0 < y 0 ∧ |y 3| + y 0 < Real.pi

/-- Conformal factor `Ω(T, χ) = 2 cos((T + χ)/2) cos((T − χ)/2) = cos T + cos χ`: twice the `cos p cos q` of Penrose
(1965), p. 183. -/
noncomputable def penroseOmega (T χ : ℝ) : ℝ :=
  2 * Real.cos ((T + χ) / 2) * Real.cos ((T - χ) / 2)

/-- Penrose conformal map (one to one onto `r > 0`: leg 78b) from the open diamond `(χ, θ, φ, T)` into spherical Minkowski
`(r, θ, φ, t)` via `t ± r = tan((T ± χ)/2)`: Penrose (1965), (8·4), p. 179, `w = tan p`, `t = tan q`,
where his `w`, `t` are `t + r`, `t − r` here. -/
noncomputable def penroseToMink (y : Point 4) : Point 4 :=
  let uPlus := (y 3 + y 0) / 2
  let uMinus := (y 3 - y 0) / 2
  ![(Real.tan uPlus - Real.tan uMinus) / 2, y 1, y 2, (Real.tan uPlus + Real.tan uMinus) / 2]

/-- Analytic Jacobian matrix `∂(r, θ, φ, t) / ∂(χ, θ, φ, T)` of `penroseToMink` on `penroseDiamond`. -/
noncomputable def penroseJac (y : Point 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let sPlus := (Real.cos ((y 3 + y 0) / 2) ^ 2)⁻¹
  let sMinus := (Real.cos ((y 3 - y 0) / 2) ^ 2)⁻¹
  !![(sPlus + sMinus) / 4, 0, 0, (sPlus - sMinus) / 4;
     0, 1, 0, 0;
     0, 0, 1, 0;
     (sPlus - sMinus) / 4, 0, 0, (sPlus + sMinus) / 4]

/-- Penrose compactified spatial angle as a function of `(r, t)`: `χ(r, t) = arctan(t + r) − arctan(t − r)`. -/
noncomputable def minkToPenroseChi (r t : ℝ) : ℝ :=
  Real.arctan (t + r) - Real.arctan (t - r)

/-- Penrose compactified time coordinate as a function of `(r, t)`: `T(r, t) = arctan(t + r) + arctan(t − r)`. -/
noncomputable def minkToPenroseT (r t : ℝ) : ℝ :=
  Real.arctan (t + r) + Real.arctan (t - r)

end Einstein1963.WeylPenrose
