import EinsteinFormal.Schwarzschild1916.Defs61

/-!
# Definitions for Kerr (1963) rotating black holes, Boyer–Lindquist (1967), and Penrose (1969), leg 67

Primary historical sources:
* R. P. Kerr, *Gravitational Field of a Spinning Mass as an Example of Algebraically Special Metrics*,
  Phys. Rev. Lett. **11** (1963), 237–238.
* R. H. Boyer & R. W. Lindquist, *Maximal Analytic Extension of the Kerr Metric*,
  J. Math. Phys. **8** (1967), 265–281.
* R. Penrose, *Gravitational Collapse: The Role of General Relativity*,
  Riv. Nuovo Cimento **1** (1969), 252–276.
* D. Christodoulou, *Reversible and Irreversible Transformations in Black-Hole Physics*,
  Phys. Rev. Lett. **25** (1970), 1596–1597.
* D. Christodoulou & R. Ruffini, *Reversible Transformations of a Charged Black Hole*,
  Phys. Rev. D **4** (1971), 3552–3555.
* J. M. Bardeen, B. Carter & S. W. Hawking, *The Four Laws of Black Hole Mechanics*,
  Commun. Math. Phys. **31** (1973), 161–170.
* J. D. Bekenstein, *Black Holes and Entropy*,
  Phys. Rev. D **7** (1973), 2333–2346.

Conventions match `EinsteinFormal.Core.CoordinateGR` and `Einstein1916.Schwarzschild` (`c = 1`, signature `(−, −, −, +)`,
Boyer–Lindquist coordinates `x = (r, θ, φ, t)` with `x 0 = r`, `x 1 = θ`, `x 2 = φ`, `x 3 = t`):

* `kerrSigma a r θ = r² + a² cos² θ`, `kerrDelta M a r = r² − 2 M r + a²`,
  `kerrA M a r θ = (r² + a²)² − a² Δ sin² θ`.
* `gKerr M a x`, `gKerrInv M a x`: Boyer–Lindquist metric and its exact inverse.
* `kerrChart M a x`: regularity domain `Σ > 0 ∧ Δ ≠ 0 ∧ sin θ ≠ 0`.
* `oblateMap a x`, `oblateJac a x`: flat oblate-spheroidal coordinate map and Jacobian (`M = 0` limit).
* `kerrOmega M a r θ`, `kerrOmegaH M a`, `kerrErgosurface M a θ`, `kerrIrreducibleMassSq M a`:
  frame-dragging angular velocity, horizon angular velocity `Ω_H`, static-limit ergosurface `r_E(θ)`,
  and the irreducible mass squared `M_irr² = M r_+ / 2`, derived from (1) of Christodoulou (1970) (the charged
  case is Christodoulou–Ruffini's, 1971).
-/

namespace Einstein1963.Kerr

open Matrix Finset
open EinsteinFormal.Core
open Einstein1916.Schwarzschild (gSchw)

/-- Kerr auxiliary function `Σ(r, θ) = r² + a² cos² θ`. -/
noncomputable def kerrSigma (a r θ : ℝ) : ℝ :=
  r ^ 2 + a ^ 2 * Real.cos θ ^ 2

/-- Kerr horizon function `Δ(r) = r² − 2 M r + a²`. -/
def kerrDelta (M a r : ℝ) : ℝ :=
  r ^ 2 - 2 * M * r + a ^ 2

/-- Kerr auxiliary function `A(r, θ) = (r² + a²)² − a² Δ(r) sin² θ`. -/
noncomputable def kerrA (M a r θ : ℝ) : ℝ :=
  (r ^ 2 + a ^ 2) ^ 2 - a ^ 2 * kerrDelta M a r * Real.sin θ ^ 2

/-- Boyer–Lindquist Kerr metric (`signature (−, −, −, +)`, `c = 1`, coords `(r, θ, φ, t)`):
`ds² = −(Σ/Δ) dr² − Σ dθ² − (A sin² θ / Σ) dφ² + (1 − 2Mr/Σ) dt² + (4Mra sin² θ / Σ) dt dφ`. This is the metric (2.13)
of Boyer–Lindquist (1967), p. 270, with the opposite overall sign and with `−φ` for their `φ̄` (or, equally, `−a` for
`a`). -/
noncomputable def gKerr (M a : ℝ) : MetricField 4 :=
  fun x =>
    let r := x 0
    let θ := x 1
    let s := Real.sin θ
    let Sig := kerrSigma a r θ
    let Δ := kerrDelta M a r
    let A := kerrA M a r θ
    !![-(Sig / Δ), 0, 0, 0;
       0, -Sig, 0, 0;
       0, 0, -(A * s ^ 2 / Sig), 2 * M * r * a * s ^ 2 / Sig;
       0, 0, 2 * M * r * a * s ^ 2 / Sig, 1 - 2 * M * r / Sig]

/-- Explicit inverse of `gKerr M a x` on `kerrChart M a x`. -/
noncomputable def gKerrInv (M a : ℝ) : MetricField 4 :=
  fun x =>
    let r := x 0
    let θ := x 1
    let s := Real.sin θ
    let Sig := kerrSigma a r θ
    let Δ := kerrDelta M a r
    let A := kerrA M a r θ
    !![-(Δ / Sig), 0, 0, 0;
       0, -Sig⁻¹, 0, 0;
       0, 0, -((Δ - a ^ 2 * s ^ 2) / (Sig * Δ * s ^ 2)), 2 * M * r * a / (Sig * Δ);
       0, 0, 2 * M * r * a / (Sig * Δ), A / (Sig * Δ)]

/-- Boyer–Lindquist chart regularity domain: `Σ > 0`, `Δ ≠ 0`, and `sin θ ≠ 0`. -/
def kerrChart (M a : ℝ) (x : Point 4) : Prop :=
  0 < kerrSigma a (x 0) (x 1) ∧ kerrDelta M a (x 0) ≠ 0 ∧ Real.sin (x 1) ≠ 0

/-- Bilinear inner product `gKerr(u, v) = Σ_{μν} g_{μν} u^μ v^ν`. -/
noncomputable def kerrInner (M a : ℝ) (x u v : Point 4) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, gKerr M a x μ ν * u μ * v ν

/-- Quadratic line element `gKerr(v, v) = Σ_{μν} g_{μν} v^μ v^ν`. -/
noncomputable def kerrLineElem (M a : ℝ) (x v : Point 4) : ℝ :=
  kerrInner M a x v v

/-- Flat-space oblate-spheroidal coordinate map `(r, θ, φ, t) ↦ (√(r² + a²) sin θ cos φ, √(r² + a²) sin θ sin φ, r cos θ, t)`
realizing the `M = 0` Kerr metric as flat Minkowski spacetime. -/
noncomputable def oblateMap (a : ℝ) (x : Point 4) : Point 4 :=
  let ρ := Real.sqrt (x 0 ^ 2 + a ^ 2)
  ![ρ * Real.sin (x 1) * Real.cos (x 2),
    ρ * Real.sin (x 1) * Real.sin (x 2),
    x 0 * Real.cos (x 1),
    x 3]

/-- Explicit Jacobian `∂(X, Y, Z, T) / ∂(r, θ, φ, t)` of `oblateMap a`. -/
noncomputable def oblateJac (a : ℝ) (x : Point 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  let ρ := Real.sqrt (x 0 ^ 2 + a ^ 2)
  let r := x 0
  let s := Real.sin (x 1)
  let c := Real.cos (x 1)
  let sp := Real.sin (x 2)
  let cp := Real.cos (x 2)
  !![(r / ρ) * s * cp, ρ * c * cp, -(ρ * s * sp), 0;
     (r / ρ) * s * sp, ρ * c * sp, ρ * s * cp, 0;
     c, -(r * s), 0, 0;
     0, 0, 0, 1]

/-- Frame-dragging (ZAMO) angular velocity `ω(r, θ) = −g_{tφ} / g_{φφ} = 2 M r a / A(r, θ)`. The ratio is
Bekenstein's (1973), p. 2345; the closed form for general `θ` is in none of the pages cited here. -/
noncomputable def kerrOmega (M a r θ : ℝ) : ℝ :=
  2 * M * r * a / kerrA M a r θ

/-- Event-horizon angular velocity `Ω_H = a / (2 M r_+) = a / (r_+² + a²)` where `r_+ = M + √(M² − a²)`:
Bardeen–Carter–Hawking, Commun. Math. Phys. 31 (1973), (14), p. 164. -/
noncomputable def kerrOmegaH (M a : ℝ) : ℝ :=
  a / (2 * M * (M + Real.sqrt (M ^ 2 - a ^ 2)))

/-- Outer ergosurface (`g_{tt} = 0`): `r_E(θ) = M + √(M² − a² cos² θ)`. Penrose (1969), p. 270, calls the surface the
"stationary limit"; he does not print the formula. -/
noncomputable def kerrErgosurface (M a θ : ℝ) : ℝ :=
  M + Real.sqrt (M ^ 2 - a ^ 2 * Real.cos θ ^ 2)

/-- Irreducible mass squared `M_irr² = ½ (M² + M √(M² − a²)) = M r_+ / 2`: Christodoulou (1970), p. 1596, (1),
`m² = m_ir² + L²/4m_ir²`, solved for `m_ir²` with `L = a m` ("a is an abbreviation for L/m", p. 1597) on the branch
`m_ir² ≥ m²/2`. The closed form is not printed; p. 1597 integrates (5) to a relation that it calls equivalent to (1)
"if condition (3) is fulfilled". The charged case is Christodoulou–Ruffini (1971). -/
noncomputable def kerrIrreducibleMassSq (M a : ℝ) : ℝ :=
  (M ^ 2 + M * Real.sqrt (M ^ 2 - a ^ 2)) / 2

end Einstein1963.Kerr
