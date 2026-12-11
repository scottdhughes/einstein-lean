import EinsteinFormal.Schwarzschild1916.Defs61

/-!
# Definitions for Schwarzschild (1916) interior incompressible-fluid solution, leg 62

Primary historical source:
* K. Schwarzschild, *Über das Gravitationsfeld einer Kugel aus inkompressibler Flüssigkeit nach der Einsteinschen Theorie*,
  Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften **1916**, 424–434
  (session of 24 February 1916).

Conventions match `EinsteinFormal.Core.CoordinateGR` and `Defs61` (`c = 1`, signature `(−, −, −, +)`,
coordinates `x = (r, θ, φ, t)`):

* `schwIntS Rc r = √(1 − r²/Rc²)`: radial curvature factor of the constant-density spatial 3-sphere
  of curvature radius `Rc = √(3 / (κ ρ₀))`.
* `schwIntB Rc Ra r = (3/2) √(1 − Ra²/Rc²) − (1/2) √(1 − r²/Rc²)`: time-lapse factor `√g_{33}` of
  Schwarzschild's interior metric (the print's (29), p. 430, and (35), p. 431, in the variable `χ`).
* `gSchwInt Rc Ra x`: interior Schwarzschild metric `diag(−(1 − r²/Rc²)⁻¹, −r², −r² sin² θ, B(r)²)`.
* `gSchwIntInv Rc Ra x`: explicit diagonal inverse of `gSchwInt Rc Ra x`.
* `schwIntChart Rc Ra x`: regularity domain `0 < r ∧ r < Rc ∧ 0 < Ra ∧ Ra < Rc ∧ 0 < schwIntB Rc Ra r ∧ sin θ ≠ 0`.
* `pSchwInt ρ₀ Rc Ra r`: exact isotropic fluid pressure
  `ρ₀ (√(1 − r²/Rc²) − √(1 − Ra²/Rc²)) / (3 √(1 − Ra²/Rc²) − √(1 − r²/Rc²))`
  (the print's (30), p. 430, in `χ`).
* `TfluidStatic g ρ p`: covariant energy-momentum tensor `T_{μν} = (ρ + p) u_μ u_ν − p g_{μν}` for a
  static perfect fluid in diagonal metric `g` (`T_{ii} = −p g_{ii}` for `i = 0,1,2`, `T_{33} = ρ g_{33}`): the
  print's (2), p. 424, `T₁¹ = T₂² = T₃³ = −p`, `T₄⁴ = ρ₀`, lowered with `g` (p. 426: `T₁₁ = T₁¹ g₁₁`, …).
-/

namespace Einstein1916.Schwarzschild

open Matrix
open EinsteinFormal.Core

/-- Spatial curvature factor `s(r) = √(1 − r² / Rc²)` inside a constant-density sphere. -/
noncomputable def schwIntS (Rc r : ℝ) : ℝ :=
  Real.sqrt (1 - r ^ 2 / Rc ^ 2)

/-- Time-lapse factor `B(r) = (3/2) √(1 − Ra² / Rc²) − (1/2) √(1 − r² / Rc²)` of Schwarzschild's
Feb. 1916 interior solution (the print's (29), p. 430, and (35), p. 431, in `χ`). -/
noncomputable def schwIntB (Rc Ra r : ℝ) : ℝ :=
  (3 / 2 : ℝ) * schwIntS Rc Ra - (1 / 2 : ℝ) * schwIntS Rc r

/-- Interior Schwarzschild metric `diag(−(1 − r²/Rc²)⁻¹, −r², −r² sin² θ, B(r)²)` in coordinates
`x = (r, θ, φ, t)` (signature `(−, −, −, +)`, `c = 1`). -/
noncomputable def gSchwInt (Rc Ra : ℝ) : MetricField 4 :=
  fun x => Matrix.diagonal
    ![-((1 - x 0 ^ 2 / Rc ^ 2)⁻¹),
      -(x 0 ^ 2),
      -(x 0 ^ 2 * Real.sin (x 1) ^ 2),
      schwIntB Rc Ra (x 0) ^ 2]

/-- Explicit diagonal inverse of `gSchwInt Rc Ra x`. -/
noncomputable def gSchwIntInv (Rc Ra : ℝ) : MetricField 4 :=
  fun x => Matrix.diagonal
    ![-(1 - x 0 ^ 2 / Rc ^ 2),
      -((x 0 ^ 2)⁻¹),
      -((x 0 ^ 2 * Real.sin (x 1) ^ 2)⁻¹),
      (schwIntB Rc Ra (x 0) ^ 2)⁻¹]

/-- Chart regularity domain for the interior Schwarzschild solution: `0 < r < Rc`, `0 < Ra < Rc`,
strictly positive lapse `B(r) > 0`, and `sin θ ≠ 0`. -/
def schwIntChart (Rc Ra : ℝ) (x : Point 4) : Prop :=
  0 < Rc ∧ 0 < x 0 ∧ x 0 < Rc ∧ 0 < Ra ∧ Ra < Rc ∧ 0 < schwIntB Rc Ra (x 0) ∧ Real.sin (x 1) ≠ 0

/-- Exact isotropic fluid pressure `p(r)` inside Schwarzschild's constant-density sphere (the print's (30),
p. 430, in `χ`). -/
noncomputable def pSchwInt (ρ₀ Rc Ra r : ℝ) : ℝ :=
  ρ₀ * (schwIntS Rc r - schwIntS Rc Ra) / (3 * schwIntS Rc Ra - schwIntS Rc r)

/-- Covariant perfect-fluid energy-momentum tensor `T_{μν} = (ρ + p) u_μ u_ν − p g_{μν}` for a
static fluid (`u^μ = (0, 0, 0, g_{33}^{-1/2})`) in a diagonal metric `g` with signature `(−, −, −, +)`. -/
def TfluidStatic (g : Matrix (Fin 4) (Fin 4) ℝ) (ρ p : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal ![-(p * g 0 0), -(p * g 1 1), -(p * g 2 2), ρ * g 3 3]

end Einstein1916.Schwarzschild
