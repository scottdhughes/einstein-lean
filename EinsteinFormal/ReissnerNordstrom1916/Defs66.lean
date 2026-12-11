import EinsteinFormal.Schwarzschild1916.Defs61

/-!
# Definitions toward Birkhoff's theorem (1923) and for the Reissner–Nordström (1916/1918) charged metric, leg 66

Primary historical sources:
* H. Reissner, *Über die Eigengravitation des elektrischen Feldes nach der Einsteinschen Theorie*,
  Annalen der Physik **50** (1916), 106–120.
* G. Nordström, *On the Energy of the Gravitation Field in Einstein's Theory*,
  Proc. Kon. Ned. Akad. Wet. **20** (1918), 1238–1245.
* J. T. Jebsen, *Über die allgemeinen kugelsymmetrischen Lösungen der Einstein'schen Gravitationsgleichungen im
  Vakuum*,
  Ark. Mat. Astron. Fys. **15** (1921), no. 18.
* G. D. Birkhoff, *Relativity and Modern Physics*, Harvard University Press (1923), Ch. XV.

Conventions match `EinsteinFormal.Core.CoordinateGR` and `Einstein1916.Schwarzschild` (`c = 1`, signature `(−, −, −, +)`,
coordinates `x = (r, θ, φ, t)` with `x 0 = r`, `x 1 = θ`, `x 2 = φ`, `x 3 = t`):

* `gSphDyn A B x`: time-dependent spherically symmetric metric of diagonal areal-radius form
  `diag(−(B r t)⁻¹, −r², −r² sin² θ, A r t)`.
* `gSphDynInv A B x`: explicit diagonal inverse of `gSphDyn A B x`.
* `rnFactor α Q r`: Reissner–Nordström metric function `f(r) = 1 − α/r + Q²/r²` (`α = 2 M`).
* `gRN α Q x`, `gRNInv α Q x`: Reissner–Nordström metric `diag(−f(r)⁻¹, −r², −r² sin² θ, f(r))` and its inverse.
* `rnChart α Q x`: regularity domain `r > 0 ∧ f(r) ≠ 0 ∧ sin θ ≠ 0`.
* `emFieldRN Q x`: radial electrostatic Faraday 2-form `F_{μν}` with `F_{03} = −Q/r²`, `F_{30} = Q/r²`.
* `emStressTensor g F x`: covariant Maxwell electromagnetic stress-energy tensor
  `T^{EM}_{μν} = (1 / 4π) (−g^{αβ} F_{μα} F_{νβ} + ¼ g_{μν} g^{αγ} g^{βδ} F_{αβ} F_{γδ})` (in `(-,-,-,+)` signature).
-/

namespace Einstein1916.ReissnerNordstrom

open Matrix Finset
open EinsteinFormal.Core
open Einstein1916.Schwarzschild (gSchw kretschmann)

/-- Dynamical spherically symmetric metric of diagonal form in areal radius `r = x 0` and time `t = x 3`:
`ds² = −B(r, t)⁻¹ dr² − r² dθ² − r² sin² θ dφ² + A(r, t) dt²`. -/
noncomputable def gSphDyn (A B : ℝ → ℝ → ℝ) : MetricField 4 :=
  fun x => Matrix.diagonal
    ![-((B (x 0) (x 3))⁻¹),
      -(x 0 ^ 2),
      -(x 0 ^ 2 * Real.sin (x 1) ^ 2),
      A (x 0) (x 3)]

/-- Explicit diagonal inverse of `gSphDyn A B x`. -/
noncomputable def gSphDynInv (A B : ℝ → ℝ → ℝ) : MetricField 4 :=
  fun x => Matrix.diagonal
    ![-(B (x 0) (x 3)),
      -((x 0 ^ 2)⁻¹),
      -((x 0 ^ 2 * Real.sin (x 1) ^ 2)⁻¹),
      (A (x 0) (x 3))⁻¹]

/-- Reissner–Nordström metric function `f(r) = 1 − α / r + Q² / r²` (`α = 2 M`). -/
noncomputable def rnFactor (α Q r : ℝ) : ℝ :=
  1 - α / r + Q ^ 2 / r ^ 2

/-- Reissner–Nordström (1916/1918) charged mass-point metric in coordinates `(r, θ, φ, t)`
(`signature (−, −, −, +)`, `c = 1`): `diag(−f(r)⁻¹, −r², −r² sin² θ, f(r))`. -/
noncomputable def gRN (α Q : ℝ) : MetricField 4 :=
  fun x => Matrix.diagonal
    ![-((rnFactor α Q (x 0))⁻¹),
      -(x 0 ^ 2),
      -(x 0 ^ 2 * Real.sin (x 1) ^ 2),
      rnFactor α Q (x 0)]

/-- Explicit diagonal inverse of `gRN α Q x`. -/
noncomputable def gRNInv (α Q : ℝ) : MetricField 4 :=
  fun x => Matrix.diagonal
    ![-(rnFactor α Q (x 0)),
      -((x 0 ^ 2)⁻¹),
      -((x 0 ^ 2 * Real.sin (x 1) ^ 2)⁻¹),
      (rnFactor α Q (x 0))⁻¹]

/-- Chart regularity domain for `gRN α Q`: `r > 0`, `f(r) ≠ 0`, and `sin θ ≠ 0`. -/
def rnChart (α Q : ℝ) (x : Point 4) : Prop :=
  0 < x 0 ∧ rnFactor α Q (x 0) ≠ 0 ∧ Real.sin (x 1) ≠ 0

/-- Radial electrostatic Faraday 2-form `F_{μν}` of a point charge `Q`: `F_{03} = −Q/r²`, `F_{30} = Q/r²`. -/
noncomputable def emFieldRN (Q : ℝ) (x : Point 4) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, -(Q / x 0 ^ 2);
     0, 0, 0, 0;
     0, 0, 0, 0;
     Q / x 0 ^ 2, 0, 0, 0]

/-- Contravariant Faraday tensor `F^{μν} = g^{μα} g^{νβ} F_{αβ}`. -/
noncomputable def emFieldUp (g : MetricField 4) (F : Point 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Point 4) (μ ν : Fin 4) : ℝ :=
  ∑ α : Fin 4, ∑ β : Fin 4, invMetric g x μ α * invMetric g x ν β * F x α β

/-- Covariant Maxwell electromagnetic stress-energy tensor in `(−, −, −, +)` signature:
`T^{EM}_{μν} = (1 / 4π) (−g^{αβ} F_{μα} F_{νβ} + ¼ g_{μν} g^{αγ} g^{βδ} F_{αβ} F_{γδ})`. -/
noncomputable def emStressTensor (g : MetricField 4) (F : Point 4 → Matrix (Fin 4) (Fin 4) ℝ)
    (x : Point 4) (μ ν : Fin 4) : ℝ :=
  (1 / (4 * Real.pi)) *
    (-(∑ α : Fin 4, ∑ β : Fin 4, invMetric g x α β * F x μ α * F x ν β) +
      (1 / 4) * g x μ ν *
        (∑ α : Fin 4, ∑ β : Fin 4, ∑ γ : Fin 4, ∑ δ : Fin 4,
          invMetric g x α γ * invMetric g x β δ * F x α β * F x γ δ))

end Einstein1916.ReissnerNordstrom
