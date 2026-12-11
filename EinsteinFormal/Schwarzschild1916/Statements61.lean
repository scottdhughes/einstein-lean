import EinsteinFormal.Schwarzschild1916.Defs61

/-!
# Statements for Schwarzschild (1916) exterior solution, leg 61

K. Schwarzschild, *Über das Gravitationsfeld eines Massenpunktes nach der Einsteinschen Theorie*,
Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften **1916**, 189–196.

Strictly proof-isolated statement file (imports only `Defs61`). Each statement is a `Prop`, proved in `Proofs61`:

* `EqSchwarzschildMetric`: symmetry, determinant `−r⁴ sin² θ`, and explicit diagonal inverse of `gSchw α`.
* `EqSchwarzschildVacuum`: all 16 components of `Core.ricci`, `Core.ricciScalar`, and `Core.einsteinTensor`
  vanish identically on `schwChart α x` (`R_{μν} = 0`, `R = 0`, `G_{μν} = 0`).
* `EqSchwarzschildAuxCoord`: Schwarzschild's original 1916 auxiliary radius `R(r) = (r³ + α³)^{1/3}`
  (mapping `r = 0` to `R = α`), unimodular determinant `det (gSchwUnimod α u) = −1` (`√−g = 1`), and exact
  metric pullback `(schwJac x)ᵀ * gSchwUnimod α (schwCoordMap α x) * schwJac x = gSchw α x` with exact
  coordinate Jacobian `∂(schwCoordMap α)^a / ∂x^μ = schwJac x a μ`.
* `EqSchwarzschildKretschmann`: exact Kretschmann curvature scalar `kretschmann (gSchw α) x = 12 α² / r⁶`
  on `schwChart α x` (which excludes `r = 0` and `r = α`; no limit at either is stated).
-/

namespace Einstein1916.Schwarzschild

open Matrix
open EinsteinFormal.Core

/-- Metric symmetry, determinant `det g = −r⁴ sin² θ`, and exact diagonal inverse of the exterior
Schwarzschild metric `gSchw α`. -/
def EqSchwarzschildMetric : Prop :=
  ∀ (α : ℝ) (x : Point 4),
    (∀ μ ν, gSchw α x μ ν = gSchw α x ν μ) ∧
    (x 0 ≠ 0 → x 0 ≠ α → (gSchw α x).det = -(x 0 ^ 4 * Real.sin (x 1) ^ 2)) ∧
    (schwChart α x → (gSchw α x).det ≠ 0 ∧ invMetric (gSchw α) x = gSchwInv α x)

/-- Exact vacuum Einstein field equations (Schwarzschild 1916, pp. 189–194): all 16 components of the
Ricci tensor, the Ricci scalar, and the Einstein tensor of `gSchw α` vanish identically on `schwChart α x`. -/
def EqSchwarzschildVacuum : Prop :=
  ∀ (α : ℝ) (x : Point 4), schwChart α x →
    (∀ μ ν : Fin 4, ricci (gSchw α) x μ ν = 0) ∧
    ricciScalar (gSchw α) x = 0 ∧
    (∀ μ ν : Fin 4, einsteinTensor (gSchw α) x μ ν = 0)

/-- Schwarzschild's original Jan. 1916 unimodular coordinate formulation (eqs. (6)–(14), pp. 190–194):
(1) auxiliary radius `R(r) = (r³ + α³)^{1/3}` has `R(0) = α` (`α ≥ 0`), `R(r)³ = r³ + α³`, and `R'(r) = r² / R(r)²`;
(2) `det (gSchwUnimod α u) = −1` (Einstein's unimodular condition `√−g = 1`);
(3) pointwise metric pullback from `gSchwUnimod` to `gSchw` under `schwCoordMap` with its true Jacobian `schwJac x`. -/
def EqSchwarzschildAuxCoord : Prop :=
  (∀ α : ℝ, 0 ≤ α → schwAuxR α 0 = α) ∧
  (∀ α r : ℝ, 0 ≤ r ^ 3 + α ^ 3 → schwAuxR α r ^ 3 = r ^ 3 + α ^ 3) ∧
  (∀ α r : ℝ, 0 < r ^ 3 + α ^ 3 → deriv (schwAuxR α) r = r ^ 2 / schwAuxR α r ^ 2) ∧
  (∀ (α : ℝ) (u : Point 4),
    0 < 3 * u 0 + α ^ 3 → schwAuxR_of_x1 α (u 0) ≠ α → 1 - u 1 ^ 2 ≠ 0 →
    (gSchwUnimod α u).det = -1) ∧
  (∀ (α : ℝ) (x : Point 4),
    0 < x 0 → x 0 ≠ α → Real.sin (x 1) ≠ 0 →
    (∀ a μ : Fin 4, pderiv (fun z => schwCoordMap α z a) μ x = schwJac x a μ) ∧
    (schwJac x)ᵀ * gSchwUnimod α (schwCoordMap α x) * schwJac x = gSchw α x)

/-- Unprinted: exact Kretschmann curvature invariant `K = R_{abcd} R^{abcd} = 12 α² / r⁶` for the exterior Schwarzschild
metric on `schwChart α x`. -/
def EqSchwarzschildKretschmann : Prop :=
  ∀ (α : ℝ) (x : Point 4), schwChart α x →
    kretschmann (gSchw α) x = 12 * α ^ 2 / x 0 ^ 6

end Einstein1916.Schwarzschild
