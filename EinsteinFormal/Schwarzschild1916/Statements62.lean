import EinsteinFormal.Schwarzschild1916.Defs62

/-!
# Statements for Schwarzschild (1916) interior incompressible-fluid solution, leg 62

K. Schwarzschild, *Über das Gravitationsfeld einer Kugel aus inkompressibler Flüssigkeit nach der Einsteinschen Theorie*,
Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften **1916**, 424–434.

Strictly proof-isolated statement file (imports only `Defs62`). Each statement is a `Prop`, proved in `Proofs62`:

* `EqSchwarzschildInterior`: all 16 components of Einstein's field equations
  `G_{μν} = −κ T_{μν}` for a static constant-density incompressible fluid (`κ ρ₀ = 3 / Rc²`) with
  isotropic pressure `pSchwInt ρ₀ Rc Ra r` hold identically for `gSchwInt Rc Ra` on `schwIntChart Rc Ra x`.
* `EqSchwarzschildJunction`: matching identities (not the full junction conditions) at the stellar surface
  `r = Ra` with total Schwarzschild radius `α = Ra³ / Rc²`:
  (1) continuous metric matching `gSchwInt Rc Ra x = gSchw α x` at `x 0 = Ra`;
  (2) vanishing surface pressure `pSchwInt ρ₀ Rc Ra Ra = 0`;
  (3) continuous radial derivative of the time-lapse component
      `∂_r (gSchwInt Rc Ra · 3 3)|_{r=Ra} = ∂_r (gSchw α · 3 3)|_{r=Ra} = α / Ra²`.
* `EqBuchdahlBound`: Schwarzschild's (1916, pp. 433–434, unnumbered) 9/8 limit `Ra > (9/8) α` for the uniform-density
  sphere, the special case later generalized by Buchdahl (1959) (equivalently `α / Ra < 8/9` or `Ra² / Rc² < 8/9`):
  (1) positive central lapse `schwIntB Rc Ra 0 > 0` holds if and only if `Ra > (9/8) α`;
  (2) when `Ra > (9/8) α`, `0 < Ra < Rc`, and `ρ₀ > 0`, the pressure `pSchwInt ρ₀ Rc Ra r` is
      non-negative and strictly decreasing on `[0, Ra]` (maximized at `r = 0`, vanishing at `r = Ra`);
  (3) as the stellar radius approaches the compactness limit from above (`u = α / Ra → (8/9)⁻`), the
      central-pressure expression `ρ₀ (1 − √(1 − u)) / (3 √(1 − u) − 1)` diverges to `+∞` (its equality with
      `pSchwInt ρ₀ Rc Ra 0` at `u = Ra² / Rc²` is not stated).
-/

namespace Einstein1916.Schwarzschild

open Matrix Filter Topology
open EinsteinFormal.Core

/-- Exact 16-component interior Einstein field equations `G_{μν} = −κ T_{μν}` for Schwarzschild's
Feb. 1916 incompressible fluid sphere (`κ ρ₀ = 3 / Rc²`). -/
def EqSchwarzschildInterior : Prop :=
  ∀ (κ ρ₀ Rc Ra : ℝ) (x : Point 4),
    schwIntChart Rc Ra x → κ * ρ₀ = 3 / Rc ^ 2 →
    ∀ μ ν : Fin 4,
      einsteinTensor (gSchwInt Rc Ra) x μ ν =
        -κ * TfluidStatic (gSchwInt Rc Ra x) ρ₀ (pSchwInt ρ₀ Rc Ra (x 0)) μ ν

/-- Matching identities at `r = Ra` (toward the junction conditions; no extrinsic-curvature condition is stated)
with Schwarzschild radius `α = Ra³ / Rc²`: metric equality `gSchwInt = gSchw` at `r = Ra`, zero surface
pressure `p(Ra) = 0`, and `C¹` radial matching of `g_{33}` (`∂_r g_{33}^{int} = ∂_r g_{33}^{ext} = α / Ra²`). -/
def EqSchwarzschildJunction : Prop :=
  ∀ (ρ₀ Rc Ra : ℝ) (x : Point 4),
    0 < Rc → 0 < Ra → Ra < Rc → x 0 = Ra →
    let α := Ra ^ 3 / Rc ^ 2
    gSchwInt Rc Ra x = gSchw α x ∧
    pSchwInt ρ₀ Rc Ra Ra = 0 ∧
    pderiv (fun z => gSchwInt Rc Ra z 3 3) 0 x = α / Ra ^ 2 ∧
    pderiv (fun z => gSchw α z 3 3) 0 x = α / Ra ^ 2

/-- Schwarzschild's (1916, pp. 433–434, unnumbered) 9/8 limit `Ra > (9/8) α` for the uniform-density sphere (the
special case later generalized by Buchdahl 1959): characterization of positive central lapse,
monotonicity/positivity of interior pressure on `[0, Ra]`, and blowup of the central-pressure expression,
written in `u = Ra² / Rc²`, as `u → (8/9)⁻`. -/
def EqBuchdahlBound : Prop :=
  (∀ Rc Ra : ℝ, 0 < Rc → 0 < Ra → Ra < Rc →
    let α := Ra ^ 3 / Rc ^ 2
    (0 < schwIntB Rc Ra 0 ↔ (9 / 8 : ℝ) * α < Ra)) ∧
  (∀ ρ₀ Rc Ra : ℝ, 0 < ρ₀ → 0 < Rc → 0 < Ra → Ra < Rc →
    (9 / 8 : ℝ) * (Ra ^ 3 / Rc ^ 2) < Ra →
    (∀ r ∈ Set.Icc (0 : ℝ) Ra, 0 ≤ pSchwInt ρ₀ Rc Ra r) ∧
    (∀ r₁ r₂ : ℝ, 0 ≤ r₁ → r₁ < r₂ → r₂ ≤ Ra →
      pSchwInt ρ₀ Rc Ra r₂ < pSchwInt ρ₀ Rc Ra r₁)) ∧
  (∀ ρ₀ : ℝ, 0 < ρ₀ →
    Tendsto (fun u : ℝ => ρ₀ * (1 - Real.sqrt (1 - u)) / (3 * Real.sqrt (1 - u) - 1))
      (𝓝[<] (8 / 9 : ℝ)) atTop)

end Einstein1916.Schwarzschild
