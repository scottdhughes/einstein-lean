import EinsteinFormal.Schwarzschild1916.Defs62

/-!
# Statements for Schwarzschild (1916) interior incompressible-fluid solution, leg 62

K. Schwarzschild, *Über das Gravitationsfeld einer Kugel aus inkompressibler Flüssigkeit nach der Einsteinschen Theorie*,
Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften **1916**, 424–434.

Strictly proof-isolated statement file (imports only `Defs62`). Each statement is a `Prop`, proved in `Proofs62`:

* `EqSchwarzschildInterior`: all 16 components of Einstein's field equations
  `G_{μν} = −κ T_{μν}` (`G` the Einstein tensor) for a static constant-density incompressible fluid
  (`κ ρ₀ = 3 / Rc²`, p. 431) with isotropic pressure `pSchwInt ρ₀ Rc Ra r` hold identically for `gSchwInt Rc Ra` on
  `schwIntChart Rc Ra x`. The print's (5), p. 425, is the trace-reversed form, with its `G_{μν}` the Ricci-type
  left side of (1), p. 424; the two are equivalent in four dimensions. `schwIntChart` also admits `Ra < r < Rc`,
  outside the sphere, where the print uses the exterior solution (36), p. 431.
* `EqSchwarzschildJunction`: matching identities (not the full junction conditions) at the stellar surface
  `r = Ra` with total Schwarzschild radius `α = Ra³ / Rc²` ((40), p. 432, with `Rc² = 3 / (κ ρ₀)`):
  (1) continuous metric matching `gSchwInt Rc Ra x = gSchw α x` at `x 0 = Ra`;
  (2) vanishing surface pressure `pSchwInt ρ₀ Rc Ra Ra = 0`;
  (3) continuous radial derivative of the time-lapse component
      `∂_r (gSchwInt Rc Ra · 3 3)|_{r=Ra} = ∂_r (gSchw α · 3 3)|_{r=Ra} = α / Ra²`.
  The print requires all the `f` and their first derivatives to be continuous at the surface in its chart (7)
  (p. 426); (3) is the `g₃₃` part of that. In the areal chart used here the interior and exterior values of
  `∂_r g₀₀` at `r = Ra` have opposite signs.
* `EqBuchdahlBound`: Schwarzschild's (1916, pp. 433–434, unnumbered) 9/8 limit `Ra > (9/8) α` for the uniform-density
  sphere, the special case later generalized by Buchdahl (1959) (equivalently `α / Ra < 8/9` or `Ra² / Rc² < 8/9`):
  (1) positive central lapse `schwIntB Rc Ra 0 > 0` holds if and only if `Ra > (9/8) α`;
  (2) when `Ra > (9/8) α`, `0 < Ra < Rc`, and `ρ₀ > 0`, the pressure `pSchwInt ρ₀ Rc Ra r` is
      non-negative and strictly decreasing on `[0, Ra]` (maximized at `r = 0`, vanishing at `r = Ra`);
  (3) as the stellar radius approaches the compactness limit from above (`u = α / Ra → (8/9)⁻`), the
      central-pressure expression `ρ₀ (1 − √(1 − u)) / (3 √(1 − u) − 1)` diverges to `+∞` (its equality with
      `pSchwInt ρ₀ Rc Ra 0` at `u = Ra² / Rc²` is not stated).
  In the print: (1) is pp. 433–434 (central light speed and pressure infinite once `cos χ_a = 1/3`; the limit
  `9/8 α`); the decrease in (2) is p. 433 (`ρ₀ + p` grows inward in proportion to the light speed (44)); the
  non-negativity in (2) is not stated as such (it follows from `p = 0` at the surface, p. 429, and that growth);
  (3) is the print's statement that the central pressure becomes infinite, written as the limit of an expression.
-/

namespace Einstein1916.Schwarzschild

open Matrix Filter Topology
open EinsteinFormal.Core

/-- Exact 16-component interior Einstein field equations `G_{μν} = −κ T_{μν}` (`G` the Einstein tensor) for
Schwarzschild's Feb. 1916 incompressible fluid sphere (`κ ρ₀ = 3 / Rc²`, p. 431). The print writes the field
equations as (5), `G_{μν} = −κ (T_{μν} − ½ g_{μν} T)` (p. 425), with its `G_{μν}` the Ricci-type left side of (1)
(p. 424): an equivalent form, not the same equation. The solution is (29), (30), p. 430, and (35), p. 431, in `χ`
with `r = Rc sin χ`. `schwIntChart` also admits `Ra < r < Rc`, outside the sphere, and requires neither `ρ₀ > 0`
nor `κ > 0`. -/
def EqSchwarzschildInterior : Prop :=
  ∀ (κ ρ₀ Rc Ra : ℝ) (x : Point 4),
    schwIntChart Rc Ra x → κ * ρ₀ = 3 / Rc ^ 2 →
    ∀ μ ν : Fin 4,
      einsteinTensor (gSchwInt Rc Ra) x μ ν =
        -κ * TfluidStatic (gSchwInt Rc Ra x) ρ₀ (pSchwInt ρ₀ Rc Ra (x 0)) μ ν

/-- Matching identities at `r = Ra` (toward the junction conditions; no extrinsic-curvature condition is stated)
with Schwarzschild radius `α = Ra³ / Rc²` ((40), p. 432): metric equality `gSchwInt = gSchw` at `r = Ra`, zero
surface pressure `p(Ra) = 0` (pp. 426, 429), and `C¹` radial matching of `g_{33}`
(`∂_r g_{33}^{int} = ∂_r g_{33}^{ext} = α / Ra²`). The print requires all the `f` and their first derivatives to be
continuous at the surface, in its chart (7) (p. 426); this states the metric and the `g_{33}` derivative only.
`Ra` is the print's `P_a = R_a` ((39), p. 432). -/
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
written in `u = Ra² / Rc²`, as `u → (8/9)⁻`. In print on pp. 430, 433–434, but for the non-negativity of the pressure,
which is not stated as such (see the header). -/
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
