import EinsteinFormal.WeylPenrose1963.Defs78

/-!
# Statements: the Weyl trace without a hypothesis on Ricci, and the boundary of Minkowski space, leg 78b

Additions to leg 78 (Penrose 1963 and 1965, § 8). Each statement is a `Prop`, proved in `Proofs78b`.

* `EqWeylTraceFree`: the two traces of `EqWeylTensorSymmetriesAndTraceFree` without the hypothesis that the Ricci tensor
  is symmetric.
* `EqPenroseInverse`: the two coordinate formulas of leg 78 are inverse to each other between the open diamond and the
  coordinate tuples `(r, θ, φ, t)` with `r > 0`.
* `EqPenroseScriNull`: `ℐ⁺` and `ℐ⁻` are null.
* `EqPenroseRays`: outgoing radial rays end on `ℐ⁺` and incoming ones begin on `ℐ⁻`, one radial ray for each point (at fixed
  `θ`, `φ`).
* `EqPenroseScriMinus`: `Ω = 0`, `∂_T Ω ≠ 0` on `ℐ⁻`.
* `EqPenroseEdge`: on the closed diamond `Ω` vanishes exactly on the outer edge, and at `I⁺`, `I⁻`, `I⁰` its first
  derivatives in `T` and `χ` vanish too.

"Print" below is Penrose's letter (1963) and pp. 178–187 of the paper of 1965, whose lengths are divided by `√2` as in
leg 78. Penrose's `p`, `q` are `(T + χ)/2`, `(T − χ)/2`, and the `Ω = cos p cos q` there (p. 183) is half of
`penroseOmega`.

Not formalized here: the extension of the map to the axis `r = 0`, null geodesics that
are not radial, the topology of the boundary, and that `I⁺`, `I⁻` and `I⁰` are the end points of the timelike and
spacelike geodesics.
-/

namespace Einstein1963.WeylPenrose

open Matrix Filter Topology Real
open EinsteinFormal.Core

/-- `g^{ρν} C_{ρσμν} = 0` and `g^{ρμ} C_{ρσμν} = 0` for every metric field at a point where it is symmetric and
non-degenerate. Leg 78 states this with the added hypothesis `(ricci g x)ᵀ = ricci g x`, which is not needed.
Printed, with no hypothesis on the Ricci tensor: `C^μ_{νμσ} = 0` (1965, p. 184), and in words in the letter (1963, p. 67).
That the symmetry of `g` at the one point is enough is added here; the identities are algebraic and need no
differentiability. -/
def EqWeylTraceFree : Prop :=
  ∀ (g : MetricField 4) (x : Point 4), (g x)ᵀ = g x → IsUnit (g x).det →
    (∀ σ μ : Fin 4, (∑ ρ : Fin 4, ∑ ν : Fin 4, invMetric g x ρ ν * weylLow g x ρ σ μ ν) = 0) ∧
    (∀ σ ν : Fin 4, (∑ ρ : Fin 4, ∑ μ : Fin 4, invMetric g x ρ μ * weylLow g x ρ σ μ ν) = 0)

/-- `(χ, T) ↦ (r, t)` maps the open diamond one to one onto the points `r > 0`, with `minkToPenroseChi` and
`minkToPenroseT` as its inverse. The print says that the region between `ℐ⁻` and `ℐ⁺` is conformally identical with
the whole of Minkowski space (1965, p. 180); the two inverse identities are not written out there. -/
def EqPenroseInverse : Prop :=
  (∀ y : Point 4, penroseDiamond y →
    minkToPenroseT (penroseToMink y 0) (penroseToMink y 3) = y 3 ∧
    minkToPenroseChi (penroseToMink y 0) (penroseToMink y 3) = y 0) ∧
  (∀ r t θ φ : ℝ, 0 < r →
    penroseDiamond ![minkToPenroseChi r t, θ, φ, minkToPenroseT r t] ∧
    penroseToMink ![minkToPenroseChi r t, θ, φ, minkToPenroseT r t] = ![r, θ, φ, t])

/-- `ℐ⁺`, `T = π − χ`, and `ℐ⁻`, `T = χ − π`, are null in the metric of the cylinder: the tangent direction
`∂_χ − ∂_T` of `ℐ⁺` is orthogonal to every vector `w` tangent to it (`w^T = −w^χ`), itself included, and `∂_χ + ∂_T`
in the same way on `ℐ⁻` (`w^T = w^χ`). Printed: 1963, p. 67; 1965, p. 186. The clauses
hold at every point `y`, since only the constant components `g_χχ = −1` and `g_TT = 1` enter. The tangent directions are
not written out in the print. The chart is regular where `sin χ sin θ ≠ 0`. -/
def EqPenroseScriNull : Prop :=
  (∀ y w : Point 4, w 3 = -w 0 →
    ∑ a, ∑ b, (![1, 0, 0, -1] : Point 4) a * gEinsteinCylinder y a b * w b = 0) ∧
  (∀ y w : Point 4, w 3 = w 0 →
    ∑ a, ∑ b, (![1, 0, 0, 1] : Point 4) a * gEinsteinCylinder y a b * w b = 0)

/-- The end point `(T, χ) = (π/2 + arctan u, π/2 − arctan u)` that leg 78 gives for the outgoing radial ray `t − r = u` lies on
`ℐ⁺`, and each `χ` in `(0, π)` belongs to exactly one `u`. The incoming radial ray `t + r = v` begins, as `r → ∞`, at
`(arctan v − π/2, arctan v + π/2)`, which lies on `ℐ⁻`, and each `χ` in `(0, π)` belongs to exactly one `v`.
The print says of all null geodesics that they originate on `ℐ⁻` and terminate on `ℐ⁺` (1963, p. 67), and that a null
straight line meets the boundary in one point of each (1965, p. 181); the formulas and the one-to-one correspondence of the
radial rays are not printed. -/
def EqPenroseRays : Prop :=
  (∀ u : ℝ, π / 2 + arctan u = π - (π / 2 - arctan u) ∧ 0 < π / 2 - arctan u ∧ π / 2 - arctan u < π) ∧
  (∀ χ : ℝ, 0 < χ → χ < π → ∃! u : ℝ, π / 2 - arctan u = χ) ∧
  (∀ v : ℝ, Tendsto (fun r => minkToPenroseT r (v - r)) atTop (𝓝 (arctan v - π / 2)) ∧
    Tendsto (fun r => minkToPenroseChi r (v - r)) atTop (𝓝 (arctan v + π / 2)) ∧
    arctan v - π / 2 = (arctan v + π / 2) - π ∧ 0 < arctan v + π / 2 ∧ arctan v + π / 2 < π) ∧
  (∀ χ : ℝ, 0 < χ → χ < π → ∃! v : ℝ, arctan v + π / 2 = χ)

/-- On `ℐ⁻`, `T = χ − π` with `0 < χ < π`: `Ω = 0` and `∂_T Ω = sin χ ≠ 0`. Printed, as for `ℐ⁺` in
leg 78: `Ω = 0` (1965, p. 180) and `∇_μ Ω ≠ 0` on `ℐ` (1963, p. 66; 1965, condition 3, p. 182); that it is the `T`
component and its value are added here. -/
def EqPenroseScriMinus : Prop :=
  ∀ χ : ℝ, 0 < χ → χ < π → penroseOmega (χ - π) χ = 0 ∧
    deriv (fun s => penroseOmega s χ) (χ - π) = sin χ ∧ sin χ ≠ 0

/-- On the closed diamond `χ ≥ 0`, `|T| + χ ≤ π`, `Ω = 0` exactly where `|T| + χ = π`. At `I⁺`, `I⁻` and `I⁰`,
`(T, χ) = (π, 0)`, `(−π, 0)` and `(0, π)`, `Ω` and its derivatives in `T` and in `χ` vanish. Printed: the boundary is `Ω = 0`
(1965, p. 180), and the gradient of `Ω` is zero at the three points (p. 183). -/
def EqPenroseEdge : Prop :=
  (∀ T χ : ℝ, 0 ≤ χ → |T| + χ ≤ π → (penroseOmega T χ = 0 ↔ |T| + χ = π)) ∧
  (∀ q ∈ ({(π, 0), (-π, 0), (0, π)} : Set (ℝ × ℝ)),
    penroseOmega q.1 q.2 = 0 ∧ deriv (fun s => penroseOmega s q.2) q.1 = 0 ∧
    deriv (fun s => penroseOmega q.1 s) q.2 = 0)

end Einstein1963.WeylPenrose
