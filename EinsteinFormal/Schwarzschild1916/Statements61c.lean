import EinsteinFormal.Schwarzschild1916.Defs61c

/-!
# Statements for Schwarzschild Geometric Vacuum Transport & Signature Covariance, leg 61c

Strictly proof-isolated statement file (imports only `Defs61c`). Upgrades leg 61 / 61b by deriving vacuum for
Schwarzschild's exterior metric `gSchw α` purely by geometric curvature transport from `gEF α` (via `pullbackMetric_ricci`,
`pullbackMetric_ricciScalar`, `pullbackMetric_einsteinTensor`) without ever importing `Proofs61` or computing
derivatives of `gSchw`, and transporting vacuum to the time-first `(+,-,-,-)` convention and the MTW `(-,+,+,+)`
convention (internal converters; there is no PhysLib dependency):

* `EqGeometricVacuumTransport`:
  (1) Local germ equality `pullbackMetric (efCoordMapExt α) (gEF α) =ᶠ[𝓝 x] gSchw α` on every point `x` in
      `schwExtDomain α x`, together with transported `ricci (gSchw α) x μ ν = 0`, `ricciScalar (gSchw α) x = 0`,
      and `einsteinTensor (gSchw α) x μ ν = 0`.
  (2) Convention interoperability: `einsteinTensor (einsteinToPhysLib (gEF α)) y μ ν = 0` on `efChart` (after
      `timePerm03`), and `einsteinTensor (einsteinToMTW (gSchw α)) y μ ν = 0` on `schwExtDomain` (after `timePerm03`).
-/

namespace Einstein1916.Schwarzschild

open Filter Topology
open EinsteinFormal.Core

/-- Exterior Schwarzschild vacuum derived by geometric curvature pullback transport from `gEF α` (leg 61b) using
`Core.Interop.pullbackMetric_einsteinTensor`, plus transport to the time-first `(+,-,-,-)` and MTW `(-,+,+,+)` sign
conventions. The route is unprinted: Finkelstein (1958), p. 966, carries `R_{μν} = 0` the other way, from the
Schwarzschild form to the extended manifold. The Ricci clause of (1) states, on `0 < α < r`, the result the print
states for (14) (p. 194; see `EqSchwarzschildVacuum`); the germ equality is Finkelstein's (2.3), (2.4), p. 966, for the
time-reversed form; the Einstein-tensor clauses are the same systems of equations as the printed `R_{μν} = 0`, for
`gSchw` in (1) and in the last clause (Kruskal (1960), (1), p. 1743, writes it in that signature with the time first),
and for the time-reversed `gEF` in (2). Unprinted: the scalar clause. -/
def EqGeometricVacuumTransport : Prop :=
  (∀ α : ℝ, ∀ x : Point 4, schwExtDomain α x →
    pullbackMetric (efCoordMapExt α) (gEF α) =ᶠ[𝓝 x] gSchw α ∧
    (∀ μ ν : Fin 4, ricci (gSchw α) x μ ν = 0) ∧
    ricciScalar (gSchw α) x = 0 ∧
    (∀ μ ν : Fin 4, einsteinTensor (gSchw α) x μ ν = 0)) ∧
  (∀ α : ℝ, ∀ y : Point 4, efChart (timePerm03.mulVec y) →
    ∀ μ ν : Fin 4, einsteinTensor (einsteinToPhysLib (gEF α)) y μ ν = 0) ∧
  (∀ α : ℝ, ∀ y : Point 4, schwExtDomain α (timePerm03.mulVec y) →
    ∀ μ ν : Fin 4, einsteinTensor (einsteinToMTW (gSchw α)) y μ ν = 0)

end Einstein1916.Schwarzschild
