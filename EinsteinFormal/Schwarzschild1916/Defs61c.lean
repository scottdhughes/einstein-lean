import EinsteinFormal.Schwarzschild1916.Defs61b
import EinsteinFormal.Core.Interop

/-!
# Definitions for Schwarzschild Geometric Vacuum Transport, leg 61c

Strictly proof-isolated definition file (imports only `Defs61b` and `Core.Interop`, NEVER `Proofs*` or
`EinsteinRosen1935`). Supplies the exterior Schwarzschild regularity predicate `schwExtDomain α x`:
`0 < α ∧ α < x 0 ∧ Real.sin (x 1) ≠ 0`, on which `efCoordMapExt α` pulls `gEF α` back smoothly to `gSchw α`
and transfers Ricci / Einstein vacuum across coordinate charts and metric-signature conventions (`einsteinToPhysLib`,
`einsteinToMTW`) without re-differentiating `gSchw`.
-/

namespace Einstein1916.Schwarzschild

open EinsteinFormal.Core

/-- Exterior Schwarzschild coordinate chart domain `(r > α > 0, sin θ ≠ 0)` on which `efCoordMapExt α` is a local
`C³` diffeomorphism into the exterior region `(r > α)` of `efChart`. -/
def schwExtDomain (α : ℝ) (x : Point 4) : Prop :=
  0 < α ∧ α < x 0 ∧ Real.sin (x 1) ≠ 0

end Einstein1916.Schwarzschild
