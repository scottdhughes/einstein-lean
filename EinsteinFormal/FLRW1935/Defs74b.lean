import EinsteinFormal.FLRW1935.Defs74

/-!
# Definitions for FLRW (1935–1937) Physical Lorentzian Domain, leg 74b

Complements leg 74 by separating the radial/angular chart domain `rwChart` (`1 − k r² ≠ 0`) from the physical
Lorentzian domain `rwLorentzianChart` (`a(t) ≠ 0 ∧ r ≠ 0 ∧ 0 < 1 − k r² ∧ sin θ ≠ 0`):

* `rwLorentzianChart k a x`: physical Lorentzian chart domain `a(t) ≠ 0 ∧ r ≠ 0 ∧ 0 < 1 − k r² ∧ sin θ ≠ 0`.
* `isLorentzianDiag M`: mostly-minus Lorentzian diagonal signature predicate `M 0 0 < 0 ∧ M 1 1 < 0 ∧ M 2 2 < 0 ∧ 0 < M 3 3`.
-/

namespace Einstein1935.FLRW

open Matrix
open EinsteinFormal.Core

/-- Physical Lorentzian chart domain for `gRW k a`: non-vanishing scale factor `a(t) ≠ 0`, `r ≠ 0`,
algebraic chart bound `0 < 1 − k r²`, and non-polar `sin θ ≠ 0`. -/
def rwLorentzianChart (k : ℝ) (a : ℝ → ℝ) (x : Point 4) : Prop :=
  a (x 3) ≠ 0 ∧ x 0 ≠ 0 ∧ 0 < 1 - k * x 0 ^ 2 ∧ Real.sin (x 1) ≠ 0

/-- Mostly-minus `(−, −, −, +)` signature predicate for a diagonal `4 × 4` metric matrix. -/
def isLorentzianDiag (M : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  M 0 0 < 0 ∧ M 1 1 < 0 ∧ M 2 2 < 0 ∧ 0 < M 3 3

end Einstein1935.FLRW
