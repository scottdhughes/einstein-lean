import EinsteinFormal.Hawking1974.Defs71

/-!
# Definitions for Kerr–Newman spin-charge area bound and Penrose functional monotonicity, leg 71b

Extends `Einstein1974.Hawking` (`Defs71`) with the lower-branch horizon area threshold and the expanded squared
Christodoulou–Ruffini mass functional `A / (16 π) + Q² / 2 + π (Q⁴ + 4 J²) / A` together with its minimum
over `A > 0`:

* `knExtremalArea J Q`: lower-branch / extremal Kerr–Newman horizon area threshold `4 π √(Q⁴ + 4 J²)`.
* `knPenroseRHS A J Q`: expanded squared Christodoulou–Ruffini / Kerr–Newman Penrose right-hand side
  `A / (16 π) + Q² / 2 + π (Q⁴ + 4 J²) / A`.
* `knPenroseMinMassSq J Q`: global minimum value `(Q² + √(Q⁴ + 4 J²)) / 2` of `knPenroseRHS A J Q` over `A > 0`.
-/

namespace Einstein1974.Hawking

/-- Lower-branch (extremal) Kerr–Newman horizon area threshold `A_*(J, Q) = 4 π √(Q⁴ + 4 J²)`. -/
noncomputable def knExtremalArea (J Q : ℝ) : ℝ :=
  4 * Real.pi * Real.sqrt (Q ^ 4 + 4 * J ^ 2)

/-- Expanded squared Kerr–Newman Penrose right-hand side `A / (16 π) + Q² / 2 + π (Q⁴ + 4 J²) / A`. -/
noncomputable def knPenroseRHS (A J Q : ℝ) : ℝ :=
  A / (16 * Real.pi) + Q ^ 2 / 2 + Real.pi * (Q ^ 4 + 4 * J ^ 2) / A

/-- Global minimum `(Q² + √(Q⁴ + 4 J²)) / 2` of `knPenroseRHS A J Q` over `A > 0`, attained at `A = knExtremalArea J Q`. -/
noncomputable def knPenroseMinMassSq (J Q : ℝ) : ℝ :=
  (Q ^ 2 + Real.sqrt (Q ^ 4 + 4 * J ^ 2)) / 2

end Einstein1974.Hawking
