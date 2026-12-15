import EinsteinFormal.TOV1939.Defs75

/-!
# Definitions for Buchdahl (1959) Quantitative Central-Lapse Margin, leg 75b

Complements leg 75 by exposing the sharp quantitative compactness ceiling `8/9 − (4/9) ζ₀ (1 + ζ₀)` induced by a
central lapse lower bound `ζ(0) ≥ ε > 0`.
-/

namespace Einstein1939.TOV

/-- Compactness ceiling `8/9 − (4/9) ζ₀ (1 + ζ₀)` as a function of the central lapse `ζ₀`: Buchdahl's (1959) (3.8),
p. 1029, solved for `2M/R`, a form he does not display. -/
noncomputable def buchdahlMaxCompactness (ζ₀ : ℝ) : ℝ :=
  8 / 9 - (4 / 9) * ζ₀ * (1 + ζ₀)

end Einstein1939.TOV
