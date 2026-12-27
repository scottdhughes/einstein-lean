import EinsteinFormal.Elektrodynamik1905.Defs18

/-!
# Definitions for leg 13b: the dimensions of a moving body of any shape (1905, p. 903)
-/

namespace Einstein1905.Elektrodynamik

/-- The dimension of `S` along the axis `i` (0, 1, 2 for X, Y, Z): the diameter of the projection of `S` to that axis. For an
unbounded `S` Lean's diameter is 0; the statements suppose `S` bounded. -/
noncomputable def extent (i : Fin 3) (S : Set (Fin 3 → ℝ)) : ℝ := Metric.diam ((fun w => w i) '' S)

end Einstein1905.Elektrodynamik
