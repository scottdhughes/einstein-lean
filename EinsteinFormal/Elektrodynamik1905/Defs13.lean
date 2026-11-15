import EinsteinFormal.Elektrodynamik1905.Defs12

/-!
# Definitions for §§ 4–5 of *Zur Elektrodynamik bewegter Körper* (1905)

A. Einstein, Annalen der Physik 17 (1905), 891–921, § 4 (pp. 903–904, "Physikalische Bedeutung der erhaltenen
Gleichungen, bewegte starre Körper und bewegte Uhren betreffend") and § 5 (pp. 905–907, "Additionstheorem der
Geschwindigkeiten"). Displays as printed (pp. 903–906).

Built on the leg-12 layer (`EinsteinFormal.Elektrodynamik1905.Defs12`): `ev x y z t` is the point (x, y, z, t) of `Pt =
Fin 4 → ℝ` with the time last (index 0 is x, 1 is y, 2 is z, 3 is t), `beta V v = 1/√(1 − (v/V)²)` and `lorentz V v` is
the transformation of p. 902, (x, y, z, t) ↦ (ξ, η, ζ, τ) = (β(x − vt), y, z, β(t − vx/V²)). `V` is the speed of light,
`v` the velocity of k along x, with |v| < V wherever a statement uses the transformation.

§ 5 adds the velocity (w_ξ, w_η, 0) of a point in k, the velocity (dx/dt, dy/dt, 0) of the same point in K, their
magnitudes U and w, the angle α, the printed expression of U and the velocity (v + w)/(1 + vw/V²).
-/

namespace Einstein1905.Elektrodynamik

open Einstein1915.Nov4 (Pt pd)

/-- p. 905, dx/dt of the display "x = (w_ξ + v)/(1 + vw_ξ/V²) t". -/
noncomputable def velX (V v wξ : ℝ) : ℝ := (wξ + v) / (1 + v * wξ / V ^ 2)

/-- p. 905, dy/dt of the display "y = √(1 − (v/V)²)/(1 + vw_ξ/V²) w_η t". -/
noncomputable def velY (V v wξ wη : ℝ) : ℝ := Real.sqrt (1 - (v / V) ^ 2) / (1 + v * wξ / V ^ 2) * wη

/-- p. 905, "U² = (dx/dt)² + (dy/dt)²": U is the nonnegative root, as p. 906 writes U as a square root. -/
noncomputable def U (V v wξ wη : ℝ) : ℝ := Real.sqrt (velX V v wξ ^ 2 + velY V v wξ wη ^ 2)

/-- p. 905, "w² = w_ξ² + w_η²": w is the nonnegative root. -/
noncomputable def wmag (wξ wη : ℝ) : ℝ := Real.sqrt (wξ ^ 2 + wη ^ 2)

/-- p. 905, "α = arctg w_y/w_x" (the print's Latin subscripts), read with the components w_ξ, w_η the page defines:
α = arctan(w_η/w_ξ). -/
noncomputable def alpha (wξ wη : ℝ) : ℝ := Real.arctan (wη / wξ)

/-- p. 906, first display, as printed (cos α in the denominator):
U = √((v² + w² + 2vw cos α) − (vw sin α/V)²) / (1 + vw cos α/V²). -/
noncomputable def Uprint (V v w α : ℝ) : ℝ :=
  Real.sqrt ((v ^ 2 + w ^ 2 + 2 * v * w * Real.cos α) - (v * w * Real.sin α / V) ^ 2)
    / (1 + v * w * Real.cos α / V ^ 2)

/-- p. 906, second display, "U = (v + w)/(1 + vw/V²)", and pp. 906–907, the velocity that takes the place of v in the
transformation from K to k′. -/
noncomputable def addVel (V v w : ℝ) : ℝ := (v + w) / (1 + v * w / V ^ 2)

end Einstein1905.Elektrodynamik
