import EinsteinFormal.Nov1915.Defs9

/-!
# Definitions for the perihelion integral of *Erklärung der Perihelbewegung des Merkur* (18 November 1915),
pp. 838–839

Same layer as `Defs9.lean`. One definition: the cubic of the orbit equation (11), the right side of `Eq11` in
`Statements8.lean` written as a function of x = 1/r.
-/

namespace Einstein1915.Nov18

/-- The right side of (11) and the radicand of the first display of p. 838, 2A/B² + (α/B²)x − x² + αx³, in the term
order of `Eq11`; its zeros are the roots of the second display of p. 838. -/
noncomputable def P11 (A B α x : ℝ) : ℝ := 2 * A / B ^ 2 + α / B ^ 2 * x - x ^ 2 + α * x ^ 3

end Einstein1915.Nov18
