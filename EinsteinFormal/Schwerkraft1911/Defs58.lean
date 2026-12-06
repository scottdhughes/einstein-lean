import EinsteinFormal.Nov1915.Defs11
import EinsteinFormal.Elektrodynamik1905.Defs17

/-!
# Definitions: *Über den Einfluß der Schwerkraft auf die Ausbreitung des Lichtes* (1911), leg 58

A. Einstein, Annalen der Physik, 4. Folge, 35 (1911), 898–908 ('Prag, Juni 1911', 'Eingegangen 21. Juni 1911'), every
display, as printed.

The layer is that of leg 11 (18 November 1915, p. 834) for the ray and of legs 16–17 (1905, pp. 911–914) for the
Doppler principle and the energy of a light complex: a point is `Pt` (Lean's index 0, 1, 2 for the space coordinates
x₁, x₂, x₃; index 3 is not used here), ∂/∂x_c is `pd`, r is `rr`, and `pl Δ y` is the point (Δ, y, 0) of the
undeflected ray that passes the origin at the distance Δ along the direction of x₂.

* `entgegen c v` is the factor by which the energy and the frequency of light grow for an observer who moves with the
  velocity v against its direction of propagation, (1 + v/c)/√(1 − (v/c)²) (legs 16–17 with cos φ = −1);
  `entgegenFirst c v` is 1 + v/c.
* `ankunft c γ h` is, for c, h, γ > 0, the time at which the light from S₂ reaches S₁ (p. 901), (√(c² + 2γh) − c)/γ.
* `c3 c₀ w Φ` is the right side of (3), c₀(1 + Φ/w²), with the velocity inside the bracket as its own argument w.
  The print has c there, the same letter as the left side.
* `cFeld c₀ Φ` is the field of velocities c₀(1 + Φ(x)/c₀²): (3) with c₀ inside the bracket.
* `dn f n x` is the derivative of f at x along the vector n (∂f/∂n′ for n′ = n); `e1` is the unit vector of x₁.
* `kruemm c n x` is −(1/c)∂c/∂n′ at x; `alpha4 Φ w n Δ` is (4) along the undeflected ray, with the constant w for the
  c of its factor 1/c².
* `phiN kM x` is the potential −kM/r of a body of mass M at the origin.
-/

namespace Einstein1911.Schwerkraft

open Einstein1915.Nov4 (Pt pd)
open Einstein1915.Nov18 (rr pl)

/-- pp. 901 and 904, "nach der gewöhnlichen Relativitätstheorie" and "vermöge des Dopplerschen Prinzipes": the ratio
E′/E = ν′/ν of 1905 (pp. 911, 913: (1 − (v/V) cos φ)/√(1 − (v/V)²)) for cos φ = −1, an observer moving with the
velocity v against the direction in which the light travels, with c for V. -/
noncomputable def entgegen (c v : ℝ) : ℝ := (1 + v / c) / Real.sqrt (1 - (v / c) ^ 2)

/-- p. 901, "Die Strahlung wird in S₁ ankommen, wenn die Zeit h/c verstrichen ist (in erster Annäherung)": the time,
in the unaccelerated system K₀, at which light sent at the time 0 from S₂ (at the height h, moving toward decreasing z
with the velocity c) meets S₁, which starts from rest at the height 0 with the acceleration γ:
h − cT = γT²/2, T = (√(c² + 2γh) − c)/γ, in the kinematics of § 1 ("nach der gewohnten Kinematik"). The velocity of S₁
at that time is γT = √(c² + 2γh) − c. -/
noncomputable def ankunft (c γ h : ℝ) : ℝ := (Real.sqrt (c ^ 2 + 2 * γ * h) - c) / γ

/-- The first-order form of `entgegen` in v: its value 1 at v = 0 plus v times its derivative 1/c there
(`Eq902First`); the bracket 1 + v/c of (1). -/
noncomputable def entgegenFirst (c v : ℝ) : ℝ := 1 + v / c

/-- p. 906, the right side of (3), c₀(1 + Φ/c²), with the velocity inside the bracket as the argument w. -/
noncomputable def c3 (c₀ w Φ : ℝ) : ℝ := c₀ * (1 + Φ / w ^ 2)

/-- The velocity of light as a function of the place by (3), read with c₀ inside the bracket:
c(x) = c₀(1 + Φ(x)/c₀²). -/
noncomputable def cFeld (c₀ : ℝ) (Φ : Pt → ℝ) : Pt → ℝ := fun x => c3 c₀ c₀ (Φ x)

/-- ∂f/∂n′ at x for n′ = n: the derivative of f at x along the vector n (Fréchet derivative applied to n; 0 where f
is not differentiable). `pd f c x` is `dn f (Pi.single c 1) x`. -/
noncomputable def dn (f : Pt → ℝ) (n x : Pt) : ℝ := fderiv ℝ f x n

/-- The unit vector of the x₁ axis. -/
def e1 : Pt := ![1, 0, 0, 0]

/-- p. 907, "Der Krümmungswinkel pro Wegeinheit des Lichtstrahles", −(1/c)∂c/∂n′ at x for n′ = n: positive when the
ray is bent toward the side of increasing n′. -/
noncomputable def kruemm (c : Pt → ℝ) (n x : Pt) : ℝ := -(1 / c x) * dn c n x

/-- p. 907, (4), α = −(1/c²)∫ ∂Φ/∂n′ ds, taken along the undeflected ray x₁ = Δ, x₃ = 0 with ds = dx₂ over the whole
line and n′ = n the same vector at every point; w is the c of the factor 1/c², a constant. The integral is Lean's
Bochner integral over ℝ (0 when the integrand is not integrable). The print takes the straight ray without comment
(Fig. 3 draws the ray as a straight line, and the display of p. 908 holds Δ fixed along it); it is the approximation of
leg 11's `huygens` (the 1916 *Grundlage*, § 22). -/
noncomputable def alpha4 (Φ : Pt → ℝ) (w : ℝ) (n : Pt) (Δ : ℝ) : ℝ := -(1 / w ^ 2) * ∫ y, dn Φ n (pl Δ y)

/-- p. 908: the gravitational potential of a body of mass M at the origin, −kM/r, zero at infinity ("k die
Gravitationskonstante, M die Masse des Himmelskörpers"); the product kM is one real number. The print displays only
its derivative, (kM/r²) cos ϑ. -/
noncomputable def phiN (kM : ℝ) (x : Pt) : ℝ := -(kM / rr x)

end Einstein1911.Schwerkraft
