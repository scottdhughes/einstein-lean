import EinsteinFormal.Elektrodynamik1905.Defs13
import EinsteinFormal.Elektrodynamik1905.Defs15

/-!
# Definitions for § 10 of *Zur Elektrodynamik bewegter Körper* (1905)

A. Einstein, Annalen der Physik 17 (1905), 891–921, § 10 (pp. 917–921): "Dynamik des (langsam beschleunigten)
Elektrons", the paper's last section. Displays as printed (pp. 917–921, 27 rows).

Coordinates as in legs 12–18: an event of K is `Pt = Fin 4 → ℝ` with index 0 = x, 1 = y, 2 = z, 3 = t, the time last; an
event of k likewise, 0 = ξ, 1 = η, 2 = ζ, 3 = τ; the transformation of § 3 is `lorentz V v` of leg 12 (inverse `lorentz
V (−v)` for |v| < V). The six fields of K are functions `Pt → ℝ`, or one function `Pt → Fin 6 → ℝ` (`vals X Y Z L M N`,
indices 0–5 = X, Y, Z, L, M, N); the fields of k are leg 15's `prime 1 V v X Y Z L M N`, with components X, β(Y −
(v/V)N), β(Z + (v/V)M), L, β(M + (v/V)Z), β(N − (v/V)Y) at the corresponding event of K. New here: the electron, a point
with the charge ε and the mass μ ("die Masse des Elektrons, sofern dasselbe langsam bewegt ist"), whose worldline in K
is given by three coordinate functions x, y, z : ℝ → ℝ of the time t of K; derivatives along it are Mathlib's `deriv`
(x′ = `deriv x`, x″ = `deriv (deriv x)`); the same worldline referred to k is given by functions of the k-time τ. `V` is
the speed of light, `v` the velocity of k, |v| < V wherever a statement needs it.
-/

namespace Einstein1905.Elektrodynamik

open Einstein1915.Nov4 (Pt)

/-- The electron's worldline in K: the event (x(t), y(t), z(t), t) at the time t of K, for the coordinate functions
x, y, z ("x, y, z die Koordinaten des Elektrons"). -/
def worldline (x y z : ℝ → ℝ) (t : ℝ) : Pt := ev (x t) (y t) (z t) t

/-- p. 917, rows 1–3, as a law at the instant t₀ for six fields E given as one function (indices 0, 1, 2 = X, Y, Z):
μ x″(t₀) = ε E(c t₀) 0, μ y″(t₀) = ε E(c t₀) 1, μ z″(t₀) = ε E(c t₀) 2, with c the worldline of x, y, z. With
E = `vals X Y Z L M N` and the coordinates of K it is p. 917 ("Ruht das Elektron in einer bestimmten Epoche, so
erfolgt in dem nächsten Zeitteilchen die Bewegung des Elektrons nach den Gleichungen"); with
E = `prime 1 V v X Y Z L M N` and the coordinate functions of k it is p. 918, rows 1–3. The condition of rest is not
part of the predicate: the statements add it as a hypothesis on the instant. -/
def RestLaw (μ ε : ℝ) (E : Pt → Fin 6 → ℝ) (x y z : ℝ → ℝ) (t₀ : ℝ) : Prop :=
  μ * deriv (deriv x) t₀ = ε * E (worldline x y z t₀) 0
  ∧ μ * deriv (deriv y) t₀ = ε * E (worldline x y z t₀) 1
  ∧ μ * deriv (deriv z) t₀ = ε * E (worldline x y z t₀) 2

/-- The k-time τ of the electron at the K-time t: the time coordinate of its event referred to k
(p. 918: τ = β(t − vx/V²) along the worldline). -/
noncomputable def kTime (V v : ℝ) (x y z : ℝ → ℝ) (t : ℝ) : ℝ := lorentz V v (worldline x y z t) 3

/-- The k-coordinate ξ of the electron at the K-time t (p. 918: ξ = β(x − vt) along the worldline). -/
noncomputable def kXi (V v : ℝ) (x y z : ℝ → ℝ) (t : ℝ) : ℝ := lorentz V v (worldline x y z t) 0

/-- The k-coordinate η of the electron at the K-time t (p. 918: η = y). -/
noncomputable def kEta (V v : ℝ) (x y z : ℝ → ℝ) (t : ℝ) : ℝ := lorentz V v (worldline x y z t) 1

/-- The k-coordinate ζ of the electron at the K-time t (p. 918: ζ = z). -/
noncomputable def kZeta (V v : ℝ) (x y z : ℝ → ℝ) (t : ℝ) : ℝ := lorentz V v (worldline x y z t) 2

/-- Ξ, H, Z′ : ℝ → ℝ describe the electron's worldline in k as functions of the k-time τ: at every K-time t,
Ξ(τ(t)) = ξ(t), H(τ(t)) = η(t), Z′(τ(t)) = ζ(t). The d²ξ/dτ², d²η/dτ², d²ζ/dτ² of p. 918 are then
`deriv (deriv Ξ)`, `deriv (deriv H)`, `deriv (deriv Z')` at τ. -/
def KWorldline (V v : ℝ) (x y z Ξ H Z' : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, Ξ (kTime V v x y z t) = kXi V v x y z t ∧ H (kTime V v x y z t) = kEta V v x y z t
    ∧ Z' (kTime V v x y z t) = kZeta V v x y z t

/-- Twice differentiable on ℝ: f and its derivative are differentiable everywhere. -/
def Twice (f : ℝ → ℝ) : Prop := Differentiable ℝ f ∧ Differentiable ℝ (deriv f)

/-- p. 919, row 5: Longitudinale Masse = μ/(√(1 − (v/V)²))³. -/
noncomputable def longMass (V v μ : ℝ) : ℝ := μ / (Real.sqrt (1 - (v / V) ^ 2)) ^ 3

/-- p. 919, row 6: Transversale Masse = μ/(1 − (v/V)²). -/
noncomputable def transMass (V v μ : ℝ) : ℝ := μ / (1 - (v / V) ^ 2)

/-- p. 920, row 1, the right member: the kinetic energy W = μV²{1/√(1 − (v/V)²) − 1} as a function of the velocity
v attained. -/
noncomputable def kineticEnergy (V v μ : ℝ) : ℝ := μ * V ^ 2 * (1 / Real.sqrt (1 - (v / V) ^ 2) - 1)

/-- p. 920: ∫εX dx along the electron's motion on the X axis, x(t), from the time 0 to the time T: the line integral
∫₀^T ε X(x(t), 0, 0, t) x′(t) dt (Mathlib's interval integral). -/
noncomputable def workX (ε : ℝ) (X : Pt → ℝ) (x : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, ε * X (ev (x t) 0 0 t) * deriv x t

/-- p. 921, row 1: the potential difference P = ∫X dx traversed along the motion on the X axis from 0 to T, the same
line integral without ε. -/
noncomputable def potentialX (X : Pt → ℝ) (x : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, X (ev (x t) 0 0 t) * deriv x t

/-- p. 920, property 1: the electric deflecting power A_e, the acceleration y″ per unit of the electric force Y with
N = 0, read off the second equation of (A): (ε/μ)(1/β). -/
noncomputable def deflectE (V v μ ε : ℝ) : ℝ := ε / μ * (1 / beta V v)

/-- p. 920, property 1: the magnetic deflecting power A_m, the magnitude of the acceleration y″ per unit of the
magnetic force N with Y = 0, read off the second equation of (A): (ε/μ)(1/β)(v/V). -/
noncomputable def deflectM (V v μ ε : ℝ) : ℝ := ε / μ * (1 / beta V v) * (v / V)

/-- p. 921, property 3: the radius of curvature R of the plane path (x(t), y(t)) at the time t,
−(√(x′² + y′²))³/(x′y″ − y′x″), signed: positive where the path bends toward −y for x′ > 0, so that at an instant
with x′ = v > 0 and y′ = 0 it gives v²/R = −y″, the print's "−d²y/dt² = v²/R" (a reading of the sign). -/
noncomputable def curvRadius (x y : ℝ → ℝ) (t : ℝ) : ℝ :=
  -(Real.sqrt (deriv x t ^ 2 + deriv y t ^ 2)) ^ 3
    / (deriv x t * deriv (deriv y) t - deriv y t * deriv (deriv x) t)

end Einstein1905.Elektrodynamik
