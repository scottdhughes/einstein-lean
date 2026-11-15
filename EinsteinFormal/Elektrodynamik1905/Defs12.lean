import EinsteinFormal.Nov1915.Defs

/-!
# Definitions for § 3 of *Zur Elektrodynamik bewegter Körper* (1905)

A. Einstein, Annalen der Physik 17 (1905), 891–921, § 3 (pp. 897–902): the transformation from the "resting" system K
(x, y, z, t) to the system k (ξ, η, ζ, τ) moving with the velocity v along x. Displays as printed (pp. 898–902).

Coordinates are leg 1's layer (`EinsteinFormal.Nov1915.Defs`): a point is `Pt = Fin 4 → ℝ` and `pd f c p` is
∂f/∂p_c. Here the time is the last coordinate: index 0 is x or x′, 1 is y, 2 is z, 3 is t. Two readings of index 0
occur, as in the print: p. 898 writes τ as a function of x′ = x − vt, y, z, t ("Wir bestimmen zuerst τ als Funktion
von x′, y, z und t"), so in `tau0`, `tau1`, `tau2` and `tauA` index 0 is x′; from p. 900 on the transformation is
written in x, y, z, t ("Setzen wir für x′ seinen Wert ein"), so in `lorPhi` and `lorentz` index 0 is x. `V` is the
speed of light and `v` the velocity of k, with |v| < V wherever a statement needs it.
-/

namespace Einstein1905.Elektrodynamik

open Einstein1915.Nov4 (Pt pd)

/-- The point (x, y, z, t), or (x′, y, z, t): the time last. -/
def ev (x y z t : ℝ) : Pt := ![x, y, z, t]

/-- p. 898, τ₀ of "½(τ₀ + τ₂) = τ₁": the reading τ(x₀′, y₀, z₀, t) of the clock at the emitter when the ray leaves. The
emitter is a point at rest in k, so with fixed x′, y, z; the print takes the origin of k and then remarks that any
other point would do ("jeden anderen Punkt als Ausgangspunkt des Lichtstrahles"). Index 0 is x′. -/
def tau0 (τ : Pt → ℝ) (x₀ y₀ z₀ t : ℝ) : ℝ := τ (ev x₀ y₀ z₀ t)

/-- p. 898, τ₁: the reading τ(x₀′ + x′, y₀, z₀, t + x′/(V − v)) at the point x′ further along the X axis when the ray
arrives there; sent toward +x, the ray takes the time x′/(V − v) of K to reach the point, which recedes at v. -/
noncomputable def tau1 (τ : Pt → ℝ) (V v x₀ y₀ z₀ t x' : ℝ) : ℝ :=
  τ (ev (x₀ + x') y₀ z₀ (t + x' / (V - v)))

/-- p. 898, τ₂: the reading τ(x₀′, y₀, z₀, t + x′/(V − v) + x′/(V + v)) at the emitter when the reflected ray returns,
the way back taking x′/(V + v). -/
noncomputable def tau2 (τ : Pt → ℝ) (V v x₀ y₀ z₀ t x' : ℝ) : ℝ :=
  τ (ev x₀ y₀ z₀ (t + x' / (V - v) + x' / (V + v)))

/-- p. 898, "die Gleichungen linear sein müssen wegen der Homogenitätseigenschaften, welche wir Raum und Zeit
beilegen": f is an affine function of the four coordinates, f p = Σ cᵢ pᵢ + c₀. -/
def IsLinearFn (f : Pt → ℝ) : Prop := ∃ (c : Fin 4 → ℝ) (c₀ : ℝ), ∀ p : Pt, f p = ∑ i, c i * p i + c₀

/-- p. 899, τ = a(t − v x′/(V² − v²)) as a function of (x′, y, z, t): index 0 is x′. -/
noncomputable def tauA (a V v : ℝ) (p : Pt) : ℝ := a * (p 3 - v / (V ^ 2 - v ^ 2) * p 0)

/-- pp. 900 and 902, β = 1/√(1 − (v/V)²). -/
noncomputable def beta (V v : ℝ) : ℝ := 1 / Real.sqrt (1 - (v / V) ^ 2)

/-- p. 900, the transformation with the "vorläufig unbekannte Funktion" φ(v), here the real parameter φ: the point
(x, y, z, t) (index 0 is x) goes to (ξ, η, ζ, τ) = (φβ(x − vt), φy, φz, φβ(t − vx/V²)), the time last. -/
noncomputable def lorPhi (φ V v : ℝ) (p : Pt) : Pt :=
  ![φ * beta V v * (p 0 - v * p 3), φ * p 1, φ * p 2, φ * beta V v * (p 3 - v / V ^ 2 * p 0)]

/-- p. 902, the final transformation, φ(v) = 1: τ = β(t − vx/V²), ξ = β(x − vt), η = y, ζ = z. -/
noncomputable def lorentz (V v : ℝ) (p : Pt) : Pt := lorPhi 1 V v p

end Einstein1905.Elektrodynamik
