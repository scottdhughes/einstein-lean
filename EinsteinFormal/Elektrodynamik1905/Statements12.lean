import EinsteinFormal.Elektrodynamik1905.Defs12

/-!
# Statements: § 3 of *Zur Elektrodynamik bewegter Körper* (1905), pp. 897–902

Same layout as the 1915 legs (`EinsteinFormal.Nov1915.Statements11`): each statement is a `Prop`, proved in
`EinsteinFormal.Elektrodynamik1905.Proofs12`. Pages: pp. 898–902, every display of § 3. This leg is § 3 alone; §§ 4–5
are the next leg.

**The light-signal conditions.** A ray leaves a point at rest in k at the time τ₀, is reflected at the point x′
further along the X axis at τ₁ and returns at τ₂; the clocks of k are synchronous (§ 1) when ½(τ₀ + τ₂) = τ₁ (p. 898,
first display). With the light times of K, x′/(V − v) out and x′/(V + v) back, this is the second display. "Hieraus
folgt, wenn man x′ unendlich klein wählt" is read as: the derivative with respect to x′ at x′ = 0 of both sides.
The ray is sent toward +x, so the condition is taken for x′ > 0 only and the derivative at 0 is the one-sided one; τ
is assumed differentiable at the emitter (`Eq898`, `Eq899YZ`). The emitter is any point at rest in k, as the print
remarks after the display.

**Linearity.** "die Gleichungen linear sein müssen wegen der Homogenitätseigenschaften" is a premise: `IsLinearFn`,
an affine function of the four coordinates. With τ = 0 at the origin of k for t = 0 (p. 899) the constant is 0
(`Eq899Tau`).

**The rays of pp. 899–900.** The print finds ξ, η, ζ from one light ray each: ξ = Vτ along the ray x = Vt, and
η = Vτ along the ray that stays on the H axis of k, with x′ = 0 and the transverse speed √(V² − v²). Formalized are
the printed substitutions on those rays (`Eq900Xi`, `Eq900EtaZeta`). That ξ depends on x′ alone, η on y alone and ζ on
z alone, which the print uses to pass from the ray to the general formula, is not stated in the print and not
formalized.

**a and φ(v).** p. 899 calls a "eine vorläufig unbekannte Funktion φ(v)"; p. 900 writes τ = φ(v)β(t − vx/V²). With a =
φ(v) literally, substituting x′ = x − vt gives τ = φβ²(t − vx/V²), not the display. The relation that gives p. 900 is a
= φ(v)√(1 − (v/V)²) = φ(v)/β, which `Eq900Lorentz` takes as a hypothesis: the φ of p. 899 and the φ of p. 900 are two
different unknown functions of v.

**φ(v) = 1.** p. 902 concludes "daß φ(v) = 1 sein muß" from φ(v)φ(−v) = 1 and φ(v) = φ(−v). These give φ(v)² = 1.
`Eq902One` adds the premise 0 < φ(v): l/φ(v) is the length in K of a rod of rest length l > 0 (p. 902). Without it φ(v)
= −1 satisfies both relations (`phi_neg_one` of `Proofs12.lean`).

**Index 0.** In `Eq898`, `Eq899PDE`, `Eq899YZ`, `Eq899Tau`, `Eq900Xi` and `Eq900EtaZeta` index 0 of `Pt` is x′ (p. 898:
τ as a function of x′, y, z, t); from `Eq900Lorentz` on it is x, as the print changes at "Setzen wir für x′ seinen
Wert ein".

Not formalized: the homogeneity argument for linearity (a premise); the synchronization rule of § 1 as a definition
(here the hypothesis of `Eq898`); the step from the rays to the general formulas for ξ, η, ζ (above); the additive
constants remark (p. 900); that K and K′ rest relative to each other makes the transformation K → K′ the identity
(p. 902, a premise of `Eq902Identity`); the symmetry argument for the equal lengths (a premise of `Eq902Even`); the
sign of φ(v) (above); the sentence of p. 901, "Hiermit ist gezeigt, daß unsere beiden Grundprinzipien miteinander vereinbar
sind" (`Eq901Sphere` has the computation before it, not a statement about the two principles); §§ 1–2 and §§ 4–5.
-/

namespace Einstein1905.Elektrodynamik

open Einstein1915.Nov4 (Pt pd)

/-- p. 898, "½(τ₀ + τ₂) = τ₁" with the arguments of the second display, and p. 899, first display: for |v| < V and
τ differentiable at the emitter p₀ = (x₀′, y₀, z₀, t), if ½[τ(x₀′, y₀, z₀, t) + τ(x₀′, y₀, z₀, t + x′/(V − v) +
x′/(V + v))] = τ(x₀′ + x′, y₀, z₀, t + x′/(V − v)) for every x′ > 0, then, "wenn man x′ unendlich klein wählt",
½(1/(V − v) + 1/(V + v)) ∂τ/∂t = ∂τ/∂x′ + (1/(V − v)) ∂τ/∂t at p₀. -/
def Eq898 : Prop :=
  ∀ (V v : ℝ) (τ : Pt → ℝ) (x₀ y₀ z₀ t : ℝ), |v| < V →
    DifferentiableAt ℝ τ (ev x₀ y₀ z₀ t) →
    (∀ x' : ℝ, 0 < x' → 1 / 2 * (tau0 τ x₀ y₀ z₀ t + tau2 τ V v x₀ y₀ z₀ t x') = tau1 τ V v x₀ y₀ z₀ t x') →
    1 / 2 * (1 / (V - v) + 1 / (V + v)) * pd τ 3 (ev x₀ y₀ z₀ t)
      = pd τ 0 (ev x₀ y₀ z₀ t) + 1 / (V - v) * pd τ 3 (ev x₀ y₀ z₀ t)

/-- p. 899, second display, "oder": for |v| < V and any values T, X of ∂τ/∂t, ∂τ/∂x′, the first display holds exactly
when ∂τ/∂x′ + v/(V² − v²) ∂τ/∂t = 0. -/
def Eq899PDE : Prop :=
  ∀ V v T X : ℝ, |v| < V →
    (1 / 2 * (1 / (V - v) + 1 / (V + v)) * T = X + 1 / (V - v) * T ↔ X + v / (V ^ 2 - v ^ 2) * T = 0)

/-- p. 899, third and fourth displays, ∂τ/∂y = 0 and ∂τ/∂z = 0, "wenn man beachtet, daß sich das Licht längs dieser
Achsen vom ruhenden System aus betrachtet stets mit der Geschwindigkeit √(V² − v²) fortpflanzt": for |v| < V,
(a) a ray that keeps to the H axis of k has in K the velocity (v, w, 0), and its speed is V with w ≥ 0 exactly when
w = √(V² − v²); (b) if τ is differentiable at p₀ = (x₀′, y₀, z₀, t) and the synchronization condition along the H
axis, ½[τ(x₀′, y₀, z₀, t) + τ(x₀′, y₀, z₀, t + 2y/√(V² − v²))] = τ(x₀′, y₀ + y, z₀, t + y/√(V² − v²)), holds for every
y > 0, then ∂τ/∂y = 0 at p₀; (c) the same along the Z axis gives ∂τ/∂z = 0. -/
def Eq899YZ : Prop :=
  ∀ V v : ℝ, |v| < V →
    (∀ w : ℝ, 0 ≤ w → (v ^ 2 + w ^ 2 = V ^ 2 ↔ w = Real.sqrt (V ^ 2 - v ^ 2)))
    ∧ (∀ (τ : Pt → ℝ) (x₀ y₀ z₀ t : ℝ), DifferentiableAt ℝ τ (ev x₀ y₀ z₀ t) →
        (∀ y : ℝ, 0 < y →
          1 / 2 * (τ (ev x₀ y₀ z₀ t) + τ (ev x₀ y₀ z₀ (t + 2 * y / Real.sqrt (V ^ 2 - v ^ 2))))
            = τ (ev x₀ (y₀ + y) z₀ (t + y / Real.sqrt (V ^ 2 - v ^ 2)))) →
        pd τ 1 (ev x₀ y₀ z₀ t) = 0)
    ∧ (∀ (τ : Pt → ℝ) (x₀ y₀ z₀ t : ℝ), DifferentiableAt ℝ τ (ev x₀ y₀ z₀ t) →
        (∀ z : ℝ, 0 < z →
          1 / 2 * (τ (ev x₀ y₀ z₀ t) + τ (ev x₀ y₀ z₀ (t + 2 * z / Real.sqrt (V ^ 2 - v ^ 2))))
            = τ (ev x₀ y₀ (z₀ + z) (t + z / Real.sqrt (V ^ 2 - v ^ 2)))) →
        pd τ 2 (ev x₀ y₀ z₀ t) = 0)

/-- p. 899, fifth display, "Aus diesen Gleichungen folgt, da τ eine lineare Funktion ist: τ = a(t − v x′/(V² − v²))",
with "im Anfangspunkte von k für τ = 0 t = 0": for |v| < V, a linear τ with τ(0, 0, 0, 0) = 0 that satisfies
∂τ/∂x′ + v/(V² − v²) ∂τ/∂t = 0, ∂τ/∂y = 0 and ∂τ/∂z = 0 at every point is `tauA a V v` for some a. -/
def Eq899Tau : Prop :=
  ∀ (V v : ℝ) (τ : Pt → ℝ), |v| < V → IsLinearFn τ → τ (ev 0 0 0 0) = 0 →
    (∀ p : Pt, pd τ 0 p + v / (V ^ 2 - v ^ 2) * pd τ 3 p = 0 ∧ pd τ 1 p = 0 ∧ pd τ 2 p = 0) →
    ∃ a : ℝ, ∀ p : Pt, τ p = tauA a V v p

/-- p. 899, sixth and seventh displays, and p. 900, first and second: "Für einen zur Zeit τ = 0 in Richtung der
wachsenden ξ ausgesandten Lichtstrahl gilt ξ = Vτ", the ray moves relative to the origin of k "mit der
Geschwindigkeit V − v, so daß gilt x′/(V − v) = t", and substituting into ξ = aV(t − v x′/(V² − v²)) gives
ξ = aV²/(V² − v²) x′. For |v| < V, on the ray x = Vt from the common origin, with x′ = x − vt: x′/(V − v) = t, and
V · τ at (x′, 0, 0, t), with τ = `tauA a V v`, is aV²/(V² − v²) x′. -/
def Eq900Xi : Prop :=
  ∀ V v a t x x' : ℝ, |v| < V → x = V * t → x' = x - v * t →
    x' / (V - v) = t ∧ V * tauA a V v (ev x' 0 0 t) = a * V ^ 2 / (V ^ 2 - v ^ 2) * x'

/-- p. 900, third to sixth displays: along the H axis of k, η = Vτ = aV(t − v x′/(V² − v²)) with y/√(V² − v²) = t
and x′ = 0, so η = aV/√(V² − v²) y; and ζ = aV/√(V² − v²) z in the same way. For |v| < V: on the ray x′ = 0,
y = √(V² − v²) t, V · τ at (0, y, 0, t) is aV/√(V² − v²) y; on the ray x′ = 0, z = √(V² − v²) t, V · τ at (0, 0, z, t)
is aV/√(V² − v²) z. -/
def Eq900EtaZeta : Prop :=
  ∀ V v a t y z : ℝ, |v| < V →
    (y = Real.sqrt (V ^ 2 - v ^ 2) * t →
      V * tauA a V v (ev 0 y 0 t) = a * V / Real.sqrt (V ^ 2 - v ^ 2) * y)
    ∧ (z = Real.sqrt (V ^ 2 - v ^ 2) * t →
      V * tauA a V v (ev 0 0 z t) = a * V / Real.sqrt (V ^ 2 - v ^ 2) * z)

/-- p. 900, seventh and eighth displays, "Setzen wir für x′ seinen Wert ein": τ = φ(v)β(t − vx/V²), ξ = φ(v)β(x − vt),
η = φ(v)y, ζ = φ(v)z, with β = 1/√(1 − (v/V)²). For |v| < V and a = φ√(1 − (v/V)²) (the relation between p. 899's a
and p. 900's φ that gives the display; with a = φ it does not, see the header): at x′ = x − vt the four expressions
of pp. 899–900, a(t − v x′/(V² − v²)), aV²/(V² − v²) x′, aV/√(V² − v²) y and aV/√(V² − v²) z, are the components τ, ξ,
η, ζ of `lorPhi φ V v (x, y, z, t)`, and those components are the printed four lines. -/
def Eq900Lorentz : Prop :=
  ∀ V v a φ x y z t : ℝ, |v| < V → a = φ * Real.sqrt (1 - (v / V) ^ 2) →
    tauA a V v (ev (x - v * t) y z t) = lorPhi φ V v (ev x y z t) 3
    ∧ a * V ^ 2 / (V ^ 2 - v ^ 2) * (x - v * t) = lorPhi φ V v (ev x y z t) 0
    ∧ a * V / Real.sqrt (V ^ 2 - v ^ 2) * y = lorPhi φ V v (ev x y z t) 1
    ∧ a * V / Real.sqrt (V ^ 2 - v ^ 2) * z = lorPhi φ V v (ev x y z t) 2
    ∧ lorPhi φ V v (ev x y z t) 3 = φ * beta V v * (t - v / V ^ 2 * x)
    ∧ lorPhi φ V v (ev x y z t) 0 = φ * beta V v * (x - v * t)
    ∧ lorPhi φ V v (ev x y z t) 1 = φ * y
    ∧ lorPhi φ V v (ev x y z t) 2 = φ * z
    ∧ beta V v = 1 / Real.sqrt (1 - (v / V) ^ 2)

/-- p. 901, first and second displays: a spherical wave x² + y² + z² = V²t² sent from the common origin at
t = τ = 0 is, "nach einfacher Rechnung", ξ² + η² + ζ² = V²τ² in k: for |v| < V and every φ, `lorPhi φ V v` carries
the first equation into the second. -/
def Eq901Sphere : Prop :=
  ∀ V v φ x y z t : ℝ, |v| < V → x ^ 2 + y ^ 2 + z ^ 2 = V ^ 2 * t ^ 2 →
    lorPhi φ V v (ev x y z t) 0 ^ 2 + lorPhi φ V v (ev x y z t) 1 ^ 2 + lorPhi φ V v (ev x y z t) 2 ^ 2
      = V ^ 2 * lorPhi φ V v (ev x y z t) 3 ^ 2

/-- p. 901, third display: the system K′ moving with −v relative to k, "durch zweimalige Anwendung unserer
Transformationsgleichungen", with φp = φ(v) and φm = φ(−v). Writing (ξ, η, ζ, τ) = `lorPhi φp V v (x, y, z, t)`, the
four printed lines, each with both of its equalities: t′ = φ(−v)β(−v){τ + vξ/V²} = φ(v)φ(−v)t,
x′ = φ(−v)β(−v){ξ + vτ} = φ(v)φ(−v)x, y′ = φ(−v)η = φ(v)φ(−v)y, z′ = φ(−v)ζ = φ(v)φ(−v)z, where t′, x′, y′, z′ are the
components of `lorPhi φm V (−v) (ξ, η, ζ, τ)`. -/
def Eq901Double : Prop :=
  ∀ V v φp φm x y z t : ℝ, |v| < V →
    let q := lorPhi φp V v (ev x y z t)
    (lorPhi φm V (-v) q 3 = φm * beta V (-v) * (q 3 + v / V ^ 2 * q 0)
      ∧ φm * beta V (-v) * (q 3 + v / V ^ 2 * q 0) = φp * φm * t)
    ∧ (lorPhi φm V (-v) q 0 = φm * beta V (-v) * (q 0 + v * q 3)
      ∧ φm * beta V (-v) * (q 0 + v * q 3) = φp * φm * x)
    ∧ (lorPhi φm V (-v) q 1 = φm * q 1 ∧ φm * q 1 = φp * φm * y)
    ∧ (lorPhi φm V (-v) q 2 = φm * q 2 ∧ φm * q 2 = φp * φm * z)

/-- p. 902, first display, φ(v)φ(−v) = 1: "es ist klar, daß die Transformation von K auf K′ die identische
Transformation sein muß" (a premise here): for |v| < V, if `lorPhi φm V (−v)` after `lorPhi φp V v` is the identity,
then φp·φm = 1. -/
def Eq902Identity : Prop :=
  ∀ V v φp φm : ℝ, |v| < V → (∀ p : Pt, lorPhi φm V (-v) (lorPhi φp V v p) = p) → φp * φm = 1

/-- p. 902, second and third displays: the piece of the H axis of k between (ξ, η, ζ) = (0, 0, 0) and (0, l, 0) has
in K the ends x₁ = vt, y₁ = l/φ(v), z₁ = 0 and x₂ = vt, y₂ = 0, z₂ = 0. For |v| < V and φ ≠ 0, the point (x, y, z, t)
has ξ = 0, η = l, ζ = 0 under `lorPhi φ V v` exactly when x = vt, y = l/φ, z = 0 (the end l = 0: x = vt, y = 0, z = 0). -/
def Eq902Rod : Prop :=
  ∀ V v φ l x y z t : ℝ, |v| < V → φ ≠ 0 →
    (lorPhi φ V v (ev x y z t) 0 = 0 ∧ lorPhi φ V v (ev x y z t) 1 = l ∧ lorPhi φ V v (ev x y z t) 2 = 0
      ↔ x = v * t ∧ y = l / φ ∧ z = 0)

/-- p. 902, fourth and fifth displays: the length l/φ(v) of the rod in K "ändert sich ... nicht, wenn v mit −v
vertauscht wird" (a symmetry premise), l/φ(v) = l/φ(−v), "oder" φ(v) = φ(−v): for l ≠ 0 and φ(v), φ(−v) ≠ 0. -/
def Eq902Even : Prop :=
  ∀ (φ : ℝ → ℝ) (v l : ℝ), l ≠ 0 → φ v ≠ 0 → φ (-v) ≠ 0 → l / φ v = l / φ (-v) → φ v = φ (-v)

/-- p. 902, "Aus dieser und der vorhin gefundenen Relation folgt, daß φ(v) = 1 sein muß": from φ(v)φ(−v) = 1 and
φ(v) = φ(−v), with the added premise 0 < φ(v) (l/φ(v) is the length in K of a rod of rest length l > 0); without it
φ(v) = −1 also satisfies both relations (`phi_neg_one`). -/
def Eq902One : Prop :=
  ∀ (φ : ℝ → ℝ) (v : ℝ), φ v * φ (-v) = 1 → φ v = φ (-v) → 0 < φ v → φ v = 1

/-- p. 902, sixth and seventh displays, the transformation with φ(v) = 1: τ = β(t − vx/V²), ξ = β(x − vt), η = y,
ζ = z, β = 1/√(1 − (v/V)²); and, from the two displays of p. 901 at φ = 1 (not printed again): it carries
x² + y² + z² = V²t² into ξ² + η² + ζ² = V²τ², and `lorentz V (−v)` undoes it. -/
def Eq902Final : Prop :=
  ∀ V v x y z t : ℝ, |v| < V →
    lorentz V v (ev x y z t) 3 = beta V v * (t - v / V ^ 2 * x)
    ∧ lorentz V v (ev x y z t) 0 = beta V v * (x - v * t)
    ∧ lorentz V v (ev x y z t) 1 = y
    ∧ lorentz V v (ev x y z t) 2 = z
    ∧ beta V v = 1 / Real.sqrt (1 - (v / V) ^ 2)
    ∧ (x ^ 2 + y ^ 2 + z ^ 2 = V ^ 2 * t ^ 2 →
        lorentz V v (ev x y z t) 0 ^ 2 + lorentz V v (ev x y z t) 1 ^ 2 + lorentz V v (ev x y z t) 2 ^ 2
          = V ^ 2 * lorentz V v (ev x y z t) 3 ^ 2)
    ∧ lorentz V (-v) (lorentz V v (ev x y z t)) = ev x y z t

end Einstein1905.Elektrodynamik
