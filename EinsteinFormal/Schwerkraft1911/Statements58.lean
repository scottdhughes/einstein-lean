import EinsteinFormal.Schwerkraft1911.Defs58

/-!
# Statements: *Über den Einfluß der Schwerkraft auf die Ausbreitung des Lichtes* (1911), leg 58

A. Einstein, Annalen der Physik 35 (1911), 898–908. Each statement is a `Prop`, proved in `Proofs58a.lean`,
`Proofs58b.lean` and `Proofs58c.lean`, which `EinsteinFormal.Schwerkraft1911.Proofs58` imports.

Displays: the equations of motion (p. 899); (1), (1a) (p. 902); M′γh − Mγh, the energy principle, (1b), the spring
balance, (2) (p. 903); (2a), ν = ν₀(1 + Φ/c²) (p. 904); the red shift (p. 905); ν₂(1 + Φ/c²), (3) (p. 906); the three
displays of Huygens' principle and (4) (p. 907); the deflection 2kM/(c²Δ) and "4·10⁻⁶ = 0,83 Bogensekunden" (p. 908).

**First order.** "Die hier abgeleiteten Beziehungen sind … nur in erster Näherung gültig" (p. 898). As in legs 8–11, the
first-order form of a quantity is its value where the field vanishes plus the parameter times its derivative there. The
parameter is linear in the strength of the field in each case: the velocity v = γh/c in (1) and (2), the potential Φ in
(3), and the factor λ of a potential λΦ in the displays of p. 907 and in (4). (1), (1a), (2), (2a) and (4) are exact
identities for these first-order forms; the statements say where the exact expressions differ. The velocity v = γh/c is
itself a first-order form: the time h/c is marked "(in erster Annäherung)" on p. 901, and `Eq901` gives the exact time
and velocity in the kinematics of § 1 and the first order in γ of the velocity.

**(1) and (2) from 1905.** Footnote 1 of p. 902 cites "Ann. d. Phys. 17. p. 913 u. 914. 1905": legs 16–17 have the
ratio E′/E = ν′/ν = (1 − (v/V) cos φ)/√(1 − (v/V)²) for a system k that moves with the velocity v along the x axis of
K, φ the angle of the wave normal with that axis. Here the light travels from S₂ down to S₁, in the direction of the
negative z, and S₁ moves in the direction of the positive z with v = γh/c when it arrives (p. 901): the wave normal is
opposite to the velocity, cos φ = −1, direction cosines (−1, 0, 0) with the z axis for the x of 1905. `Eq902Bridge`
derives the sign of v/c from that; nothing is chosen.

**(3).** The print has c on both sides, c = c₀(1 + Φ/c²). `c3 c₀ w Φ` keeps the velocity in the bracket apart. `Eq3`
gives the reading with c₀ there, the reading with c itself there (an implicit equation, a cubic for c), that the two
agree for Φ = 0 only, and that they have the same first-order form c₀ + Φ/c₀. The clock sentences of p. 906 ("die
1 + Φ/c² mal langsamer läuft") are the reading by which (3) follows from (2a): a clock whose unit is 1 + Φ/c² times as
long counts 1 + Φ/c² times as many periods and as much path per unit; that reading is not a statement here.

**Huygens' principle (p. 907).** P₁ and P₂ "welche den Abstand 1 besitzen": `Eq907` gives, for |(c₁ − c₂)dt| ≤ 1, the
equation for the common tangent of the circles of radii c₁dt, c₂dt about two points at the distance 1 (it has turned
through the angle arcsin((c₁ − c₂)dt), whose first order in dt is (c₁ − c₂)dt) and reads c₁ − c₂, for c differentiable
at P, as the rate −∂c/∂n′ (the derivative of c(P) − c(P + d·n′) in the distance d at d = 0; exact at the distance 1 for
a velocity that is affine along n′, a remark that is not stated). The angle is counted positive toward increasing n′, as
the print says.

**Signs in (4) and on p. 908.** (4) has a minus sign and the display of p. 908 a plus. With Φ = −kM/r and the ray along
x₂ at x₁ = Δ > 0, ∂Φ/∂x₁ = (kM/r²)(Δ/r) = (kM/r²) cos ϑ (Fig. 3: ϑ the angle at M between Δ and r). `Eq4Sun` gives (4)
for n′ = +e₁ (away from the body): −2kM/(c²Δ), a bend toward decreasing n′; and for n′ = −e₁ (toward the body):
+2kM/(c²Δ), the display of p. 908, "nach der dem Himmelskörper zugewandten Seite". The integral of p. 908 has ds for
its measure and ϑ = ∓π/2 for its limits: `Eq4Sun` takes it over the whole line in s, `Eq908Theta` in ϑ with
s = Δ tan ϑ.

**Leg 11.** `Eq908Bridge11` is a cross-check only: in the units of 18 November 1915 (c = 1, α = 2kM) the velocity
field of (3) is leg 11's `cOldFirst`, the first-order speed of leg 11's reconstructed earlier field `gOld`, and (4) is
leg 11's `huygens` for it, α/Δ. That `gOld` is what "die früheren Rechnungen" (1915, p. 834) used is leg 11's
reconstruction, not a result of this leg.

**Numbers.** The inputs of 2·10⁻⁶ and 4·10⁻⁶ (the sun's mass and radius, c, k) and of the ¹/₁₀₀ for Jupiter are not
printed. `Eq908Numbers` has what does not need them: 4·10⁻⁶ in seconds of arc lies between 0,825 and 0,826 (printed
"0,83"); a ray that grazes a body is deflected by twice the −Φ/c² of its surface against infinity, so 4·10⁻⁶ is twice
2·10⁻⁶ (the print's Φ is the difference between the sun's surface and the earth, which this ignores); and the ratio of
two grazing deflections is (M_J/M_S)(R_S/R_J).

Not formalized: the hypothesis of § 1 as such (the equivalence of K and K′) and every step "Nach unserer Annahme" that
carries a relation from K′ to K; that the equations of motion hold in K "aus der Erfahrung"; the definition of time in K
(p. 905) and the clock reading of (3); the numbers 2·10⁻⁶ and ¹/₁₀₀; the apparent increase of the star's distance from
the sun; that an arbitrary gravitational field cannot be replaced by a state of motion (footnote, p. 899) and that the field is
homogeneous only in first approximation (footnote, p. 900); what would follow if the gravitating mass did not grow with the energy
(p. 900); (2a) for fields of another form, which the print assumes (p. 904); that the constancy of the velocity of light does not hold
here in its usual form (p. 906); the same bend taken directly from K′ (p. 907); that the path of (4) may be taken as the undeflected straight line; the deflection beyond first order; the
paper plane of p. 907, "P₁ und P₂ liegen in der Papierebene, die so gewählt ist, daß der in der Richtung ihrer Normale
genommene Differentialquotient von Φ also auch von c verschwindet", in general (`papierebene_phiN` gives it for Φ =
−kM/r, the ray of `Eq4Sun` and the plane x₃ = 0).
-/

namespace Einstein1911.Schwerkraft

open Einstein1915.Nov4 (Pt pd)
open Einstein1915.Nov18 (rr pl cOldFirst huygens)
open Einstein1905.Elektrodynamik (omega' energyE energyE' amp2E Transverse)

/-- p. 899, "d²x_ν/dt² = 0, d²y_ν/dt² = 0, d²z_ν/dt² = −γ", "Dies folgt für das beschleunigte System K′ direkt aus dem"
Galilean principle: let the origin of K′ have the z coordinate u s + γ s²/2 in an unaccelerated system at the time s
(velocity u at s = 0, acceleration γ along the positive z), and let a free point have the coordinate a + b s there
(uniform motion). Then its z coordinate relative to K′, (a + b s) − (u s + γ s²/2), has the second derivative −γ at
every time; a coordinate a + b s that K′ shares with the unaccelerated system (x, y) has the second derivative 0. -/
def Eq899 : Prop :=
  ∀ (a b u γ t : ℝ),
    deriv (deriv (fun s : ℝ => (a + b * s) - (u * s + γ * s ^ 2 / 2))) t = -γ
    ∧ deriv (deriv (fun s : ℝ => a + b * s)) t = 0

/-- p. 901, "Die Strahlung wird in S₁ ankommen, wenn die Zeit h/c verstrichen ist (in erster Annäherung). In diesem
Momente besitzt aber S₁ in bezug auf K₀ die Geschwindigkeit γ.h/c = v": for c > 0 and h > 0, (i) for γ > 0 the time
T = `ankunft c γ h` is positive, the light and S₁ meet then (h − cT = γT²/2), and the velocity of S₁ then is
γT = √(c² + 2γh) − c; (ii) as a function of γ that velocity vanishes at γ = 0 and has the derivative h/c there, so its
first-order form is γh/c; (iii) for γ > 0 it is smaller than γh/c; (iv) the factor `entgegen c` of that velocity has
the γ-derivative h/c² at γ = 0, the γh/c² of (1) and (2). -/
def Eq901 : Prop :=
  ∀ (c h : ℝ), 0 < c → 0 < h →
    (∀ γ : ℝ, 0 < γ →
        0 < ankunft c γ h
        ∧ h - c * ankunft c γ h = γ * ankunft c γ h ^ 2 / 2
        ∧ γ * ankunft c γ h = Real.sqrt (c ^ 2 + 2 * γ * h) - c)
    ∧ Real.sqrt (c ^ 2 + 2 * 0 * h) - c = 0
    ∧ HasDerivAt (fun γ : ℝ => Real.sqrt (c ^ 2 + 2 * γ * h) - c) (h / c) 0
    ∧ (∀ γ : ℝ, 0 < γ → Real.sqrt (c ^ 2 + 2 * γ * h) - c < γ * h / c)
    ∧ HasDerivAt (fun γ : ℝ => entgegen c (Real.sqrt (c ^ 2 + 2 * γ * h) - c)) (h / c ^ 2) 0

/-- pp. 902 and 903, "in erster Annäherung": for c > 0 the factor `entgegen c v` is 1 at v = 0 and has the derivative
1/c there, so its first-order form is `entgegenFirst c v` = 1 + v/c; for v = γh/c (p. 901, "die Geschwindigkeit
γ.h/c = v") that is 1 + γh/c², the bracket of (1) and of (2). Exactly, for |v| < c, the factor is √((1 + v/c)/(1 − v/c))
(p. 912 of 1905 with −v), and for 0 < v < c it is greater than its first-order form. -/
def Eq902First : Prop :=
  ∀ c : ℝ, 0 < c →
    entgegen c 0 = 1
    ∧ HasDerivAt (fun v => entgegen c v) (1 / c) 0
    ∧ (∀ v : ℝ, entgegenFirst c v = entgegen c 0 + v * (1 / c))
    ∧ (∀ γ h : ℝ, entgegenFirst c (γ * h / c) = 1 + γ * h / c ^ 2)
    ∧ (∀ v : ℝ, |v| < c → entgegen c v = Real.sqrt ((1 + v / c) / (1 - v / c)))
    ∧ (∀ v : ℝ, 0 < v → v < c → entgegenFirst c v < entgegen c v)

/-- pp. 901–904, the geometry of (1) and (2) in the formulas of 1905 (legs 16–17): for |v| < V, a wave with the
direction cosines (−1, 0, 0) (it travels along the negative first axis: against the velocity of the observer's system
when v > 0), transverse amplitudes A with A² ≠ 0 and R > 0, the energy ratio E′/E of p. 913 is `entgegen V v`; and the
frequency ν′ = ω′/2π of p. 911 is ν = ω/2π times `entgegen V v` (1905, p. 914: "die Energie und die Frequenz eines
Lichtkomplexes" change by the same law). -/
def Eq902Bridge : Prop :=
  ∀ (V v ω R : ℝ) (A : Fin 6 → ℝ), |v| < V → Transverse A (-1) 0 0 → 0 < R → amp2E A ≠ 0 →
    energyE' V v (-1) 0 0 A R / energyE A R = entgegen V v
    ∧ omega' V v ω (-1) / (2 * Real.pi) = ω / (2 * Real.pi) * entgegen V v

/-- pp. 902–904, the displays (1), (1a), (2), (2a) for c ≠ 0. (1): E₂ times the first-order factor at v = γh/c is E₂(1 +
v/c) = E₂(1 + γh/c²). (1a): with Φ for γh, E₂(1 + Φ/c²) = E₂ + (E₂/c²)Φ, which differs from E₂ by (E₂/c²)Φ, "um die
potentielle Energie der Masse E₂/c² im Schwerefelde". (2), (2a): the same for the frequency, ν₂(1 + γh/c²) and ν₂(1 +
Φ/c²). -/
def Eq1Eq2 : Prop :=
  ∀ (E₂ ν₂ γ h c Φ : ℝ), c ≠ 0 →
    E₂ * entgegenFirst c (γ * h / c) = E₂ * (1 + γ * h / c / c)
    ∧ E₂ * (1 + γ * h / c / c) = E₂ * (1 + γ * h / c ^ 2)
    ∧ (Φ = γ * h → E₂ * (1 + γ * h / c ^ 2) = E₂ + E₂ / c ^ 2 * Φ)
    ∧ (E₂ + E₂ / c ^ 2 * Φ) - E₂ = E₂ / c ^ 2 * Φ
    ∧ ν₂ * entgegenFirst c (γ * h / c) = ν₂ * (1 + γ * h / c ^ 2)
    ∧ (Φ = γ * h → ν₂ * (1 + γ * h / c ^ 2) = ν₂ * (1 + Φ / c ^ 2))

/-- pp. 902–903, the cycle ("Kreisprozess") and (1b), for c ≠ 0. S₁ takes up E(1 + γh/c²) in step 1 and gives E to the
body W in step 3: its gain is E(γh/c²). The work supplied is M′γh (step 4) less Mγh (step 2). "Nach dem Energieprinzip
muß also" E γh/c² = M′γh − Mγh; for γh ≠ 0 that holds exactly when M′ − M = E/c², (1b). For γh = 0 it holds for every
M′, so the cycle gives (1b) only between places of different potential. The spring balance of p. 903: the reading (M₀ +
E/c²)γ differs from M₀γ by (E/c²)γ. -/
def Eq903Cycle : Prop :=
  ∀ (E M M' M₀ γ h c : ℝ), c ≠ 0 →
    E * (1 + γ * h / c ^ 2) - E = E * (γ * h / c ^ 2)
    ∧ M' * γ * h - M * γ * h = (M' - M) * (γ * h)
    ∧ (γ * h ≠ 0 → (E * (γ * h / c ^ 2) = M' * γ * h - M * γ * h ↔ M' - M = E / c ^ 2))
    ∧ (γ * h = 0 → E * (γ * h / c ^ 2) = M' * γ * h - M * γ * h)
    ∧ (M₀ + E / c ^ 2) * γ - M₀ * γ = E / c ^ 2 * γ

/-- pp. 904–905, "Dann ist nach (2a)" ν = ν₀(1 + Φ/c²), and the lines of the sun are shifted "nach dem Rot …, und
zwar um den relativen Betrag" (ν₀ − ν)/ν₀ = −Φ/c²: for ν₀ ≠ 0 the identity; and for Φ < 0 ("die (negative)
Gravitationspotentialdifferenz"), ν₀ > 0 and c ≠ 0, ν is smaller than ν₀. The value 2·10⁻⁶ is not formalized. -/
def Eq905 : Prop :=
  ∀ (ν₀ Φ c : ℝ), ν₀ ≠ 0 →
    (ν₀ - ν₀ * (1 + Φ / c ^ 2)) / ν₀ = -Φ / c ^ 2
    ∧ (Φ < 0 → 0 < ν₀ → c ≠ 0 → ν₀ * (1 + Φ / c ^ 2) < ν₀)

/-- p. 906, (3), "c = c₀(1 + Φ/c²)", for c₀ > 0. (i) With c₀ inside the bracket the right side is c₀ + Φ/c₀, with the
derivative 1/c₀ in Φ. (ii) With c itself inside the bracket (3) is an equation for c; every solution c(Φ) that is
continuous at Φ = 0 with c(0) = c₀ has the derivative 1/c₀ there, so both readings have the first-order form
c₀ + Φ/c₀. (iii) Such a solution exists near Φ = 0. (iv) A velocity c > 0 that satisfies both readings at once has
Φ = 0: beyond first order the readings differ. -/
def Eq3 : Prop :=
  ∀ c₀ : ℝ, 0 < c₀ →
    (∀ Φ : ℝ, c3 c₀ c₀ Φ = c₀ + Φ / c₀)
    ∧ HasDerivAt (fun Φ => c3 c₀ c₀ Φ) (1 / c₀) 0
    ∧ (∀ f : ℝ → ℝ, ContinuousAt f 0 → f 0 = c₀ → (∀ᶠ Φ in nhds 0, f Φ = c3 c₀ (f Φ) Φ) →
        HasDerivAt f (1 / c₀) 0)
    ∧ (∃ f : ℝ → ℝ, ContinuousAt f 0 ∧ f 0 = c₀ ∧ ∀ᶠ Φ in nhds 0, f Φ = c3 c₀ (f Φ) Φ)
    ∧ (∀ Φ c : ℝ, 0 < c → c = c3 c₀ c Φ → c = c3 c₀ c₀ Φ → Φ = 0)

/-- p. 907, Huygens' principle. (i) The condition of tangency, in signed distances: let P₂ = P₁ + n′ (distance 1,
n′ a unit vector in the old plane of equal phase), and let a line have the unit normal u that makes the angle θ with
the old wave normal, toward n′ (u·n′ = sin θ). If it lies at the distance c₁t from P₁ (it touches the circle about P₁,
"an diese die Tangente legen"), its distance from P₂ is c₁t − 1·sin θ; the conjunct says that this is c₂t, the radius
of the circle about P₂, for θ = arcsin((c₁ − c₂)t/1) and |(c₁ − c₂)t| ≤ 1. The plane geometry behind that distance
from P₂ is not stated in Lean. (ii) The first order of that angle in t is
(c₁ − c₂)t, the left side of the first display, "(c₁ − c₂)dt/1". (iii) Its right side: for c differentiable at x,
c(x) − c(x + d·n) has the derivative −∂c/∂n′ in the distance d at d = 0. (iv) "Der Krümmungswinkel pro Wegeinheit":
for c(x) ≠ 0, −(1/c)∂c/∂n′ times the path c dt is −(∂c/∂n′)dt. -/
def Eq907 : Prop :=
  (∀ c₁ c₂ t : ℝ, |(c₁ - c₂) * t| ≤ 1 →
      c₁ * t - 1 * Real.sin (Real.arcsin ((c₁ - c₂) * t / 1)) = c₂ * t)
  ∧ (∀ c₁ c₂ : ℝ, HasDerivAt (fun t : ℝ => Real.arcsin ((c₁ - c₂) * t / 1)) (c₁ - c₂) 0)
  ∧ (∀ (c : Pt → ℝ) (n x : Pt), DifferentiableAt ℝ c x →
      HasDerivAt (fun d : ℝ => c x - c (x + d • n)) (-dn c n x) 0)
  ∧ (∀ (c : Pt → ℝ) (n x : Pt) (dt : ℝ), c x ≠ 0 → kruemm c n x * (c x * dt) = -dn c n x * dt)

/-- p. 907, "oder nach (3) gleich" −(1/c²)∂Φ/∂n′, for c₀ > 0 and Φ differentiable at x, with the velocity field
`cFeld c₀ Φ` of (3). (i) Where c₀² + Φ(x) ≠ 0, −(1/c)∂c/∂n′ is exactly −(1/(c₀c))∂Φ/∂n′ with c = c(x); (ii) there it
equals −(1/c₀²)∂Φ/∂n′ exactly when Φ(x) = 0 or ∂Φ/∂n′ = 0. (iii) First order, for the potential λΦ: −(1/c)∂c/∂n′
vanishes at λ = 0 and has the λ-derivative −(1/c₀²)∂Φ/∂n′ there; (iv) so has −(1/c²)∂(λΦ)/∂n′ with the local velocity
c for the c of the print. In first order the displays agree whichever velocity stands in 1/c². -/
def Eq907Nach3 : Prop :=
  ∀ (c₀ : ℝ) (Φ : Pt → ℝ) (n x : Pt), 0 < c₀ → DifferentiableAt ℝ Φ x →
    (c₀ ^ 2 + Φ x ≠ 0 →
        kruemm (cFeld c₀ Φ) n x = -(1 / (c₀ * cFeld c₀ Φ x)) * dn Φ n x
        ∧ (kruemm (cFeld c₀ Φ) n x = -(1 / c₀ ^ 2) * dn Φ n x ↔ (Φ x = 0 ∨ dn Φ n x = 0)))
    ∧ kruemm (cFeld c₀ (fun y => (0 : ℝ) * Φ y)) n x = 0
    ∧ HasDerivAt (fun lam : ℝ => kruemm (cFeld c₀ (fun y => lam * Φ y)) n x) (-(1 / c₀ ^ 2) * dn Φ n x) 0
    ∧ HasDerivAt (fun lam : ℝ => -(1 / cFeld c₀ (fun y => lam * Φ y) x ^ 2) * dn (fun y => lam * Φ y) n x)
        (-(1 / c₀ ^ 2) * dn Φ n x) 0

/-- pp. 907–908, (4) for the potential −kM/r and the ray x₁ = Δ > 0, x₃ = 0, "Nach Gleichung (4) erleidet ein an einem
Himmelskörper vorbeigehender Lichtstrahl eine Ablenkung nach der Seite sinkenden Gravitationspotentials, also nach der
dem Himmelskörper zugewandten Seite von der Größe" 2kM/(c²Δ). The potential is differentiable at every point of the
ray; ∂Φ/∂x₁ there is (kM/r²)(Δ/r) with r² = Δ² + s² (the "(kM/r²) cos ϑ" of the display); it is integrable over the
line; (4) with n′ = e₁ is −2kM/(c²Δ) and with n′ = −e₁ (toward the body) +2kM/(c²Δ), which is (1/c²)∫(kM/r²) cos ϑ ds
over the whole ray. -/
def Eq4Sun : Prop :=
  ∀ (kM w Δ : ℝ), 0 < Δ →
    (∀ y : ℝ, DifferentiableAt ℝ (phiN kM) (pl Δ y))
    ∧ (∀ y : ℝ, dn (phiN kM) e1 (pl Δ y) = kM / (Δ ^ 2 + y ^ 2) * (Δ / Real.sqrt (Δ ^ 2 + y ^ 2)))
    ∧ MeasureTheory.Integrable (fun y : ℝ => dn (phiN kM) e1 (pl Δ y))
    ∧ alpha4 (phiN kM) w e1 Δ = -(2 * kM / (w ^ 2 * Δ))
    ∧ alpha4 (phiN kM) w (-e1) Δ = 2 * kM / (w ^ 2 * Δ)
    ∧ alpha4 (phiN kM) w (-e1) Δ
        = 1 / w ^ 2 * ∫ y : ℝ, kM / (Δ ^ 2 + y ^ 2) * (Δ / Real.sqrt (Δ ^ 2 + y ^ 2))

/-- p. 908, the limits "ϑ = −π/2", "ϑ = +π/2" of the display and Fig. 3: for Δ > 0 and −π/2 < ϑ < π/2, the point of
the ray at s = Δ tan ϑ has r = √(Δ² + s²) = Δ/cos ϑ and Δ/r = cos ϑ; ds/dϑ = Δ/cos²ϑ; and (kM/r²) cos ϑ · ds/dϑ =
(kM/Δ) cos ϑ. The integral of that from −π/2 to π/2 is 2kM/Δ. -/
def Eq908Theta : Prop :=
  ∀ (kM Δ : ℝ), 0 < Δ →
    (∀ ϑ : ℝ, -(Real.pi / 2) < ϑ → ϑ < Real.pi / 2 →
        Real.sqrt (Δ ^ 2 + (Δ * Real.tan ϑ) ^ 2) = Δ / Real.cos ϑ
        ∧ Δ / Real.sqrt (Δ ^ 2 + (Δ * Real.tan ϑ) ^ 2) = Real.cos ϑ
        ∧ HasDerivAt (fun θ : ℝ => Δ * Real.tan θ) (Δ / Real.cos ϑ ^ 2) ϑ
        ∧ kM / (Δ ^ 2 + (Δ * Real.tan ϑ) ^ 2) * Real.cos ϑ * (Δ / Real.cos ϑ ^ 2) = kM / Δ * Real.cos ϑ)
    ∧ ∫ ϑ in (-(Real.pi / 2))..(Real.pi / 2), kM / Δ * Real.cos ϑ = 2 * kM / Δ

/-- Unprinted cross-check against leg 11 (18 November 1915, p. 834, "den Wert α/Δ"), in its units c = 1, α = 2kM: the
velocity field of (3) for −kM/r is leg 11's `cOldFirst (2kM)`; (4) toward the body is leg 11's `huygens` for it; and
that is 2kM/Δ = α/Δ. -/
def Eq908Bridge11 : Prop :=
  ∀ (kM Δ : ℝ), 0 < Δ →
    (∀ x : Pt, cFeld 1 (phiN kM) x = cOldFirst (2 * kM) x)
    ∧ alpha4 (phiN kM) 1 (-e1) Δ = huygens (fun x => cOldFirst (2 * kM) x) Δ
    ∧ huygens (fun x => cOldFirst (2 * kM) x) Δ = 2 * kM / Δ

/-- Unprinted: beyond first order the rule −(1/c)∂c/∂n′ and the integrand of (4) differ (their first orders agree:
`Eq907Nach3`). For kM > 0, c₀ > 0 and a ray outside the radius kM/c₀² (kM < c₀²Δ), at every point of the ray the bend
per unit path toward the body by the rule with the velocity field of (3), −(1/c)∂c/∂n′, is greater than the integrand
−(1/c₀²)∂Φ/∂n′ of (4). -/
def Eq908Exact : Prop :=
  ∀ (kM c₀ Δ : ℝ), 0 < Δ → 0 < c₀ → 0 < kM → kM < c₀ ^ 2 * Δ →
    ∀ y : ℝ, -(1 / c₀ ^ 2) * dn (phiN kM) (-e1) (pl Δ y) < kruemm (cFeld c₀ (phiN kM)) (-e1) (pl Δ y)

/-- p. 908, "eine Ablenkung vom Betrage 4·10⁻⁶ = 0,83 Bogensekunden" and "etwa ¹/₁₀₀". (i) 4·10⁻⁶ radians are
4·10⁻⁶·180·3600/π seconds of arc, between 0,825 and 0,826. (ii) At a point x at the distance r from the body, the
deflection 2kM/(c²r) of a ray passing at that distance is twice −Φ/c² for the potential −kM/r; so if −Φ/c² is 2·10⁻⁶
there, the deflection is 4·10⁻⁶. (iii) For two bodies with the products kM_S ≠ 0, kM_J and rays at the distances R_S ≠
0, R_J ≠ 0, with c ≠ 0, the ratio of the deflections is (kM_J/kM_S)(R_S/R_J). -/
def Eq908Numbers : Prop :=
  ((825 : ℝ) / 1000 < 4 / 10 ^ 6 * (180 * 3600 / Real.pi) ∧ 4 / 10 ^ 6 * (180 * 3600 / Real.pi) < (826 : ℝ) / 1000)
  ∧ (∀ (kM c : ℝ) (x : Pt), 2 * kM / (c ^ 2 * rr x) = 2 * (-(phiN kM x) / c ^ 2))
  ∧ (∀ (kM c : ℝ) (x : Pt), -(phiN kM x) / c ^ 2 = 2 / 10 ^ 6 → 2 * kM / (c ^ 2 * rr x) = 4 / 10 ^ 6)
  ∧ (∀ (kMS kMJ RS RJ c : ℝ), kMS ≠ 0 → RS ≠ 0 → RJ ≠ 0 → c ≠ 0 →
      (2 * kMJ / (c ^ 2 * RJ)) / (2 * kMS / (c ^ 2 * RS)) = kMJ / kMS * (RS / RJ))

end Einstein1911.Schwerkraft
