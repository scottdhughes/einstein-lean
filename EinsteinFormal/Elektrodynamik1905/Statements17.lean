import EinsteinFormal.Elektrodynamik1905.Defs17

/-!
# Statements: § 8 of *Zur Elektrodynamik bewegter Körper* (1905), pp. 913–915

Same layout as legs 12–16 (`EinsteinFormal.Elektrodynamik1905.Statements16`): each statement is a `Prop`, proved in
`EinsteinFormal.Elektrodynamik1905.Proofs17`. Pages: pp. 913–915, every display of § 8, 16 rows: the moving sphere, its
form in k at τ = 0, S′/S, E′/E (p. 913, 4 rows); E′/E for φ = 0, the incident light seen from k (A′, cos φ′, ν′), the
reflected light in k (A″, cos φ″, ν″) (p. 914, 7 rows); the reflected light in K (A‴, cos φ‴, ν‴), the pressure P and
its first approximation (p. 915, 5 rows). Four claims of the prose with a definite content are stated with them: "A²/8π
gleich der Lichtenergie pro Volumeneinheit" and "durch die Oberflächenelemente … keine Energie hindurch" (p. 913), "daß
die Energie und die Frequenz eines Lichtkomplexes sich … nach demselben Gesetze … ändern" (p. 914), and the two energies
arriving at and leaving the mirror with the balance "nach dem Energieprinzip" that defines P (p. 915).

**Energy (readings).** The print asserts A²/8π as the light energy per unit volume. The statements read this in
Gaussian units, u = (E² + H²)/8π (`energyDensity`), with the flow of energy (V/4π) E × H (`poynting`): for the
wave of p. 910 with direction cosines and transverse amplitudes (leg 16's tacit premise), u averaged over one period
at any point is A²/8π (|H₀| = |E₀| and the mean of sin² is ½; `Eq913Density`), and the flux is V·u·(a, b, c) at every
event: the energy moves with the velocity V(a, b, c) of the sphere, which is the content of "keine Energie
hindurch" (the print does not write u or the flux). The same theorem applied to the wave of k (its amplitudes are
transverse to (a′, b′, c′), leg 16's `transverse_in_k`) gives A′²/8π "nach dem Relativitätsprinzip". The energy of
the complex is density times volume (`lightEnergy`); E and E′ are `energyE`, `energyE'`, with S the volume of the
solid sphere `ball3 R` and S′ that of the solid ellipsoid `ellipsoid3`, Lebesgue measure on `Fin 3 → ℝ`.

**The ellipsoid and its volume.** The event (ξ, η, ζ, τ = 0) of k has the K-image `lorentz V (−v) (ev ξ η ζ 0)`,
and lies on the moving sphere exactly when (βξ − aβ(v/V)ξ)² + (η − bβ(v/V)ξ)² + (ζ − cβ(v/V)ξ)² = R²
(`Eq913Sphere`). The left side is |L(ξ, η, ζ)|² for the linear map L with matrix
[[β(1 − a v/V), 0, 0], [−bβv/V, 1, 0], [−cβv/V, 0, 1]], so the solid ellipsoid is L⁻¹(ball) and its volume is
|det L|⁻¹ times the volume of the ball, det L = β(1 − a v/V) > 0: "wie eine einfache Rechnung zeigt",
S′/S = √(1 − (v/V)²)/(1 − (v/V) cos φ) (`Eq913Volume`, as the product form of the ratio, with 0 < S < ∞ for R > 0).

**The mirror (a premise).** "Es sei die Ebene ξ = 0 eine vollkommen spiegelnde Fläche": the reflected light in k has A″
= A′, cos φ″ = −cos φ′, ν″ = ν′ (`ampRefl`, `cosRefl`, `omegaRefl`: the three printed lines, stated by definition; not
derived from § 6, which has no boundary condition), with b″ = b′, c″ = c′ (the mirror reverses the ξ-component of the
normal). `Eq914Reflected` displays the three lines by unfolding; its theorem content is that (−a′, b′, c′) is a unit
vector. "Rücktransformieren auf das ruhende System K" is § 7 with −v: `Eq915Back` states the phase identity of p. 911 at
−v (the K-phase of a wave of k is Φ with ω, a, b, c from ω″, a″, b″, c″ by the printed formulas at −v), the three middle
members of p. 915 for any A″, cos φ″, ν″, and the three right members on the chain A → A′ → A″ → A‴ with the layer's
`ampl'`, `a'`, `omega'`; the printed ν‴ has (1 − v/V)² where the chain gives 1 − (v/V)² (a misprint; the printed form
fails at a witness, `nu3_printed_false`).

**The pressure.** The energy arriving on the unit area of the mirror per unit time is A²/8π (V cos φ − v) ("offenbar":
the density times the normal speed of the light relative to the mirror), the energy leaving is A‴²/8π (−V cos φ‴ + v)
(`fluxIn`, `fluxOut`: readings of the prose); "die Differenz … ist nach dem Energieprinzip die vom Lichtdrucke in der
Zeiteinheit geleistete Arbeit. Setzt man letztere gleich dem Produkt P·v": the balance fluxIn − fluxOut = P·v holds
identically with the printed P on the chain (`Eq915Pressure`), so for v ≠ 0 the balance determines P as the printed
formula. At v = 0 the balance reads 0 = 0 and determines nothing; "in erster Annäherung" is read as the leading order,
the value at v = 0 and the limit v → 0 of the printed P, which is 2(A²/8π) cos² φ (the first-order term −4(A²/8π)(v/V)
cos φ is not zero: `pressure_first_order`).

**Readings.** (1) a = cos φ as in leg 16 (v signed; φ the angle of the wave normal from +x): the statements of
pp. 914–915 write `Real.cos φ` where the print writes cos φ, those of p. 913 take a = cos φ as a hypothesis.
(2) A′ = A(1 − (v/V) cos φ)/√(1 − (v/V)²) is the nonnegative root of p. 912's A′² (1 − (v/V) cos φ > 0 for |v| < V);
`Eq914Incident` ties it to the wave: A′² of leg 16 is `ampl'` of √(A²). (3) ν = ω/2π, ν′ = ω′/2π as in leg 16.
(4) The volumes S, S′ are those of the solids; the ratio is stated as volume (ellipsoid) = r · volume (ball).

**Hypotheses.** |v| < V wherever β, the transformation, A′ or the back-transformation occurs; `IsDirection a b c`
wherever the sphere's speed, b′, c′ or the volume occurs (it gives 1 − a v/V > 0 and det L > 0); `Transverse`
wherever an amplitude of the wave is asserted (leg 16); ω ≠ 0 for the period 2π/ω; 0 < R and amp2E A ≠ 0 for the
ratio E′/E (E ≠ 0). `Eq915Pressure` needs no hypothesis on φ: |cos φ| ≤ 1 gives 1 − 2(v/V) cos φ + (v/V)² > 0.
Lean's x/0 = 0, `Real.sqrt` of a negative number = 0 and `ENNReal.toReal ⊤ = 0` never enter under these
hypotheses. `∫ t in t₀..t₀ + 2π/ω, f t` is the interval integral; `MeasureTheory.volume` is Lebesgue measure;
`ENNReal.ofReal`, `ENNReal.toReal` convert between ℝ and [0, ∞].

**Not formalized.** "Umschließt dauernd denselben Lichtkomplex" beyond the flux identity (no theorem on the flux
through a moving surface); the mirror as a boundary condition of § 6's equations (the reflection law is the
premise above); "in Übereinstimmung mit der Erfahrung und mit anderen Theorien"; the closing sentence, that "alle
Probleme der Optik bewegter Körper" are solvable by the method; §§ 9–10.

**Further named lemmas** (proved in `Proofs17`): `nu3_printed_false` (above), `pressure_first_order` (the exact
expansion P = 2(A²/8π)(cos² φ − 2(v/V) cos φ) + 2(A²/8π)(v/V)²(1 + cos² φ − 2(v/V) cos φ)/(1 − (v/V)²)), `density_in_k`
(the mean density of the wave of k over its period is A′²/8π), and helpers.
-/

namespace Einstein1905.Elektrodynamik

open Einstein1915.Nov4 (Pt pd)

/-- p. 913, the prose: "A²/8π gleich der Lichtenergie pro Volumeneinheit" and "keine Energie hindurch". For direction
cosines a, b, c and transverse amplitudes: (i) for ω ≠ 0 the integral of the energy density (E² + H²)/8π of the wave
of p. 910 over one period 2π/ω, at any point (x, y, z), is (2π/ω)·A²/8π (the mean density is A²/8π, A² = X₀² + Y₀² + Z₀²);
(ii) the energy flux (V/4π) E × H of the wave is V·u·(a, b, c) at every event (the energy moves with the velocity
V(a, b, c) of the sphere of p. 913). -/
def Eq913Density : Prop :=
  ∀ (V ω a b c : ℝ) (A : Fin 6 → ℝ), IsDirection a b c → Transverse A a b c →
    (ω ≠ 0 → ∀ x y z t₀ : ℝ,
      ∫ t in t₀..t₀ + 2 * Real.pi / ω, energyDensity (planeWave A ω a b c V (ev x y z t))
        = 2 * Real.pi / ω * (amp2E A / (8 * Real.pi)))
    ∧ ∀ (p : Pt) (i : Fin 3),
        poynting V (planeWave A ω a b c V p) i = V * energyDensity (planeWave A ω a b c V p) * ![a, b, c] i

/-- p. 913, rows 1–2: the sphere (x − Vat)² + (y − Vbt)² + (z − Vct)² = R² (by unfolding); it moves "mit
Lichtgeschwindigkeit": its centre (Vat, Vbt, Vct) is at distance V|t| from the origin for direction cosines; and
"im bewegten System betrachtet … für die Zeit τ = 0": for |v| < V the event (ξ, η, ζ, 0) of k lies on the sphere
(its K-image under `lorentz V (−v)`) exactly when (βξ − aβ(v/V)ξ)² + (η − bβ(v/V)ξ)² + (ζ − cβ(v/V)ξ)² = R²
(`ellLHS`, displayed). -/
def Eq913Sphere : Prop :=
  ∀ (V v a b c R : ℝ),
    (∀ p : Pt, OnSphere V a b c R p
      ↔ (p 0 - V * a * p 3) ^ 2 + (p 1 - V * b * p 3) ^ 2 + (p 2 - V * c * p 3) ^ 2 = R ^ 2)
    ∧ (IsDirection a b c → ∀ t : ℝ, (V * a * t) ^ 2 + (V * b * t) ^ 2 + (V * c * t) ^ 2 = (V * t) ^ 2)
    ∧ (|v| < V → ∀ ξ η ζ : ℝ,
        (OnSphere V a b c R (lorentz V (-v) (ev ξ η ζ 0)) ↔ ellLHS V v a b c ξ η ζ = R ^ 2)
        ∧ ellLHS V v a b c ξ η ζ
          = (beta V v * ξ - a * beta V v * (v / V) * ξ) ^ 2 + (η - b * beta V v * (v / V) * ξ) ^ 2
            + (ζ - c * beta V v * (v / V) * ξ) ^ 2)

/-- p. 913, row 3: S′/S = √(1 − (v/V)²)/(1 − (v/V) cos φ), "wie eine einfache Rechnung zeigt", as
volume (ellipsoid) = that number times volume (sphere), for |v| < V, direction cosines and a = cos φ (every R);
and for R > 0 the volume S of the sphere is positive and finite, so the ratio S′/S is that number. -/
def Eq913Volume : Prop :=
  ∀ (V v a b c φ R : ℝ), |v| < V → IsDirection a b c → a = Real.cos φ →
    MeasureTheory.volume (ellipsoid3 V v a b c R)
      = ENNReal.ofReal (Real.sqrt (1 - (v / V) ^ 2) / (1 - v / V * Real.cos φ))
        * MeasureTheory.volume (ball3 R)
    ∧ (0 < R → 0 < MeasureTheory.volume (ball3 R) ∧ MeasureTheory.volume (ball3 R) < ⊤)

/-- p. 913, row 4, and p. 914, row 1 and the sentence "nach demselben Gesetze": with E = A²/8π · S and
E′ = A′²/8π · S′ (A′² the squared amplitude of the wave seen from k, leg 16), for |v| < V, direction cosines,
a = cos φ, transverse amplitudes, R > 0 and A² ≠ 0: E′/E = (A′²/8π · S′)/(A²/8π · S) (unfolding)
= (1 − (v/V) cos φ)/√(1 − (v/V)²); for φ = 0, E′/E = √((1 − v/V)/(1 + v/V)); and for ω ≠ 0, E′/E = ν′/ν with
ν′ = ω′/2π, ν = ω/2π (the energy and the frequency of a light complex change by the same law). -/
def Eq913EnergyRatio : Prop :=
  ∀ (V v ω a b c φ R : ℝ) (A : Fin 6 → ℝ), |v| < V → IsDirection a b c → a = Real.cos φ →
    Transverse A a b c → 0 < R → amp2E A ≠ 0 →
    energyE' V v a b c A R / energyE A R
      = (amp2E (fieldT 1 V v A) / (8 * Real.pi) * (MeasureTheory.volume (ellipsoid3 V v a b c R)).toReal)
        / (amp2E A / (8 * Real.pi) * (MeasureTheory.volume (ball3 R)).toReal)
    ∧ energyE' V v a b c A R / energyE A R = (1 - v / V * Real.cos φ) / Real.sqrt (1 - (v / V) ^ 2)
    ∧ (φ = 0 → energyE' V v a b c A R / energyE A R = Real.sqrt ((1 - v / V) / (1 + v / V)))
    ∧ (ω ≠ 0 → energyE' V v a b c A R / energyE A R
        = (omega' V v ω a / (2 * Real.pi)) / (ω / (2 * Real.pi)))

/-- p. 914, rows 2–4, the incident light "von k aus betrachtet", for |v| < V: A′ = A(1 − (v/V) cos φ)/√(1 − (v/V)²)
(`ampl'`, displayed), A′² is p. 912's A′², A′ ≥ 0 for A ≥ 0 (the nonnegative root), and for the wave with transverse
amplitudes A6 and direction cosines (cos φ, b, c) the squared amplitude of the wave seen from k (leg 16) is A′² with
A = √(X₀² + Y₀² + Z₀²); cos φ′ = (cos φ − v/V)/(1 − (v/V) cos φ) is a′ (p. 912); ν′ = ν(1 − (v/V) cos φ)/√(1 − (v/V)²)
is ω′/2π with ν = ω/2π (p. 911). -/
def Eq914Incident : Prop :=
  ∀ (V v ω φ A b c : ℝ) (A6 : Fin 6 → ℝ), |v| < V →
    ampl' V v A (Real.cos φ) = A * (1 - v / V * Real.cos φ) / Real.sqrt (1 - (v / V) ^ 2)
    ∧ ampl' V v A (Real.cos φ) ^ 2 = A ^ 2 * (1 - v / V * Real.cos φ) ^ 2 / (1 - (v / V) ^ 2)
    ∧ (0 ≤ A → 0 ≤ ampl' V v A (Real.cos φ))
    ∧ (IsDirection (Real.cos φ) b c → Transverse A6 (Real.cos φ) b c →
        amp2E (fieldT 1 V v A6) = ampl' V v (Real.sqrt (amp2E A6)) (Real.cos φ) ^ 2)
    ∧ a' V v (Real.cos φ) = (Real.cos φ - v / V) / (1 - v / V * Real.cos φ)
    ∧ omega' V v ω (Real.cos φ) / (2 * Real.pi)
        = ω / (2 * Real.pi) * (1 - v / V * Real.cos φ) / Real.sqrt (1 - (v / V) ^ 2)

/-- p. 914, rows 5–7, the reflected light "auf das System k bezogen": A″ = A′, cos φ″ = −cos φ′, ν″ = ν′ (the
premise of the perfect mirror at rest in k, `ampRefl`, `cosRefl`, `omegaRefl`, displayed by unfolding); and the
theorem content: the reflected normal (−a′, b′, c′) is a unit vector, for |v| < V and direction cosines
(cos φ, b, c), so the reflected light of k has direction cosines and § 7 applies to it. -/
def Eq914Reflected : Prop :=
  ∀ (V v ω φ A b c : ℝ), |v| < V → IsDirection (Real.cos φ) b c →
    ampRefl (ampl' V v A (Real.cos φ)) = ampl' V v A (Real.cos φ)
    ∧ cosRefl (a' V v (Real.cos φ)) = -(a' V v (Real.cos φ))
    ∧ omegaRefl (omega' V v ω (Real.cos φ)) / (2 * Real.pi) = omega' V v ω (Real.cos φ) / (2 * Real.pi)
    ∧ cosRefl (a' V v (Real.cos φ)) ^ 2 + b' V v (Real.cos φ) b ^ 2 + c' V v (Real.cos φ) c ^ 2 = 1

/-- p. 915, rows 1–3, "durch Rücktransformieren auf das ruhende System K", for |v| < V and direction cosines
(cos φ, b, c): § 7 with −v (the phase of a wave of k with direction cosines a″, b″, c″ at the image `lorentz V v p`
of an event p of K is the phase of K with ω, a, b, c given by p. 911's formulas at −v); the middle members for any
A″, cos φ″ = a″, ν″ = ω″/2π: A‴ = A″(1 + (v/V) cos φ″)/√(1 − (v/V)²), cos φ‴ = (cos φ″ + v/V)/(1 + (v/V) cos φ″),
ν‴ = ν″(1 + (v/V) cos φ″)/√(1 − (v/V)²); the right members on the chain A′ = `ampl'`, cos φ′ = `a'`, ω′ = `omega'`
and the reflection premise: A‴ = A(1 − 2(v/V) cos φ + (v/V)²)/(1 − (v/V)²),
cos φ‴ = −((1 + (v/V)²) cos φ − 2(v/V))/(1 − 2(v/V) cos φ + (v/V)²),
ν‴ = ν(1 − 2(v/V) cos φ + (v/V)²)/(1 − (v/V)²) (the print's last denominator (1 − v/V)² is a misprint); and the
normal of the reflected light in K, (a‴, b‴, c‴) by p. 911's formulas at −v, is a unit vector. -/
def Eq915Back : Prop :=
  ∀ (V v ω φ A b c : ℝ), |v| < V → IsDirection (Real.cos φ) b c →
    (∀ (ω'' a'' b'' c'' : ℝ), IsDirection a'' b'' c'' → ∀ p : Pt,
        phase ω'' a'' b'' c'' V (lorentz V v p) = phase' V (-v) ω'' a'' b'' c'' p)
    ∧ (∀ A'' a'' : ℝ, ampl' V (-v) A'' a'' = A'' * (1 + v / V * a'') / Real.sqrt (1 - (v / V) ^ 2))
    ∧ (∀ a'' : ℝ, a' V (-v) a'' = (a'' + v / V) / (1 + v / V * a''))
    ∧ (∀ ω'' a'' : ℝ, omega' V (-v) ω'' a'' / (2 * Real.pi)
        = ω'' / (2 * Real.pi) * (1 + v / V * a'') / Real.sqrt (1 - (v / V) ^ 2))
    ∧ ampl' V (-v) (ampRefl (ampl' V v A (Real.cos φ))) (cosRefl (a' V v (Real.cos φ)))
        = A * (1 - 2 * (v / V) * Real.cos φ + (v / V) ^ 2) / (1 - (v / V) ^ 2)
    ∧ a' V (-v) (cosRefl (a' V v (Real.cos φ)))
        = -(((1 + (v / V) ^ 2) * Real.cos φ - 2 * (v / V)) / (1 - 2 * (v / V) * Real.cos φ + (v / V) ^ 2))
    ∧ omega' V (-v) (omegaRefl (omega' V v ω (Real.cos φ))) (cosRefl (a' V v (Real.cos φ))) / (2 * Real.pi)
        = ω / (2 * Real.pi) * (1 - 2 * (v / V) * Real.cos φ + (v / V) ^ 2) / (1 - (v / V) ^ 2)
    ∧ a' V (-v) (cosRefl (a' V v (Real.cos φ))) ^ 2
        + b' V (-v) (cosRefl (a' V v (Real.cos φ))) (b' V v (Real.cos φ) b) ^ 2
        + c' V (-v) (cosRefl (a' V v (Real.cos φ))) (c' V v (Real.cos φ) c) ^ 2 = 1

/-- p. 915, rows 4–5 with the prose, for |v| < V (no hypothesis on φ): the energy arriving per unit area and time,
A²/8π (V cos φ − v), and leaving, A‴²/8π (−V cos φ‴ + v) (`fluxIn`, `fluxOut`, displayed by unfolding); their
difference, "nach dem Energieprinzip die vom Lichtdrucke in der Zeiteinheit geleistete Arbeit", set equal to P·v,
with A‴ and cos φ‴ on the chain of `Eq915Back`: fluxIn − fluxOut = P·v for the printed
P = 2(A²/8π)(cos φ − v/V)²/(1 − (v/V)²) (`pressure`, displayed), so that for v ≠ 0 the balance gives P as the
printed formula; "in erster Annäherung": P at v = 0 is 2(A²/8π) cos² φ, and P tends to it as v → 0. -/
def Eq915Pressure : Prop :=
  ∀ (V v φ A : ℝ), |v| < V →
    fluxIn V v A (Real.cos φ) = A ^ 2 / (8 * Real.pi) * (V * Real.cos φ - v)
    ∧ (∀ A3 a3 : ℝ, fluxOut V v A3 a3 = A3 ^ 2 / (8 * Real.pi) * (-V * a3 + v))
    ∧ fluxIn V v A (Real.cos φ)
        - fluxOut V v (ampl' V (-v) (ampRefl (ampl' V v A (Real.cos φ))) (cosRefl (a' V v (Real.cos φ))))
            (a' V (-v) (cosRefl (a' V v (Real.cos φ))))
      = pressure V v A (Real.cos φ) * v
    ∧ (v ≠ 0 → pressure V v A (Real.cos φ)
        = (fluxIn V v A (Real.cos φ)
            - fluxOut V v (ampl' V (-v) (ampRefl (ampl' V v A (Real.cos φ))) (cosRefl (a' V v (Real.cos φ))))
                (a' V (-v) (cosRefl (a' V v (Real.cos φ))))) / v)
    ∧ pressure V v A (Real.cos φ) = 2 * (A ^ 2 / (8 * Real.pi)) * (Real.cos φ - v / V) ^ 2 / (1 - (v / V) ^ 2)
    ∧ pressure V 0 A (Real.cos φ) = 2 * (A ^ 2 / (8 * Real.pi)) * Real.cos φ ^ 2
    ∧ Filter.Tendsto (fun w : ℝ => pressure V w A (Real.cos φ)) (nhds 0)
        (nhds (2 * (A ^ 2 / (8 * Real.pi)) * Real.cos φ ^ 2))

end Einstein1905.Elektrodynamik
