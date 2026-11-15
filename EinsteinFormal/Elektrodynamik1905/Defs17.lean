import EinsteinFormal.Elektrodynamik1905.Defs16

/-!
# Definitions for § 8 of *Zur Elektrodynamik bewegter Körper* (1905)

A. Einstein, Annalen der Physik 17 (1905), 891–921, § 8 (pp. 913–915): "Transformation der Energie der Lichtstrahlen.
Theorie des auf vollkommene Spiegel ausgeübten Strahlungsdruckes". Displays as printed (pp. 913–915).

Coordinates as in legs 12–16: a point (event) of K is `Pt = Fin 4 → ℝ` with index 0 = x, 1 = y, 2 = z, 3 = t, the time
last; a point of k likewise, 0 = ξ, 1 = η, 2 = ζ, 3 = τ; the transformation of § 3 is `lorentz V v` of leg 12, with
inverse `lorentz V (−v)`; the wave of § 7 is leg 16's `planeWave A ω a b c V` with the phase `phase`, and ω′, a′, b′, c′
are leg 16's `omega'`, `a'`, `b'`, `c'`. A region of space at one time is a `Set (Fin 3 → ℝ)` (index 0 = x or ξ, 1 = y
or η, 2 = z or ζ) and its volume is Lebesgue measure, `MeasureTheory.volume`. Field values and amplitudes are `Fin 6 →
ℝ` in the order X, Y, Z, L, M, N. `V` is the speed of light, `v` the velocity of k. The print writes cos φ for the first
direction cosine a of the wave normal (leg 16's reading: with v signed, φ is the angle of the wave normal from the +x
axis).
-/

namespace Einstein1905.Elektrodynamik

open Einstein1915.Nov4 (Pt pd)

/-- p. 913, the sphere moving with the speed of light along the wave normal, "der mit Lichtgeschwindigkeit bewegten
Kugelfläche": the event p = (x, y, z, t) lies on it when (x − Vat)² + (y − Vbt)² + (z − Vct)² = R². -/
def OnSphere (V a b c R : ℝ) (p : Pt) : Prop :=
  (p 0 - V * a * p 3) ^ 2 + (p 1 - V * b * p 3) ^ 2 + (p 2 - V * c * p 3) ^ 2 = R ^ 2

/-- p. 913, the left side of the equation of the ellipsoid in k at τ = 0:
(βξ − aβ(v/V)ξ)² + (η − bβ(v/V)ξ)² + (ζ − cβ(v/V)ξ)². -/
noncomputable def ellLHS (V v a b c ξ η ζ : ℝ) : ℝ :=
  (beta V v * ξ - a * beta V v * (v / V) * ξ) ^ 2 + (η - b * beta V v * (v / V) * ξ) ^ 2
    + (ζ - c * beta V v * (v / V) * ξ) ^ 2

/-- The solid sphere of radius R about the origin of (x, y, z), the "Kugel" whose volume is S. -/
def ball3 (R : ℝ) : Set (Fin 3 → ℝ) := {u | u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 ≤ R ^ 2}

/-- p. 913, the solid ellipsoid of k at τ = 0, "dieses Ellipsoides", whose volume is S′: the points (ξ, η, ζ) with
`ellLHS` ≤ R². -/
noncomputable def ellipsoid3 (V v a b c R : ℝ) : Set (Fin 3 → ℝ) :=
  {u | ellLHS V v a b c (u 0) (u 1) (u 2) ≤ R ^ 2}

/-- p. 913, "A²/8π gleich der Lichtenergie pro Volumeneinheit": the light energy of the complex of squared amplitude
A2 filling the region S is A2/8π times the volume of S (a reading: energy = density × volume; the volume as a real
number, `ENNReal.toReal`, which is 0 for an infinite volume). -/
noncomputable def lightEnergy (A2 : ℝ) (S : Set (Fin 3 → ℝ)) : ℝ :=
  A2 / (8 * Real.pi) * (MeasureTheory.volume S).toReal

/-- p. 913, E, "die im ruhenden System gemessene … Lichtenergie, welche von der betrachteten Fläche umschlossen
wird": A²/8π times the volume S of the sphere, with A² = `amp2E A` the squared electric amplitude of the wave of
p. 910. -/
noncomputable def energyE (A : Fin 6 → ℝ) (R : ℝ) : ℝ := lightEnergy (amp2E A) (ball3 R)

/-- p. 913, E′, "die im bewegten System gemessene" light energy enclosed by the same surface: A′²/8π times the
volume S′ of the ellipsoid, with A′² = `amp2E (fieldT 1 V v A)` the squared electric amplitude of the wave seen from
k (p. 911, leg 16). -/
noncomputable def energyE' (V v a b c : ℝ) (A : Fin 6 → ℝ) (R : ℝ) : ℝ :=
  lightEnergy (amp2E (fieldT 1 V v A)) (ellipsoid3 V v a b c R)

/-- The energy density (X² + Y² + Z² + L² + M² + N²)/8π of a field value (Gaussian units, (E² + H²)/8π: the standard
reading of "Lichtenergie pro Volumeneinheit"; the print does not write it). -/
noncomputable def energyDensity (F : Fin 6 → ℝ) : ℝ :=
  (F 0 ^ 2 + F 1 ^ 2 + F 2 ^ 2 + F 3 ^ 2 + F 4 ^ 2 + F 5 ^ 2) / (8 * Real.pi)

/-- The energy flux (Poynting) vector (V/4π) E × H of a field value, with E = (X, Y, Z), H = (L, M, N) (Gaussian
units; the standard reading of the flow of light energy; the print does not write it). -/
noncomputable def poynting (V : ℝ) (F : Fin 6 → ℝ) : Fin 3 → ℝ :=
  ![V / (4 * Real.pi) * (F 1 * F 5 - F 2 * F 4), V / (4 * Real.pi) * (F 2 * F 3 - F 0 * F 5),
    V / (4 * Real.pi) * (F 0 * F 4 - F 1 * F 3)]

/-- p. 914, A′ = A(1 − (v/V) cos φ)/√(1 − (v/V)²), the amplitude of the incident light seen from k (the nonnegative
root of p. 912's A′²); here with a for cos φ. -/
noncomputable def ampl' (V v A a : ℝ) : ℝ := A * (1 - a * (v / V)) / Real.sqrt (1 - (v / V) ^ 2)

/-- p. 914, the reflected light "auf das System k bezogen": A″ = A′. With `cosRefl` and `omegaRefl` this is the
premise of a perfectly reflecting plane ξ = 0 at rest in k ("eine vollkommen spiegelnde Fläche"), stated by
definition, not derived from § 6. -/
def ampRefl (A' : ℝ) : ℝ := A'

/-- p. 914, cos φ″ = −cos φ′ (the mirror ξ = 0 reverses the ξ-component of the wave normal). -/
def cosRefl (c' : ℝ) : ℝ := -c'

/-- p. 914, ν″ = ν′, as ω″ = ω′ (ν = ω/2π). -/
def omegaRefl (ω' : ℝ) : ℝ := ω'

/-- p. 915, "die auf die Flächeneinheit des Spiegels pro Zeiteinheit auftreffende (im ruhenden System gemessene)
Energie ist offenbar A²/8π (V cos φ − v)": the density times the normal speed of the light relative to the mirror
(a reading of the prose; here a for cos φ). -/
noncomputable def fluxIn (V v A a : ℝ) : ℝ := A ^ 2 / (8 * Real.pi) * (V * a - v)

/-- p. 915, "die von der Flächeneinheit des Spiegels in der Zeiteinheit sich entfernende Energie ist
A‴²/8π (−V cos φ‴ + v)" (a reading of the prose; A3 for A‴, a3 for cos φ‴). -/
noncomputable def fluxOut (V v A3 a3 : ℝ) : ℝ := A3 ^ 2 / (8 * Real.pi) * (-V * a3 + v)

/-- p. 915, the light pressure P = 2(A²/8π)(cos φ − v/V)²/(1 − (v/V)²); here a for cos φ. -/
noncomputable def pressure (V v A a : ℝ) : ℝ :=
  2 * (A ^ 2 / (8 * Real.pi)) * (a - v / V) ^ 2 / (1 - (v / V) ^ 2)

end Einstein1905.Elektrodynamik
