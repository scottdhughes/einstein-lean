import EinsteinFormal.Nov1915.Defs10

/-!
# Statements: *Erklärung der Perihelbewegung des Merkur* (18 November 1915), the perihelion integral and (12)–(14), pp.
838–839

Same layout as `EinsteinFormal.Nov1915.Statements9`: each statement is a `Prop`, proved in
`EinsteinFormal.Nov1915.Proofs10`. Pages: pp. 838–839. The orbit equation (11) is leg 8's `Eq11`; its right side is
`P11`.

**The approximations of p. 838.** "Mit der von uns zu fordernden Genauigkeit" is not encoded as an order. Each
approximate step is stated with an explicit two-sided bound instead, on an explicit range: `EqExpand` for the two
expansions, `EqPhi` for the integral, `Eq12` and `Eq13` for the results. The constants (3, 4, 16, 32) are proof
constants with slack, not asymptotic coefficients. The lower bounds are exact: the integral is never below the
printed value, so the perihelion advances ("im Sinne der Bahnbewegung").

**Junk values.** Lean's `Real.sqrt` is 0 on negatives and 1/0 = 0, so the integrand 1/√P is 0 at the roots α₁, α₂ (a
null set; `∫ x in a..b` integrates over (a, b]). The integrals are improper at both ends; each statement that uses one
asserts its integrability, except `Eq12`, which uses the integral of (12) without asserting its convergence
(`eq12_integrable` proves it under the hypotheses of `Eq12`).

**Misprint**, stated in corrected form: the prefactor of the third and fourth displays of p. 838 is printed [1 + α(α₁ +
α₂)]; the factorization of `EqFactor` gives [1 + ½α(α₁ + α₂)], which yields the printed result π[1 + ¾α(α₁ + α₂)] (the
printed prefactor would give 5/4).

Not formalized here: that α₁, α₂ lie "sehr benachbart" to the roots of the quadratic without the term αx³; that orbits
with the hypotheses of `EqPhiInt` and `Eq13` exist (the hypotheses on the roots are satisfiable, `eqPhi_satisfiable`
in `Proofs10.lean`; no orbit X is constructed); that the orbit is near an ellipse (a and e are defined here by the
extreme distances, a(1 ± e), which is all the print uses); Kepler's third law (a premise of `Eq14`); the numbers of
p. 839 (43″ for Mercury, 4″ and 1″ for Earth and Mars, Newcomb's table), whose inputs are not printed.
-/

namespace Einstein1915.Nov18

/-- p. 838, first display: "Der vom Radiusvektor zwischen dem Perihel und dem Aphel beschriebene Winkel wird demnach
durch das elliptische Integral" φ = ∫_{α₁}^{α₂} dx/√(2A/B² + (α/B²)x − x² + αx³) gegeben. For an orbit x = X(φ) that
satisfies (11), (dX/dφ)² = P(X), on [φ₁, φ₂] and runs strictly monotonically between α₁ and α₂ there (from the
aphelion α₁ to the perihelion α₂, or back), with P > 0 between the roots: the angle φ₂ − φ₁ is the integral, which
converges. -/
def EqPhiInt : Prop :=
  ∀ (A B α α₁ α₂ φ₁ φ₂ : ℝ) (X X' : ℝ → ℝ), φ₁ < φ₂ → α₁ < α₂ →
    (∀ φ ∈ Set.Icc φ₁ φ₂, HasDerivAt X (X' φ) φ) →
    (∀ φ ∈ Set.Icc φ₁ φ₂, X' φ ^ 2 = P11 A B α (X φ)) →
    (∀ x, α₁ < x → x < α₂ → 0 < P11 A B α x) →
    ((StrictMonoOn X (Set.Icc φ₁ φ₂) ∧ X φ₁ = α₁ ∧ X φ₂ = α₂)
      ∨ (StrictAntiOn X (Set.Icc φ₁ φ₂) ∧ X φ₁ = α₂ ∧ X φ₂ = α₁)) →
    IntervalIntegrable (fun x => 1 / Real.sqrt (P11 A B α x)) MeasureTheory.volume α₁ α₂
    ∧ φ₂ - φ₁ = ∫ x in α₁..α₂, 1 / Real.sqrt (P11 A B α x)

/-- p. 838, second display and the factorization behind the third: if α₁ ≠ α₂ are roots of
2A/B² + (α/B²)x − x² + αx³ = 0, then P(x) = −(x − α₁)(x − α₂)(1 − α(α₁ + α₂) − αx) for every x, and for α ≠ 0 the
third root is 1/α − α₁ − α₂. "Diejenigen Wurzeln": for α > 0, 0 ≤ α₁ < α₂ and α(α₁ + α₂) ≤ ¼, the third root lies
beyond α₂ and P > 0 strictly between α₁ and α₂, so α₁, α₂ bound the range of x = 1/r. -/
def EqFactor : Prop :=
  ∀ (A B α α₁ α₂ : ℝ), α₁ ≠ α₂ → P11 A B α α₁ = 0 → P11 A B α α₂ = 0 →
    (∀ x, P11 A B α x = -((x - α₁) * (x - α₂)) * (1 - α * (α₁ + α₂) - α * x))
    ∧ (α ≠ 0 → P11 A B α (1 / α - α₁ - α₂) = 0)
    ∧ (0 < α → 0 ≤ α₁ → α₁ < α₂ → α * (α₁ + α₂) ≤ 1 / 4 →
        α₂ < 1 / α - α₁ - α₂ ∧ ∀ x, α₁ < x → x < α₂ → 0 < P11 A B α x)

/-- p. 838, third and fourth displays, the two expansions, with u = α(α₁ + α₂) and t = αx (so 0 ≤ t ≤ u for
0 ≤ α₁ ≤ x ≤ α₂):
* "Hierfür kann mit der von uns zu fordernden Genauigkeit gesetzt werden": 1/√(1 − u − t) = [1 + u/2]/√(1 − t) up to
  at most 3u², and never less, for 0 ≤ t ≤ u ≤ ¼ (printed prefactor [1 + u]);
* "nach Entwicklung von (1 − αx)^{−1/2}": 1/√(1 − t) = 1 + t/2 up to at most t², and never less, for 0 ≤ t ≤ ½. -/
def EqExpand : Prop :=
  (∀ u t : ℝ, 0 ≤ t → t ≤ u → u ≤ 1 / 4 →
      0 ≤ 1 / Real.sqrt (1 - u - t) - (1 + u / 2) / Real.sqrt (1 - t)
      ∧ 1 / Real.sqrt (1 - u - t) - (1 + u / 2) / Real.sqrt (1 - t) ≤ 3 * u ^ 2)
  ∧ ∀ t : ℝ, 0 ≤ t → t ≤ 1 / 2 →
      0 ≤ 1 / Real.sqrt (1 - t) - (1 + t / 2) ∧ 1 / Real.sqrt (1 - t) - (1 + t / 2) ≤ t ^ 2

/-- p. 838, "Die Integration liefert": for α₁ < α₂ the integrals ∫_{α₁}^{α₂} dx/√(−(x − α₁)(x − α₂)) = π and
∫_{α₁}^{α₂} x dx/√(−(x − α₁)(x − α₂)) = π(α₁ + α₂)/2 converge and have these values. -/
def EqIntegrals : Prop :=
  ∀ α₁ α₂ : ℝ, α₁ < α₂ →
    IntervalIntegrable (fun x => 1 / Real.sqrt (-((x - α₁) * (x - α₂)))) MeasureTheory.volume α₁ α₂
    ∧ IntervalIntegrable (fun x => x / Real.sqrt (-((x - α₁) * (x - α₂)))) MeasureTheory.volume α₁ α₂
    ∧ ∫ x in α₁..α₂, 1 / Real.sqrt (-((x - α₁) * (x - α₂))) = Real.pi
    ∧ ∫ x in α₁..α₂, x / Real.sqrt (-((x - α₁) * (x - α₂))) = Real.pi * (α₁ + α₂) / 2

/-- p. 838, the result before (12): φ = π[1 + ¾α(α₁ + α₂)]. For α > 0 and roots 0 ≤ α₁ < α₂ of P with
u = α(α₁ + α₂) ≤ ¼, the integral of the first display converges and lies between π(1 + ¾u) and π(1 + ¾u) + 4πu². -/
def EqPhi : Prop :=
  ∀ (A B α α₁ α₂ : ℝ), 0 < α → 0 ≤ α₁ → α₁ < α₂ → P11 A B α α₁ = 0 → P11 A B α α₂ = 0 →
    α * (α₁ + α₂) ≤ 1 / 4 →
    IntervalIntegrable (fun x => 1 / Real.sqrt (P11 A B α x)) MeasureTheory.volume α₁ α₂
    ∧ Real.pi * (1 + 3 / 4 * (α * (α₁ + α₂))) ≤ ∫ x in α₁..α₂, 1 / Real.sqrt (P11 A B α x)
    ∧ (∫ x in α₁..α₂, 1 / Real.sqrt (P11 A B α x))
        ≤ Real.pi * (1 + 3 / 4 * (α * (α₁ + α₂))) + 4 * Real.pi * (α * (α₁ + α₂)) ^ 2

/-- p. 838, (12): "wenn man bedenkt, daß α₁ und α₂ die reziproken Werte der maximalen bzw. minimalen Sonnendistanz
bedeuten", α₁ = 1/(a(1 + e)) and α₂ = 1/(a(1 − e)) with a > 0, 0 < e < 1, so that α(α₁ + α₂) = 2α/(a(1 − e²)):
φ = π(1 + (3/2)α/(a(1 − e²))). With k = α/(a(1 − e²)) ≤ ⅛ the integral lies between π(1 + (3/2)k) and
π(1 + (3/2)k) + 16πk². -/
def Eq12 : Prop :=
  ∀ (A B α a e : ℝ), 0 < α → 0 < a → 0 < e → e < 1 →
    P11 A B α (1 / (a * (1 + e))) = 0 → P11 A B α (1 / (a * (1 - e))) = 0 →
    α / (a * (1 - e ^ 2)) ≤ 1 / 8 →
    Real.pi * (1 + 3 / 2 * (α / (a * (1 - e ^ 2))))
        ≤ ∫ x in (1 / (a * (1 + e)))..(1 / (a * (1 - e))), 1 / Real.sqrt (P11 A B α x)
    ∧ (∫ x in (1 / (a * (1 + e)))..(1 / (a * (1 - e))), 1 / Real.sqrt (P11 A B α x))
        ≤ Real.pi * (1 + 3 / 2 * (α / (a * (1 - e ^ 2)))) + 16 * Real.pi * (α / (a * (1 - e ^ 2))) ^ 2

/-- p. 838, (13): "Bei einem ganzen Umlauf rückt also das Perihel um ε = 3πα/(a(1 − e²)) im Sinne der Bahnbewegung
vor". An orbit x = X(φ) satisfying (11) on [φ₀, φ₂], at the perihelion x = 1/(a(1 − e)) at φ₀, decreasing to the
aphelion x = 1/(a(1 + e)) at φ₁, increasing back to the perihelion at φ₂, with the hypotheses of (12): the advance
ε = (φ₂ − φ₀) − 2π lies between 3πk and 3πk + 32πk², k = α/(a(1 − e²)). -/
def Eq13 : Prop :=
  ∀ (A B α a e φ₀ φ₁ φ₂ : ℝ) (X X' : ℝ → ℝ), 0 < α → 0 < a → 0 < e → e < 1 →
    P11 A B α (1 / (a * (1 + e))) = 0 → P11 A B α (1 / (a * (1 - e))) = 0 →
    α / (a * (1 - e ^ 2)) ≤ 1 / 8 → φ₀ < φ₁ → φ₁ < φ₂ →
    (∀ φ ∈ Set.Icc φ₀ φ₂, HasDerivAt X (X' φ) φ) →
    (∀ φ ∈ Set.Icc φ₀ φ₂, X' φ ^ 2 = P11 A B α (X φ)) →
    StrictAntiOn X (Set.Icc φ₀ φ₁) → StrictMonoOn X (Set.Icc φ₁ φ₂) →
    X φ₀ = 1 / (a * (1 - e)) → X φ₁ = 1 / (a * (1 + e)) → X φ₂ = 1 / (a * (1 - e)) →
    3 * Real.pi * (α / (a * (1 - e ^ 2))) ≤ (φ₂ - φ₀) - 2 * Real.pi
    ∧ (φ₂ - φ₀) - 2 * Real.pi ≤ 3 * Real.pi * (α / (a * (1 - e ^ 2))) + 32 * Real.pi * (α / (a * (1 - e ^ 2))) ^ 2

/-- p. 838–839, (14): "Führt man die Umlaufszeit T (in Sekunden) ein, so erhält man, wenn c die Lichtgeschwindigkeit
in cm/sec. bedeutet": ε = 24π³a²/(T²c²(1 − e²)). The premise is Kepler's third law for the Newtonian motion of (7a),
d²x_ν/dx₄² = −(α/2)x_ν/r³, in the time x₄ = ct: the mean motion 2π/(cT) per unit of x₄ satisfies
a³(2π/(cT))² = α/2 (i.e. GM/c² = α/2). Then 3πα/(a(1 − e²)) = 24π³a²/(T²c²(1 − e²)). With Lean's 1/0 = 0 no side
condition is needed. -/
def Eq14 : Prop :=
  ∀ (α a e T c : ℝ), a ^ 3 * (2 * Real.pi / (c * T)) ^ 2 = α / 2 →
    3 * Real.pi * (α / (a * (1 - e ^ 2))) = 24 * Real.pi ^ 3 * a ^ 2 / (T ^ 2 * c ^ 2 * (1 - e ^ 2))

end Einstein1915.Nov18
