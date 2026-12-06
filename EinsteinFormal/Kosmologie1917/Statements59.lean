import EinsteinFormal.Kosmologie1917.Defs59

/-!
# Statements: *Kosmologische Betrachtungen zur allgemeinen Relativitätstheorie* (1917), § 1, pp. 142–143, leg 59

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1917, 142–152 (session of 8 February
1917). One sentence of § 1 "Die Newtonsche Theorie" and its footnote, as printed: "Dann folgt aus der Poissonschen
Gleichung, daß die mittlere Dichte ρ rascher als 1/r² mit wachsender Entfernung r vom Mittelpunkt zu null herabsinken
muß, damit φ im Unendlichen einem Limes zustrebe¹" (pp. 142–143), and footnote 1 of p. 143, "ρ ist die mittlere Dichte
der Materie, gebildet für einen Raum, der groß ist gegenüber der Distanz benachbarter Fixsterne, aber klein gegenüber
den Abmessungen des ganzen Sternsystems."

Readings, stated once:
* As in leg 48: exact spherical symmetry about the origin, φ = f(r) and ρ = ρ(r); (1) is read at a point, Δ as leg 37's
  `lap3`; "einem Limes zustrebe" is a finite limit of f as r → ∞.
* "rascher als 1/r² … zu null herabsinken muß, damit …" is read here as the necessity of the limit: if f has a finite
  limit, then ρ(r) r² → 0. Leg 48 states what does follow from a finite limit: no bound ρ(r) r² ≥ c > 0 holds for all
  large r (`Eq1` (vi)), and ρ(r) r² → 0 for a density that is nonnegative and nonincreasing beyond some radius
  (`eq1_monotone_necessity`). The statement below is that, for a function ρ(r), the limit does not follow without such a
  premise.
* The mean of footnote 1 is not formalized: ρ is a function of r, and this density is not shown to be a mean in the
  footnote's sense. Clause (vi) below gives ρ r² ≥ 1/2 on whole intervals of r of length 1/4, one near each e^{πn}. With
  ρ of order 1/r² there, a locally uniform arrangement of stars of a fixed mass has distances of order r^(2/3), so a
  region that is large against that distance is wider than these shells from some radius on. Leg 59b has wider shells.

Not formalized here: whether a system of stars can have such a density, and everything else the paper says of the
Newtonian system (leg 48).
-/

namespace Einstein1917.Kosmologie

open Filter Topology
open Einstein1915.Nov4 (Pt)
open Einstein1915.Nov18 (rr)
open Einstein1916.Grundlage (lap3)

/-- pp. 142–143, "Dann folgt aus der Poissonschen Gleichung, daß die mittlere Dichte ρ rascher als 1/r² mit wachsender
Entfernung r vom Mittelpunkt zu null herabsinken muß, damit φ im Unendlichen einem Limes zustrebe", read as "a finite
limit of φ requires ρ r² → 0": the density `shellRho` and the radial field `shellPot K` meet every hypothesis of leg
48's `eq1_monotone_necessity` except that the density is nonincreasing beyond some radius, and its conclusion ρ r² → 0
fails; the pair obeys the restriction of `Eq1` (vi) (no bound ρ r² ≥ c > 0 for all large r). For K > 0: (i) `shellPot K`
is C² for r > 0; (ii) the radial field satisfies (1) with the density `shellRho` at every point off the centre; (iii)
`shellRho` is continuous and positive for r ≥ 0, the centre included; (iv) Gauss's law from the centre: for r > 0, r²
times the derivative of `shellPot K` at r is K times the mass ∫₀^r 4πs² ρ(s) ds inside r, so there is no point mass at
the centre; (v) `shellPot K` has a finite limit as r → ∞; (vi) for n ≥ 1, ρ(r) r² ≥ 1/2 for every r with e^{πn} − 3/4 ≤
r ≤ e^{πn} − 1/2; (vii) hence ρ(r) r² does not tend to 0. -/
def EqShells143 : Prop :=
  ∀ K : ℝ, 0 < K →
    ContDiffOn ℝ 2 (shellPot K) (Set.Ioi 0)
    ∧ (∀ x : Pt, rr x ≠ 0 → lap3 (fun z => shellPot K (rr z)) x = 4 * Real.pi * K * shellRho (rr x))
    ∧ (ContinuousOn shellRho (Set.Ici 0) ∧ ∀ r : ℝ, 0 ≤ r → 0 < shellRho r)
    ∧ (∀ r : ℝ, 0 < r →
        r ^ 2 * deriv (shellPot K) r = K * ∫ s in (0 : ℝ)..r, 4 * Real.pi * s ^ 2 * shellRho s)
    ∧ (∃ L : ℝ, Tendsto (shellPot K) atTop (𝓝 L))
    ∧ (∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, Real.exp (Real.pi * n) - 3 / 4 ≤ r → r ≤ Real.exp (Real.pi * n) - 1 / 2 →
        1 / 2 ≤ shellRho r * r ^ 2)
    ∧ ¬ Tendsto (fun r => shellRho r * r ^ 2) atTop (𝓝 0)

end Einstein1917.Kosmologie
