import EinsteinFormal.Kosmologie1917.Defs59b

/-!
# Statements: *Kosmologische Betrachtungen zur allgemeinen Relativitätstheorie* (1917), § 1, pp. 142–143, leg 59b

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1917, 142–152. The sentence of
leg 59 and its footnote, as printed: "Dann folgt aus der Poissonschen Gleichung, daß die mittlere Dichte ρ rascher als
1/r² mit wachsender Entfernung r vom Mittelpunkt zu null herabsinken muß, damit φ im Unendlichen einem Limes zustrebe¹"
(pp. 142–143), and footnote 1 of p. 143, "ρ ist die mittlere Dichte der Materie, gebildet für einen Raum, der groß ist
gegenüber der Distanz benachbarter Fixsterne, aber klein gegenüber den Abmessungen des ganzen Sternsystems."

Why a second statement. Leg 59's density has shells of a fixed width. Where the density is of order 1/r², a locally
uniform arrangement of stars of a fixed mass m has distances of order (m/ρ)^(1/3), that is r^(2/3), so a region that is
large against the distance of neighbouring stars is wider than those shells from some radius on: over a ball of a radius
d with r^(2/3) ≪ d ≪ r the mean of that density, times r², tends to 0 (an estimate by hand). Leg 59 therefore does not
establish its density as a mean in the sense of footnote 1. Here the shells have a width of order r^(4/5), and clauses
(x)–(xii) state for the continuous density a bound on a neighbourhood, a count and a ratio that stand for the footnote's
two conditions.

Readings, stated once:
* As in legs 48 and 59: exact spherical symmetry about the origin, φ = f(r) and ρ = ρ(r); (1) is read at a point, Δ
  as leg 37's `lap3`; "einem Limes zustrebe" is a finite limit of f as r → ∞; "rascher als 1/r² … zu null herabsinken
  muß, damit …" is read as the necessity "if f has a finite limit, then ρ(r) r² → 0". The decline is what the sentence
  concludes ("Dann folgt …, daß … muß"), not a premise on ρ: no monotone or regular decline is assumed of the density.
* Footnote 1 is read for stars of one mass m > 0, with ρ(r) a³/m as a continuum estimate of the number of stars in a
  cube of side a at the radius r, and with the side a = r^(3/4) of the region of the mean. "groß gegenüber der Distanz
  benachbarter Fixsterne" is read as: that number tends to infinity with r, in the shells and between them (clause
  (xi)). "klein gegenüber den Abmessungen des ganzen Sternsystems" is read as a/r → 0 (clause (xii)): r is the distance
  from the centre, and the density here is positive at every radius, so the system has no radius of its own
  (`wideN_tendsto`: the mass inside r tends to infinity). Clause (x) is the bound on the region: for n ≥ 4 and Z =
  e^(πn) − 1, every radius s within a of a radius r in the middle half of the interval from Z⁵ to Z⁵ + Z⁴ has ρ(s) s² ≥
  1/10. The mean of the continuous density over a ball of radius a about a point at such a radius r is then at least
  (1/10)/(r + a)² (a step that is not formalized). The size of the region matters: over a ball of radius r^(19/20) the
  mean of the same density, times r², tends to 0 (`eqMean_wide_ball`), and the footnote does not fix the size. The stars
  themselves, their places and the mean as an operation on them are not formalized.

Not formalized here: whether a system of stars in equilibrium can have such a density, and everything else the paper
says of the Newtonian system (leg 48).
-/

namespace Einstein1917.Kosmologie

open Filter Topology
open Einstein1915.Nov4 (Pt)
open Einstein1915.Nov18 (rr)
open Einstein1916.Grundlage (lap3)

/-- pp. 142–143, "daß die mittlere Dichte ρ rascher als 1/r² … zu null herabsinken muß, damit φ im Unendlichen einem
Limes zustrebe", read as "a finite limit of φ requires ρ r² → 0", with footnote 1 read for stars of one mass and a
region of the mean of side r^(3/4): the conclusion fails for the continuous density `wideRho` with the radial field
`widePot K`, and for the mean of that density over such a region (for its mean over a ball of radius r^(19/20) the
conclusion holds: `eqMean_wide_ball`). No system of stars is formalized. For K > 0: (i) `widePot K` is C² for r > 0;
(ii) the radial field satisfies (1) with the density `wideRho` at every point off the centre; (iii) `wideRho` is
continuous and positive for r ≥ 0, the centre included; (iv) Gauss's law from the centre: for r > 0, r² times the
derivative of `widePot K` at r is K times the mass ∫₀^r 4πs² ρ(s) ds inside r, so there is no point mass at the centre;
(v) `widePot K` has a finite limit as r → ∞; (vi) ρ(r) → 0 as r → ∞; (vii) the shells: for n ≥ 1 and Z = e^{πn} − 1,
ρ(r) r² ≥ 1/10 for every r with Z⁵ + 1 ≤ r ≤ Z⁵ + Z⁴; (viii) hence ρ(r) r² does not tend to 0; (ix) ρ r² has no positive
lower bound for all large r (the density thins between the shells); (x) the region of the mean inside a shell: for n ≥
4, every s within r^(3/4) of an r with Z⁵ + Z⁴/4 ≤ r ≤ Z⁵ + 3Z⁴/4 has ρ(s) s² ≥ 1/10; (xi) for every mass m > 0 the
continuum estimate ρ(r) (r^(3/4))³/m of the number of stars in a cube of side r^(3/4) tends to infinity with r (at every
point of the region: `eqMean_count_region`); (xii) r^(3/4)/r → 0. -/
def EqShells143Mean : Prop :=
  ∀ K : ℝ, 0 < K →
    ContDiffOn ℝ 2 (widePot K) (Set.Ioi 0)
    ∧ (∀ x : Pt, rr x ≠ 0 → lap3 (fun z => widePot K (rr z)) x = 4 * Real.pi * K * wideRho (rr x))
    ∧ (ContinuousOn wideRho (Set.Ici 0) ∧ ∀ r : ℝ, 0 ≤ r → 0 < wideRho r)
    ∧ (∀ r : ℝ, 0 < r →
        r ^ 2 * deriv (widePot K) r = K * ∫ s in (0 : ℝ)..r, 4 * Real.pi * s ^ 2 * wideRho s)
    ∧ (∃ L : ℝ, Tendsto (widePot K) atTop (𝓝 L))
    ∧ Tendsto wideRho atTop (𝓝 0)
    ∧ (∀ n : ℕ, 1 ≤ n → ∀ r : ℝ, (Real.exp (Real.pi * n) - 1) ^ 5 + 1 ≤ r →
        r ≤ (Real.exp (Real.pi * n) - 1) ^ 5 + (Real.exp (Real.pi * n) - 1) ^ 4 → 1 / 10 ≤ wideRho r * r ^ 2)
    ∧ ¬ Tendsto (fun r => wideRho r * r ^ 2) atTop (𝓝 0)
    ∧ (∀ c : ℝ, 0 < c → ∀ R : ℝ, ∃ r : ℝ, R ≤ r ∧ wideRho r * r ^ 2 < c)
    ∧ (∀ n : ℕ, 4 ≤ n → ∀ r : ℝ,
        (Real.exp (Real.pi * n) - 1) ^ 5 + (Real.exp (Real.pi * n) - 1) ^ 4 / 4 ≤ r →
        r ≤ (Real.exp (Real.pi * n) - 1) ^ 5 + 3 * (Real.exp (Real.pi * n) - 1) ^ 4 / 4 →
        ∀ s : ℝ, |s - r| ≤ r ^ ((3 : ℝ) / 4) → 1 / 10 ≤ wideRho s * s ^ 2)
    ∧ (∀ m : ℝ, 0 < m → Tendsto (fun r => wideRho r * (r ^ ((3 : ℝ) / 4)) ^ 3 / m) atTop atTop)
    ∧ Tendsto (fun r : ℝ => r ^ ((3 : ℝ) / 4) / r) atTop (𝓝 0)

end Einstein1917.Kosmologie
