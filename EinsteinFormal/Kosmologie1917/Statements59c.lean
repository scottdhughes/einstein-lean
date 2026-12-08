import EinsteinFormal.Kosmologie1917.Defs59c

/-!
# Statements: *Kosmologische Betrachtungen zur allgemeinen Relativitätstheorie* (1917), § 1, pp. 142–143, leg 59c

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1917, 142–152. The sentence of
pp. 142–143 and footnote 1 of p. 143: "Dann folgt aus der Poissonschen Gleichung, daß die mittlere Dichte ρ rascher als
1/r² mit wachsender Entfernung r vom Mittelpunkt zu null herabsinken muß, damit φ im Unendlichen einem Limes zustrebe¹"
and footnote 1, "ρ ist die mittlere Dichte der Materie, gebildet für einen Raum, der groß ist gegenüber der Distanz
benachbarter Fixsterne, aber klein gegenüber den Abmessungen des ganzen Sternsystems."

Why a third statement. Legs 59 and 59b constructed continuous densities `shellRho` and `wideRho`, leaving the stars
themselves, their positions, and the discrete local average of footnote 1 unformalized. Here `shellStars m n` gives an
explicit discrete system of point stars of equal positive mass `m` arranged in cubic-lattice shells at radii `2^(15n)`
of thickness `2^(12n)`.

Readings, stated once:
* The stars are the union over `n ≥ 1` of the finite sets `shellStars m n ⊆ ℝ³`, each star carrying mass `m > 0`.
* The averaging region of footnote 1 is the closed cube `cube3 x (starA n)` of side `a = 2^(11n)` centred at `x`, with
  exact discrete mean density `cubeMean m n x a = m · #(stars in cube) / a³`. Clause (iv) proves that for every `x` in
  the middle half of shell `n` (`n` large), no star of any other shell enters the cube, so `cubeStars m n x a` is the
  exact intersection of the entire infinite star system with the cube.
* "damit φ im Unendlichen einem Limes zustrebe" is verified in two independent ways: (vi) the exact 3D discrete
  Newtonian potential `starPot3D K m x = −K ∑_{n} ∑_{p ∈ shellStars m n} m / ‖x − p‖` is summable at every point off the
  stars and tends to 0 as `‖x‖ → ∞` outside excluded balls of radius `2^n` around stars in shell `n` (whose radius is a
  vanishing fraction `2^(−9n) / m^(1/3) → 0` of the local inter-star spacing `starH m n`); and (vii) the radial Gauss
  potential `starGaussPot K m r = K ∫₁^r starCumMass m s / s² ds` of the discrete cumulative mass distribution tends to
  a finite limit as `r → ∞`.
* Scale sensitivity (clause (v)): over wider cubes of side `starB n = 2^(14n)` (still small against `starR n`), the
  exact discrete mean density times `‖x‖²` tends to 0.

Not formalized here: whether such a discrete system of stars can persist in dynamical equilibrium (the paper's
equilibrium discussion comes later in § 1, after the Poisson-equation sentence of pp. 142–143).
-/

set_option autoImplicit false

namespace Einstein1917.Kosmologie

open Filter Topology

/-- pp. 142–143 and footnote 1 of p. 143: an explicit discrete system of point stars of equal mass `m > 0` refuting the
unqualified implication "finite potential limit at infinity ⇒ local mean density ρ satisfies ρ r² → 0" at the averaging
scale `starA n = 2^(11n)`, while illustrating scale sensitivity at `starB n = 2^(14n)`. For every `K > 0` and `m > 0`:
(i) the shells `shellStars m n` are pairwise disjoint and the exact cumulative stellar mass `starCumMass m r` tends to
`+∞` as `r → ∞`;
(ii) distinct stars in shell `n ≥ 1` have Euclidean separation at least `starH m n`;
(iii) footnote 1's scale conditions hold for `starA n`: `starA n / starH m n → +∞` and `starA n / starR n → 0`;
(iv) there exists `N₀` such that for all `n ≥ N₀` and every `x : Pt3` in the middle half of shell `n`
(`starR n + starW n / 4 ≤ norm3 x ≤ starR n + 3 * starW n / 4`), no star of any other shell `k ≠ n` lies in
`cube3 x (starA n)`, the cube contains at least `(starA n / starH m n − 1)³` stars, and the exact discrete mean density
satisfies `cubeMean m n x (starA n) * (norm3 x)² ≥ 1 / 2`;
(v) over the wider averaging cube `starB n` (`starB n / starR n → 0`), for `n ≥ 4` no star of any other shell lies in
`cube3 x (starB n)` for `x` in the middle half of shell `n`, and `cubeMean m n (x n) (starB n) * (norm3 (x n))² → 0`
for every sequence `x n` in the middle half of shell `n`;
(vi) the exact 3D discrete Newtonian potential `starPot3D K m x` is shell-summable at every point `x` not coinciding with
a star, and tends to `0` as `norm3 x → ∞` on the complement of the excluded balls `dist3 x p < 2^n` around stars in
shell `n ≥ 1`;
(vii) the radial Gauss potential `starGaussPot K m r` of the exact discrete cumulative mass tends to a finite limit as
`r → ∞`. -/
def EqStars143 : Prop :=
  ∀ K m : ℝ, 0 < K → 0 < m →
    (∀ n₁ n₂ : ℕ, n₁ ≠ n₂ → Disjoint (shellStars m n₁) (shellStars m n₂))
    ∧ Tendsto (starCumMass m) atTop atTop
    ∧ (∀ n : ℕ, 1 ≤ n → ∀ p ∈ shellStars m n, ∀ q ∈ shellStars m n, p ≠ q → starH m n ≤ dist3 p q)
    ∧ Tendsto (fun n => starA n / starH m n) atTop atTop
    ∧ Tendsto (fun n => starA n / starR n) atTop (𝓝 0)
    ∧ (∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → ∀ x : Pt3,
        starR n + starW n / 4 ≤ norm3 x → norm3 x ≤ starR n + 3 * starW n / 4 →
          (∀ k : ℕ, k ≠ n → ∀ p ∈ shellStars m k, p ∉ cube3 x (starA n))
          ∧ (starA n / starH m n - 1) ^ 3 ≤ ((cubeStars m n x (starA n)).card : ℝ)
          ∧ 1 / 2 ≤ cubeMean m n x (starA n) * norm3 x ^ 2)
    ∧ (Tendsto (fun n => starB n / starR n) atTop (𝓝 0)
        ∧ (∀ n : ℕ, 4 ≤ n → ∀ x : Pt3,
            starR n + starW n / 4 ≤ norm3 x → norm3 x ≤ starR n + 3 * starW n / 4 →
              ∀ k : ℕ, k ≠ n → ∀ p ∈ shellStars m k, p ∉ cube3 x (starB n))
        ∧ ∀ x : ℕ → Pt3,
            (∀ n : ℕ, starR n + starW n / 4 ≤ norm3 (x n) ∧ norm3 (x n) ≤ starR n + 3 * starW n / 4) →
              Tendsto (fun n => cubeMean m n (x n) (starB n) * norm3 (x n) ^ 2) atTop (𝓝 0))
    ∧ ((∀ x : Pt3, (∀ n : ℕ, x ∉ shellStars m n) → Summable (fun n => shellPotTerm K m n x))
        ∧ ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, ∀ x : Pt3, R₀ ≤ norm3 x →
            (∀ n : ℕ, 1 ≤ n → ∀ p ∈ shellStars m n, (2 : ℝ) ^ n ≤ dist3 x p) →
              |starPot3D K m x| < ε)
    ∧ (∃ L : ℝ, Tendsto (starGaussPot K m) atTop (𝓝 L))

end Einstein1917.Kosmologie
