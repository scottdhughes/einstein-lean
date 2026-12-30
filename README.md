# Einstein's relativity papers, 1905–1918, in Lean 4

Fifteen of Einstein's papers on special and general relativity, worked through equation by equation in Lean 4 with
Mathlib: from *Zur Elektrodynamik bewegter Körper* and *E = mc²* (1905), through the four papers of November 1915 and *Die
Grundlage der allgemeinen Relativitätstheorie* (1916), to gravitational waves and the energy of the closed universe (1918).
A formula is stated as Einstein printed it, where the print is right, and proved, sometimes with an added hypothesis or in a
special case. Where the print is wrong, a corrected form is proved, or an example against the printed one. A separate list records
[102 errata and 45 deviations](docs/ERRATA-AND-DEVIATIONS.md), from wrong values to conventions that the print leaves unsaid; all
but one are in these papers.

Three examples:

- **Mercury (18 November 1915, p. 838).** If the cubic of Einstein's orbit equation (11) has the reciprocal nearest and
  farthest distances as roots, and `α/(a(1 − e²)) ≤ 1/8`, there is an orbit between them, and its perihelion advances per
  revolution by `3πα/(a(1 − e²))`, with an explicit bound on the error of that approximation (`AdvanceOfOrbit`).
- **Gravitational waves (1918, p. 164).** The printed formula (30) for the energy a system radiates has `ϰ/80π`. The
  value that follows from the paper's own energy expression (9) is `ϰ/40π`, twice as much. Both are derived (`Eq30`).
- **De Sitter's universe (1918, pp. 271–272).** Einstein held that the surface `r = πR/2` is a genuine singularity until the
  contrary is proved. Another choice of coordinates is regular there
  ([`docs/ERRATA-AND-DEVIATIONS.md`](docs/ERRATA-AND-DEVIATIONS.md)).

## What is in the library

| Part | Size | What it is |
|---|---|---|
| [Fifteen papers of Einstein, 1905–1918](#the-fifteen-papers-compared-with-the-first-prints) | 660 statements, and the 9 theorems of the *E = mc²* paper | The main part, about three quarters of the code. 602 of the statements come from a comparison, equation by equation, with the papers as first printed; 58 were added later (see *How to read a statement*, below). |
| [Eighteen further works, 1905–1975](#the-eighteen-further-works) | 114 statements | Selected results on later topics: Schwarzschild, Friedmann, Lemaître, Bell and CHSH, Oppenheimer–Snyder, Kerr, Hawking and others. Often narrower than the famous theorem of the work. |
| [Modern supplement](#modern-supplement-the-initial-singularity-of-robertsonwalker-universes) | 16 statements | The initial singularity of Robertson–Walker universes. From no historical paper, and not counted among the 774. |
| `EinsteinFormal/Core/` | 18 modules | Christoffel symbols, curvature and the Einstein tensor computed from a metric in coordinates, and a bridge to Mathlib's manifolds; and, in twelve modules, lemmas on polynomial changes of coordinates. |
| [EinsteinBench](benchmark/README.md) | 3 tracks | A benchmark made from the library: prove a statement, or judge whether a printed claim holds. |

Each of the 774 statements and each of the 16 of the supplement is proved by exactly one theorem, with no `sorry` and only
Lean's three standard axioms.

**How to read a statement of the fifteen papers.** Its docstring as a rule names the page, quotes the German where
there is a sentence to quote, and says what is stated: the formula as printed, the formula corrected, or the formula under a
hypothesis that the print leaves tacit. Approximations are stated as derivatives, with exact remainders or with explicit error
bounds; a few enter as hypotheses. Statements
marked unprinted go beyond the print. So do, wholly or in part, 19 statements added after the comparison (legs `20b`, `28b`,
`29b`, `38b`, `51c`, `59c`, `59d`, `59e`, and `59f`, added in `v2.6.0`). The nine added in `v2.3.0` (`Nov1915` legs `80`, `80b`, `80c`) state further claims of the
papers of November 1915: the display (3) of 4 November, and what the papers say in words, mostly on the covariance of the
field equations. Five more, added in `v2.4.0` (`Grundlage1916` legs `28c`, `30b`, `81`; `Energiesatz1918` leg `53c`) state claims that
two papers of 1916 and 1918 make in words. Seven more were added in `v2.7.0`: `Hamilton1916` leg `51d` (two statements) varies the
gravitational field and the matter functions together, `Nov1915` leg `80d` has coordinates with √−g = 1 (two statements on
sentences of 11 and 25 November 1915, and two unprinted, on one point), and leg `80e` (one, unprinted) shows that they can be
chosen so that every Γ vanishes at a given point. Two more were added in `v2.8.0`: `Hamilton1916` leg `51e` has the variational
principle (1) for a function linear in the second derivatives of the gravitational field, on a bounded region and with the
boundary conditions of p. 1112, and the case in which that function is formed from the curvature scalar. One more was added in
`v2.9.0`: `Hamilton1916` leg `51f`, the uniqueness of the curvature scalar that p. 1113 claims, up to a constant factor and an
additive constant. One more was added in `v2.10.0`: `Nov1915` leg `80f` (unprinted), on coordinates in which the first
derivatives of the g_μν and the second derivatives of det g vanish at a point, so that √−g is constant there to the second
order. In all of them the scalar G at the point is Σ_α ∂/∂x_α (Σ_β ∂g^{αβ}/∂x_β), and for the signature of
diag(−1, −1, −1, 1) every array of trace G is the array of the ∂/∂x_c (Σ_β ∂g^{αβ}/∂x_β) there in some of them. One more was added in
`v2.11.0`: `Nov1915` leg `80g` (unprinted), in which the first derivatives of the g_μν need not vanish. For the signature of
diag(−1, −1, −1, 1) and every array W there are coordinates in which, at the point, the first and second derivatives of
det g vanish, Σ_β ∂g^{αβ}/∂x_β = 0, and the ∂/∂x_c (Σ_β ∂g^{αβ}/∂x_β) are the array W, with no condition on its trace. Two more
were added in `v2.12.0`: `Elektrodynamik1905` leg `13b`, what p. 903 says of a moving body "von beliebiger Gestalt": for a
bounded body the Y- and Z-dimensions are those at rest and the X-dimension is √(1 − (v/V)²) times that at rest, smaller at the
greater speed if it is not 0; the collapse at v = V is read as a limit, the X-dimension tending to 0 as v → V from below; and
`Hamilton1916` leg `51g`, which joins legs `51e` and `51f`: for fields of the signature of diag(−1, −1, −1, 1), every invariant
that p. 1113 allows, as leg `51f` reads its conditions, is c times the curvature scalar plus a constant (the print has the
factor only), and if c ≠ 0 the variational principle holds if and only if the field equations (7), (8) of the curvature scalar
do, with a factor and a term in √−g that c and the constant fix. Two more were added in `v2.13.0`: `Nov1915` leg `80h` (both
unprinted) goes one order further than leg `80f`, in coordinates in which the first derivatives of the g_μν vanish at a point.
In all of them Σ_α ∂²/∂x_α∂x_c (Σ_μν g^{μν} Γ^α_μν) + Σ_μν g^{μν} ∂³ lg √−g/∂x_μ∂x_ν∂x_c = ∂G/∂x_c there. If g_μν = diag(−1, −1, −1, 1)
at the point, a change of coordinates that leaves the g_μν and their first and second derivatives there as they are can give the two
arrays of derivatives any values that have the symmetry of such derivatives and satisfy this equation. And for the signature of
diag(−1, −1, −1, 1) there are coordinates in which the first derivatives of the g_μν vanish at the point, √−g is constant to the third
order and Σ_μν g^{μν} Γ^α_μν = 0 to the second, if and only if G and its first derivatives vanish at the point. One more was added in
`v2.14.0`: `Hamilton1916` leg `51h` (unprinted), which extends the last statement to c = 0: the variational principle holds if and only if field
equations hold that are not divided by c. For c = 0 the first of them is ½ d √−g g_μν = ∂𝔐/∂g^{μν}, d being the constant. Eight more were added in `v2.19.0`, all unprinted, on the
coordinates of `Chart m`, defined in [`CHANGELOG.md`](CHANGELOG.md) under `v2.19.0`: new coordinates around a point, one-to-one and of class C^{m+1}, with a Jacobian
determinant that is not 0, such that at the point g_μν = diag(−1, −1, −1, 1), the first derivatives of the g_μν vanish, √−g is constant to the order m, and
Σ_μν g^{μν} Γ^α_μν = 0 to the order m − 1. The question is whether, for every metric of class C^m with this signature at the point, such coordinates exist
if and only if the curvature scalar G and its first derivatives vanish there. `Nov1915` leg `80i` (three statements) gives, for each m ≥ 4, a condition on
polynomials that suffices for a yes: one field of polynomials with two properties, or a field and a linear map that have them approximately, within
stated bounds. Such a field is given here for m = 4 only. Leg `80j` (five) shows that the answer is no for every m ≥ 23: in a family of metrics with 17515 real
coefficients, for all of which G and its first derivatives vanish at the origin, the coordinates exist at the origin only for a set of coefficients of measure 0.
This is no statement about each single metric: the constant metric, which belongs to the family, and a plane wave with a Riemann tensor that is not 0, which does not,
have them at the origin for every m. For the orders from 5 to 22 this library proves neither answer; the bounds known for the order 22 come from a separate computation outside Lean, which
is not part of this repository and which no statement here uses.

**What it is not.**

- It is not every line of the fifteen papers. Nearly all the displayed equations are stated, a few only in part or in a
  special case. Left out are, among others: the potentials in space as integrals over a
  general source (`Grundlage1916` leg `38b` has them for a homogeneous sphere, in the retarded case with a density that depends on
  the time); and physical interpretation. The headers
  of the files name the main omissions; they do not list everything that a paper says only in words.
- It is not a general theory of relativity on manifolds. Nearly everything is computed in coordinates, at a point or in one
  chart.
- It does not show that the physics is true. Physical assumptions enter as hypotheses, as they do in the papers.

## The fifteen papers compared with the first prints

| Paper | Lean directory | Namespace | Statements |
|---|---|---|---|
| *Zur Elektrodynamik bewegter Körper*, Annalen der Physik 17 (1905), 891–921 | `Elektrodynamik1905` | `Einstein1905.Elektrodynamik` | 71 |
| *Ist die Trägheit eines Körpers von seinem Energieinhalt abhängig?*, Annalen der Physik 18 (1905), 639–641 | `Traegheit1905.lean` | `Einstein1905.Traegheit` | 9 indexed theorems |
| *Über den Einfluß der Schwerkraft auf die Ausbreitung des Lichtes*, Annalen der Physik 35 (1911), 898–908 † | `Schwerkraft1911` | `Einstein1911.Schwerkraft` | 15 |
| *Zur allgemeinen Relativitätstheorie* (4 November 1915), Sitzungsberichte 1915, 778–786 | `Nov1915` | `Einstein1915.Nov4` | 36 |
| *Zur allgemeinen Relativitätstheorie, Nachtrag* (11 November 1915), 799–801 | `Nov1915` | `Einstein1915.Nov11` | 7 |
| *Erklärung der Perihelbewegung des Merkur aus der allgemeinen Relativitätstheorie* (18 November 1915), 831–839 | `Nov1915` | `Einstein1915.Nov18` | 41 |
| *Die Feldgleichungen der Gravitation* (25 November 1915), 844–847 | `Nov1915` | `Einstein1915.Nov25` | 34 |
| *Die Grundlage der allgemeinen Relativitätstheorie*, Annalen der Physik 49 (1916), 769–822 | `Grundlage1916` | `Einstein1916.Grundlage` | 267 |
| *Näherungsweise Integration der Feldgleichungen der Gravitation*, Sitzungsberichte 1916, 688–696 | `Naeherung1916` | `Einstein1916.Naeherung` | 33 |
| *Hamiltonsches Prinzip und allgemeine Relativitätstheorie*, Sitzungsberichte 1916, 1111–1116 † | `Hamilton1916` | `Einstein1916.Hamilton` | 21 |
| *Kosmologische Betrachtungen zur allgemeinen Relativitätstheorie*, Sitzungsberichte 1917, 142–152 | `Kosmologie1917` | `Einstein1917.Kosmologie` | 35 |
| *Über Gravitationswellen*, Sitzungsberichte 1918, 154–167 | `Gravitationswellen1918` | `Einstein1918.Gravitationswellen` | 52 |
| *Prinzipielles zur allgemeinen Relativitätstheorie*, Annalen der Physik 55 (1918), 241–244 † | `Prinzipielles1918` | `Einstein1918.Prinzipielles` | 7 |
| *Kritisches zu einer von Hrn. de Sitter gegebenen Lösung der Gravitationsgleichungen*, Sitzungsberichte 1918, 270–272 † | `DeSitter1918` | `Einstein1918.DeSitter` | 4 |
| *Der Energiesatz in der allgemeinen Relativitätstheorie*, Sitzungsberichte 1918, 448–459 † | `Energiesatz1918` | `Einstein1918.Energiesatz` | 37 |

The five papers marked † were added in release `v1.1`. The papers themselves are not included. Page numbers in the
docstrings of these directories refer to the first printings. CPAE in the docstrings is *The Collected Papers of
Albert Einstein* (Princeton University Press), cited by volume and document number; "the CPAE translation" is its
English translation supplement.

## The eighteen further works

These are selected results from two more of Einstein's 1905 papers and from later papers by Einstein and by other authors.
They are written in modern notation. Some agree with a displayed equation of the paper, others are derived from it or stand in
no print, and several are later than the paper their directory is named after. A directory name or an `Einstein<year>` namespace says where a statement is filed, not
who wrote the result. The statements of seventeen of these works were compared with the prints
([below](#comparison-of-the-further-works-with-the-prints)); the three of `KerrNewman1965` were not.

Read each row as the whole claim. "Computed from the metric" means that the curvature is computed in Lean from the
metric written in the definitions, through `EinsteinFormal/Core/`. "Supplied" means that a formula or a hypothesis is
written into the definition or the statement and is not derived.

| Work | Directory | Statements | What is stated, and what is not |
|---|---|---|---|
| Einstein, *Über einen die Erzeugung und Verwandlung des Lichtes betreffenden heuristischen Gesichtspunkt*, Annalen der Physik 17 (1905), 132–148 | `Lichtquanten1905` | 8 | The divergence of the Rayleigh–Jeans energy, the volume dependence of the entropy in Wien's regime, Stokes's rule and the photoelectric relation, each from supplied formulas; the step from φ(W₁W₂) = φ₁(W₁) + φ₂(W₂) to the logarithm (§ 5), for a φ that does not decrease; the mean energy quantum 3(R/N)T of Wien's formula (§ 6); Planck's formula for large T/ν and N from its constants (§ 2); W = (v/v₀)ⁿ for independent, uniformly distributed points, the entropy from it, and the gas law from an entropy of this form at every volume (§ 5). Not stated: the derivation of the density in § 1, the extremum argument of § 3, the numbers of § 8 and the ionization of gases (§ 9); the headers of `Statements64`, `Statements64b` and `Statements64c` name more. |
| Einstein, *Über die von der molekularkinetischen Theorie der Wärme geforderte Bewegung von in ruhenden Flüssigkeiten suspendierten Teilchen*, Annalen der Physik 17 (1905), 549–560 | `Brownsche1905` | 17 | The osmotic pressure p = (RT/V∗)(n/N) from the free energy, by B = J V∗ⁿ, if any two systems of equal small cells, one for each particle, have equal probabilities wherever they lie in V∗ and a wall moved outward changes only the limits of integration (§ 2), and, unprinted, the pressure, where J has a derivative, if the energy may depend on the position of the wall; the equilibrium of an outside force and the forces of the osmotic pressure, Kν − ∂p/∂x = 0, (1) of § 3, from δF = 0 for every virtual displacement of the particles, which is taken here to be zero at the two end planes (p. 554), and, unprinted, a free energy whose variation this is; for a continuous ν ≥ 0, δF = 0 for every such displacement if and only if this free energy is the least among all continuous densities ≥ 0 with the same number of particles; the diffusion coefficient from (1) and (2); the distribution of the particles at the time t + τ from the law φ(Δ) of their displacements, the expansion of f(x + Δ, t) in powers of Δ under the integral, and the diffusion equation (1) of § 4, with a bound of the error for one τ and exactly in the limit τ → 0 (pp. 557–558); the Gaussian solution for the diffusion from one point, and that no other f ≥ 0 meets the conditions, read as f(x, t) → 0 for t → 0 at each x ≠ 0 and ∫f dx = n for every t > 0, with ∂f/∂t continuous (p. 558); its normalization and second moment as Lebesgue integrals, and the root of the mean square of the total displacement, λ_x√3, if the displacement along each axis has the density found for the X-axis; N from λ_x, and the two values of λ_x on p. 559. Not stated: the derivation of the entropy of § 2, which the paper takes from earlier papers, and that the displacements counted from the places at t = 0 obey (1) too (p. 558). |
| Schwarzschild, *Über das Gravitationsfeld eines Massenpunktes nach der Einsteinschen Theorie* and *Über das Gravitationsfeld einer Kugel aus inkompressibler Flüssigkeit*, Sitzungsberichte 1916, 189–196 and 424–434 | `Schwarzschild1916` | 11 | The exterior metric, with its vacuum equations and Kretschmann scalar computed from the metric; the interior solution of uniform density with Schwarzschild's 9/8 limit. Later material: the ingoing Eddington–Finkelstein form (vacuum equations across `r = α`, and pointwise light-cone inequalities at and inside `r = α`), and the Kruskal–Szekeres map on regions I and II with its pullback identity. Not stated: the maximal extension, regions III and IV, the geodesic equation for the infall curve, trapped surfaces. At the surface of the sphere the metric values agree; only one component is matched in its derivative. |
| Reissner, *Über die Eigengravitation des elektrischen Feldes nach der Einsteinschen Theorie*, Annalen der Physik 50 (1916), 106–120; Nordström 1918; Jebsen 1921; Birkhoff 1923 | `ReissnerNordstrom1916` | 3 | The Reissner–Nordström metric with the Einstein–Maxwell equations computed from it, for all values of the two constants; the roots of `f` for `M > 0`, `Q ≠ 0`; and a vacuum reduction inside a supplied diagonal ansatz in the areal radius. Birkhoff's theorem for a general spherically symmetric metric is not stated. Nordström (1918) prints the solution and its two zeros (p. 1242); the curvature invariant and the bounds on the zeros are in neither print. |
| Friedmann, *Über die Krümmung des Raumes*, Z. Phys. 10 (1922), 377–386; Einstein's remark and note on it, Z. Phys. 11 (1922), 326 and 16 (1923), 228 | `Friedmann1922` | 8 | Friedmann's metric and field equations, the conservation law, the static and de Sitter cases, a cycloid solution, and a solution with `R′(0) ≠ 0` against the claim of Einstein's 1922 remark. |
| Lemaître, *Un Univers homogène de masse constante et de rayon croissant*, Ann. Soc. Sci. Bruxelles 47A (1927), 49–59; Eddington 1930 | `Lemaitre1927` | 5 | The field equations, energy conservation, the redshift for rays with a fixed value of `∫ dt/R`, the velocity–distance law as the limit of `z/d` for nearby sources, and, for dust with the `λ` and mass of the static solution, the sign of `R″` on either side of its radius. The instability of the static solution is not stated as a statement about solutions. |
| Robertson, *Relativistic Cosmology* (1933) and *Kinematics and World-Structure* (1935–1936); Walker 1937; Etherington 1933 | `FLRW1935` | 4 | For the supplied Robertson–Walker metric with any real `k`: the field equations, computed from the metric, are equivalent to the two Friedmann equations; pullback identities with supplied Jacobians; the redshift for rays with a fixed value of `∫ dt/a`; the range of `r` in which the metric is Lorentzian. The relation `d_L = (1+z)² d_A` holds for the closed forms by their definitions. Not stated: that the symmetry forces this metric, and Etherington's theorem for a general spacetime. |
| Einstein, Podolsky and Rosen, *Can Quantum-Mechanical Description of Physical Reality Be Considered Complete?*, Phys. Rev. 47 (1935), 777–780; Bohm 1951; Bell 1964; Clauser, Horne, Shimony and Holt 1969; Tsirelson 1980 | `EPR1935` | 10 | The singlet correlations in Bohm's spin form, as real 4×4 matrices; the CHSH bound 2 over any probability space, and Bell's three-angle inequality when the two response functions are perfectly anticorrelated (`B = −A`); the violation by the singlet, and the bound 2√2 for real unit vectors and spin directions in one plane; Mathlib's Tsirelson inequality for ordered ★-algebras; also, marked unprinted (leg `69c`), Cauchy's planar half-perimeter average `(1/4) ∫_0^{2π} (max − min) dθ` (`π/2` times the directional mean width) for two and three points (distance and triangle half-perimeter, unchanged when a fourth point lies on a side `[a, b]`), algebraic identities for two hand-entered `2×4` and `4×4` matrices, and the planar `ℓ¹` metric on the unit square against the midpoint and four-point parallelogram-defect identities in any real inner-product space. Of the 1935 paper itself, the equations of its two examples (leg `69d`): the plane wave (2) with (4)–(6); momentum and coordinate have no common eigenfunction, on tempered distributions; and (9)–(18) for two particles, with the integrals over `p` tested against Schwartz functions of `x₁` and of `x₂`. The general expansions (7), (8) are not stated, and the argument of the 1935 paper is not formalized. |
| Einstein and Rosen, *The Particle Problem in the General Theory of Relativity*, Phys. Rev. 48 (1935), 73–77; Kruskal 1960; Fuller and Wheeler 1962 | `EinsteinRosen1935` | 11 | The bridge metric, its vacuum equations for `u ≠ 0` computed from the metric, its pullback from the Kruskal form, the degeneracy at `u = 0`, and injectivity of the fixed-time slice maps. A light-cone lemma in the `(X, T)` plane: a curve with `abs X′ ≤ T′` that starts in `X > abs T` does not reach `X < −abs T`. That no causal curve of the metric crosses the bridge is not stated. The field equations without denominators (3a), `g²R_kl = 0`, at every point, `g = 0` included, for the metric (1) and for the bridge with `m > 0` (leg `76c`); and the combined field of § 3 (leg `76d`): the tensor (7), the equations (9), the solution (8), the bridge without mass (8a) and, unprinted, a bridge for every real mass, both for `ε ≠ 0`. Unprinted: with the usual sign of the energy tensor (note 4) the solution has a bridge at a zero of `g₄₄` for `m > 0` and `ε² < 2m²`, and for all other `m`, `ε` no change of `r` alone gives such a bridge at any `r > 0` (leg `76e`). The energy tensor that p. 74 gives for the metric (1a) is not stated; what the paper says about negative mass and in note 4 about every change of the variables is stated only for the cases that the docstrings name. |
| Tolman 1939; Oppenheimer and Volkoff, *On Massive Neutron Cores*, Phys. Rev. 55 (1939), 374–381; Buchdahl 1959 | `TOV1939` | 4 | The Tolman–Oppenheimer–Volkoff equations derived from the field equations of a static spherically symmetric perfect fluid; Schwarzschild's interior solution satisfies them; `2M/R < 8/9` for functions `m`, `ζ` under the statement's hypotheses, among them Buchdahl's identity, `m/r³` non-increasing, `ζ` continuous on `[0, R]`, the matching at the surface and `ζ(0) > 0`. The two parts are not joined into a statement about every fluid star. |
| Oppenheimer and Snyder, *On Continued Gravitational Contraction*, Phys. Rev. 56 (1939), 455–459 | `OppenheimerSnyder1939` | 3 | A closed dust interior in cycloid form (the paper itself treats the marginally bound case `f² = 1`, p. 457) satisfies the Friedmann identities; scalar identities at the boundary (mass, speed, one component of the extrinsic curvature, normalization); the surface reaches `r = 2M` in finite proper time, and `dt/dτ` diverges there. None of the three is printed in the paper, which matches the two sides by continuity (p. 458) and states the approach to `r = 2M` only as a limit (pp. 456, 459). No glued spacetime is built, and no event horizon or trapped surface is stated. |
| Arnowitt, Deser and Misner, *Dynamical Structure and Definition of Energy in General Relativity*, Phys. Rev. 116 (1959), 1322–1330, and *The Dynamics of General Relativity* (1962) | `ADM1959` | 3 | The lapse and shift form of a metric with constant coefficients, its determinant and inverse; algebra of the extrinsic curvature and momentum, and `−2 G_nn` for a diagonal homogeneous metric; identities for Painlevé–Gullstrand and Robertson–Walker slices with supplied extrinsic curvature. No action, Hamiltonian, Poisson bracket, evolution equation or energy is stated. |
| Weyl 1918; Penrose, *Asymptotic Properties of Fields and Space-Times*, Phys. Rev. Lett. 10 (1963), 66–68, and 1965 | `WeylPenrose1963` | 9 | The Weyl tensor: antisymmetry in its last two indices, vanishing traces, equality with the Riemann tensor in vacuum; it vanishes for the Robertson–Walker metric and has `C₀₃₀₃ = α/r³` for Schwarzschild. For Minkowski space the conformal pullback identity on the open diamond, `Ω = 0` with `∂_T Ω ≠ 0` on past and future null infinity, which are shown to be null; the coordinate map is one to one onto the points `r > 0`; outgoing and incoming radial rays end and begin on them, one for each point at fixed angles; the gradient of `Ω` vanishes at `I⁺`, `I⁻`, `I⁰`. Not stated: the axis `r = 0`, the topology of the boundary, and the other geodesics. |
| Kerr, *Gravitational Field of a Spinning Mass as an Example of Algebraically Special Metrics*, Phys. Rev. Lett. 11 (1963), 237–238; Boyer and Lindquist 1967 | `Kerr1963` | 4 | The Kerr metric in Boyer–Lindquist coordinates: determinant, inverse, the limits `a = 0` and `M = 0`, and the vacuum equations computed from the metric on the chart; the roots of `Δ` and bounds on the ergosurface; at `r₊` the vector `∂_t + Ω_H ∂_φ` is null; a timelike vector of negative Killing energy in the ergoregion. The Penrose process is not stated: the vector is not shown to be tangent to a geodesic, and the energy balance is arithmetic. |
| Penrose, *Gravitational Collapse and Space-Time Singularities*, Phys. Rev. Lett. 14 (1965), 57–59; Raychaudhuri 1955 | `Penrose1965` | 3 | The decomposition of `tr(B²)` for a real matrix; a comparison lemma for a real function with `θ′ ≤ −θ²/d`; the signs of the two supplied null expansions of round spheres in the Eddington–Finkelstein form. Penrose's singularity theorem is not stated: there is no incompleteness, energy condition or congruence in these statements. |
| Newman, Couch, Chinnapared, Exton, Prakash and Torrence, *Metric of a Rotating, Charged Mass*, J. Math. Phys. 6 (1965), 918–919 | `KerrNewman1965` | 3 | The Kerr–Newman metric in Boyer–Lindquist coordinates with its limits; the field as the exterior derivative of the potential, with both Maxwell equations; the Einstein–Maxwell equations, with curvature and stress tensor computed from the metric and the field. |
| Christodoulou and Ruffini 1971; Smarr 1973; Bardeen, Carter and Hawking 1973; Hawking 1971 and 1974 | `Hawking1974` | 5 | Identities among the closed-form horizon quantities of Kerr–Newman: the mass formulas of Christodoulou–Ruffini and Smarr, the differential of the mass formula (the form of the first law), a bound on the energy radiated when two Schwarzschild black holes merge, under the hypothesis that the area does not decrease, the temperature formula, and `κ = 0` at extremality; also (leg `71b`) the lower bound `4π√(Q⁴ + 4J²) ≤ A`, printed for `Q = 0` only, and, marked unprinted, the factorization `A² − 16π²(Q⁴ + 4J²) = 4MκA²`, the minimum of the mass over the area, the monotonicity of the Christodoulou–Ruffini mass on `A ≥ 4π√(Q⁴ + 4J²)`, and the change `4π δJ(2J + δJ)/A` of the squared mass under `J ↦ J + δJ`. The quantities are not computed from the metric, and the laws of black-hole mechanics are not proved. |
| Hawking, *Particle Creation by Black Holes*, Commun. Math. Phys. 43 (1975), 199–220 | `Hawking1975` | 3 | Identities for the Kruskal null coordinates; the occupation numbers that follow from a supplied normalization and a supplied Boltzmann ratio of the Bogoliubov coefficients; the Planck form with its two limits; the solution of a supplied law `dM/dt = −γ/M²`. No quantum field is defined, and the ratio is not derived. Of the 36 clauses 15 are in the paper wholly or in part, about half of them in words only; among the formulas are `κ = 1/4M` (p. 209), the step to its (2.29) in general and for the fraction 1 (pp. 210–211), and its fermion form (p. 211). |

The namespace of each directory is `Einstein<year>.<Name>` (for example `Einstein1963.Kerr`);
[`STATEMENTS.md`](STATEMENTS.md) lists them. The release in which each directory was added is in
[`CHANGELOG.md`](CHANGELOG.md).

### Modern supplement: the initial singularity of Robertson–Walker universes

`FLRWSingularity` (legs `79`, `79b`, `79c`, namespace `EinsteinFormal.FLRWSingularity`, 16 statements) is a modern statement about the
metric of `FLRW1935`, for every spatial curvature `k`. The scale factor is assumed `C²` and positive only after the
initial time `tb`, so matter and radiation universes, whose expansion rate is unbounded there, are included. For an
expanding universe that satisfies the field equations with `ρ + 3p ≥ 0`:

- the past is no longer than `1/H₀`, and neither is the proper time along any past-directed timelike curve in the chart;
  the affine length of past-directed null geodesics in the chart is bounded by their initial data: with `τ` the time at which
  the geodesic starts and `E = a(τ)·|dt/ds|` there, it is at most `a(τ)²/(2 a′(τ) E)`, and a universe with `a = t` attains this;
- if the deceleration parameter is at least `q ≥ 0` along the geodesic, the bound is `a(τ)²/((2 + q) a′(τ) E)`, and the scale
  factor along a geodesic whose length is close to it is close to that of a universe with constant deceleration parameter `q`.
  For every `q > 0` such a universe attains the bound;
- if also `ρ(t₀) > 0` and `a → 0` at `tb`, the density and `R_{abcd} R^{abcd}` are unbounded along every such curve on
  which `t → tb`, and the comoving timelike geodesics are incomplete to the past: they have proper time at most `1/H₀`
  and no end point, in any larger space, at which `R_{abcd} R^{abcd}` is still continuous;
- a radiation universe for every `k` and the flat dust universe satisfy all the hypotheses; the empty Milne universe and
  the de Sitter universe show that `ρ(t₀) > 0` and `ρ + 3p ≥ 0` cannot be dropped.

What is not stated: `a → 0` is a hypothesis, proved for the two examples only; the statements hold in one coordinate
chart; incompleteness is stated for the comoving geodesics only; and whether the spacetime can be extended in some other
way is left open. This is not the Hawking or the Penrose singularity theorem.

### Comparison of the further works with the prints

**Citations in these directories.** For `v2.0.1` the titles, page numbers, section numbers and equation numbers that
the docstrings cite were checked against page images of the following prints, and the wrong ones were corrected
([`CHANGELOG.md`](CHANGELOG.md) lists them): Einstein's two 1905 papers; Schwarzschild's two 1916 papers; Reissner
1916, Nordström 1918 and the title page of Jebsen 1921; Friedmann 1922 with Einstein's remark and note;
Lemaître 1927; Einstein, Podolsky and Rosen 1935, Bell 1964, and Clauser, Horne, Shimony and Holt 1969; Einstein and
Rosen 1935; Oppenheimer and Snyder 1939; Weyl 1918; Penrose 1963 and 1965. Robertson 1935–1936 (parts I and II) and
Tolman 1939 were read in part; for `v2.0.5`, Robertson 1933, the three parts of Robertson 1935–1936, Walker 1937 and
Etherington 1933 were read in full. Hawking 1975 was read for `v2.0.3`, whose two corrected citations are in
[`CHANGELOG.md`](CHANGELOG.md), and Christodoulou 1970 for `v2.0.5`. For `v2.0.6` the sources named in `EPR1935`,
`EinsteinRosen1935`, `TOV1939`, `ADM1959`, `WeylPenrose1963`, `Kerr1963`, `Penrose1965` and `Hawking1974` were read, and
the later sources of the horizon coordinates in `Schwarzschild1916` (Eddington 1924, Finkelstein 1958, Kruskal 1960,
Szekeres 1960), with these exceptions: of Bohm 1951 only pp. 611–623 were read, of Penrose's 1965 paper in the
*Proceedings of the Royal Society* only pp. 178–187, and Gullstrand 1922 and Hawking and Ellis 1973 were not read. The
source of `KerrNewman1965` was not read.

For `v2.0.2` the statements themselves were compared with the prints for six directories:
`Lichtquanten1905`, `Brownsche1905`, `Schwarzschild1916`, `Friedmann1922`, `Lemaitre1927` and
`OppenheimerSnyder1939` (the table below and [`docs/PRINT-COMPARISON.md`](docs/PRINT-COMPARISON.md)); for `v2.0.4`, those
of `ReissnerNordstrom1916` (with Jebsen 1921 and chapter XV of Birkhoff 1923) and `Hawking1975`; for `v2.0.5`, those of
`FLRW1935` (with Robertson 1933). For `v2.0.6` the statements of the eight directories named above were compared with
the sources read; the docstrings give the result, and the table below does not count them. The statements of
`KerrNewman1965` are still not compared with the print.

For `v2.0.7` the 253 clauses that the table then had were compared with the printed pages a second time. The clauses on the horizon
coordinates in `Schwarzschild1916` were compared with the later papers that print them, where the first comparison had used
Schwarzschild's two papers only, and some clauses of `Friedmann1922` and `Lemaitre1927` with Lemaître 1927 and Eddington
1930. The verdicts of 65 clauses changed, 60 of them from "not in print"; [`CHANGELOG.md`](CHANGELOG.md) gives the reasons.

For `v2.0.8` the same was done for the 29 statements of the eight directories compared for `v2.0.6`. `ADM1959` was compared
in addition with Schwarzschild 1916, Walker 1937 (p. 121) and Robertson 1933 (pp. 63–66, 83 and 84), and `Penrose1965` with
Eddington 1924, Finkelstein 1958 and Oppenheimer and Snyder 1939. 27 docstrings changed, in most of them because a clause
called unprinted is in print.

For `v2.1.1` the same was done for the four statements added in `v2.1.0`. In `Hawking1974` leg `71b` the area bounds
are printed for `Q = 0` only, as the ceiling of `EqSmarrAndChristodoulouRuffini` is, and the mass formula in its
expanded form is Smarr's (p. 71); the bounds with charge, the factorizations, the minimum over the area and the
monotonicity are not printed as stated. The clauses of `EPR1935` leg `69c` are in none of the prints of that directory. The docstrings of
both legs also name the 2026 manuscripts whose setting the legs follow; no result of those manuscripts is formalized.

For `v2.3.0` the six statements added in `WeylPenrose1963` leg `78b` were compared with Penrose 1963 and pp. 178–187 of
Penrose 1965, not with Weyl 1918; the docstrings say which clauses are printed.

The three statements added in `v2.12.0` (`Lichtquanten1905` leg `64b`, `Brownsche1905` leg `65b`) were compared with the printed
pages once, when they were added; the table counts their twelve clauses. The same holds for the three added in `v2.13.0`
(`Lichtquanten1905` leg `64c`, `Brownsche1905` leg `65c`), with sixteen clauses, for the three added in `v2.14.0`
(`Brownsche1905` leg `65d`), with seventeen, for the four added in `v2.15.0` (`Brownsche1905` leg `65e`), with twenty-one, and for the five added in `v2.16.0`
(`Brownsche1905` legs `65f`, `65g`), with twenty-three.

The nine statements added in `v2.17.0` (`EinsteinRosen1935` legs `76c`, `76d` and `EPR1935` leg `69d`) were compared with the two papers of 1935 once, when
they were added; the docstrings say which clauses are not printed, and the table does not count them. The statement added in `v2.18.0`
(`EinsteinRosen1935` leg `76e`) is unprinted.

Each statement was split into clauses (its conjuncts, and the two directions of an equivalence). A clause counts as
printed only where the page states it in words or in a display; a clause that follows from the printed text by a
computation counts as not in the print. What counts as notation, and what as a special case of a printed formula, is said
in the introduction of [`docs/PRINT-COMPARISON.md`](docs/PRINT-COMPARISON.md). The comparison also found citations and descriptions that the check of
`v2.0.1` had passed; they are corrected in `v2.0.2` ([`CHANGELOG.md`](CHANGELOG.md)).

| Directory | Statements | Clauses | Same | Special case | Generalization | Weaker | Stronger | Differs | Added hypothesis | Not in print | Print wrong |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| `Lichtquanten1905` | 8 | 33 | 12 | 0 | 0 | 2 | 1 | 0 | 7 | 9 | 2 |
| `Brownsche1905` | 17 | 75 | 16 | 0 | 4 | 1 | 0 | 0 | 12 | 42 | 0 |
| `Schwarzschild1916` | 11 | 62 | 20 | 2 | 14 | 5 | 2 | 0 | 1 | 18 | 0 |
| `ReissnerNordstrom1916` | 3 | 33 | 5 | 10 | 1 | 2 | 0 | 0 | 3 | 12 | 0 |
| `Friedmann1922` | 8 | 25 | 7 | 5 | 0 | 1 | 1 | 0 | 0 | 9 | 2 |
| `Lemaitre1927` | 5 | 14 | 8 | 3 | 0 | 1 | 0 | 0 | 0 | 2 | 0 |
| `FLRW1935` | 4 | 31 | 6 | 1 | 3 | 0 | 0 | 1 | 0 | 20 | 0 |
| `OppenheimerSnyder1939` | 3 | 33 | 0 | 0 | 0 | 0 | 0 | 2 | 0 | 31 | 0 |
| `Hawking1975` | 3 | 36 | 8 | 2 | 0 | 2 | 3 | 0 | 0 | 21 | 0 |
| **Total** | **62** | **342** | **82** | **23** | **22** | **14** | **7** | **3** | **23** | **164** | **4** |

"Print wrong" is, in two clauses, one step of Einstein's 1922 remark on Friedmann's paper, which he withdrew in 1923, and, in two
clauses of `Lichtquanten1905` leg `64c`, the exponent of α on p. 136, which does not give the N of p. 137 with the values of the gas
constant and the speed of light, and a factor T missing in the footnote on p. 142. The clauses not in the print are mostly consequences that the papers do not draw (determinants, inverses,
Jacobians, curvature scalars, converses) or material that those papers do not have, such as the closed interior that
`OppenheimerSnyder1939` uses where the paper has `f² = 1`, and the Kruskal coordinates of `Hawking1975`.

## Layout

Each directory under `EinsteinFormal/` is split into numbered legs. A leg is one group of files with the same number:
`StatementsN.lean` (the statements, each a `def X : Prop` with a docstring), `ProofsN.lean` (each statement proved by
one `theorem x : X`) and, where the leg needs new definitions, `DefsN.lean`. The first leg of `Nov1915` has no number
(`Defs.lean`, `Statements.lean`, `Proofs.lean`). A letter after the number (`Statements53b.lean`, `Proofs58a.lean`)
marks a further file of the same leg. To read a result, open the statement in the `Statements` file; its proof is in
the `Proofs` file with the same number. [`STATEMENTS.md`](STATEMENTS.md) lists every statement with its theorem, file
and the start of its docstring.

`EinsteinFormal/Core/` holds 18 modules. Five hold general tools for the later directories: coordinate curvature
(`CoordinateGR`), linearized gravity (`LinearizedGR`), a bridge to the definitions of the fifteen papers
(`PaperBridge`), a bridge to Mathlib's manifolds (`ManifoldBridge`), and conversions between index orders and
signature conventions, with the behaviour of curvature under a change of coordinates (`Interop`); a sixth, `ArithCongr`, is a small
tactic used in proofs. The other twelve were written for `Nov1915` legs `80i` and `80j` and import nothing from the directories of the papers. Several lemmas
in them can be used on their own; [`CHANGELOG.md`](CHANGELOG.md) lists some under `v2.19.0`. The library has no dependency other than Mathlib.

## Building and checking

Toolchain: Lean `v4.37.1` (`lean-toolchain`) and Mathlib `v4.37.1` (commit
`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`, pinned in `lake-manifest.json`). With
[elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get                    # download Mathlib's prebuilt files
lake build
python3 scripts/lean_audit.py --lean
```

`scripts/lean_audit.py` (Python 3 standard library only) checks, from the text of the files, that each statement has
exactly one theorem declared for it and that `STATEMENTS.md` is up to date. With `--lean` it also runs `lake build`,
has Lean check each of the 790 theorems against its statement (`example : X := x`), and runs
[`scripts/Axioms.lean`](scripts/Axioms.lean), which collects the axioms of every declaration in the library. The
result is that every declaration depends only on `propext`, `Classical.choice` and `Quot.sound`; there is no `sorry`.

[`scripts/verify_kernels.py`](scripts/verify_kernels.py) extends that audit: it checks that `EinsteinFormal.lean`
reaches every `.lean` module under `EinsteinFormal/`, checks source hygiene outside comments and strings, typechecks
the zero-`Proofs*` external bridge [`bridges/InteropAndCHSHBridge.lean`](bridges/InteropAndCHSHBridge.lean) through
`CoreM`, verifies [`ComparatorChallenges/`](ComparatorChallenges/README.md) and [`formalization.yaml`](formalization.yaml)
(`v0.4`), and (when the external checkers are installed) checks the 783 theorems and the 16 of the supplement through Lean `v4.37.1` (`CoreM`
`Prop` type pairing + `scripts/Axioms.lean`), Rust `nanoda-check` (`nanoda_bin 0.4.31`), and Rocq-extracted OCaml
`con-leche --verified` (plus missing-name, malformed-NDJSON, and schema-valid ill-typed NDJSON kernel mutants), and
replays 8 theorems across 6 modules through Lean's own kernel in Wolfram `LeanLink` `KernelCheck`, with positive and bad-proof
string-import controls (`docs/MULTI_KERNEL_AUDIT.json`); `KernelCheck` is a second route to Lean's kernel, not an
independent kernel. The external checkers are not distributed with this repository: `nanoda-check` (a wrapper that
exports the declarations and runs the [nanoda](https://github.com/ammkrn/nanoda_lib) kernel on them),
[`con-leche`](https://github.com/leanprover/con-leche), and a Wolfram Engine with the `LeanLink` paclet and a runner
script, given by `--leanlink-root` and `--wolfram-local`. `LeanLink` must be built for the Lean version of this
repository: a build for another version, even `v4.37.0`, cannot read its files. `--skip-external` runs the part that needs only Lean.

These checks show that each statement is proved. They do not show that a statement says what its docstring or this
README says; for 602 statements of the fifteen papers that was the comparison with the prints, for nine of the eighteen further works it
is [`docs/PRINT-COMPARISON.md`](docs/PRINT-COMPARISON.md), for eight more the comparison reported in their docstrings,
and for `KerrNewman1965` the table above.

## Errata and deviations

A Lean theorem cannot prove a false formula, so where the print has a misprint or an argument slip, or leaves a premise
or a convention unstated, the Lean statement departs from it.
[`docs/ERRATA-AND-DEVIATIONS.md`](docs/ERRATA-AND-DEVIATIONS.md) lists every such place found, with the declarations
that state it where there are any: 102 errata (misprints, and claims false in a case they cover) and 45
deviations (a premise the paper does not give or gives elsewhere, a convention left unstated, a derivation
omitted, a point of wording, or a notation that is correct as written).
Slips in German words and equation numbering are not counted.

| Paper | Errata | Deviations |
|---|---|---|
| Zur Elektrodynamik bewegter Körper (1905) | 9 | 9 |
| Ist die Trägheit eines Körpers von seinem Energieinhalt abhängig? (1905) | 0 | 0 |
| Über den Einfluß der Schwerkraft auf die Ausbreitung des Lichtes (1911) † | 0 | 0 |
| Zur allgemeinen Relativitätstheorie (4 November 1915) | 6 | 1 |
| Nachtrag (11 November 1915) | 1 | 2 |
| Erklärung der Perihelbewegung des Merkur (18 November 1915) | 11 | 2 |
| Die Feldgleichungen der Gravitation (25 November 1915) | 0 | 0 |
| Die Grundlage der allgemeinen Relativitätstheorie (1916) | 29 | 11 |
| Näherungsweise Integration der Feldgleichungen der Gravitation (1916) | 17 | 2 |
| Hamiltonsches Prinzip und allgemeine Relativitätstheorie (1916) † | 5 | 0 |
| Kosmologische Betrachtungen zur allgemeinen Relativitätstheorie (1917) | 2 | 8 |
| Über Gravitationswellen (1918) | 14 | 4 |
| Prinzipielles zur allgemeinen Relativitätstheorie (1918) † | 1 | 1 |
| Kritisches zu einer von Hrn. de Sitter gegebenen Lösung der Gravitationsgleichungen (1918) † | 3 | 0 |
| Der Energiesatz in der allgemeinen Relativitätstheorie (1918) † | 3 | 5 |
| **The fifteen papers** | **101** | **45** |
| Einstein's remark on Friedmann's paper (1922) | 1 | not compared |
| Nine further works, statements compared in [`docs/PRINT-COMPARISON.md`](docs/PRINT-COMPARISON.md) | not listed | not listed |
| Eight further works, statements compared for `v2.0.6` and `v2.0.8` (the four added in `v2.1.0` for `v2.1.1`; the six added in `v2.3.0` with it), result in the docstrings | not listed | not listed |
| Newman et al. 1965 (`KerrNewman1965`) | not compared | not compared |
| **Total** | **102** | **45** |

The ten papers of release `v1.0` account for 89 errata and 39 deviations (release `v1.0` listed 40 deviations; one
entry is withdrawn, see the record's last section), and the five papers marked † for 12 and 6. The one entry outside
the fifteen papers is the claim of Einstein's 1922 remark on Friedmann's paper. For seventeen of the eighteen further
works the statements were compared with the prints, nine in `docs/PRINT-COMPARISON.md` and eight in their
docstrings; that comparison records where a statement departs from the print and lists no misprints
("not listed"). The statements of `KerrNewman1965` were not compared. Neither "not listed" nor "not compared" is a
finding that those prints are free of misprints.

Three of the entries:

- *Näherungsweise Integration* (1916), p. 695: the mean radiation over all directions, ⅔ ΣJ⃛², is not fixed by the two
  reasons the paper gives for it. The mean of (20) is (7 ΣJ⃛² + (ΣJ⃛_αα)²)/15 (both without the factor
  ϰ/64π²R² of (20)), and the total (21) exceeds the total of
  that mean by ϰ/80π [ΣJ⃛² − ⅓ (ΣJ⃛_αα)²], which for ϰ > 0 is positive unless J⃛ is a multiple of the identity
  (`EqMean695`, `EqTotal695`).
- *Näherungsweise Integration* (1916), Nachtrag, p. 696: the claim that the ten equations of the plane-wave Ansatz
  with √g = 1 (to first order, Σ α_αα = 0) leave only α₂₂, α₃₃ and α₂₃ is false; the wave types a, b and c also survive. It holds for a representative modulo those three
  coordinate waves, or with α_μ4 = 0 added (`EqTen696`, `nachtrag_representative`, `nachtrag_gauge4`).
- *Die Grundlage* (1916), p. 819, (70a): α = ϰM/4π, where the print has ϰM/8π; stated for the field of a homogeneous
  sphere outside it (`EqAlpha70a`).

## Web explorer and benchmark

- **Explorer.** [`scripts/build_site.py`](scripts/build_site.py) generates a static page that lists the statements
  with their Lean text, the errata and deviations, and the dependencies between directories. It is published at
  <https://scottdhughes.github.io/einstein-lean/>; to build it locally run
  `python3 scripts/build_site.py --out _site --verify`.
- **EinsteinBench (`v2.19.0`).** [`benchmark/`](benchmark/README.md) exports three sets of records from the library:
  the 783 statements and theorems as proving targets; the 147 entries of the record as refereeing items; and 88
  short passages for blind refereeing (44 controls and 44 with a planted or recorded defect). The 88 passages are
  English paraphrases written for the benchmark from 13 of the works (1905–1922). They are not quotations of the
  prints. The directory also holds a schema, a grader that checks submitted proofs with Lean
  ([`scripts/grade_benchmark.py`](scripts/grade_benchmark.py)), a harness for model runs
  ([`scripts/eval_llm.py`](scripts/eval_llm.py)), reference baselines and archived model runs; see
  [`benchmark/BASELINES.md`](benchmark/BASELINES.md).

## License

Apache License 2.0; see [`LICENSE`](LICENSE). Copyright 2026 Scott D. Hughes.
