# Releases

One entry per release: what was added, by directory and leg. Counts are `Prop` statements; the nine theorems of the
*E = mc²* paper are counted separately throughout. What each statement says, and what it does not, is in its
docstring and in the scope section of the [README](README.md).

| Release | Statements | What changed |
|---|---:|---|
| `v1.0` | 526 | Ten papers of Einstein (1905–1918): the displayed equations, compared with the first prints. |
| `v1.1` | 600 | Five more papers of Einstein (1911–1918), marked † in the README (74 statements). No Lean file of the ten papers changed. |
| `v1.2` | 602 | Two statements on one sentence of the 1917 paper, pp. 142–143 (`Kosmologie1917` legs `59`, `59b`). |
| `v1.2.1` | 602 | Wording only (README, statement index, record). No Lean file changed. |
| `v1.3.0` | 620 | `Kosmologie1917` leg `59c` (a discrete system of point stars for the same sentence); nine statements in `Nov1915` leg `20b` and `Grundlage1916` legs `29b`, `38b`; `EinsteinFormal/Core/` (four modules); `Friedmann1922` leg `60` (eight statements). |
| `v1.4.0` | 645 | `Grundlage1916` leg `28b`; `Kosmologie1917` leg `59d`; `Hamilton1916` leg `51c`; `Schwarzschild1916` legs `61`, `62`; `Lemaitre1927` leg `63`; `Lichtquanten1905` leg `64`; `Brownsche1905` leg `65`. |
| `v1.5.0` | 651 | `Schwarzschild1916` leg `61b`; `ReissnerNordstrom1916` leg `66`; `scripts/eval_llm.py`. |
| `v1.6.0` | 661 | `Kerr1963` leg `67`; `OppenheimerSnyder1939` leg `68`; `EPR1935` leg `69`. |
| `v1.7.0` | 670 | `Penrose1965` leg `70`; `Hawking1974` leg `71`; `KerrNewman1965` leg `72`. |
| `v1.8.0` | 679 | `Hawking1975` leg `73`; `FLRW1935` leg `74`; `TOV1939` leg `75`; `Core/ManifoldBridge`, `Core/Interop`. |
| `v1.9.0` | 688 | `EinsteinRosen1935` leg `76`; `ADM1959` leg `77`; `WeylPenrose1963` leg `78`; JSON Schema for the benchmark files. |
| `v2.0.0` | 696 | `Kosmologie1917` leg `59e`; `Schwarzschild1916` leg `61c`; `EPR1935` leg `69b`; `FLRW1935` leg `74b`; `TOV1939` leg `75b`; `EinsteinRosen1935` leg `76b`; curvature pullback in `Core/Interop`; benchmark Track 3. |
| `v2.0.1` | 696 | Corrections to wording, titles and citations. No Lean statement or proof changed. The benchmark files are exported again as `v2.0.1`. See below. |
| `v2.0.2` | 696 | The statements of six further directories compared with the prints, clause by clause ([`docs/PRINT-COMPARISON.md`](docs/PRINT-COMPARISON.md)); docstrings corrected to match. No Lean statement or proof changed. The benchmark files are exported again as `v2.0.2`. See below. |
| `v2.0.3` | 696 | Docstrings of `ReissnerNordstrom1916` and `Hawking1975` and a comment of `WeylPenrose1963` corrected. No Lean statement or proof changed. The benchmark files are exported again as `v2.0.3`. See below. |
| `v2.0.4` | 696 | The statements of `ReissnerNordstrom1916` and `Hawking1975` compared with the prints, clause by clause ([`docs/PRINT-COMPARISON.md`](docs/PRINT-COMPARISON.md)); docstrings corrected to match, and one date in `Hawking1974`. No Lean statement or proof changed. The benchmark files are exported again as `v2.0.4`. See below. |
| `v2.0.5` | 696 | The statements of `FLRW1935` compared with the prints, clause by clause ([`docs/PRINT-COMPARISON.md`](docs/PRINT-COMPARISON.md)), with Robertson's 1933 report added to its sources; docstrings of `FLRW1935` and `Kerr1963` corrected to match. No Lean statement or proof changed. The benchmark files are exported again as `v2.0.5`. See below. |
| `v2.0.6` | 696 | The statements of eight further directories compared with the prints, the result given in their docstrings; the docstrings of the horizon coordinates in `Schwarzschild1916` name their later sources. No Lean statement or proof changed. The benchmark files are exported again as `v2.0.6`. See below. |
| `v2.0.7` | 696 | The nine tables of [`docs/PRINT-COMPARISON.md`](docs/PRINT-COMPARISON.md) compared with the printed pages a second time: 65 of the 253 verdicts corrected, most of them clauses marked "not in print" that are printed; docstrings corrected to match. No Lean statement or proof changed. The benchmark files are exported again as `v2.0.7`. See below. |
| `v2.0.8` | 696 | The 29 statements of the eight directories compared for `v2.0.6` compared with the printed pages a second time; 27 docstrings corrected, in most of them because a clause called unprinted is in print. No Lean statement or proof changed. The benchmark files are exported again as `v2.0.8`. See below. |
| `v2.1.0` | 700 | `EPR1935` leg `69c` and `Hawking1974` leg `71b` (four statements); `scripts/verify_kernels.py`, `ComparatorChallenges/`, `formalization.yaml` (`v0.4`), `bridges/InteropAndCHSHBridge.lean`, and `--proving-strategy decompose` / `--referee-mode balanced` in `scripts/eval_llm.py`. See below. |
| `v2.1.1` | 700 | The four statements of `v2.1.0` compared with the prints; their docstrings corrected, and the description of the kernel checks. No Lean statement or proof changed. The benchmark files are exported again as `v2.1.1`. See below. |
| `v2.2.0` | 700 + 10 | `FLRWSingularity` leg `79`, a modern supplement of ten statements on the initial singularity of Robertson–Walker universes, counted separately from the 700; Lean and Mathlib `v4.37.1`. No earlier statement changed. The benchmark files are exported again as `v2.2.0`. See below. |
| `v2.3.0` | 715 + 13 | `Nov1915` legs `80`, `80b`, `80c` (nine statements on further claims of the November 1915 papers, mostly on covariance); `WeylPenrose1963` leg `78b` (six); `FLRWSingularity` leg `79b` (three, in the supplement). File headers name more of what is left out. No earlier statement changed. The benchmark files are exported again as `v2.3.0`. See below. |
| `v2.4.0` | 720 + 13 | `Grundlage1916` legs `28c`, `30b`, `81` (four statements) and `Energiesatz1918` leg `53c` (one) on claims that the papers of 1916 and 1918 make in words. File headers name more of what is left out. No earlier statement changed. The benchmark files are exported again as `v2.4.0`. See below. |
| `v2.5.0` | 720 + 16 | `FLRWSingularity` leg `79c` (three statements, in the supplement) on the scale factor along past null geodesics. No earlier statement changed. The benchmark files are exported again as `v2.5.0`. See below. |
| `v2.6.0` | 721 + 16 | `Kosmologie1917` leg `59f` (one statement: near every point the projection of the sphere to the elliptic space is a homeomorphism). Descriptions corrected in 18 files and in the README. No earlier statement changed. The benchmark files are exported again as `v2.6.0`. See below. |
| `v2.7.0` | 728 + 16 | `Hamilton1916` leg `51d` (two statements: the gravitational field and the matter functions varied together), `Nov1915` leg `80d` (four: coordinates with √−g = 1) and leg `80e` (one: such coordinates with every Γ zero at a point). No earlier statement changed. The benchmark files are exported again as `v2.7.0`. See below. |
| `v2.8.0` | 730 + 16 | `Hamilton1916` leg `51e` (two statements: the variational principle (1) for a function linear in the second derivatives of the gravitational field, and the case of the curvature scalar). No earlier statement changed. The benchmark files are exported again as `v2.8.0`. See below. |
| `v2.9.0` | 731 + 16 | `Hamilton1916` leg `51f` (one statement: the uniqueness of the curvature scalar, p. 1113). No earlier statement changed. The benchmark files are exported again as `v2.9.0`. See below. |
| `v2.10.0` | 732 + 16 | `Nov1915` leg `80f` (one statement, unprinted: the scalar G in coordinates with √−g constant to the second order at a point). No earlier statement changed. The benchmark files are exported again as `v2.10.0`. See below. |
| `v2.11.0` | 733 + 16 | `Nov1915` leg `80g` (one statement, unprinted: coordinates with √−g constant to the second order and Σ_β ∂g^{αβ}/∂x_β = 0 at a point, the first derivatives of the sum prescribed). No earlier statement changed. The benchmark files are exported again as `v2.11.0`. See below. |
| `v2.12.0` | 738 + 16 | `Elektrodynamik1905` leg `13b` (one statement: a moving body of any shape), `Lichtquanten1905` leg `64b` (two: Boltzmann's logarithm, the mean energy quantum), `Brownsche1905` leg `65b` (one: the root of the mean square of the total displacement), `Hamilton1916` leg `51g` (one: the field equations (7), (8) for the invariants of p. 1113). File headers name more of what is left out. No earlier statement changed. The benchmark files are exported again as `v2.12.0`. See below. |
| `v2.13.0` | 743 + 16 | `Nov1915` leg `80h` (two statements, unprinted: √−g to the third order at a point where the first derivatives of the g_μν vanish), `Lichtquanten1905` leg `64c` (two: N from the constants of Planck's formula, the gas law), `Brownsche1905` leg `65c` (one: N from λ_x). No earlier statement changed. The benchmark files are exported again as `v2.13.0`. See below. |
| `v2.14.0` | 747 + 16 | `Brownsche1905` leg `65d` (three statements: the osmotic pressure from the molecular theory of heat, § 2; one of them unprinted), `Hamilton1916` leg `51h` (one, unprinted: the field equations for every invariant of p. 1113, a constant one included). No earlier statement changed. The benchmark files are exported again as `v2.14.0`. See below. |
| `v2.15.0` | 751 + 16 | `Brownsche1905` leg `65e` (four statements: the equilibrium condition (1) of § 3 from the variation of the free energy, and the diffusion coefficient from this and (2); two of them unprinted). No earlier statement changed. The benchmark files are exported again as `v2.15.0`. See below. |
| `v2.16.0` | 756 + 16 | `Brownsche1905` legs `65f` (four statements: the diffusion equation of § 4 from the law φ(Δ) of the displacements; one of them unprinted) and `65g` (one: the diffusion from one point, with the uniqueness of the solution, p. 558). No earlier statement changed. The benchmark files are exported again as `v2.16.0`. See below. |
| `v2.17.0` | 765 + 16 | `EinsteinRosen1935` legs `76c` (three statements: the field equations without denominators (3a), also where g = 0) and `76d` (three: the combined field of § 3 and the charged bridge), `EPR1935` leg `69d` (three: the wave functions of the 1935 paper). No earlier statement changed. The benchmark files are exported again as `v2.17.0`. See below. |
| `v2.18.0` | 766 + 16 | `EinsteinRosen1935` leg `76e` (one statement, unprinted: for which m and ε the solution of note 4, with the usual sign of T_ik, has a bridge at a zero of g₄₄). No earlier statement changed. The benchmark files are exported again as `v2.18.0`. See below. |
| `v2.19.0` | 774 + 16 | For each m ≥ 4, `Nov1915` leg `80i` (three statements, unprinted) gives a condition on polynomials that suffices for `ChartIff m`, defined below. Leg `80j` (five, unprinted) shows that for every m ≥ 23 there are metrics for which G and its first derivatives vanish at a point and the coordinates of `Chart m`, defined below, do not exist there. Twelve modules in `EinsteinFormal/Core/`. No earlier statement changed. The benchmark files are exported again as `v2.19.0`. See below. |

## `v2.19.0`

Eight statements, all unprinted, that continue `Nov1915` leg `80h`. Write η = diag(−1, −1, −1, 1) and G = Σ_μν g^{μν} G_μν, the curvature scalar.
`Chart m` asks for new coordinates around a point (one-to-one, of class C^{m+1}, with a Jacobian determinant that is not 0) for which the following holds at
this point: g_μν = η, the first derivatives of the g_μν vanish, √−g is constant to the order m, and Σ_μν g^{μν} Γ^α_μν = 0 to the order m − 1. `ChartIff m`
says: for every metric of class C^m on an open set, with g_μν = g_νμ and g < 0 there, and every point of the set at which it has the signature of η, these
coordinates exist if and only if G and its first derivatives vanish at the point.

- `Nov1915` leg `80i`, a criterion. B^{μν} is a constant symmetric array of the signature of η or of −η (`Sig B`). A field V = (V¹, …, V⁴) of real polynomials in four
  variables is residual if it has no terms of degree less than 3, Σ_i ∂_i V^i = 0, and Σ_ij B^{ij} ∂_i∂_j V^k = 0 for every k. `pairing B V W` = Σ_ijkl B^{ij} ∂_i∂_l V^k ∂_j∂_k W^l.
  - `ChartStage`: let n ≥ 2. If for some such B there is a residual V such that (a) `pairing B V V` has no terms of the degrees 2, …, n, and (b) for every polynomial p
    there is a residual W with `pairing B V W` = p in these degrees, then `ChartIff (n + 2)` holds.
  - `ChartStageApprox`: let n ≥ 2, and let π be a linear map from the polynomials to a complete real normed space Y such that π p = 0 only if p has no terms of the
    degrees 2, …, n. Write Q(V, W) = π(`pairing B V W`). Let V₀ be a residual field, S a linear map from Y to the residual fields, and r, ε, K, R real numbers,
    ε, K, R ≥ 0, with ‖Q(V₀, V₀)‖ ≤ r, ‖y − 2Q(V₀, S y)‖ ≤ ε‖y‖ and ‖Q(S y, S z)‖ ≤ K‖y‖‖z‖ for all y, z in Y. If r + εR + KR² ≤ R and ε + 2KR < 1, then
    `ChartIff (n + 2)` holds.
  - `ChartStageFour`: `ChartIff 4`, with no hypothesis on polynomials.
- `Nov1915` leg `80j`, a limit. `confG c` is the metric e^{2u} η, u the polynomial with terms of the degrees 4, …, 23 only and the 17515 coefficients c.
  - `ConfJet`: for every c the g_μν have derivatives of every order and g < 0 everywhere, and at the origin g_μν = η, and the first derivatives of the g_μν, G and the first
    derivatives of G vanish.
  - `ChartRare`: for every m ≥ 23 the c for which the coordinates of `Chart m` exist at the origin form a set of Lebesgue measure 0 in ℝ^17515.
  - `ChartIffNot`: so `ChartIff m` is false for every m ≥ 23. `FieldNone`: so for n ≥ 21 no residual field, for any B with `Sig B`, satisfies both (a) and (b).
  - `ChartExact`: some metrics do have the coordinates of `Chart m` at the origin for every m. Two are named: the constant metric η, which is `confG 0`, and the plane wave
    ds² = dx₄² − dx₁² − dx₂² − dx₃² + (x₁² − x₂²)(dx₃ − dx₄)², which is not in the family and whose Riemann tensor is not 0 at the origin.
- What Lean proves and what it does not. `ChartStage` and `ChartStageApprox` are proved for every n ≥ 2 as implications: their conditions are hypotheses. A field that satisfies (a) and (b)
  is given in this library for n = 2 only, that is for m = 4, and no numbers r, ε, K, R are given in it for any n. For n = 20, that is for m = 22, such numbers
  come from a separate computation in exact integers and fractions outside Lean. That certificate is verified separately, it is not part of the repository, and no statement or proof here uses
  it. For m = 5, …, 22 no theorem here states `ChartIff m` or its negation.
- Several lemmas in `EinsteinFormal/Core/` can be used on their own, among them:
  - `QuadraticFixedPoint`, `exists_zero_of_approx_right_inverse`: let Q be a symmetric bilinear map from a real vector space U to a complete real normed space Y, v₀ in U, and S a linear map from Y
    to U, with r, ε, K, R and the inequalities as in `ChartStageApprox`. Then there is a v = v₀ + S y with ‖y‖ ≤ R and Q(v, v) = 0, and every z in Y is Q(v, S w) for some w in Y.
  - `WaveLift`, for symmetric arrays G and B with BG = 1, in three or more variables (finitely many) over a field of characteristic 0; □ = Σ_ij B^{ij} ∂_i∂_j. `proj` is a projection of the
    homogeneous fields W of a given degree onto those with Σ_i ∂_i W^i = 0 and □W^k = 0 for every k (`dv_proj`, `box_proj`, `proj_eq_self`). `exists_dv_box_iff`: for w homogeneous of degree n + 1
    and T^k homogeneous of degree n, a field U, homogeneous of degree n + 2, with Σ_i ∂_i U^i = w and □U^k = T^k for every k exists if and only if □w = Σ_k ∂_k T^k.
  - `ChartPolynomial`, `exists_chart_polynomial`: from a residual field with (a) and (b), a polynomial change of the four coordinates with a prescribed Jacobian determinant to the order n + 2 and a
    prescribed second-order equation to the order n + 1, under conditions on the lowest terms of the data that the docstring lists.
  - `FlatJet`, `exists_taylor`: for a real function f of finitely many real variables that is of class C^n at x, a polynomial p of degree at most n such that f(y) − p(y − x) and all its partial
    derivatives up to the order n vanish at x.
  - `PolyImage`, `volume_zero_of_adjoin`: if on a set T in ℝ^d all d coordinates are polynomials in the same k real functions on T, and k < d, then T has Lebesgue measure 0.
- The 147 entries of the errata record are unchanged.
- Benchmark: 783 targets (8 new), and the same 147 findings and 88 passages.

## `v2.18.0`

One statement on note 4 of the paper of Einstein and Rosen (1935), p. 77. With "the usual sign for T_ik", that is with (7) itself in (4), the solution is φ₄ = ε/r,
ds² = −dr²/f − r²(dθ² + sin²θ dφ²) + f dt² with f = 1 − 2m/r + ε²/2r².

- `EinsteinRosen1935` leg `76e`, `EqUsualSignBridge1935`. All clauses are unprinted.
  - For m > 0 and ε² < 2m², r = r₊ + u² with r₊ = m + (m² − ε²/2)^½ gives a bridge: the g_μν and φ₄ are regular functions of u and θ, and the field equations with this
    sign, written without denominators, hold at every point, also for u = 0, where g₄₄ and g vanish.
  - For m ≤ 0, and for ε² > 2m², f has no zero for r > 0.
  - For m > 0 and ε² = 2m², f has a double zero at r = m, and there is no such bridge: if r = ρ(u) is differentiable near u = 0, f = 0 at u = 0, and the new g₁₁ is
    continuous at u = 0, then ρ is constant near u = 0.
  - Only changes of r alone are treated, and only places where g₄₄ = 0. Other coordinate transformations are not treated.
- The bridge lemmas that the proofs of legs `76d` and `76e` share are in `Bridge76d.lean` and hold for both signs. The statements of leg `76d` are the same.

## `v2.17.0`

The equations of two papers of 1935: Einstein and Rosen on the particle problem, and Einstein, Podolsky and Rosen on quantum mechanics.

- `EinsteinRosen1935` leg `76c` has the field equations without denominators, (3a), R\*_kl = g²R_kl = 0 (pp. 74–75).
  - `EqClearedRicci1935` (p. 74): for metrics with continuous second derivatives R\*_kl is one polynomial in the g_μν and their first and second derivatives, and
    R\*_kl = g²R_kl where g ≠ 0. Unprinted: if g = 0 at a point, points with g ≠ 0 lie in every neighbourhood of it, and R_kl = 0 at all such points near it, then
    R\*_kl = 0 there too. Unprinted: (3a) is a condition where g = 0 as well; ds² = −dx₁² − dx₂² − dx₃² + x₁dx₄² has g = 0 and R\*₁₁ ≠ 0 at x₁ = 0.
  - `EqHomogeneousField1935` (pp. 74–75): the metric (1), ds² = −dx₁² − dx₂² − dx₃² + α²x₁²dx₄² with α ≠ 0, satisfies (2) and (3) for x₁ ≠ 0 and (3a) at every point; the
    transformation of note 1.
  - `EqBridgeField1935` (p. 75): the bridge (5a) with m > 0 satisfies (3a) at every point, also for u = 0. The sentence that no bridge corresponds to a negative mass is
    stated for the substitution u² = r − 2m only.
- `EinsteinRosen1935` leg `76d` has the combined field of § 3 (pp. 76–77).
  - `EqElectricEnergyTensor1935`: in the special theory of relativity T₄⁴ of (7) is half the sum of the squares of the six φ_ik, i < k. For symmetric g_ik with g ≠ 0, in
    four dimensions, T_α^α = 0. For metrics with continuous second derivatives and g ≠ 0, the left sides of (9) are g² times those of the equations with denominators.
  - `EqChargedSolution1935`: the solution (8) satisfies (6), and (4) with the negative of (7), where r ≠ 0, g₄₄ ≠ 0 and sin θ ≠ 0. Note 4: with (7) itself, +ε² stands in place of −ε².
    The note adds that then no solution free from singularities is obtained by a transformation of the coordinates. This is not formalized; the statement has
    g₄₄ > 0 for r > 0 and g₄₄ → ∞ for r → 0, if 2m² < ε².
  - `EqChargedBridge1935`, for ε ≠ 0: with m = 0 and r = (u² + ε²/2)^½, (8) becomes (8a) for u ≠ 0, and (8a) satisfies (9) at every point, also for u = 0. Unprinted: for
    every real m, r = r₀ + u² with r₀ = m + (m² + ε²/2)^½ gives such a bridge.
- `EPR1935` leg `69d` has the wave functions of the 1935 paper, for h > 0. The criterion of reality, the condition of completeness, the change of the state by a measurement and the
  conclusion of the paper are not formalized, and the general expansions (7), (8) are not stated.
  - `EqPlaneWave1935` (p. 778): (4), (5) and (6) for the state (2).
  - `EqNoCommonEigenfunction1935` (p. 778): that the precise knowledge of one of two quantities precludes that of the other if AB ≠ BA is stated for momentum and coordinate only. The
    states are tempered distributions, which the print does not say. The functions (2) are eigenfunctions of the momentum, the functions δ(x₁ − x) of the coordinate, and no
    distribution other than 0 satisfies both eigenvalue equations.
  - `EqEPRExample1935` (pp. 779–780): (9)–(18). The integrals over p in (9) and (16) do not converge as they stand; (9) is integrated against products f(x₁)g(x₂) of Schwartz
    functions and (16) against g(x₂), which the print does not say.
- The nine statements were compared with the two papers when they were added, and their docstrings say which clauses are not printed. The 147 entries of the errata record are unchanged.
- Benchmark: 774 targets (9 new), and the same 147 findings and 88 passages.

## `v2.16.0`

- `Brownsche1905` leg `65f` has the argument of § 4, pp. 556–558. The displacements Δ in the time τ have a law φ ≥ 0 with ∫φ(Δ)dΔ = 1 and φ(Δ) = φ(−Δ).
  - `EqJumpStep1905` (p. 557): if the displacement of a particle is independent of its place, the number of particles in a measurable set B at the time t + τ is
    ∫_B (∫f(x + Δ, t)φ(Δ)dΔ) dx, where the number is n times the probability for one particle. Unprinted: without φ(Δ) = φ(−Δ), f(x − Δ, t) stands in place of f(x + Δ, t).
  - `EqJumpExpansion1905` (p. 557): let φ(Δ) = 0 for |Δ| > δ. The integrals ∫Δᵏφ(Δ)dΔ are 0 for odd k. If g(x + Δ) is the sum of its Taylor series at x for
    |Δ| < r, with some r > δ, the series may be integrated term by term against φ, and the first, third, fifth etc. terms alone give ∫g(x + Δ)φ(Δ)dΔ.
    Unprinted: ∫Δ^(2j+2)φ(Δ)dΔ ≤ δ²∫Δ^(2j)φ(Δ)dΔ.
  - `EqDiffusionFromJumps1905` (pp. 557–558): from f(x, t + τ) = ∫f(x + Δ, t)φ(Δ)dΔ to (1), ∂f/∂t = D ∂²f/∂x², with D = (1/τ)∫(Δ²/2)φ(Δ)dΔ. For one τ, and φ(Δ) = 0 for
    |Δ| > δ, the two sides of (1) differ by at most Aτ/2 + BDδ²/12, where A bounds |∂²f/∂t²| from t to t + τ and B bounds |∂⁴f/∂x⁴| from x − δ to x + δ; this bound is unprinted.
    For laws φ_τ with ∫Δ²φ_τ(Δ)dΔ finite, (1) holds exactly at x and t if the equation for f(x, t + τ) holds for all small τ > 0 and, for τ → 0,
    (1/τ)∫(Δ²/2)φ_τ(Δ)dΔ → D and the part of (1/τ)∫Δ²φ_τ(Δ)dΔ from |Δ| > δ tends to 0 for each δ > 0; f(·, t) is measurable, bounded, and twice continuously
    differentiable at x, and f(x, ·) is differentiable at t. The print has one τ, «sehr klein». Unprinted: for D > 0, the normal density
    with the mean 0 and the variance 2Dτ is such a φ_τ, and with it the f(x, t) of p. 558 satisfies the equation for f(x, t + τ) for all t, τ > 0.
  - `EqManyJumps1905` (unprinted): for independent displacements with the same law φ, ∫Δ²φ(Δ)dΔ finite, D > 0 and the mean square of the sum of m of them is 2D·mτ,
    without use of (1). For m → ∞, with φ and τ fixed, the sum divided by √(mτ) has in the limit the normal distribution with the variance 2D.
- `Brownsche1905` leg `65g`, `EqPointSource1905` (p. 558), has the problem of the diffusion from one point, for n > 0 and D > 0. The conditions «für x ≷ 0 und t = 0» are read as
  f(x, t) → 0 for t → 0 at each x ≠ 0, and ∫f(x, t)dx = n for every t > 0. The printed f(x, t) = (n/√(4πD))·exp(−x²/(4Dt))/√t meets them and (1), and it is the only f ≥ 0
  with ∂f/∂t continuous for t > 0 that does. Unprinted: with the conditions read in this way f ≥ 0 cannot be left out, since (1 + x/t) times the printed f meets them and (1) too.
- [`docs/PRINT-COMPARISON.md`](docs/PRINT-COMPARISON.md): the five statements of legs `65f` and `65g`, twenty-three clauses, fourteen of them not in the print. The 147 entries of the
  errata record are unchanged.
- Benchmark: 765 targets (5 new), and the same 147 findings and 88 passages.

## `v2.15.0`

- `Brownsche1905` leg `65e` has the argument of § 3, p. 554, for the equilibrium of particles under a force K(x) between the planes x = 0 and x = l. K and the
  number ν of particles per unit volume are continuous. A virtual displacement δx is continuously differentiable and zero at the two planes; the print does
  not say that it is zero there.
  - `EqForceBalance1905` (p. 554): if ν has a derivative at every x between the planes, and ∂ν/∂x is integrable, the two printed forms of δS agree for every
    virtual displacement. If δF = δE − TδS = 0 for every virtual displacement,
    then ν has a derivative and (1) holds at every x between the planes: −Kν + (RT/N)∂ν/∂x = 0, or Kν − ∂p/∂x = 0 with p = (RT/N)ν. It is enough that
    δF = 0 for every smooth δx that vanishes near the planes. The converse, for a ν that has a derivative, is proved too; it is unprinted. Also
    unprinted: δF = 0 for every continuously differentiable δx, zero at the planes or not, if and only if ν = 0 from x = 0 to x = l, so that there are no particles.
  - `EqDiffusionForce1905` (pp. 554–555): let δF = 0 for every virtual displacement, let K ≠ 0 at some x between the planes and ν ≠ 0 at some x between them. Then (2) holds at
    every x between the planes if and only if D = (RT/N) · 1/(6πkP). `EqStokesEinstein1905` of leg `65` has (1) as a hypothesis, at one point with ∂ν/∂x ≠ 0.
  - `EqDisplacedColumn1905` (unprinted): the printed δE and the first printed form of δS are the derivatives, at ε = 0, of E = −∫₀ˡ (∫₀ˣ K) ν dx and S = −(R/N)∫₀ˡ ν lg ν dx (with 0 lg 0 = 0) when the
    substance at x is moved to x + ε δx(x) and every layer keeps its particles. For small ε, S changes by (R/N)∫₀ˡ ν lg(1 + ε ∂δx/∂x) dx. The term
    −(RT/N) n lg V∗ of F in § 2, applied to each layer, gives the same change of S at fixed T.
  - `EqColumnMinimum1905` (unprinted): for a continuous ν ≥ 0, δF = 0 for every virtual displacement if and only if ν(x) = ν(0) exp((N/(RT))∫₀ˣ K) for all x from
    0 to l, and if and only if F = E − TS is the least among all continuous densities ≥ 0 with the same number of particles. No other of them then has this F.
- [`docs/PRINT-COMPARISON.md`](docs/PRINT-COMPARISON.md): the four statements of leg `65e`, twenty-one clauses, seventeen of them not in the print. The 147 entries of the
  errata record are unchanged.
- Benchmark: 760 targets (4 new), and the same 147 findings and 88 passages.

## `v2.14.0`

- `Brownsche1905` leg `65d` has the argument of § 2, pp. 551–553, for the osmotic pressure; the expression for the entropy is supplied. The state of the system is (p₁, …, p_l), B is ∫e^(−EN/(RT)) dp₁…dp_l over the admissible states
  with all n centres of gravity in V∗, and dB is the same integral with each centre in its own small cell.
  - `EqEqualCells1905` (p. 553): if the positions of the particles are independent and each is uniformly distributed over V∗, any two systems of
    cells in V∗, one cell for each particle, that differ only in position have the same probability dB/B. The converse is proved too; it is unprinted. Its
    hypothesis is this equality for all systems of cells with edges below some δ > 0, of every such size and at any two places in V∗, and not for the cells
    of one fixed partition only.
  - `EqOsmotic1905` (pp. 551–553): F = −(RT/N) lg B from the printed entropy. Let the wall be moved outward, so that the volumes V∗ lie one inside the
    other, and let it change only the limits of integration. If in each V∗ any two systems of cells, with edges below some δ > 0, that differ only in position have the same probability, then dB = dx₁dy₁…dz_n · J with
    one J for all of them, B = J V∗ⁿ, F = −(RT/N){lg J + n lg V∗} and p = −∂F/∂V∗ = (RT/V∗)(n/N) = (RT/N)ν.
  - `EqOsmoticWall1905` (unprinted): the energy and the other conditions may depend on the position of the wall. The same condition at each
    position gives dB = dx₁dy₁…dz_n · J(V∗) and B = J(V∗) V∗ⁿ, and where J has a derivative −∂F/∂V∗ = (RT/N)(n/V∗ + J′/J). On an interval J is constant if and
    only if dB is the same for every two positions of the wall and all cells inside both, and if and only if J has a derivative and −∂F/∂V∗ = (RT/N)ν everywhere. The print says that J does not
    depend on the position of the wall (p. 552).
  - `wall_energy`, an example: the centres of gravity are the only state variables, V∗ is a box, and the energy is c·V∗ for every state. The condition on the
    probabilities holds at every position of the wall, and the pressure is (RT/N)ν − c.
- `Hamilton1916` leg `51h`, `EqInvariantActionAll` (unprinted): leg `51g` has the field equations for the invariants c · G + d of p. 1113 if c ≠ 0. Here they
  are not divided by c, and for every c the variational principle holds if and only if these equations hold: −c times the left side of (7), plus ½ d √−g g_μν, is
  ∂𝔐/∂g^{μν}, with (8). For c = 0 the first is
  ½ d √−g g_μν = ∂𝔐/∂g^{μν}, without derivatives of the g_μν; if also 𝔐 = 0 and d ≠ 0 it has no solution (`volume_vacuum`).
- [`docs/PRINT-COMPARISON.md`](docs/PRINT-COMPARISON.md): the three statements of leg `65d`, seventeen clauses. The 147 entries of the errata record are unchanged.
- Benchmark: 756 targets (4 new), and the same 147 findings and 88 passages.

## `v2.13.0`

- `Nov1915` leg `80h` (unprinted) goes one order further than leg `80f`. The coordinates are those in which the first derivatives of the
  g_μν vanish at a point; the metric is of class C³.
  - `CoordThird`: in all of them Σ_α ∂²/∂x_α∂x_c (Σ_μν g^{μν} Γ^α_μν) + Σ_μν g^{μν} ∂³ lg √−g/∂x_μ∂x_ν∂x_c = ∂G/∂x_c at the point (Γ^σ_μν = −{μν, σ}).
    If g_μν = diag(−1, −1, −1, 1) there, arrays of third derivatives of lg √−g and of second derivatives of Σ_μν g^{μν} Γ^α_μν occur in
    coordinates x' with ∂x_μ/∂x'_ν = δ_μν at the point and the same first and second derivatives of the g_μν there if and only if they have
    the symmetry of such derivatives and satisfy this equation.
  - `CoordThirdFlat`: for the signature of diag(−1, −1, −1, 1), there are coordinates with g_μν = diag(−1, −1, −1, 1) and vanishing first
    derivatives of the g_μν at the point in which √−g is constant there to the third order and Σ_μν g^{μν} Γ^α_μν = 0 to the second order, if
    and only if G and its first derivatives vanish at the point.
  - `quartic_forms`: for a cubic form f and quadratic forms H_a with Σ_i ε_i ∂²f/∂x_i² = Σ_a ∂H_a/∂x_a there are homogeneous forms q_a of the
    fourth degree with Σ_a ∂q_a/∂x_a = f and Σ_i ε_i ∂²q_a/∂x_i² = H_a. `solve_quartic` has the same for the coefficients, where the condition
    is also shown to be necessary.
  - `coordThird_flrw`: for ds² = −(1 + t³)(dx₁² + dx₂² + dx₃²) + dt² at the origin, G = 0 and ∂G/∂t = 18, so the coordinates of leg `80f` with W = 0
    exist there and those of `CoordThirdFlat` do not.
- `Lichtquanten1905` leg `64c`:
  - `EqAvogadroPlanck1905` (pp. 136–137): the ratio of Planck's formula to (α/β) ν² T tends to 1 as T/ν → ∞; its ratio to the
    density of § 1 tends to 1 if and only if (R/N)(8π/L³) = α/β, that is N = (β/α)(8πR/L³); and N = 6,17·10²³, 1/N = 1,62·10⁻²⁴, rounded to
    three figures. For the numbers R = 8,31·10⁷ and L = 3·10¹⁰ are supplied, and α is 6,10·10⁻⁵⁷; p. 136 prints the exponent −56, which gives
    6,17·10²² with the same R and L (`avogadro_printed_alpha`).
  - `EqGasLaw1905` (pp. 141–142): W = (v/v₀)ⁿ for n independent points, each uniformly distributed over the whole region of volume v₀,
    and a part of it of volume v; (R/N) lg W = R(n/N) lg(v/v₀) for v > 0; and, for S − S₀ of this form at every volume and constant T and E, pv = R(n/N)T from
    −d(E − TS) = p dv. The last member of the first display of the footnote lacks the factor T (`gas_footnote_printed`).
- `Brownsche1905` leg `65c`, `EqAvogadroBrownian1905` (pp. 559–560): N = (t/λ_x²) · RT/(3πkP), and the two values of λ_x on p. 559, with a
  supplied value of R. λ_x is the root of the mean square of the displacements along one axis.
- [`docs/PRINT-COMPARISON.md`](docs/PRINT-COMPARISON.md): the three statements of legs `64c` and `65c`, sixteen clauses. Two are rated "print wrong":
  the exponent and the factor named above. This paper is outside the errata record, whose 147 entries are unchanged.
- Corrected: `CITATION.cff` and `benchmark/README.md` still gave 86 as the number of statements on the further works (it was 89 in `v2.12.0`), and
  the table of proof lengths in `benchmark/README.md` had not been updated; `export_benchmark.py --check` now compares that table with the records.
- Benchmark: 752 targets (5 new), and the same 147 findings and 88 passages.

## `v2.12.0`

- `Elektrodynamik1905` leg `13b`, `Eq903Body`: p. 903, the sentences on a body "von beliebiger Gestalt". The body is any set of points at
  rest in k, and |v| < V. Its region in K at the time t is its image under (ξ, η, ζ) ↦ (√(1 − (v/V)²) ξ + vt, η, ζ). For a bounded body
  the X-dimension is √(1 − (v/V)²) times that at rest, and the Y- and Z-dimensions are those at rest; the X-dimension is smaller at the
  greater speed, if it is not 0, and tends to 0 as v → V from below. "Dimension" is read as the diameter of the projection to the axis,
  and the sentence on v = V as this limit.
- `Lichtquanten1905` leg `64b`:
  - `EqBoltzmannLog1905` (pp. 140–141): `φ(W₁·W₂) = φ₁(W₁) + φ₂(W₂)` gives the logarithm with one constant `C ≥ 0` for the three functions, if `φ` does not
    decrease. The equation alone does not give it, and the proof file has a counterexample. The print names no such condition at this step;
    its premise on p. 140, that every increase of the entropy is a passage to a more probable state, is read as this condition.
  - `EqMeanQuantum1905` (p. 143): the quotient of the two integrals is `3 (R/N) T`, and both integrals exist, for positive `R`, `N`, `α`, `β`, `T`.
- `Brownsche1905` leg `65b`, `EqTotalDisplacement1905` (p. 559): the root of the mean square of the total displacement is `λ_x√3`. The print finds the law
  for the X-axis only; that the displacements along the other two axes have that same density `f(x, t)/n` is a hypothesis. Independence is not needed.
- `Hamilton1916` leg `51g`, `EqInvariantAction` (pp. 1111–1113), joins legs `51e` and `51f`. For every `G` linear in the second derivatives, with
  coefficients that depend on the `g^{μν}` only, up to a term in the `g^{μν}` and their first derivatives, and invariant for arbitrary substitutions, there are constants `c`, `d` with `G = c · Gsc + d` for
  the fields of the signature of diag(−1, −1, −1, 1); if `c ≠ 0`, the variational principle for `√−g G + 𝔐` is equivalent to (7) and (8) with the
  `𝔊*` of the curvature scalar, `κ = −1/c` and `lam = −d/(2c)`. Not stated: what the principle gives for `c = 0`, and the other signature.
- Headers: legs `12`, `15`, `19`, `58`, `64`, `65` and the file of the *E = mc²* paper name more of what the papers say and these files do not
  state; the last also points to legs `16` and `17`, which state two formulas it said were not formalized. The header of `Proofs13` listed
  `axis_zero_at_V` as unprinted; p. 903 has it in words. The header of leg `80f` names the second equation (22) of p. 786.
- [`docs/PRINT-COMPARISON.md`](docs/PRINT-COMPARISON.md): the three statements of legs `64b` and `65b`, twelve clauses.
- Benchmark: 747 targets (5 new), and the same 147 findings and 88 passages.

## `v2.11.0`

- `Nov1915` leg `80g`, `CoordHarmonicPoint`, unprinted. The nearest printed passage is (22) of p. 786 of the paper of
  4 November 1915, `Σ_β ∂g^{αβ}/∂x_β = 0`, which the paper sets for the first approximation. Here there is no approximation
  and no field equation, and the statement is about one point. `Γ^σ_μν = −{μν, σ}` as in that paper.
  - Take a symmetric metric of class C² with det g < 0, a point x at which the `g_μν` have the signature of
    diag(−1, −1, −1, 1), and any array `W_αc` of real numbers. There are coordinates of class C³, one-to-one near the point, in
    which at the point: `g_μν` = diag(−1, −1, −1, 1); all first and second derivatives of det g vanish, so that √−g is 1 there
    and constant to the second order; `Σ_β ∂g^{αβ}/∂x_β = 0` and `Σ_μν g^{μν} Γ^α_μν = 0`; and
    `∂/∂x_c (Σ_β ∂g^{αβ}/∂x_β) = W_αc` and `∂/∂x_c (Σ_μν g^{μν} Γ^α_μν) = W_αc` for all α and c.
  - There is no condition on `W`. With `W = 0` both sums vanish at the point together with all their first derivatives.
  - In leg `80f` the first derivatives of the `g_μν` and the second derivatives of det g vanish at the point, and the trace
    of `W` is then the scalar `G`. Here the first derivatives of the `g_μν` are not required to vanish: where
    `Σ_α W_αα ≠ G` they do not all vanish in these coordinates, and for `W = 0` that is so wherever `G ≠ 0`.
  - Not stated: that any of these equations holds in a neighbourhood of the point.
- Benchmark: 742 targets (1 new), and the same 147 findings and 88 passages.

## `v2.10.0`

- `Nov1915` leg `80f`, `CoordScalar`, unprinted. For a symmetric metric of class C² with det g < 0 and a point x, take
  coordinates of class C³ in which the first derivatives of the `g_μν` and the second derivatives of det g vanish at the
  point, so that √−g is constant there to the second order. No field equation is supposed. `Γ^σ_μν = −{μν, σ}` and `G` are
  those of the paper of 4 November 1915.
  - In all such coordinates the scalar `G` at x is `Σ_α ∂/∂x_α (Σ_β ∂g^{αβ}/∂x_β)`, and it is
    `Σ_α ∂/∂x_α (Σ_μν g^{μν} Γ^α_μν)`. The double sum is the one in (21) of 4 November 1915. Up to the sign conventions this
    is the value at the point of a known coordinate formula for the scalar; see for instance the proof of Proposition 3.4
    in M. Lassas and T. Liimatainen, *Conformal harmonic coordinates*, arXiv:1912.08030.
  - For the signature of diag(−1, −1, −1, 1) and every array `W_αc` with `Σ_α W_αα = G` there are such coordinates, one-to-one
    near the point, with `g_μν` = diag(−1, −1, −1, 1) at the point and `∂/∂x_c (Σ_β ∂g^{αβ}/∂x_β) = W_αc` for all α and c;
    `∂/∂x_c (Σ_μν g^{μν} Γ^α_μν)` has the same value. `(G/4) δ_αc` is one such array.
  - So for this signature the arrays of first derivatives of `Σ_β ∂g^{αβ}/∂x_β` at the point in such coordinates are the
    arrays of trace `G`. Where `G = 0` there are coordinates in which all of them vanish, and where `G ≠ 0` there are none.
- Benchmark: 741 targets (1 new), and the same 147 findings and 88 passages.

## `v2.9.0`

- `Hamilton1916` leg `51f`, `EqScalarUnique`, on the sentence of p. 1113 that `G` must be the scalar of the Riemann tensor up to a
  constant factor. Write `Q = (g^{μν})` for the inverse metric. Let `G = Σ a^{στ}_{μν}(Q) ∂_σ∂_τ g^{μν} + r(Q, ∂Q)`, with the same
  functions `a` and `r` for every field and point. Assume `G` is invariant under pullback by every C³ map `φ` between open sets with
  `det Dφ ≠ 0` throughout its domain. For symmetric C² metric fields with the signature of diag(−1, −1, −1, 1):
  - `G` is `c` times the curvature scalar plus `d`, with the same two constants for all fields and points, and every such
    combination is an invariant of this form. The constants are determined. If `G` is 0 for constant `g_μν`, then `d = 0`.
  - No continuity or other regularity is assumed of the coefficient functions `a` or the remainder `r`.
  - With g < 0 alone, which admits two signatures, no single pair of constants need serve both.
  - The classical theorem is known; Pauli's *Theory of Relativity*, § 17, states it, up to a constant factor, and refers to
    Vermeil and Weyl. Weyl's *Space–Time–Matter* (1922), Appendix II, proves it for a definite metric, with the additive constant.
- The header of leg `51`, which named this point as left out, now points to the new leg.
- Benchmark: 740 targets (1 new), and the same 147 findings and 88 passages.

## `v2.8.0`

- `Hamilton1916` leg `51e`, the principle (1) of p. 1111 for a function `ℌ` linear in the second derivatives of the `g^{μν}`,
  on any bounded open region, with the variations of p. 1112: `δq_(ϱ)`, `δg^{μν}` and the first derivatives of `δg^{μν}` vanish
  on the boundary.
  - `EqHamiltonSecond`: for `ℌ` linear in the second derivatives, with coefficients that depend on the `g^{μν}` only, (2) and (3)
    hold with the `ℌ*` of the partial integration, (1) is equivalent to (1a), and both to (4) and (5).
  - `EqHamiltonCurvature`: for `ℌ = 𝔊 + 𝔐`, with `𝔊` a constant times √−g times the curvature scalar, or that with a cosmological term
    added, which this paper does not have, (1) is equivalent to (7) and (8).
  - In the proofs, not counted as statements: `region_pd_zero`, the integral of ∂V/∂x_c over a bounded open set is 0 for a
    function V of class C¹ near its closure that vanishes on the boundary, with nothing supposed of the boundary.
  - Left out: that the `F` of (2) is a surface integral, and the uniqueness of the curvature scalar (p. 1113).
- The headers of legs `51`, `51c` and `51d`, which named these points as left out, now point to the new leg.
- Benchmark: 739 targets (2 new), and the same 147 findings and 88 passages.

## `v2.7.0`

- `Hamilton1916` leg `51d`, the common variation of the `g^{μν}` and the matter functions `q_(ϱ)`, with compact support:
  - `EqHamiltonJoint`: for a function `ℌ*` of the fields and their first derivatives, the first variation, and its vanishing
    for all pairs of variations if and only if (4) and (5) hold (pp. 1111–1112).
  - `EqHamiltonSeparated`: for `ℌ* = 𝔊* + 𝔐`, with `𝔊*` that of footnote 2 of p. 1113, if and only if (7) and (8) hold.
  - In the proofs, not counted as statements: the electromagnetic `𝔐` meets the hypotheses, and (21) follows from the
    principle for fields of class C³.
  - A function `ℌ` that contains second derivatives, and the step from (1) to (1a), are still left out.
- `Nov1915` leg `80d`, coordinates with √−g = 1:
  - `Coord801` (11 November, p. 801): for a metric of class C³ on a product of open intervals, ℝ⁴ included, coordinates with
    √−g = 1 on the whole of it.
  - `Coord845` (25 November, p. 845): for a metric of class C³ on any open region, such coordinates near every point, and in
    them (2a) is equivalent to (6).
  - `Eq2a_6_jet` and `CoordPoint`, unprinted, for a metric of class C²: (2a) and (6) are equivalent at a point where the
    first and second derivatives of the determinant vanish, and every point has coordinates that achieve this at that point.
  - Regions of another shape as a whole are left out, and so are coordinates with √−g = 1 near a point for a metric that is
    only of class C².
- `Nov1915` leg `80e`, `CoordGamma`, unprinted: for a metric of class C³, every point has coordinates with √−g = 1 on a
  neighbourhood in which, at the point, every Γ^σ_μν and every t^λ_σ of (20a) and (8a) vanishes, and (2a) reads
  Σ_α ∂Γ^α_im/∂x_α = −κ(T_im − ½ g_im T).
- The headers of `Nov1915` legs `4`, `6`, `80b`, `80c`, `Grundlage1916` legs `24`, `28` and `Hamilton1916` legs `51`, `51b`, `51c`, which named these
  points as left out, now point to the new legs.
- Benchmark: 737 targets (7 new), and the same 147 findings and 88 passages.

## `v2.6.0`

- `Kosmologie1917` leg `59f`: `EqEllipticLocal` (for `R > 0` every point of the sphere `S3 R` has an open neighbourhood, disjoint
  from its antipodal image, on which the projection to `RP3 R` is an open embedding; the projection is a local
  homeomorphism). The header of leg `59d` had claimed this for `EqEllipticQuotient149`, which does not state it.
- Descriptions corrected, with no change to a statement, definition or proof:
  - `Hamilton1916` leg `51c`: the statements start from functions of first derivatives, so (1) and (3) of the paper are not
    among them; the matter term is a given array, and `𝔐` does not occur; `eulerLagrange` is minus the left side of (4) and (5).
  - `Kosmologie1917` leg `59d`: pp. 149–152 do not mention the elliptic space, and no clause connects the array (11) or the
    integral with the sphere or its quotient. Leg `59e`: not a complete classification; for `β = 4/5` the limits of the
    mean density are given along two sequences of centres only. The shells, cubes and exponents are not the paper's.
  - `Grundlage1916` leg `38b`: the potential integrals are those of a homogeneous sphere, not of a general source. `Grundlage1916`
    legs `37`, `38`, `Naeherung1916` leg `45`, `Gravitationswellen1918` legs `39`, `40`, `Kosmologie1917` leg `49` and `Hamilton1916` leg
    `51` now point to the legs that state what they leave out.
    The exact retarded potential is evaluated for `0 < r < R` and `r > R`, not at the centre or the surface.
  - `Nov1915` leg `20b`: `y₁y′₂ − y₂y′₁` is twice the areal velocity; for angular momentum zero no plane is stated; the periodic orbit is
    shown to exist, not to continue a given arc. `Grundlage1916` legs `28b`, `29b`: hypotheses named.
  - Definitions of legs `51c`, `59d`, `38b`: what holds only for `R > 0`, or only with compact support, says so.
- README: the variational principles and the potentials as integrals are no longer listed as left out altogether; 602 statements of the
  fifteen papers come from the comparison with the first prints, and 33 were added later. The web page gives the
  same numbers, `formalization.yaml` no longer calls the library a complete formalization, and the web page no longer says that two results of `WeylPenrose1963` leg `78b` are not stated.
- Benchmark: 730 targets (1 new), and the same 147 findings (the entry on the elliptic space reworded) and 88 passages; the docstrings of the corrected statements changed.

## `v2.5.0`

- `FLRWSingularity` leg `79c`, in the setting of `PastNullBoundDeceleration` (leg `79b`), with `S` the affine length and `Smax` its
  bound: `NullScaleFactorBounds` (`a(t(s))/a(τ)` lies between `(1 − s/S)^(1/(2+q))` and `(1 − s/Smax)^(1/(2+q))`),
  `NullScaleFactorClose` (it differs from the second by at most `(1 − S/Smax)^(1/(2+q))`), `PowerLawSharp` (for every
  `q > 0` a flat universe and a null geodesic with `S = Smax`; dust, radiation and `p = ρ` are among them).
  The header names two papers with related results.
- One sentence in the header of leg `79b` now points to leg `79c`.
- No earlier statement, definition or theorem changed.
- Benchmark: the same 729 targets, 147 findings and 88 passages; the supplement is not part of it.
  The baselines were measured again, with the same results.

## `v2.4.0`

- `Grundlage1916` leg `28c` (pp. 800–801): `EqRiemTensorRegion` (B^ϱ_{μστ} is a tensor for changes of coordinates between
  open regions), `EqFlatIff` (B^ϱ_{μστ} = 0 on an open set is necessary and sufficient for coordinates with constant g_{μν}
  near each of its points).
- `Grundlage1916` leg `30b` (p. 803): `EqMassPoint803` (no change of coordinates makes the g_{μν} of the exact Schwarzschild
  field constant on a nonempty open set).
- `Grundlage1916` leg `81` (pp. 774–775): `EqDisc775` (in a rotating system the measured circumference of a circle is more
  than π times its diameter, and a clock on it runs slower than one at the centre).
- `Energiesatz1918` leg `53c` (p. 452): `EqNoChart452` (the sphere in four dimensions has no system of coordinates that is
  regular everywhere).
- The headers of ten statement files of the papers of 1916–1918 name claims in words that are not formalized and were not
  mentioned before, or point to the statement that covers a claim.
- No earlier statement, definition or theorem changed.
- Benchmark: 729 targets (5 new), and the same 147 findings and 88 passages.
  The baselines were measured again; neither tactic script solves a target of the Track 1 slice.
- Continuous integration: swap space and a time limit for the step that grades known proofs through Lean, which could run out
  of memory on a hosted runner.

## `v2.3.0`

- `Nov1915` leg `80` (4 November): `EqSqrt779` ((3), √−g′ = √−g for determinant 1), `Cov782` (R_im and S_im are tensors for
  determinant 1), `Cov783` ((16) is covariant for determinant 1), `Cons784` (the conservation law (20) from (16a) and (14) in
  one step), `Det785` (√−g = 1 is impossible where the scalar of the energy tensor is not zero).
- `Nov1915` leg `80b` (11 November): `CovG800` (G_im is a tensor, and (16b) is covariant, for arbitrary substitutions).
- `Nov1915` leg `80c` (25 November): `Cov845` (the right side of (2a) is a tensor, and (2a) is covariant), `Vac844` (the vacuum
  equations are unchanged), `Eq2a_6` ((2a) and (6) are equivalent where √−g = 1).
- `WeylPenrose1963` leg `78b`: `EqWeylTraceFree` (the traces of the Weyl tensor vanish without the hypothesis of leg `78` that
  the Ricci tensor is symmetric), `EqPenroseInverse`, `EqPenroseScriNull`, `EqPenroseRays`, `EqPenroseScriMinus`,
  `EqPenroseEdge`.
- `FLRWSingularity` leg `79b`: `PastNullBoundSharp` (the affine length of a past-directed null geodesic is at most
  `a(τ)²/(2 a′(τ) E)`), `PastNullBoundDeceleration` (the bound with a deceleration parameter), `CoastingSharp` (a universe
  with `a = t` in which the first bound is attained).
- The headers of the statement files of the November 1915 papers name claims in words that are not formalized and were not
  mentioned before. The README said that the headers list everything that is left out; they do not, and it now says so.
- Three docstrings of `Nov1915` leg `4` cited a page one too early: (7) and (7a) are on p. 845, the relation before (8) on
  p. 846, and the sentence quoted at `Div2a` on pp. 846–847. The name `Eq845` is kept.
- `lakefile.toml` still gave the version as `2.1.1`.
- Some lemmas of `FLRWSingularity/Proofs79` are no longer private. No earlier statement, definition or theorem changed its type.
- Benchmark: 724 targets (15 new), and the same 147 findings and 88 passages.
  The baselines were measured again; the slice of Track 1 is a different one, and neither tactic script solves a target of it.

## `v2.2.0`

- `FLRWSingularity` leg `79` (new, namespace `EinsteinFormal.FLRWSingularity`): `FiniteAge`, `PastTimelikeBound`,
  `PastNullBound`, `BlowUpAlong`, `InitialSingularity`, `PastIncompleteness`, `RadiationUniverse`, `DustUniverse`,
  `MilneControl`, `DeSitterControl`. The scale factor is `C²` after the initial time only, and the spatial curvature is
  arbitrary. The statements come from no historical paper: they are indexed in `STATEMENTS.md` and checked like the
  others, but are not among the 700 statements, the benchmark targets or the entries of the web explorer. The
  [README](README.md) says what they state and what they do not.
- Lean and Mathlib `v4.35.0` → `v4.37.1`. Proofs were changed where the new version needed it. No earlier statement or
  theorem changed its type; some definitions of leg `53` are now marked `noncomputable`. `Core/ArithCongr` is a small tactic
  used in these proofs.
- `scripts/grade_benchmark.py`: the proof checker used a Lean function that `v4.37.1` no longer has and would have rejected
  every correct proof. It now reads the constants of the submitted module directly, checks that
  their names agree, and requires the submitted theorem to be among those replayed in the kernel. The new `--self-test-lean`, run in
  continuous integration, grades two correct proofs and a wrong one through Lean.
- `scripts/verify_kernels.py` loads the `LeanLink` it is given by path; a registered copy of a higher version could take its
  place. The recorded run used `LeanLink` rebuilt for `v4.37.1`; a build for `v4.37.0` cannot read these files.
- `scripts/lean_audit.py` and `scripts/verify_kernels.py` also check the supplement (710 statements, 719 theorems).
  `docs/MULTI_KERNEL_AUDIT.json` is from a new run; its field `corpus_theorems_total` is now `theorems_total`, next to
  `supplement_theorems`.
- The README, the explorer and `CITATION.cff` describe the library by its main part, the fifteen papers, and say that nearly
  all, not all, of their displayed equations are stated.
- Benchmark: the same 709 targets, 147 findings and 88 passages. In the proving file only line numbers and
  proof lengths differ. The baselines were measured again.

## `v2.1.1`

The four statements added in `v2.1.0` were compared clause by clause with the prints of their directories, as the
other statements of those directories were for `v2.0.8`. No Lean statement or proof changed; the changes are to
docstrings, documentation and scripts.

- `Hawking1974` leg `71b`. What `v2.1.0` marked printed and unprinted stands: of
  `EqKerrNewmanAreaSpinChargeIdentity` only the two area bounds at `Q = 0` are printed, as conclusion (3) of
  Christodoulou (1970) with Christodoulou and Ruffini's area (4), the reading `EqSmarrAndChristodoulouRuffini` gives the
  ceiling, and no clause of `EqKerrNewmanPenroseMonotonicityAndEMTailShift` is printed as stated. The docstrings now name the nearest prints:
  `knPenroseRHS` is the square of Smarr's mass formula (p. 71) and `crMass` is Christodoulou and Ruffini's (2) with
  (4), so `crMass² = knPenroseRHS` is the identity of two printed forms of the mass; the `A`-derivative and the second
  factorization are Smarr's `T` (p. 72) times `2M` and `32πMA²`; the minimum over the area is the square of the
  extreme mass that Christodoulou and Ruffini's (6) gives. They also say that the clauses other than the monotonicity
  hold for every `A > 0`, a wider range than the prints'. The masses of the shift satisfy `crMass A J Q ≤ m`, which the
  docstring had written as an open interval, and the lower bound is attained only when `Q⁴ + 4J² > 0`, where the
  docstring had called it a global minimum. A consequence of Bekenstein's (5) and (7), listed as printed although it is
  no clause of the statement, and the sentence saying the clauses were not compared are gone.
- `EPR1935` leg `69c`. The docstrings named Bohm 1951 among the prints that do not contain the clauses; only
  pp. 611–623 of it were read, and the docstrings now say so.
- The docstrings of both legs name the manuscripts whose setting the legs follow, *The Kerr–Newman Penrose Inequality
  for Axisymmetric Electrovacuum Exteriors* and *Electromagnetic tails and the Kerr–Newman Penrose inequality*
  (5 October 2026) for `71b` and *Euclidean geometry in the asymptotic spectrum of tensors* (24 November 2026) for
  `69c`, all in `github.com/openai/math`. For `71b` they also say that the first presents a proof of the Kerr–Newman
  Penrose inequality for a class of exteriors, with the total angular momentum including its electromagnetic part,
  and the second exteriors of zero total charge that violate it with the gravitational angular momentum alone and
  electromagnetic fields decaying only like `r⁻²`. No result of these manuscripts is formalized.
- The README's `Hawking1974` row says that the lower bound is printed for `Q = 0` only and lists the minimum over the
  area. The sentences in the README,
  `CITATION.cff`, the record, the explorer and `formalization.yaml` that placed the four statements outside the print
  comparison now say that they were compared for `v2.1.1`.
- [`scripts/verify_kernels.py`](scripts/verify_kernels.py): Gate 5, Wolfram `LeanLink` `KernelCheck`, replays the
  declarations through Lean's own kernel and is not an independent kernel. The script's title ("Four-Kernel") and the
  heading of Gate 5 are corrected, and the README and `ComparatorChallenges/README.md` say so. `--wolfram-local` and
  `--leanlink-root` defaulted to a location outside the repository; they now default to `WOLFRAM_LOCAL` (or a
  `wolfram_local.py` on the `PATH`) and `LEANLINK_ROOT` only, and a missing checker stops the script before any gate
  runs. The README says which external checkers Gates 3–5 need and that they are not distributed with the repository.
- `ComparatorChallenges/README.md`: compiling the stubs checks only that they elaborate, not that they match
  `EinsteinFormal`, as the old comment said, and the configurations are not run by continuous integration.
- [`benchmark/BASELINES.md`](benchmark/BASELINES.md): the `v2.0.0`–`v2.0.8` Track 1 latency of `tactic_unfold_aesop` was
  `6.77 s`, not `8.04 s`. The baselines were run again on this tree (`baselines_v2.1.1.json`).
- Continuous integration also runs `scripts/export_comparator.py --check` and Gates 1–2 of
  `scripts/verify_kernels.py`.
- The benchmark files are exported again as `v2.1.1`. The Track 2 and Track 3 files are byte-identical to `v2.1.0`; in
  Track 1 only the docstrings and line numbers of the four records of legs `69c` and `71b` changed.

## `v2.1.0`

Four statements added in `EPR1935` leg `69c` and `Hawking1974` leg `71b`, together with multi-kernel verification,
`Comparator` / `formalization.yaml` exports, external statement bridges, and benchmark tooling. No existing Lean
statement or proof changed.

- `Hawking1974` leg `71b`: `EqKerrNewmanAreaSpinChargeIdentity` gives the Kerr–Newman horizon area factorizations
  `A² − 16π²(Q⁴ + 4J²) = 16π M √(M² − a² − Q²) A = 4MκA²` for `M > 0`, `a² + Q² ≤ M²`, `J = Ma`, the bounds
  `4π√(Q⁴ + 4J²) ≤ A ≤ 16π M²`, and `A = 4π√(Q⁴ + 4J²) ↔ a² + Q² = M²` (its docstring notes the printed `Q = 0` and
  extremal bounds in Christodoulou 1970, Christodoulou–Ruffini 1971 and Bekenstein 1973, and marks the factorizations
  and two-way equivalences unprinted). `EqKerrNewmanPenroseMonotonicityAndEMTailShift` (unprinted) equates
  `crMass A J Q ^ 2` with `A/(16π) + Q²/2 + π(Q⁴ + 4J²)/A` for `A > 0`, gives its `A`-derivative and minimum
  `(Q² + √(Q⁴ + 4J²))/2`, proves monotonicity on `A ≥ 4π√(Q⁴ + 4J²)` (so `0 < A_H ≤ A_surf`, `4π√(Q⁴ + 4J²) ≤ A_H`,
  and `crMass A_surf J Q ≤ m` imply `crMass A_H J Q ≤ m`), and states the additive shift `4π δJ(2J + δJ)/A` under
  `J ↦ J + δJ` for a free real parameter `δJ` (with both `∀ m` and `∃ m > 0` on `(crMass A J Q, crMass A (J + δJ) Q)`;
  no ADM angular momentum, ADM charge, Maxwell field, or Einstein–Maxwell initial data is formalized).
- `EPR1935` leg `69c` (two statements, marked unprinted): `EqPlanarMeanWidthAndSharedBitTriangle` equates Cauchy's
  planar half-perimeter angular average `(1/4) ∫_0^{2π} (max − min) dθ` (`π/2` times the `(1/2π) ∫_0^{2π}`
  directional mean width) with `‖a − b‖₂` for two points and with `(‖a − b‖₂ + ‖b − c‖₂ + ‖c − a‖₂)/2` for three
  points (strictly below the perimeter when `a ≠ b`), shows invariance under inserting a fourth point on `[a, b]`, and
  verifies matrix identities for the hand-entered `2×4` matrix `ghzFlatten3` and `4×4` identity matrix
  `triWireFlatten3` (no tensor product or rank is formalized). `EqSquareCutObstructionAndHadamardCAT0` states
  `√(2·1) + √(1·2) = 2√2 < 3 = √((2 + 1)(1 + 2))`, proves all metric-space axioms and a unit-square four-point
  violation (`8 > 4`) for the planar `ℓ¹` metric `hammingSquareDist`, and proves the midpoint (Apollonius) and
  four-point parallelogram-defect identities (Berg–Nikolaev `CAT(0)` condition) in any real `InnerProductSpace` (`E` is
  not assumed complete).
- Multi-kernel audit, `Comparator`, `formalization.yaml`, and external bridge:
  [`scripts/verify_kernels.py`](scripts/verify_kernels.py) checks module reachability from `EinsteinFormal.lean`, source
  hygiene outside comments/strings, `CoreM` `ConstantInfo.type` `Prop`/`theorem` pairing and axiom checks,
  [`bridges/InteropAndCHSHBridge.lean`](bridges/InteropAndCHSHBridge.lean) (zero `Proofs*` imports; Bridges 1–3 have
  zero `EinsteinFormal` identifiers in their conclusions, while Bridge 4 uses `EinsteinFormal.Core.Interop` directly
  for forward transport of `G_{μν} = 0`), [`ComparatorChallenges/`](ComparatorChallenges/README.md) (`definition_names = []`)
  and [`formalization.yaml`](formalization.yaml) (`v0.4`, generated by [`scripts/export_comparator.py`](scripts/export_comparator.py)).
  All 709 theorems are verified across Lean `v4.35.0`, Rust `nanoda-check` (`nanoda_bin 0.4.31`), and Rocq-extracted
  OCaml `con-leche --verified` (with missing-name, malformed-NDJSON, and schema-valid ill-typed NDJSON mutants), and 8
  theorems across 6 modules are verified through Wolfram `LeanLink` `KernelCheck` with positive and bad-proof
  string-import controls (`docs/MULTI_KERNEL_AUDIT.json`).
- Explorer and EinsteinBench (`v2.1.0`): [`scripts/build_site.py`](scripts/build_site.py) fixes the `v1.3`/`v1.4`/`v1.5`/
  `v1.7` release-filter regexes, adds the `v2.1` filter (`legs 69c & 71b`), updates the meta description from six to
  seventeen works, and asserts exact corpus and paper LOC in `--verify`. [`scripts/grade_benchmark.py`](scripts/grade_benchmark.py)
  adds lexer-aware hygiene rules (`stop`, `#exit`, char/raw/interpolated strings, `«…»` identifiers) and two-step
  `.olean` compilation with separate-process `Lean.Kernel.Environment.replay` and `CoreM` `ConstantInfo.type`
  checks. [`scripts/eval_llm.py`](scripts/eval_llm.py) adds `--proving-strategy {direct,decompose}` for Track 1,
  `--referee-mode {standard,balanced}` for Tracks 2 and 3, and `raw_decode`-based JSON parsing. The three statements
  of `KerrNewman1965` are not compared with the print. The benchmark files and deterministic baselines are exported for
  `v2.1.0` (709 proving targets, 147 referee items, 88 blind passages): the 705 pre-existing Track 1 records are
  field-for-field identical to `v2.0.8`, 4 `long` Track 1 records are added, and the Track 2 and Track 3 JSONL files
  are byte-identical to `v2.0.8`.

## `v2.0.8`

The 29 statements of `EPR1935`, `EinsteinRosen1935`, `TOV1939`, `ADM1959`, `WeylPenrose1963`, `Kerr1963`, `Penrose1965`
and `Hawking1974` were compared with the printed pages a second time, under the rule as it is worded since `v2.0.7` in the
introduction of [`docs/PRINT-COMPARISON.md`](docs/PRINT-COMPARISON.md). 27 docstrings change; those of
`EqBuchdahlCompactnessBound` and `EqWeylTensorSymmetriesAndTraceFree` stand. There is still no clause table for these
directories; the docstrings give the result.

- **Four statements were marked "Unprinted" as a whole, and clauses of each are in print:**
  `EqEinsteinRosenThroatDegeneracyAndSliceEmbedding` (the collapse at `u = 0`: Kruskal 1960, p. 1744, Fig. 2);
  `EqADMSchwarzschildAndFLRWFoliations` (the three line elements: Schwarzschild 1916, p. 194; Painlevé 1921, p. 679; Walker
  1937, p. 121; and the last relation, for the third: Robertson 1933, p. 66); `EqConjugatePointFocusing` (in words, that the
  parameter is bounded: Penrose 1965, p. 59, and Raychaudhuri 1955, p. 1125); `EqWeylFLRWFlatAndSchwarzschildTidal` (in
  words and without its factor, the component `α / r³`: Penrose 1965, p. 181). For the one of `ADM1959` this withdraws the
  mark that `v2.0.6` had given it; `EqADMExtrinsicCurvatureAndConstraints` keeps its mark, and its docstring now says what
  it takes from the general identity of Arnowitt, Deser and Misner (1959), (3.8a), p. 1325.
- **In five more no clause is called unprinted any longer:** `EqBellCHSHBound`, `EqBellViolationAndTsirelson`,
  `EqGeneralStarAlgebraTsirelson`, `EqTOVSchwarzschildInteriorMatch` and `EqFirstLawBlackHoleMechanics`. The docstrings say
  where the statement is wider or narrower than the print, and which values it adds.
- **The clauses not in print are named.** Nine docstrings had "Unprinted: the rest". The clauses that remain are
  mostly values of determinants, inverses, Jacobians, curvature scalars, the equality cases of inequalities, and signs.

Single corrections:

- `TOV1939`: the potential equation is also Oppenheimer and Volkoff's (1939) (3), p. 375, solved for `ν′`. The docstring of
  `TOVPotentialODE`, and the entry of `v2.0.6` below, said that they do not display it.
- `EPR1935`: the averaged bound 2 is cited to Clauser, Horne, Shimony and Holt (1969), (1a), p. 881, and the lower sides of
  the bound `2√2` to Cirel'son's (1980) upper bound for arbitrary observables, p. 94.
- `EinsteinRosen1935`: the regions of the Kruskal map are cited to the caption of Kruskal's (1960) Fig. 2, p. 1744, and the
  least area to the words of Einstein and Rosen, p. 75, on `r`.
- `Kerr1963`: `Δ = (r − r_-)(r − r_+)` is Bekenstein's (1973) (A4), p. 2343, and `0 < r_-` is in Boyer and Lindquist (1967),
  p. 279. The comment of `kerrOmega` said that its closed form is in none of the pages cited; it now says this of general
  `θ` only.
- `Hawking1974`: `T_H dS_BH = (κ / 8π) dA` is in Hawking (1975), p. 203, and the sign of `δM − Ω_H δJ − Φ_H δQ` in his (3.2),
  p. 213, and in words in Bekenstein (1973), p. 2344. Christodoulou (1970) is added to the sources.
- `Penrose1965`: Eddington (1924) and Finkelstein (1958) are added to the sources.

`ADM1959` was compared in addition with Schwarzschild (1916), Walker (1937), p. 121, and Robertson (1933), pp. 63–66, 83 and
84; `Penrose1965` with Eddington (1924), Finkelstein (1958) and Oppenheimer and Snyder (1939), and with Sachs (1961) for all
its statements. Not read are still Gullstrand (1922) and Hawking and Ellis (1973), and the pages of Bohm (1951) and of
Penrose's paper in the *Proceedings of the Royal Society* (1965) that `v2.0.6` left out. The three statements of
`KerrNewman1965` are not compared.

No Lean statement and no proof changed: in the 15 Lean files that differ from `v2.0.7`, the differences are inside
comments and docstrings only. The benchmark files are exported again as `v2.0.8`. Of the Track 1 records, 27 differ in their
docstrings and one more in its line numbers only; the Track 2 and Track 3 records are those of `v2.0.2`, and so are the
baselines ([`benchmark/BASELINES.md`](benchmark/BASELINES.md)).

## `v2.0.7`

The 253 clauses of [`docs/PRINT-COMPARISON.md`](docs/PRINT-COMPARISON.md) (44 statements in nine directories) were compared
with the printed pages a second time. The verdicts of 65 clauses change, and the page, display or note of 81 more. Sixty of
the 65 were "not in print":

| New verdict | Clauses | Earlier verdict |
|---|---:|---|
| Same | 26 | not in print 22, stronger 3, weaker 1 |
| Special case | 13 | not in print |
| Generalization | 10 | not in print 9, same 1 |
| Weaker | 10 | not in print |
| Stronger | 5 | not in print |
| Print wrong | 1 | not in print |

"Not in print" falls from 177 clauses to 117, and "same" rises from 39 to 64. The reasons:

- **The clause had been compared without the paper that prints it (31 clauses).** 24 of them are in `Schwarzschild1916`: the
  statements in Eddington–Finkelstein and Kruskal–Szekeres coordinates had been compared with Schwarzschild's two papers
  only, and are now compared with Eddington (1924), Finkelstein (1958), Kruskal (1960), Szekeres (1960) and Penrose's letter
  (1965). Four are in `Friedmann1922`: the conservation law, the constancy of `ρR³` and the static solution are in
  Lemaître (1927), pp. 52–53. Three are in `Lemaitre1927`: the acceleration near Einstein's static radius is in Eddington
  (1930), p. 670, which is added to the sources.
- **A passage had been missed or read too narrowly (17 clauses).** Eleven are in `Hawking1975`, whose sentences in words had
  been passed over: the last ray that escapes and the infinite number of cycles just before `v₀` (p. 208), the order of the frequency factor (p. 210),
  the fraction of the thermal number that escapes (p. 218), the temperature (pp. 199, 211), and the loss of mass, the rising
  temperature and the finite lifetime (pp. 199, 202). Three are in `ReissnerNordstrom1916`: Birkhoff (1923), pp. 253–256,
  extends the Schwarzschild form from the static field to every spherically symmetric vacuum field. Three are in
  `Schwarzschild1916`, on the surface and the centre of the fluid sphere.
- **The rule is now explicit (17 clauses).** The page had been read, and the clause is a nonzero multiple of a printed formula,
  a part of a printed claim (the symmetry of a diagonal metric, a determinant that does not vanish), a printed formula at one
  value of a parameter or on a larger domain, or the field equations in their other form. One of the 17 is the new "print wrong": `ρ′(0) ≠ 0` in
  `EqEinstein1922Error` contradicts the same display of Einstein's 1922 remark as the conservation law of
  `EqFriedmannConservation`, which already had this verdict. Einstein withdrew the remark in 1923.

The rule is that of `v2.0.2`, a clause counts as printed only where the page states it in words or in a display. The
introduction now also says what counts as notation (a nonzero factor, a change of chart, the reversal of time), that the
field equations with the Ricci tensor and with the Einstein tensor are counted as one system, and that Jacobians,
inverses and the values of determinants are not notation, and that a definition or convention for all metrics is not counted
as a statement about the metric of a clause. The introduction of each section names the papers compared.

Docstrings corrected to match, and marks or citations corrected in other directories:

- `Schwarzschild1916`: legs `61`, `61b` and `61c` say for each clause that is printed where it is printed, and name those that
  are not. The germ equality of `EqGeometricVacuumTransport` is Finkelstein's (2.3), (2.4), p. 966, for the reversed time.
- `ReissnerNordstrom1916`: the value `1 − α/r` is cited to Birkhoff (1923), pp. 251 and 253–256 (it was called unprinted).
- `Friedmann1922`: `EqFriedmannConservation` cites Lemaître (1927), p. 52; `EqFriedmannBianchiMass` cites Lemaître's (5), p. 52, and Friedmann's (8), p. 382;
  `EqFriedmannStaticLimit` cites Lemaître (1927), p. 53.
- `Lemaitre1927`: the condition of `EqEinsteinStaticUnstable` is `κ ρ R³ = 2 R_E`; a comment of `Defs63.lean` wrote it as a
  condition on the total mass, `κ M_E = 2 R_E`. The double root `R₀` is cited to p. 58.
- `Hawking1975`: the header counts 15 of the 36 clauses as in the paper, wholly or in part (it said four).
- `FLRW1935`: the `k = 0` identity is Walker's (90), p. 121, at `K = 0` (it was called unprinted). Robertson's (4.9), p. 68,
  expands (4.8), `1 − R₁/R₀`, not `R₀/R₁ − 1`.
- `OppenheimerSnyder1939`: the surface falls as if from rest at infinity; the asymptotic approach to `r₀` is also in the
  abstract, p. 455; the nearest passage on the contraction, in words on p. 456, is named.
- `Lichtquanten1905` and `Brownsche1905`: the rule in wavelengths and the second moment differ from the print by a nonzero
  factor and are no longer called unprinted.
- `Kerr1963`: the vanishing angular momentum of `u_ZAMO` and `ω = −g_{tφ}/g_{φφ}` are cited to Bekenstein (1973), p. 2345, and
  the bound `δM / Ω_H` to Christodoulou (1970), p. 1597; both were called unprinted.
- `Hawking1974`, `Penrose1965`, `TOV1939`, `EinsteinRosen1935`, `WeylPenrose1963`: one or two citations each, for clauses or
  nearest passages that the docstrings of `v2.0.6` did not give: Christodoulou and Ruffini (1971), (4), p. 3553; Penrose
  (1965), p. 59; Buchdahl (1959), (1.1), p. 1027, and (3.3), p. 1029; Schwarzschild (1916), pp. 433–434; Fuller and Wheeler
  (1962), Fig. 5, p. 924; Penrose (1963), p. 66.

No Lean statement and no proof changed: in the 24 Lean files that differ from `v2.0.6`, the differences are inside
comments and docstrings only. The benchmark files are exported again as `v2.0.7`. Of the Track 1 records, 34 differ in their
docstrings and 16 more in their line numbers only; the Track 2
and Track 3 records are those of `v2.0.2`, and so are the baselines
([`benchmark/BASELINES.md`](benchmark/BASELINES.md)).

## `v2.0.6`

The 29 statements of `EPR1935`, `EinsteinRosen1935`, `TOV1939`, `ADM1959`, `WeylPenrose1963`, `Kerr1963`, `Penrose1965`
and `Hawking1974` were compared with the prints, clause by clause, under the rule of `v2.0.2`: a clause counts as printed
only where the page states it in words or in a display. The docstrings now say which clauses are printed, with page and
display, and mark the rest "Unprinted". There is no table for these directories in
[`docs/PRINT-COMPARISON.md`](docs/PRINT-COMPARISON.md), and its counts are unchanged. The three statements of
`KerrNewman1965` are not compared. Of Bohm (1951) only pp. 611–623 were read, of Penrose's paper in the *Proceedings of
the Royal Society* (1965) only pp. 178–187; Gullstrand (1922) and Hawking and Ellis (1973) were not read, and Sachs (1961)
was compared for `EqRaychaudhuriDecomposition` only.

Marks and attributions corrected:

- **"Unprinted" on a whole statement of which a part is printed.** Twelve docstrings had it: `EqEPRSingletCorrelations`;
  `EqKerrMetricAndLimits`, `EqKerrHorizonsAndErgosphere`, `EqKerrFrameDraggingAndPenrose`; `EqRaychaudhuriDecomposition`,
  `EqPenroseTrappedFocusing`; `EqSmarrAndChristodoulouRuffini`, `EqFirstLawBlackHoleMechanics`;
  `EqBuchdahlQuantitativeMargin`; `EqEddingtonFinkelsteinRegular`, `EqHorizonTrappedSurface`, `EqKruskalSzekeres`. Each now
  cites the printed clauses.
- **No mark where nothing is printed.** `EqADMExtrinsicCurvatureAndConstraints` and `EqADMSchwarzschildAndFLRWFoliations`
  are now marked "Unprinted".
- `TOV1939`: the potential equation is Buchdahl's (1959) (2.9), p. 1028. It was called an equation of Tolman, Oppenheimer
  and Volkoff; Oppenheimer and Volkoff eliminate `ν′` between their (3) and (5) and do not display it. The bound
  `2M/R < 8/9` is cited to Buchdahl's (3.6), `1 − 2M/R ≥ 1/9`, p. 1029, and to the sentence after it, that equality holds
  only for constant `ρ` and `ζ(0) = 0`. The docstrings name the added hypothesis that `ζ` is `C²` and `m` differentiable
  on `(0, R]`.
- `Hawking1974`: the differential of the mass formula with its charge term is in Bekenstein (1973), (8)–(9c), p. 2335,
  Smarr (1973), p. 71, and Hawking (1975), (3.1), p. 213; the first law of Bardeen, Carter and Hawking (1973), (34),
  p. 167, has no charge term. The mass as a function of area, spin and charge is displayed by Smarr (1973), p. 71. The
  temperature `ℏκ/(2πk_B)` is cited to Hawking (1975), p. 199 (was 1974).
- `ADM1959`: `admMomentum` is minus the momentum of Arnowitt, Deser and Misner for the same `K_{ij}` (1962, p. 237), and
  the metric here is minus theirs. `gPG` is Painlevé's (2), p. 679, with the time reversed. The extrinsic curvatures of the
  flat slices and of the Robertson–Walker slices are supplied.
- `Schwarzschild1916`, leg `61b`: `gEF` is the ingoing form, displayed by Penrose (1965), p. 58; Eddington (1924) and
  Finkelstein (1958) display its time reverse. That the Ricci tensor vanishes across `r = α` is Finkelstein's, p. 966; the
  Kruskal relation and the two pullbacks are Kruskal's (p. 1743; Table II and the caption of Fig. 2, p. 1744) and
  Szekeres's (pp. 286–287); the infall curve is Szekeres's, (21), (22), p. 296. "Future-directed" is replaced by the
  condition of the statement, `v̇ > 0`, which leaves out the ingoing null direction.
- `Penrose1965`: the dust ball of clause (3) is the closed one of `OppenheimerSnyder1939/Defs68`, not the model of
  Oppenheimer and Snyder's paper.
- `WeylPenrose1963`: the conformal map and factor are cited to Penrose (1965), pp. 179–180 and 183; the docstring no
  longer says that the limit point lies on `ℐ⁺`, which is not stated in Lean.
- `Kerr1963`: the metric is Boyer and Lindquist's (2.13), p. 270, with the opposite overall sign and `−φ` for their `φ̄`.
  `EqKerrFrameDraggingAndPenrose`: the module header lists the clauses in the order of the statement.
- `EinsteinRosen1935`: Kruskal (1960) is added to the sources. Clause (3) of `EqEinsteinRosenKruskalNonTraversable` is
  compared with the argument of Fuller and Wheeler (1962), p. 922.

The [README](README.md), the [record](docs/ERRATA-AND-DEVIATIONS.md), `CITATION.cff` and the explorer now say that the
statements of seventeen of the eighteen further works were compared with the prints. The sentence of `CITATION.cff` that
none were had been out of date since `v2.0.2`.

No Lean statement and no proof changed: in the 22 Lean files that differ from `v2.0.5`, the differences are inside
comments and docstrings only. The benchmark files are exported again as `v2.0.6`. Of the Track 1 records, 31 differ in
their docstrings and line numbers (28 of the 29 statements above and the three of `Schwarzschild1916/Statements61b.lean`),
and `EqConjugatePointFocusing` in its line numbers; the Track 2 and Track 3 records are those of `v2.0.2`, and so are the
baselines ([`benchmark/BASELINES.md`](benchmark/BASELINES.md)).

## `v2.0.5`

The comparison of `v2.0.2`, clause by clause, is extended to `FLRW1935` in
[`docs/PRINT-COMPARISON.md`](docs/PRINT-COMPARISON.md): four statements and 31 clauses, against Robertson's *Relativistic
Cosmology* (1933), the three parts of his *Kinematics and World-Structure* (1935–1936), Walker (1937) and Etherington
(1933). With it the comparison covers nine of the eighteen further directories, 44 statements and 253 clauses. Of the
31 new clauses, 6 state what the print states and 3 a generalization of it (the Ricci scalar and the two directions of
the field equations, which Robertson (1933) gives for any spatial metric of constant curvature and the statements give
in Walker's chart, also where 1 − k r² < 0); one states something different (`d_L = (1 + z)² d_A`, where Etherington's
(23) has the first power), and 21 are not in the print. The rule of `v2.0.2` applies: a clause counts as printed only
where the page states it in words or in a display.

`FLRW1935/Defs74.lean` adds a source: H. P. Robertson, *Relativistic Cosmology*, Rev. Mod. Phys. 5 (1933), 62–90. It
displays the field equations of the Robertson–Walker line element, (3.1)–(3.2), p. 66; Robertson 1936a, p. 195, and
1936b, p. 267, refer to them without displaying them.

Docstrings corrected to match:

- `EqRWEinsteinEquations` (`FLRW1935/Statements74.lean`): cites Robertson (1933) for the Ricci scalar ((A.9), p. 83),
  the equivalence ((3.1)–(3.2), p. 66) and the conservation law ((3.3), (3.6), p. 66), says that the statement has the
  first two in Walker's chart (90) at every point of `rwChart`, also where `1 − k r² < 0`, and that the inverse metric
  and the acceleration equation are unprinted.
- `EqRWCurvaturePullbacks` (same file): the `k = ±1` pullbacks, the `k = 0` identity and the Einstein–de Sitter
  density are not stated in the cited papers. Robertson (1933) prints the Einstein–de Sitter scale factor ((8.8), p. 78) and `R = ct` for `k = −1`
  (Table II, p. 77); Robertson (1935) names the Einstein–de Sitter model (p. 300) and gives Milne's model as special
  cases of his line elements (pp. 287, 298), and Walker's (92), p. 121, has `R(t) ≡ t` under Milne's hypothesis.
- `EqRWRedshiftAndEtherington` (same file): `d_L = (1 + z)² d_A` holds for the closed forms by their definitions;
  Etherington's (23), p. 770, has the first power, the square follows from it only with a step the paper does not
  state, and the paper gives the square as Tolman's (p. 771). The redshift clause cites Robertson's (1.8), p. 292, of
  1935 and p. 68 of 1933. The expansion of `d_L` is not in the cited papers; the nearest is Robertson's second-order
  law (4.9), p. 68, of 1933.
- `Kerr1963/Defs67.lean` and `Statements67.lean`: `Defs67` adds Christodoulou, Phys. Rev. Lett. 25 (1970), 1596–1597,
  to its sources. The irreducible mass `M_irr² = M r_+ / 2` is derived from Christodoulou's (1), p. 1596, solved with
  `L = a m` (p. 1597) on the branch `m_ir² ≥ m²/2`; the closed form is not printed. It was called
  Christodoulou–Ruffini's; their 1971 paper is cited for the charged case. In `EqKerrFrameDraggingAndPenrose`,
  conclusion (3), p. 1596, gives the range of reversible transformations by its endpoints, and Fig. 1 plots `m`
  against `L`; the strict inequality `M²/2 < M_irr² < M²` is not printed.

The README's account of which citations were checked now names Christodoulou (1970) for `Kerr1963`.

No Lean statement and no proof changed: in the 4 Lean files that differ from `v2.0.4`, the differences are inside
comments and docstrings only. The benchmark files are exported again as `v2.0.5`. Of the Track 1 records, the three
`FLRW1935` statements of `Statements74.lean` and `EqKerrFrameDraggingAndPenrose` differ in their docstrings and line
numbers; the Track 2 and Track 3 records are those of `v2.0.2`, and so are the baselines
([`benchmark/BASELINES.md`](benchmark/BASELINES.md)).

## `v2.0.4`

The comparison of `v2.0.2`, clause by clause, is extended to two more directories in
[`docs/PRINT-COMPARISON.md`](docs/PRINT-COMPARISON.md): `ReissnerNordstrom1916` (Reissner 1916 and Nordström 1918;
for `EqBirkhoffTheorem`, Jebsen 1921 and chapter XV of Birkhoff 1923) and `Hawking1975`, six statements and 69
clauses. With them it covers eight of the eighteen further directories, 40 statements and 222 clauses. Of the 69 new
clauses, 4 state what the print states, 9 a special case of it and one a generalization; 3 state more than it (the
two conclusions and the congruence of `EqBirkhoffTheorem`, whose form Jebsen prints without the value), 3 are
hypotheses the print does not state, and 49 are not in the print. The rule of `v2.0.2` applies: a clause counts as printed only where the page states it in words or in a
display.

Docstrings corrected to match:

- `EqBirkhoffTheorem` (`ReissnerNordstrom1916/Statements66.lean`): the module header called `f` a positive function;
  the statement makes it positive on `(t₁, t₂)` only. The docstring now cites what Jebsen (1921) prints, the metric
  form ((1), p. 3), the vacuum equations ((II), p. 6), that `B` does not depend on `t` (p. 7) and `A = f(t) B`
  ((3), p. 8), and his new time coordinate (p. 8), whose pointwise form is the congruence, and names what is
  unprinted: the domain, the signs, the `C²` hypothesis, `f > 0` and the value `1 − α / r` in this chart, which
  names the target of the congruence. Birkhoff's "by a proper choice of coördinates" (p. 255, once uniqueness is
  shown; concluded on p. 256) is named beside it; the statement gives only the Jacobian of such a change.
- `EqReissnerNordstrom` (same file): the docstring now names the printed sources of the clauses that are printed:
  Nordström's field equations (8), p. 1240, and his solution (11), (12), pp. 1241–1242; Reissner's field in the chart
  `g₁ = −1` (pp. 111–114), in the areal form only for `λ = 0` (p. 120); the divergence equation (Reissner (1), p. 108;
  Nordström, p. 1239); and the zero trace (Nordström's footnote, pp. 1240–1241).
- `ReissnerNordstrom1916/Defs66.lean`: Jebsen's title reads "Einsteinschen", as printed (was "Einstein'schen").
- `Hawking1975/Statements73.lean`: the module header and the three docstrings now say which clauses the paper states
  (four of 36: `κ = 1/(4M)` on p. 209; the step from (2.27), (2.28), p. 210, to (2.29), p. 211, in general and for
  the fraction 1; and its fermion form on p. 211 for the fraction 1) and that the rest is not in it: the paper has no
  Kruskal coordinates, relates `v` and `u` only through phases valid for `v₀ − v` small and positive ((2.17), (2.18),
  p. 209, and their analogues on pp. 212 and 215), continues a coefficient in the frequency `ω′`, and derives the
  relation of `|α|` and `|β|` at each `ω′`, where the statements take the ratio of the integrals as a hypothesis.
  "Gravitational frequency redshift" is now "frequency factor": the paper's word, p. 208, for the wave traced back to
  the collapsing body, is "blue-shift". For a rotating or charged black hole the paper's thermal factor is in
  `ω − mΩ` ((3.4), p. 214) and `ω − eΦ` (p. 215), so the first two clauses of
  `EqHawkingPlanckSpectrumAndEvaporation` are that factor only for `mΩ = 0` and `eΦ = 0`.

One date corrected: the docstrings of `bhEntropy` (`Hawking1974/Defs71.lean`) and `EqHawkingAreaTempAndLaws`
(`Hawking1974/Statements71.lean`) dated the entropy `k_B A / (4 ℓ_P²)` 1973. Bekenstein (1973) writes
`S_bh = η ħ⁻¹ α` with `α = A / 4π` and proposes `η = ½ ln 2` ((4), p. 2334; (14), p. 2337; (16), p. 2338); the factor
1/4 is printed in Hawking (1975), pp. 199 and 203. The date is dropped.

No Lean statement and no proof changed: in the 5 Lean files that differ from `v2.0.3`, the differences are inside
comments and docstrings only. The benchmark files are exported again as `v2.0.4`. Of the Track 1 records, the two
`ReissnerNordstrom1916` statements above, the three `Hawking1975` statements and `EqHawkingAreaTempAndLaws` differ in
their docstrings, and the first five and `EqReissnerNordstromHorizons` in their line numbers; the Track 2 and Track 3
records are those of `v2.0.2`, and so are the baselines ([`benchmark/BASELINES.md`](benchmark/BASELINES.md)).

## `v2.0.3`

Corrections to comments and docstrings in three Lean files.

- `EqReissnerNordstromHorizons` (`ReissnerNordstrom1916/Statements66.lean`): the docstring marked the whole statement
  "Unprinted". Nordström (1918), p. 1242, gives the two zeros of `w²` of his (12) for `α²/4 > ε²` and states that
  `w²` is everywhere positive for `ε² > α²/4`. The docstring now cites the page and names what is not printed: the
  bounds on the roots, that they are the only zeros, the sign as an equivalence and the extremal case.
- `EqReissnerNordstrom` (same file): the docstring attributed `R = 0` and the Kretschmann invariant to Reissner (1916)
  and Nordström (1918), and the module header listed the symmetry, determinant and inverse of the metric under the
  same attribution. Neither paper states `R = 0` or the Kretschmann invariant, nor the symmetry, determinant and
  inverse of `gRN` in its areal-radius chart `(r, θ, φ, t)` (Nordström gives `√−g` in his own chart, and the spatial
  components of the inverse at a point of one axis); they are now marked "Unprinted".
- `WeylPenrose1963/Defs78.lean`, module header: it said that Einstein's `B^ρ_{μστ}` is `−R^{MTW,ρ}_{μστ}`.
  `Core.riemann`, Einstein's `B` of *Die Grundlage* (43), equals MTW's `R^ρ_{μστ}` of their (11.12) term by term;
  the minus sign in `ricci = −R^{MTW}` comes from contracting the first and fourth indices. The conclusions
  `ricci = −R^{MTW}` and `ricciScalar = −R^{MTW}` were right for the same `g_{μν}`; the header now says so.
- `Hawking1975/Defs73.lean`, two citations: `peelingRetarded` cited "eq. (2.15)", which is the Bogoliubov integral
  for `p_ω`; the paper does not display the map, which (2.17) and (2.18), p. 209, imply for `v₀ − v` small and
  positive. `hawkingModeAnalyticCont` cited "§2, pp. 207–208" for the rule `log(−v) ↦ log v − iπ`, which is on no
  page of the paper; the continuation it makes before (2.21), p. 209, is of a Fourier coefficient in the frequency
  `ω′`. Both docstrings now say so.

No Lean statement and no proof changed: in the 3 Lean files that differ from `v2.0.2`, the differences are inside
comments and docstrings only. The benchmark files are exported again as `v2.0.3`. Of the Track 1 records, the two
`ReissnerNordstrom1916` statements above differ in their docstrings, and these two and `EqBirkhoffTheorem` in their
line numbers; the Track 2 and Track 3 records are those of `v2.0.2`, and so are the baselines
([`benchmark/BASELINES.md`](benchmark/BASELINES.md)).

## `v2.0.2`

`v2.0.1` checked the citations of the eighteen further directories against the prints. This release compares the
statements themselves with the printed papers, clause by clause, for six of them: `Lichtquanten1905`,
`Brownsche1905`, `Schwarzschild1916`, `Friedmann1922`, `Lemaitre1927` and `OppenheimerSnyder1939` (34 statements).
The result is [`docs/PRINT-COMPARISON.md`](docs/PRINT-COMPARISON.md): for each clause, the printed page and display, and
whether the statement says the same as the print, a special case of it, more or less than it, or something the print
does not contain. A clause counts as printed only where the page states it in words or in a display; a clause that
follows from printed material by a computation counts as not in the print. Of the 153 clauses, 29 state what the
print states and 107 are not in the print (later material, such as the Eddington–Finkelstein and Kruskal–Szekeres
statements, and steps the print does not display); 16 state a special case, a generalization, less or more than the
print, a different claim, or add a hypothesis; one corrects the step of Einstein's 1922 remark that he withdrew. No
Lean statement and no proof changed: in the 16 Lean files that differ from `v2.0.1`, the differences are inside
comments and docstrings only.

**What the citation check of `v2.0.1` missed**

The comparison found citations, attributions and descriptions that the check of `v2.0.1` had passed. They are
corrected:

- `Lichtquanten1905`: the relation `∂φ/∂ρ = 1/T` is printed in § 3, p. 138 (it was cited as §§ 4–6, pp. 139–144).
  The docstrings called `c` Einstein's notation; the print writes `L` for the speed of light. `wienTotalEntropy` is
  the print's `S = v φ(ϱ, ν) dν` at `dν = 1`, which was not said. The integrated energy is on p. 136 (was
  pp. 135–136), the photoelectric relation on p. 146 (was pp. 145–147). The closed form of the energy for a finite
  `M`, Stokes's rule in wavelengths and the threshold frequency are now marked unprinted. The print does not give the
  value of the slope `dΠ/dν`; it says that the slope does not depend on the substance.
- `Brownsche1905`: the print names neither van 't Hoff, Stokes, Fick nor Stokes–Einstein (for the drag of a sphere it
  cites Kirchhoff, p. 555); the docstrings used those names as the paper's. The hypothesis `∂ν/∂x ≠ 0`, the converse
  direction and the second moment `∫ x² f = 2Dtn` are now marked as not in the print, and the print's initial
  condition, which the statement does not state, is named.
- `Schwarzschild1916`: the symmetry, determinant and inverse of the metric, the scalar and Einstein-tensor clauses of
  the vacuum statement, the derivative `R′` and the Jacobian of the coordinate change are now marked unprinted: the
  paper gives (14) as a line element, and its field equations are (4) only. The unimodular form is (5), p. 190, and
  (6)–(14), pp. 191–194 (was pp. 190–194). The paper does not write `α = 2GM/c²`, and "event horizon" is a later term.
  The chart of the metric, vacuum and Kretschmann statements and the coordinate change of `EqSchwarzschildAuxCoord`
  admit `0 < R < α`, outside the print's range `R > α` (`R` the radius of the print's (14), `x 0` in the statements).
  The Kruskal docstring called the function a bijection onto `(−1, ∞)`; the statement does not say that it takes no
  value `≤ −1`. In the interior
  paper the field equations are printed in trace-reversed form, (5), p. 425; at the surface the print requires all
  metric functions and their first derivatives to be continuous in its chart (7), p. 426, while the statement matches
  one derivative, and in the areal chart of the statement the radial derivative of `g_rr` has opposite signs on the
  two sides.
- `Friedmann1922`: `v2.0.1` quoted Friedmann's (8) as `ρ = 3A/(κR³)`; the docstring now obtains that form from (5) and
  the first integral (6), and says that the print reaches (6) under `R′ ≠ 0`, which the statement does not need. The
  hypotheses of that statement were described as `R > 0` and `ρ` of class `C¹`; the statement has `R ≠ 0` and `ρ`
  differentiable. The de Sitter solution in `cosh` form, marked unprinted, is printed in Lemaître 1927, (12), p. 53.
  For the claim against Einstein's remark: that non-static solutions exist is Friedmann's printed result, which the
  1923 note accepts; the witness and the refutation are unprinted. The remark reaches a constant `R` from
  `∂ρ/∂x₄ = 0` "zusammen mit (8)", which the docstring left out. The symmetry, determinant and inverse of the metric,
  and the cycloid, are now marked unprinted.
- `Lemaitre1927`: `v2.0.1` said that (11), p. 53, is not factored in the print; the factored form is the integrand
  of (16), p. 54. The radius the statements call `R_E` is the print's `R₀`; the print's own `R_E`, (17), p. 54, is a
  different radius. The acceleration and the exponential functions are now marked unprinted. The print states the
  velocity–distance law to first order, for a nearby source; the statement is an exact limit, for `R` continuous and
  positive everywhere and differentiable at `t₀` (the docstring said `C¹` with `R(t₀) > 0`).
- `OppenheimerSnyder1939`: none of the three statements is printed in the paper; `v2.0.1` marked only the closed
  interior. The paper matches interior and exterior by continuity (p. 458), with no extrinsic
  curvature. It states the approach to `r₀ = 2M` as a limit, the exterior time `t → ∞` (p. 456) and a finite comoving
  `τ₀` (p. 459), and no crossing. The divergence of `dt/dτ` stated here and its `t → ∞` are different claims;
  neither implies the other.

**Record, README, explorer**

- Friedmann S1 in the record: the finding now says that `∂ρ/∂x₄ = 0` gives a constant `R` together with Friedmann's
  (8), and quotes the remark's sentence.
- The record, the README and the explorer say that the statements of six further works were compared with the
  prints. In the tables of counts those works show "not listed" (the record lists no misprints for them) where they
  showed "not compared"; the explorer marks them "s/c". The README has a table of the verdicts by directory, and the
  row and card on Oppenheimer–Snyder say that none of its statements is printed in the paper.

**Benchmark**

- The three data files are exported again as `v2.0.2`. Proving track: 26 docstrings and the line numbers of 34
  statements differ from `v2.0.1`; every `lean_statement` and title is identical. Referee track: one `finding` cell
  (Friedmann S1, above). Blind track: one passage, the Friedmann one, now quotes "welche zusammen mit (8) die zeitliche
  Konstanz des Weltradius R erfordert"; its gold verdict is unchanged.
- The Track 2 and Track 3 baselines were run again. Two changed because of those two texts: `lexical_rubric` on
  Track 2 (verdict accuracy 49.7% → 49.0%) and `loocv_multinomial_nb` (Track 2 category accuracy 83.7% → 84.4%;
  Track 3 macro F₁ 0.258 → 0.257, defect F₁ unchanged at 0.692). The Track 1 baselines are carried over from `v2.0.0`.
- The archived model evaluations were measured on the `v1.8.0` files and were not repeated; the run had no Track 3.
  Since `v2.0.0` `scripts/eval_llm.py` adds the definitions of transitively imported modules to a Track 1 prompt, so
  with the current script 35 of the 36 Track 1 prompts of that run differ from the archived ones. With the `v1.8.0`
  script on the `v2.0.2` files, 29 differ (the paper title in all 29, the docstring in 23) and 7 are identical. Of the
  147 Track 2 prompts, whose builder is unchanged, 145 are identical (Friedmann S1 and the 1917 entry D:S1 differ).

## `v2.0.1`

The earlier releases described all thirty-three works in the words that fit only the fifteen papers of Einstein that
were compared with their first prints, and several docstrings and titles named a theorem that the Lean does not
state. This release corrects the text. No Lean statement and no proof changed: in the 60 Lean files that differ from
`v2.0.0`, the differences are inside comments and docstrings only.

**README, citation file, explorer**

- The README separates the fifteen compared papers from the eighteen further works, whose statements are selected
  results in modern notation, and says in one row per work what is stated and what is not.
- The release history that filled the README is replaced by this file.
- In the tables of errata and deviations, a work that was not compared with its print shows "not compared" where it
  showed "0 | 0".
- The explorer's headline, cards and scope table are reworded to match, and it shows "n/c" for those works.
- Rows of the README and cards of the explorer now carry hypotheses that the statements have: the Lemaître redshift is
  for rays with a fixed value of `∫ dt/R`, and the velocity–distance law is a limit for nearby sources; Bell's
  three-angle inequality assumes `B = −A`; the 8/9 bound assumes `ζ(0) > 0` and `ζ` continuous on `[0, R]`; the
  boundary of the conformal map is `T = π − χ` with `0 < χ < π`; the merger bound is for two Schwarzschild black
  holes; the entropy form of the first law assumes `ℓ_P² = ℏ`; the de Sitter card has `ϰ ≠ 0`; the potential of the
  1917 point stars is stated to tend to 0 along points at distance at least `2^n` from the stars of shell `n`. The
  explorer's lapse-and-shift card gives `−2 G_nn` in the `H_i` that the statement uses, its conformal-map card names
  the coordinate functions, the critical-scale card names `critMidCenter` (it named a declaration that does not
  exist), and the two cards on § 14 of the 1916 paper cite p. 804 and pp. 803–804, as the docstrings do.

**Titles and docstrings**

- Titles that named a theorem the Lean does not state now name what is stated. Examples: `ReissnerNordstrom1916`
  states a vacuum reduction for one metric form, not Birkhoff's theorem; `Penrose1965` states a focusing comparison
  and trapped-surface conditions, not the singularity theorem; `Hawking1974` states identities among the Kerr–Newman
  horizon formulas, not the laws of black-hole mechanics; `Hawking1975` states the occupation numbers that follow
  from supplied Bogoliubov relations, not their derivation.
- Docstrings in the eighteen further directories and in `Core/Interop.lean` are reworded in the same way. Several
  statements that are not in the paper their directory is named after are now marked "Unprinted"; the README row of
  each directory names its later material.
- Statements on a metric's determinant say that it is nonzero only where `sin θ ≠ 0` (Eddington–Finkelstein form,
  Painlevé–Gullstrand slices). The Brownian-motion header names the hypotheses `∂ν/∂x ≠ 0` and `n ≠ 0`.
- `Penrose1965` no longer calls its statements or its file titles closed trapped surfaces, an apparent horizon or
  trapped-surface formation: they give the signs of the null expansions of round spheres, also at the surface radius
  of Oppenheimer–Snyder collapse substituted into them. `B = Bᵀ` is no longer called hypersurface-orthogonal.
- The statements of `ReissnerNordstrom1916`, `Kerr1963` and `KerrNewman1965` and their docstrings speak of the
  roots of `f` or `Δ` where they spoke of horizons, event horizons, surface gravity and a Killing horizon generator;
  at `r₊` the statement shows that a vector is null. Definitions keep the usual names of the quantities (for example
  "horizon angular velocity" for `Ω_H`).

**Citations corrected against page images of the prints**

- `Lichtquanten1905`: the Rayleigh–Jeans density is on p. 136 (was p. 135); `φ` and `S` of § 4 are on p. 139 (was
  p. 140).
- `Brownsche1905`: the osmotic pressure is in § 1, p. 551; the Stokes velocity, the equilibrium condition and `D`
  are in § 3, pp. 554–555 (were cited to § 2, pp. 552–556); the displacement formula with `3πkP` is in § 5, p. 559.
- `Schwarzschild1916` (interior solution): the metric functions are (29), p. 430, and the line element is (35),
  p. 431; the pressure is (30), p. 430; the 9/8 limit is unnumbered, pp. 433–434.
- `ReissnerNordstrom1916`: Nordström's title reads "Gravitation Field"; Jebsen's reads "Einstein'schen".
- `Friedmann1922`: the metric is (D₃), p. 381 (was "(D)"); Friedmann's (8) is `ρ = 3A/(κR³)`, so `κρR³ = 3A` (the
  docstring had `A = κρR³`); the periodic world is no. 6, p. 385, and the cycloid form is not printed there.
- `Lemaitre1927`: equations (2)–(5) are on p. 52 (was p. 50); the conservation law in the stated form is (5); (11)
  is on p. 53 and is not factored there; the redshift is (20)–(22), pp. 54–55; the velocity–distance relation is
  (23), p. 55 (was "(24), p. 56").
- `EinsteinRosen1935`: the substitution `u² = r − 2m` is unnumbered, p. 75 (was "eq. (3)").
- `OppenheimerSnyder1939`: the paper treats the marginally bound case `f² = 1` (p. 457); the closed cycloid interior
  stated here is marked "Unprinted".
- `EPR1935`: Bell's own example (1964, p. 199) uses `a·c = 0`, `a·b = b·c = 1/√2`, not the angles `(0, π/3, 2π/3)`
  of the statement.
- `WeylPenrose1963`: Penrose's 1963 letter gives no explicit map for Minkowski space on p. 67; the docstrings now
  say "setting of". The citation of Weyl in the explorer is corrected to Math. Z. 2 (1918), 384–411.

The README lists which prints were read for this check and which sources were not checked.

**Record of errata and deviations**

- The opening, the summary table and the scope section say that the record covers the fifteen papers and one claim
  of Einstein's 1922 remark on Friedmann's paper.
- The release notes that had accumulated in the record are removed; this file carries them.
- In the Friedmann entry, "exhibited an expanding positive-density closed universe" now reads "proves that a
  non-static positive-density closed universe exists", which is what `EqEinstein1922Error` states.
- The opening said that 8 entries are marked "not stated in Lean". The tables have 7 since `v2.0.0`, where the entry
  on the elliptic space (1917 paper, p. 149) points to the statements of leg `59d`; the sentence is corrected.

**Benchmark**

- The three data files are exported again as `v2.0.1`. In the proving track every `lean_statement` is identical to
  `v2.0.0` except that of `EqKerrFrameDraggingAndPenrose`, whose comment lines changed (without its comments it is
  identical); 58 docstrings, 56 titles and the line numbers of 57 statements differ. In the referee track one `effect`
  cell differs (the Friedmann entry above). The blind track is unchanged.
- Track 3 is called "Blind Referee". Its passages are English paraphrases written for the benchmark, not
  quotations of the prints. The Track 3 prompt of `scripts/eval_llm.py` now says so (it said "Primary-source
  excerpt"); no archived model run used that prompt.
- The Track 2 and Track 3 baselines were run again and did not change. The Track 1 baselines are carried over from
  `v2.0.0`, and the archived model evaluations were measured on the `v1.8.0` files.
