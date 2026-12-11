# Foundational physics papers in Lean 4 (1905–1975)

Thirty-three foundational historical physics papers—all four of Albert Einstein's 1905 *Annus Mirabilis* papers, his
1911–1918 general relativity corpus, Karl Schwarzschild's 1916 exterior and interior solutions (extended with
Eddington–Finkelstein and Kruskal–Szekeres horizons), the Reissner–Nordström (1916/1918) charged black hole and
Jebsen–Birkhoff (1921/1923) uniqueness theorem, the 1922–1923 Friedmann–Einstein cosmological exchange, Georges
Lemaître's 1927 expanding universe, Einstein & Rosen's (1935) wormhole bridge and Fuller–Wheeler (1962)
non-traversability, Robertson–Walker–Etherington (1933–1937) unified FLRW cosmology and distance reciprocity,
Einstein–Podolsky–Rosen (1935) with Bell–CHSH–Tsirelson (1964–1980), Tolman–Oppenheimer–Volkoff (1939)
relativistic stars with Buchdahl's (1959) compactness bound, Oppenheimer–Snyder (1939) gravitational collapse to a
black hole, Arnowitt–Deser–Misner (1959–1962) `3+1` Hamiltonian decomposition and Painlevé–Gullstrand foliation,
Weyl (1918) conformal curvature and Penrose (1963/1965) conformal compactification of null infinity `ℐ⁺`, Roy Kerr's
(1963) rotating black hole with the Penrose process, Kerr–Newman's (1965) charged rotating black hole,
Raychaudhuri–Penrose (1955/1965) geodesic focusing and closed trapped surfaces, Bardeen–Carter–Hawking (1971–1974)
black-hole mechanics, and Hawking's (1975) Bogoliubov quantum particle creation and black-hole evaporation—as first
printed, stated in Lean 4 with Mathlib and proved. There are
696 strictly proof-isolated `Prop` statements, each proved by exactly one theorem, plus 9 indexed theorems of the
*E = mc²* paper (705 targets across 33 historical work groups, 1905–1975 plus Tsirelson's 1980 bound) and a 5-module reusable GR core (`EinsteinFormal/Core/`, 3,774 LOC, 165 public
declarations; 294 Lean library files [293 under `EinsteinFormal/` + root `EinsteinFormal.lean`] and 103,214 LOC; 295 first-party `.lean` files / 103,237 LOC including `scripts/Axioms.lean`) bridged to Mathlib's smooth manifolds (`IsManifold`, `TangentSpace`, `mfderiv`, `C²` parallel transport &
geodesics), nonlinear coordinate curvature covariance (`pullbackMetric_einsteinTensor`), and PhysLib/MTW signature conventions (`Core/Interop`). Each statement's
docstring names its passage, quotes the print where there is one (in German, French, or English) and says what is
stated (the formula as printed, the formula corrected where the print is wrong, or the formula under a hypothesis that
the print leaves tacit); what of the passage is not formalized is named there or in the header of the file. Statements
marked unprinted go beyond the print. Approximations are stated as derivatives or with explicit error bounds; the static
Newtonian and retarded 3D ball potential integrals are derived from genuine 3D Lebesgue integration in `Grundlage1916`
leg `38b`, Euler–Lagrange variations from 4D Lebesgue integration in `Hamilton1916` leg `51c`, Brownian mean-squared
displacement from exact 1D Lebesgue Gaussian integration in `Brownsche1905` leg `65`, and Bell/CHSH local
hidden-variable inequalities over arbitrary probability spaces in `EPR1935` leg `69`. For some misprints and argument
slips a statement or theorem also shows the printed form false at an explicit witness.

## The papers

| Paper | Lean directory | Namespace | Statements |
|---|---|---|---|
| *Über einen die Erzeugung und Verwandlung des Lichtes betreffenden heuristischen Gesichtspunkt*, Annalen der Physik 17 (1905), 132–148 § | `Lichtquanten1905` | `Einstein1905.Lichtquanten` | 4 |
| *Über die von der molekularkinetischen Theorie der Wärme geforderte Bewegung von in ruhenden Flüssigkeiten suspendierten Teilchen*, Annalen der Physik 17 (1905), 549–560 § | `Brownsche1905` | `Einstein1905.Brownsche` | 3 |
| *Zur Elektrodynamik bewegter Körper*, Annalen der Physik 17 (1905), 891–921 | `Elektrodynamik1905` | `Einstein1905.Elektrodynamik` | 70 |
| *Ist die Trägheit eines Körpers von seinem Energieinhalt abhängig?*, Annalen der Physik 18 (1905), 639–641 | `Traegheit1905.lean` | `Einstein1905.Traegheit` | 9 indexed theorems |
| *Über den Einfluß der Schwerkraft auf die Ausbreitung des Lichtes*, Annalen der Physik 35 (1911), 898–908 † | `Schwerkraft1911` | `Einstein1911.Schwerkraft` | 15 |
| *Zur allgemeinen Relativitätstheorie* (4 November 1915), Sitzungsberichte 1915, 778–786 | `Nov1915` | `Einstein1915.Nov4` | 31 |
| *Zur allgemeinen Relativitätstheorie, Nachtrag* (11 November 1915), 799–801 | `Nov1915` | `Einstein1915.Nov11` | 6 |
| *Erklärung der Perihelbewegung des Merkur aus der allgemeinen Relativitätstheorie* (18 November 1915), 831–839 | `Nov1915` | `Einstein1915.Nov18` | 41 |
| *Die Feldgleichungen der Gravitation* (25 November 1915), 844–847 | `Nov1915` | `Einstein1915.Nov25` | 14 |
| *Über das Gravitationsfeld eines Massenpunktes & einer Kugel aus inkompressibler Flüssigkeit* (Schwarzschild 1916; horizons 1924/1960), Sitzungsberichte 1916, 189–196 & 424–434 §‖★ | `Schwarzschild1916` | `Einstein1916.Schwarzschild` | 11 |
| *Reissner–Nordström Charged Black Hole & Jebsen–Birkhoff Uniqueness Theorem* (1916–1923), Ann. Phys. 50, 106–120; Nordström 1918; Jebsen 1921; Birkhoff 1923 ‖ | `ReissnerNordstrom1916` | `Einstein1916.ReissnerNordstrom` | 3 |
| *Die Grundlage der allgemeinen Relativitätstheorie*, Annalen der Physik 49 (1916), 769–822 | `Grundlage1916` | `Einstein1916.Grundlage` | 263 |
| *Näherungsweise Integration der Feldgleichungen der Gravitation*, Sitzungsberichte 1916, 688–696 | `Naeherung1916` | `Einstein1916.Naeherung` | 33 |
| *Hamiltonsches Prinzip und allgemeine Relativitätstheorie*, Sitzungsberichte 1916, 1111–1116 † | `Hamilton1916` | `Einstein1916.Hamilton` | 14 |
| *Kosmologische Betrachtungen zur allgemeinen Relativitätstheorie*, Sitzungsberichte 1917, 142–152 ★ | `Kosmologie1917` | `Einstein1917.Kosmologie` | 34 |
| *Über Gravitationswellen*, Sitzungsberichte 1918, 154–167 | `Gravitationswellen1918` | `Einstein1918.Gravitationswellen` | 52 |
| *Prinzipielles zur allgemeinen Relativitätstheorie*, Annalen der Physik 55 (1918), 241–244 † | `Prinzipielles1918` | `Einstein1918.Prinzipielles` | 7 |
| *Kritisches zu einer von Hrn. de Sitter gegebenen Lösung der Gravitationsgleichungen*, Sitzungsberichte 1918, 270–272 † | `DeSitter1918` | `Einstein1918.DeSitter` | 4 |
| *Der Energiesatz in der allgemeinen Relativitätstheorie*, Sitzungsberichte 1918, 448–459 † | `Energiesatz1918` | `Einstein1918.Energiesatz` | 36 |
| *Über die Krümmung des Raumes* (Friedmann 1922) & *Bemerkung / Notiz* (Einstein 1922–1923), Z. Phys. 10, 11, 16 ‡ | `Friedmann1922` | `Einstein1922.Friedmann` | 8 |
| *Un Univers homogène de masse constante et de rayon croissant* (Lemaître 1927), Ann. Soc. Sci. Bruxelles 47A, 49–59 § | `Lemaitre1927` | `Einstein1927.Lemaitre` | 5 |
| *Kinematics and World-Structure & Distance Reciprocity* (Etherington 1933; Robertson 1935–1936; Walker 1937) ∗★ | `FLRW1935` | `Einstein1935.FLRW` | 4 |
| *Can Quantum-Mechanical Description of Physical Reality Be Considered Complete?* (EPR 1935; Bell 1964; CHSH 1969; Tsirelson 1980) ¶★ | `EPR1935` | `Einstein1935.EPR` | 5 |
| *The Particle Problem in the General Theory of Relativity* (Einstein & Rosen 1935; Fuller & Wheeler 1962) ◊★ | `EinsteinRosen1935` | `Einstein1935.EinsteinRosen` | 4 |
| *Static Solutions, Massive Neutron Cores & Buchdahl Compactness Bound* (Tolman 1939; Oppenheimer–Volkoff 1939; Buchdahl 1959) ∗★ | `TOV1939` | `Einstein1939.TOV` | 4 |
| *On Continued Gravitational Contraction* (Oppenheimer & Snyder 1939), Phys. Rev. 56, 455–459 ¶ | `OppenheimerSnyder1939` | `Einstein1939.OppenheimerSnyder` | 3 |
| *Dynamical Structure and 3+1 Hamiltonian Formulation of General Relativity* (Arnowitt, Deser & Misner 1959–1962) ◊ | `ADM1959` | `Einstein1959.ADM` | 3 |
| *Weyl Conformal Curvature & Penrose Conformal Compactification of Null Infinity* (Weyl 1918; Penrose 1963/1965) ◊ | `WeylPenrose1963` | `Einstein1963.WeylPenrose` | 3 |
| *Gravitational Field of a Spinning Mass* (Kerr 1963; Boyer–Lindquist 1967; Penrose 1969; Christodoulou–Ruffini 1971) ¶ | `Kerr1963` | `Einstein1963.Kerr` | 4 |
| *Gravitational Collapse and Space-Time Singularities* (Raychaudhuri 1955; Sachs 1961; Penrose 1965), Phys. Rev. Lett. 14, 57–59 # | `Penrose1965` | `Einstein1965.Penrose` | 3 |
| *Metric of a Rotating, Charged Mass* (Newman et al. 1965), J. Math. Phys. 6, 918–919 # | `KerrNewman1965` | `Einstein1965.KerrNewman` | 3 |
| *Four Laws of Black Hole Mechanics & Hawking Thermodynamics* (Christodoulou–Ruffini 1971; Hawking 1971/1974; Smarr 1973; BCH 1973) # | `Hawking1974` | `Einstein1974.Hawking` | 3 |
| *Particle Creation by Black Holes* (Hawking 1975), Commun. Math. Phys. 43, 199–220 ∗ | `Hawking1975` | `Einstein1975.HawkingRadiation` | 3 |

The papers themselves are not included. Page numbers in the docstrings refer to these first printings.
CPAE in the docstrings is *The Collected Papers of Albert Einstein* (Princeton University Press), cited by volume and
document number; "the CPAE translation" is its English translation supplement.

Release `v1.0` holds the ten papers without a mark (526 statements). Release `v1.1` adds the five papers marked †
(74 statements) and leaves the Lean files of those ten papers unchanged. Release `v1.2` adds two statements on one
sentence of the 1917 paper (pp. 142–143; six new files, numbered 59 and 59b, and two import lines in
`EinsteinFormal.lean`) and changes no other Lean file. Release `v1.2.1` changes no Lean file. It corrects wording: in
this README (what the docstrings and the audit script do, the potential integrals, the namespace of the E = mc² file,
what CPAE is), in the statement index (a note on its last column; underscores that GitHub showed as italics in six
rows are escaped) and in the record, as listed in its last section. Release `v1.3.0` adds 18 `Prop` statements
(bringing the corpus from 602 to 620): leg `59c` (`EqStars143`, an explicit infinite discrete system of equal-mass
point stars on cubic-lattice shells in ℝ³ answering Einstein's 1917 pp. 142–143 footnote 1 directly at the discrete
level), 9 statements closing Phase 3 mathematical gaps (`Nov1915` leg `20b`, `Grundlage1916` legs `29b` and `38b`),
4 reusable GR core and Mathlib smooth-manifold bridge modules (`EinsteinFormal/Core/`), and 8 statements in
`Friedmann1922` leg `60` (marked ‡, formalizing Friedmann's 1922 non-stationary cosmology and refuting Einstein's 1922
*Bemerkung* error). Release `v1.4.0` adds 25 `Prop` statements (bringing the corpus from 620 to 645, and 654 total
targets across 20 works): Riemann flatness sufficiency (`Grundlage1916` leg `28b`), `S³ → ℝP³` elliptic quotient and
volume (`Kosmologie1917` leg `59d`), integral variational Euler–Lagrange derivations (`Hamilton1916` leg `51c`),
Schwarzschild's 1916 exterior and interior solutions with the exact Kretschmann scalar and Buchdahl bound
(`Schwarzschild1916` legs `61`–`62`, marked §), Lemaître's 1927 expanding universe and Hubble–Lemaître law
(`Lemaitre1927` leg `63`, marked §), and the two remaining 1905 *Annus Mirabilis* papers (`Lichtquanten1905` leg `64` and `Brownsche1905` leg `65`, marked §). Release `v1.5.0` adds 6 `Prop` statements
(bringing the corpus from 645 to 651, and 660 total targets across 21 works) plus a multi-provider stdlib-only
LLM evaluation harness ([`scripts/eval_llm.py`](scripts/eval_llm.py)): Eddington–Finkelstein regular horizon
coordinates across `r = α`, event-horizon causal trapping & finite proper-time infall, and the Kruskal–Szekeres
maximal analytic extension (`Schwarzschild1916` leg `61b`, marked ‖), together with the Jebsen–Birkhoff uniqueness
theorem for dynamical spherically symmetric vacuum spacetimes, the full 16-component Reissner–Nordström
Einstein–Maxwell solution with exact Kretschmann scalar, and complete horizon classification (`ReissnerNordstrom1916`
leg `66`, marked ‖). Release `v1.6.0` adds 10 `Prop` statements across three landmark works marked ¶ (bringing the
corpus from 651 to 661 `Prop` statements, and 670 total targets across 24 works, 1905–1963) plus live Gemini frontier
evaluations on `EinsteinBench` ([`benchmark/llm_eval_v1.6.0.json`](benchmark/llm_eval_v1.6.0.json)): Roy Kerr's 1963
rotating black hole—verifying all 16 Boyer–Lindquist vacuum Einstein equations, determinant, inverse, Schwarzschild and
flat oblate-spheroidal limits, horizons and ergosphere, ZAMO frame dragging, null Killing horizon, forced corotation,
explicit timelike negative-energy Penrose orbits, rotational energy extraction, and the Christodoulou–Ruffini
irreducible-mass bound (`Kerr1963` leg `67`); Oppenheimer & Snyder's 1939 gravitational collapse proving scalar
junction and horizon identities across the stellar boundary in the closed Friedmann cycloid parametrization with finite
proper-time Eddington–Finkelstein horizon crossing and infinite exterior coordinate-time redshift
(`OppenheimerSnyder1939` leg `68`); and the EPR (1935) spin-½ singlet, measure-theoretic Bell (1964) and CHSH (1969)
local hidden-variable bounds over arbitrary probability spaces, Bell's no-go theorem, and Tsirelson's (1980) universal
`2√2` bound (`EPR1935` leg `69`). Release `v1.7.0` adds 9 `Prop` statements across three landmark works marked `#`
(bringing the corpus from 661 to 670 `Prop` statements, and 679 total targets across 27 works, 1905–1974), adds an
interactive Swiss-monochrome `EinsteinBench` leaderboard to the Audit tab of the web explorer, and expands live Gemini
evaluations with head-to-head `gemini-3.1-pro-preview` vs. `gemini-3.8-flash` proving benchmarks: Raychaudhuri's (1955)
tensor decomposition, finite-affine-parameter conjugate-point blow-up, and Penrose (1965) closed trapped surfaces in
Eddington–Finkelstein horizons and Oppenheimer–Snyder collapse (`Penrose1965` leg `70`); Newman et al.'s (1965) full
16-component charged rotating Kerr–Newman Einstein–Maxwell solution with exterior derivative, all 64 Bianchi
identities, source-free covariant Maxwell equations `∇_μ F^{μν} = 0`, exact Kerr (`Q = 0`) and Reissner–Nordström
(`a = 0`) limits, and complete horizon classification (`KerrNewman1965` leg `72`); and Bardeen–Carter–Hawking
(1971–1974) black-hole mechanics—the Christodoulou–Ruffini mass identity, Smarr (1973) formula, exact multivariate
`HasFDerivAt` First Law `dM = (κ/8π) dA + Ω_H dJ + Φ_H dQ`, Hawking's (1971) 29.3% binary-merger efficiency bound,
Bekenstein–Hawking entropy, Hawking (1974) temperature with negative Schwarzschild heat capacity `dT_H/dM < 0`, and
Third-Law extremal vanishing (`Hawking1974` leg `71`). Release `v1.8.0` completes the 1905–1975 physics arc by adding
9 `Prop` statements across three foundational works marked `∗` (bringing the corpus from 670 to 679 `Prop` statements,
and 688 total targets across 30 works), expands `EinsteinFormal/Core/` to 5 modules (`Core/ManifoldBridge` `C²`
parallel transport & chart-independent geodesics plus `Core/Interop` PhysLib/MTW & Mathlib `LinearMap.BilinForm`
adapters), archives expanded live Gemini frontier evaluations across all 19 post-1927 showcase targets
([`benchmark/llm_eval_v1.7.0.json`](benchmark/llm_eval_v1.7.0.json)), and upgrades the Audit leaderboard with a
side-by-side Flash vs. Pro pass matrix: Robertson–Walker–Etherington (1933–1937) unified FLRW cosmology for arbitrary
spatial curvature `k ∈ ℝ` with all 16 Einstein equations, exact closed/flat/open pullbacks, Etherington reciprocity
`d_L = (1+z)² d_A`, and second-order Hubble–deceleration expansion `d²d_L/dz²|_{z=0} = (1 − q₀)/H₀` (`FLRW1935` leg `74`);
Tolman–Oppenheimer–Volkoff (1939) relativistic stars deriving all 16 perfect-fluid Einstein equations, the TOV
hydrostatic-equilibrium ODE, Schwarzschild interior match, and Buchdahl's (1959) universal `2M/R < 8/9` compactness
bound for any smooth non-increasing density profile (`TOV1939` leg `75`); and Hawking's (1975) Bogoliubov quantum
particle creation from Kruskal null-ray peeling and lower-half-plane complex analytic continuation, Bose–Einstein /
Fermi–Dirac / greybody Planck emission spectra, exact Schwarzschild Stefan–Boltzmann power `P(M) ∝ M⁻²`, and
closed-form cubic evaporation `M(t) = M₀(1 − t/t_evap)^(1/3)` with runaway heating `T_H → +∞` (`Hawking1975` leg `73`). Release `v1.9.0` adds 9 strictly proof-isolated `Prop` statements across three foundational works marked `◊` (bringing the corpus from 679 to 688 `Prop` statements, and 697 total targets across 33 work groups, 276 Lean library files [275 under `EinsteinFormal/`], 99,184 LOC), archives live `v1.8.0` Gemini evaluations (`benchmark/llm_eval_v1.8.0.json`: 0/9 on `FLRW1935` + `TOV1939` + `Hawking1975`, 0/28 passes on post-1927 showcase targets with 0 API errors), adds a 46-run Lean 4 compiler failure-mode taxonomy to `scripts/eval_llm.py` and the Explorer Audit tab, enforces Draft 2020-12 JSON Schema validation (`benchmark/schema.json`) inside `scripts/export_benchmark.py --check`, and equips the web explorer with per-statement benchmark provenance badges and a 33-node dependency graph with transitive highlighting: Einstein & Rosen (1935) two-sheeted bridge metric, all 16 vacuum Einstein equations on `u ≠ 0`, `4π α²` minimal throat flare-out, Kruskal–Szekeres global 4D coordinate map/pullback, and Fuller–Wheeler (1962) causal non-traversability (`EinsteinRosen1935` leg `76`); Arnowitt–Deser–Misner (1959–1962) `3+1` lapse–shift Schur decomposition, `π^{ij}` Legendre duality, DeWitt supermetric kinetic identity, Bianchi I / Kasner Gauss–Codazzi Hamiltonian constraint, and Painlevé–Gullstrand / FLRW foliations (`ADM1959` leg `77`); and Weyl (1918) trace-free conformal tensor and Ricci-flat `C² = K` reduction, uniform conformal flatness of arbitrary-`k` FLRW (`C_{ρσμν} = 0`) vs. Schwarzschild tidal `C_{abcd}C^{abcd} = 12α²/r⁶ ≠ 0`, and Penrose (1963/1965) conformal compactification onto Einstein's static cylinder with outgoing radial null rays (`t = u + r`) reaching future null infinity `ℐ⁺` (`WeylPenrose1963` leg `78`). Release `v2.0.0` (additions marked ★) adds 8 strictly proof-isolated `Prop` statements across 6 new sub-legs (bringing the corpus to 696 `Prop` statements + 9 `Traegheit1905` theorems = 705 targets across 33 work groups, 294 Lean library files [293 under `EinsteinFormal/` + root `EinsteinFormal.lean`], 103,214 LOC, 11,762 audited constants), completes full nonlinear Riemann/Ricci/Einstein curvature pullback covariance and `ChartCovTensor2.toLeviCivitaConnection` in `Core/Interop.lean` (`2,058` LOC, `59` public declarations), proves Schwarzschild exterior vacuum strictly by geometric pullback from Eddington–Finkelstein without importing `Proofs61` (`Schwarzschild1916` leg `61c`: `EqGeometricVacuumTransport`), establishes the full continuous two-regime power-law `β ∈ (2/3, 1)` averaging phase transition and `β = 4/5` critical boundary in the 1917 discrete star model (`Kosmologie1917` leg `59e`: `EqStarsScaleRegimes`, `EqStarsCriticalScaleBoundary`), bridges `EPR1935` directly to Mathlib's abstract noncommutative ordered `★`-algebra CHSH inequality (`EPR1935` leg `69b`: `EqGeneralStarAlgebraTsirelson`, `EqMatrixCHSHTupleAndSingletRecovery`), explicitly characterizes the Einstein–Rosen 3D spatial slice embedding vs. 4D throat collapse (`EinsteinRosen1935` leg `76b`: `EqEinsteinRosenThroatDegeneracyAndSliceEmbedding`), the FLRW Lorentzian signature boundary (`FLRW1935` leg `74b`: `EqFLRWLorentzianDomain`), and Buchdahl's sharp quadratic central-lapse margin (`TOV1939` leg `75b`: `EqBuchdahlQuantitativeMargin`), and upgrades `EinsteinBench` to 3 tracks with Track 3 Blind Referee (`88` paper-stratified primary-source passages across 13 works [1905–1922]: `44` controls + `44` balanced defects) plus transitive `Defs*`/`Core.*` context resolution (`--context-mode transitive`) in `scripts/eval_llm.py`.

## Formal Scope & Supplied Premises

To keep theorem hypotheses transparent without overclaiming beyond coordinate charts or supplied boundary-value ODEs, `v2.0.0` documents formal scope explicitly across seven flagship areas (four adding new companion characterizations `76b`, `74b`, `75b`, `69b`, and three detailing prior legs `66`, `68`, `78`):

| Area | Leg(s) | Exact Formal Scope |
|---|---|---|
| **Einstein–Rosen Bridge** | `76`, `76b` | `erKruskalMap` is a global smooth 4D map / metric pullback (non-injective at `u = 0`: `(0, θ, φ, t) ↦ (0, θ, φ, 0)`, `det J₄ = 0`; 16 vacuum eqs on `u ≠ 0`), while every fixed-`t` 3D spatial slice map is injective with `0 < det J₃` across `u = 0` (`EqEinsteinRosenThroatDegeneracyAndSliceEmbedding`). |
| **FLRW Radial Domain** | `74`, `74b` | For `a(t) ≠ 0, r ≠ 0, sin θ ≠ 0`, reduced-circumference coordinates carry Lorentzian signature `(−,−,−,+)` iff `0 < 1 − k r²` (`|r| < 1/√k` for `k > 0`), with an explicit `(+,−,−,+)` algebraic extension witness at `k = 1, r = 2, a = 1` beyond `1 − k r² = 0` (`EqFLRWLorentzianDomain`). |
| **Buchdahl Compactness** | `75`, `75b` | Assumes `ζ` continuous on `[0, R]` and positive `C²` on `(0, R]`, differentiable `m` on `(0, R]` with `(m/r³)' ≤ 0`, the isotropic Buchdahl ODE, and both boundary matchings at `R`; yields `2M/R ≤ 8/9 − (4/9) ζ₀ (1 + ζ₀)` (strict when `ζ₀ > 0`) and Schwarzschild interior equality (`EqBuchdahlQuantitativeMargin`). |
| **Birkhoff Reduction** | `66` | Vacuum reduction within a supplied diagonal areal-radius ansatz (`A, B > 0`, `C²` on a `(t, r)` rectangle), deriving `f(t) > 0` and constant `α` with `B = 1 − α/r`, `A = f(t) B`, and pointwise congruence by `diag(1, 1, 1, √f)`. |
| **Oppenheimer–Snyder Collapse** | `68` | Proves scalar matching identities (mass/radius, boundary speed, angular extrinsic-curvature scalar, exterior 4-velocity normalization) and horizon/redshift bounds in the supplied cycloidal parametrization. |
| **Penrose Conformal Infinity** | `78` | Proves conformal metric pullback `Jᵀ g_Mink J = Ω⁻² g_cyl`, `ℐ⁺` regularity (`Ω = 0, ∂_T Ω ≠ 0`), and outgoing radial null-ray (`t = u + r`) endpoint limits on Minkowski spacetime. |
| **EPR–Bell–Tsirelson** | `69`, `69b` | Pairs Mathlib's general ordered `StarOrderedRing` `tsirelson_inequality` and commutative `≤ 2` bound (`EqGeneralStarAlgebraTsirelson`) with the concrete real `Matrix (Fin 4) (Fin 4) ℝ`, `Fin 4 → ℝ` unit-vector, planar Pauli singlet specialization (`EqMatrixCHSHTupleAndSingletRecovery`). |

## Layout

Each directory under `EinsteinFormal/` is split into numbered legs. A leg is one group of files with the same number:
`StatementsN.lean` (the statements, each a `def X : Prop` with a docstring naming the passage), `ProofsN.lean` (each
statement proved by one `theorem x : X`) and, where the leg needs new definitions, `DefsN.lean`. The first leg of
`Nov1915` has no number (`Defs.lean`, `Statements.lean`, `Proofs.lean`). A letter after the number
(`Statements53b.lean`, `Proofs58a.lean`) marks a further file of the same leg. To read a result, open the statement in
the `Statements` file; its proof is in the `Proofs` file with the same number. [`STATEMENTS.md`](STATEMENTS.md) lists
every statement with its theorem, file and the start of its docstring.

## Building and checking

Toolchain: Lean `v4.35.0` (`lean-toolchain`) and Mathlib `v4.35.0` (commit
`56a005855ea17e0b0958f73ec801ae140b0a1679`, pinned in `lake-manifest.json`). With
[elan](https://github.com/leanprover/elan) installed:

```sh
lake exe cache get                    # download Mathlib's prebuilt files
lake build
python3 scripts/lean_audit.py --lean
```

`scripts/lean_audit.py` (Python 3 standard library only) checks, from the text of the files, that each statement has
exactly one theorem declared for it and that `STATEMENTS.md` is up to date. With `--lean` it also runs `lake build`,
has Lean check each of the 696 theorems against its statement (`example : X := x`), and runs
[`scripts/Axioms.lean`](scripts/Axioms.lean), which collects the axioms of every declaration in the library. The
result is that every declaration depends only on `propext`, `Classical.choice` and `Quot.sound`; there is no `sorry`.

## Errata and deviations

A Lean theorem cannot prove a false formula, so where the print has a misprint or an argument slip, or leaves a premise
or a convention unstated, the Lean statement departs from it.
<!-- errata-counts: generated, do not edit -->

[`docs/ERRATA-AND-DEVIATIONS.md`](docs/ERRATA-AND-DEVIATIONS.md) lists every such place, with the declarations
that state it where there are any: 102 errata (misprints, and claims false in a case they cover) and 45
deviations (a premise the paper does not give or gives elsewhere, a convention left unstated, a derivation
omitted, a point of wording, or a notation that is correct as written).
Slips in German words and equation numbering are not counted.

| Paper | Errata | Deviations |
|---|---|---|
| Über einen die Erzeugung und Verwandlung des Lichtes betreffenden heuristischen Gesichtspunkt (1905) § | 0 | 0 |
| Über die von der molekularkinetischen Theorie der Wärme geforderte Bewegung (1905) § | 0 | 0 |
| Zur Elektrodynamik bewegter Körper (1905) | 9 | 9 |
| Ist die Trägheit eines Körpers von seinem Energieinhalt abhängig? (1905) | 0 | 0 |
| Über den Einfluß der Schwerkraft auf die Ausbreitung des Lichtes (1911) † | 0 | 0 |
| Zur allgemeinen Relativitätstheorie (4 November 1915) | 6 | 1 |
| Nachtrag (11 November 1915) | 1 | 2 |
| Erklärung der Perihelbewegung des Merkur (18 November 1915) | 11 | 2 |
| Die Feldgleichungen der Gravitation (25 November 1915) | 0 | 0 |
| Über das Gravitationsfeld eines Massenpunktes & einer Kugel (Schwarzschild 1916; horizons 1924/1960) §‖ | 0 | 0 |
| Reissner–Nordström Charged Black Hole & Jebsen–Birkhoff Uniqueness (1916–1923) ‖ | 0 | 0 |
| Die Grundlage der allgemeinen Relativitätstheorie (1916) | 29 | 11 |
| Näherungsweise Integration der Feldgleichungen der Gravitation (1916) | 17 | 2 |
| Hamiltonsches Prinzip und allgemeine Relativitätstheorie (1916) † | 5 | 0 |
| Kosmologische Betrachtungen zur allgemeinen Relativitätstheorie (1917) | 2 | 8 |
| Über Gravitationswellen (1918) | 14 | 4 |
| Prinzipielles zur allgemeinen Relativitätstheorie (1918) † | 1 | 1 |
| Kritisches zu einer von Hrn. de Sitter gegebenen Lösung der Gravitationsgleichungen (1918) † | 3 | 0 |
| Der Energiesatz in der allgemeinen Relativitätstheorie (1918) † | 3 | 5 |
| Über die Krümmung des Raumes & Bemerkung / Notiz (1922–1923) ‡ | 1 | 0 |
| Un Univers homogène de masse constante et de rayon croissant (Lemaître 1927) § | 0 | 0 |
| Kinematics and World-Structure & Etherington Reciprocity (1933–1937) ∗ | 0 | 0 |
| EPR Paradox, Bell–CHSH Inequalities & Tsirelson Bound (1935–1980) ¶ | 0 | 0 |
| The Particle Problem in the General Theory of Relativity (Einstein & Rosen 1935) ◊ | 0 | 0 |
| Static Solutions, Massive Neutron Cores & Buchdahl Bound (1939/1959) ∗ | 0 | 0 |
| On Continued Gravitational Contraction (Oppenheimer & Snyder, 1939) ¶ | 0 | 0 |
| Dynamical Structure and 3+1 Hamiltonian Formulation of GR (ADM 1959–1962) ◊ | 0 | 0 |
| Weyl Conformal Curvature & Penrose Null Infinity (1918/1963–1965) ◊ | 0 | 0 |
| Gravitational Field of a Spinning Mass & Penrose Process (Kerr 1963–1971) ¶ | 0 | 0 |
| Raychaudhuri Focusing & Penrose Singularity Theorem (1955/1965) # | 0 | 0 |
| Metric of a Rotating, Charged Mass (Kerr–Newman, 1965) # | 0 | 0 |
| Four Laws of Black Hole Mechanics & Hawking Thermodynamics (1971–1974) # | 0 | 0 |
| Particle Creation by Black Holes (Hawking 1975) ∗ | 0 | 0 |
| **Total** | **102** | **45** |

The five papers marked † were added in release v1.1; the 1922–1923 cosmological exchange marked ‡ was added in release
v1.3.0; the four works marked § were added in release v1.4.0; the horizon extension and Reissner–Nordström /
Jebsen–Birkhoff work marked ‖ were added in release v1.5.0; the three works marked ¶ (Kerr 1963,
Oppenheimer–Snyder 1939, EPR–Bell–CHSH–Tsirelson 1935–1980) were added in release v1.6.0; the three works marked #
(Raychaudhuri–Penrose 1955/1965, Kerr–Newman 1965, Black-Hole Mechanics & Hawking Thermodynamics 1971–1974) were added
in release v1.7.0; the three works marked ∗ (Robertson–Walker–Etherington unified FLRW cosmology 1933–1937,
Tolman–Oppenheimer–Volkoff relativistic stars & Buchdahl bound 1939/1959, and Hawking 1975 Bogoliubov particle creation)
were added in release v1.8.0; and the three works marked ◊ (Einstein–Rosen bridge & Kruskal non-traversability 1935/1962,
ADM 3+1 Hamiltonian GR & Painlevé–Gullstrand foliation 1959–1962, and Weyl conformal curvature & Penrose conformal infinity 1918/1963–1965)
were added in release v1.9.0. The original ten papers account for 89 errata and 39 deviations (release v1.0 listed 40 deviations;
one entry is withdrawn, see the record's last section), the five v1.1 papers for 12 and 6, the 1922–1923 exchange for
1 erratum and 0 deviations, and the v1.4.0–v1.9.0 works for 0 and 0.

<!-- /errata-counts -->

Three of them:

- *Näherungsweise Integration* (1916), p. 695: the mean radiation over all directions, ⅔ ΣJ⃛², is not fixed by the two
  reasons the paper gives for it. The mean of (20) is (7 ΣJ⃛² + (ΣJ⃛_αα)²)/15, and the total (21) exceeds the total of
  that mean by ϰ/80π [ΣJ⃛² − ⅓ (ΣJ⃛_αα)²], which for ϰ > 0 is positive unless J⃛ is a multiple of the identity
  (`EqMean695`, `EqTotal695`).
- *Näherungsweise Integration* (1916), Nachtrag, p. 696: the claim that the ten equations of the plane-wave Ansatz
  with √g = 1 (to first order, Σ α_αα = 0) leave only α₂₂, α₃₃ and α₂₃ is false; the wave types a, b and c also survive. It holds for a representative modulo those three
  coordinate waves, or with α_μ4 = 0 added (`EqTen696`, `nachtrag_representative`, `nachtrag_gauge4`).
- *Die Grundlage* (1916), p. 819, (70a): α = ϰM/4π, where the print has ϰM/8π; stated for the field of a homogeneous
  sphere outside it (`EqAlpha70a`).

## Web explorer and benchmark

- **Interactive explorer:** [`scripts/build_site.py`](scripts/build_site.py) generates a static monochrome explorer of
  all 33 work groups, 705 statements/theorems, 147 errata and deviations, the 5-module `Core/` & nonlinear curvature
  covariance / project `Core.ChartCovTensor2` (`Core/ManifoldBridge.lean`) / PhysLib interop showcase, KaTeX formula rendering, per-statement
  `EinsteinBench` provenance badges, interactive Track 1, Track 2, & Track 3 (Blind Referee) leaderboards with a
  head-to-head Flash vs. Pro kernel-verified pass matrix and 46-run compiler failure diagnostics, Formal Scope &
  Supplied Premises disclosures, one-click BibTeX and Lean 4 import copy controls, and a 33-work 6-column dependency
  graph with BFS transitive closure highlighting (published via GitHub Pages at
  <https://scottdhughes.github.io/einstein-lean/>; run locally with `python3 scripts/build_site.py --out _site --verify`).
- **EinsteinBench (`v2.0.0`):** [`benchmark/`](benchmark/README.md) exports three JSONL tracks directly from the
  corpus—705 physics proving targets (696 strictly proof-isolated `Prop` statements + 9 *E = mc²* theorems), 147
  formal-referee findings, and 88 paper-stratified primary-source passages across 13 works (1905–1922: 44 controls + 44
  balanced defects with opaque hash IDs and automated blindness checks)—validated against Draft 2020-12 [`benchmark/schema.json`](benchmark/schema.json), along
  with an isolated Lean 4 verifier ([`scripts/grade_benchmark.py`](scripts/grade_benchmark.py)), a multi-provider LLM
  evaluation harness supporting transitive `Defs*`/`Core.*` context resolution
  ([`scripts/eval_llm.py`](scripts/eval_llm.py)), deterministic baselines
  ([`benchmark/baselines_v2.0.0.json`](benchmark/baselines_v2.0.0.json)), archived live Gemini frontier evaluations
  ([`benchmark/llm_eval_v1.8.0.json`](benchmark/llm_eval_v1.8.0.json)), and [`benchmark/BASELINES.md`](benchmark/BASELINES.md).

## License

Apache License 2.0; see [`LICENSE`](LICENSE). Copyright 2026 Scott D. Hughes.
