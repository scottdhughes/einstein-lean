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
