# Statements compared with the printed papers

Each clause of the 62 statements in the nine directories below was compared with the printed pages of the papers that the introduction of its section names. A clause is a conjunct of a statement, or one direction of an equivalence. A clause counts as printed only when a page of those papers states it in words or in a display; a clause that adds a value, a rate or a formula to printed words is rated STRONGER. Counted as notation: other names, units and signature, a nonzero factor, moving a term, a change of chart, the reversal of time, and reading the components off a printed line element. Einstein's field equations with the Ricci tensor and with the Einstein tensor count as one system. Jacobians, inverses and the values of determinants are not counted as notation. A printed general formula taken at one point or at one value of a parameter gives a SPECIAL CASE. What a paper lays down for every metric, as a definition or a convention (a symmetrical metric tensor, a negative determinant), is not counted as a statement about the metric of the clause; the note names it. A clause that follows from the printed text only by a derivation is rated NOT IN PRINT, and its note gives the nearest printed passage. Page numbers are the printed page numbers of the journal or book.

Verdicts:

- **SAME**: the clause states what the page states, up to notation.
- **SPECIAL CASE**: the clause is a special case of the printed statement.
- **GENERALIZATION**: the clause states the printed result on a larger domain or with fewer hypotheses.
- **WEAKER**: the clause states less than the page: where the page applies, the printed statement implies it, not conversely.
- **STRONGER**: the clause states more than the page.
- **DIFFERS**: the page makes a claim about the same quantity, and neither claim implies the other.
- **HYPOTHESIS NOT IN PRINT**: the clause matches the page but adds a hypothesis the page does not state at that point.
- **NOT IN PRINT**: the page does not state the clause; the note gives the nearest printed passage.
- **PRINT WRONG**: the page states something false, and the clause states the correct form.

## References

- A. Einstein, *Über einen die Erzeugung und Verwandlung des Lichtes betreffenden heuristischen Gesichtspunkt*, Annalen der Physik 17 (1905), 132–148.
- A. Einstein, *Über die von der molekularkinetischen Theorie der Wärme geforderte Bewegung von in ruhenden Flüssigkeiten suspendierten Teilchen*, Annalen der Physik 17 (1905), 549–560.
- K. Schwarzschild, *Über das Gravitationsfeld eines Massenpunktes nach der Einsteinschen Theorie*, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1916, 189–196 (the exterior paper).
- K. Schwarzschild, *Über das Gravitationsfeld einer Kugel aus inkompressibler Flüssigkeit nach der Einsteinschen Theorie*, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1916, 424–434 (the interior paper).
- A. S. Eddington, *A Comparison of Whitehead's and Einstein's Formulæ*, Nature 113 (1924), 192.
- D. Finkelstein, *Past-Future Asymmetry of the Gravitational Field of a Point Particle*, Physical Review 110 (1958), 965–967.
- M. D. Kruskal, *Maximal Extension of Schwarzschild Metric*, Physical Review 119 (1960), 1743–1745.
- G. Szekeres, *On the singularities of a Riemannian manifold*, Publicationes Mathematicae Debrecen 7 (1960), 285–301.
- R. Penrose, *Gravitational Collapse and Space-Time Singularities*, Physical Review Letters 14 (1965), 57–59.
- H. Reissner, *Über die Eigengravitation des elektrischen Feldes nach der Einsteinschen Theorie*, Annalen der Physik 50 (1916), 106–120.
- G. Nordström, *On the Energy of the Gravitation Field in Einstein's Theory*, Proc. Kon. Ned. Akad. Wet. 20 (1918), 1238–1245.
- J. T. Jebsen, *Über die allgemeinen kugelsymmetrischen Lösungen der Einsteinschen Gravitationsgleichungen im Vakuum*, Arkiv för Matematik, Astronomi och Fysik 15 (1921), N:o 18.
- G. D. Birkhoff, *Relativity and Modern Physics*, Harvard University Press (1923), chapter XV, pp. 241–256.
- A. Friedmann, *Über die Krümmung des Raumes*, Zeitschrift für Physik 10 (1922), 377–386.
- A. Einstein, *Bemerkung zu der Arbeit von A. Friedmann „Über die Krümmung des Raumes“*, Zeitschrift für Physik 11 (1922), 326.
- A. Einstein, *Notiz zu der Arbeit von A. Friedmann „Über die Krümmung des Raumes“*, Zeitschrift für Physik 16 (1923), 228.
- G. Lemaître, *Un Univers homogène de masse constante et de rayon croissant rendant compte de la vitesse radiale des nébuleuses extra-galactiques*, Annales de la Société Scientifique de Bruxelles 47A (1927), 49–59.
- A. S. Eddington, *On the Instability of Einstein's Spherical World*, Monthly Notices of the Royal Astronomical Society 90 (1930), 668–678.
- I. M. H. Etherington, *On the Definition of Distance in General Relativity*, Philosophical Magazine (7) 15 (1933), 761–773.
- H. P. Robertson, *Relativistic Cosmology*, Reviews of Modern Physics 5 (1933), 62–90 (Robertson 1933).
- H. P. Robertson, *Kinematics and World-Structure*, Astrophysical Journal 82 (1935), 284–301 (Robertson 1935).
- H. P. Robertson, *Kinematics and World-Structure. II*, Astrophysical Journal 83 (1936), 187–201 (Robertson 1936a).
- H. P. Robertson, *Kinematics and World-Structure. III*, Astrophysical Journal 83 (1936), 257–271 (Robertson 1936b).
- A. G. Walker, *On Milne's Theory of World-Structure*, Proceedings of the London Mathematical Society (2) 42 (1937), 90–127.
- J. R. Oppenheimer and H. Snyder, *On Continued Gravitational Contraction*, Physical Review 56 (1939), 455–459.
- S. W. Hawking, *Particle Creation by Black Holes*, Communications in Mathematical Physics 43 (1975), 199–220; the erratum, 46 (1976), 206, gives only the date of receipt.

## Lichtquanten1905

Paper compared: Einstein, Annalen der Physik 17, 132–148. The print writes L for the speed of light (the statements' c) and lg for the natural logarithm.

### `EqRayleighJeansDiverge` (`Statements64.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| ∫₀^M ρ_RJ(ν) dν = (8πRT/(3Nc³))·M³ for every M, with ρ_RJ = (R/N)(8πν²/c³)T | p. 136 | unnumbered | NOT IN PRINT | nearest: p. 136, ∫₀^∞ ϱ_ν dν = (R/N)(8π/L³)T ∫₀^∞ ν² dν = ∞ (L is the speed of light); for a finite range the page has only words, «Je weiter nämlich der Schwingungszahlenbereich der Resonatoren gewählt wird, desto größer wird die Strahlungsenergie des Raumes». |
| ∫₀^M ρ_RJ dν → +∞ as M → +∞ | p. 136 | unnumbered | SAME | The printed «= ∞» taken as the limit of the integrals up to M. Print L = statement c. |

### `EqWienEntropyVolume` (`Statements64.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| ∂φ/∂ϱ = 1/T at Wien's ϱ = αν³·exp(−βν/T), for φ(ϱ) = −(ϱ/βν)(ln(ϱ/αν³) − 1) | pp. 138–139 | unnumbered (§ 3, § 4) | WEAKER | p. 138 states ∂φ/∂ϱ = 1/T; p. 139 integrates it along Wien's law and fixes φ «mit Rücksicht darauf, daß φ für ϱ = 0 verschwindet». The statement gives only the derivative of the printed φ, which fixes φ up to a function of ν. lg = ln. |
| S(E, v) − S(E, v₀) = (E/βν)·ln(v/v₀), with S(E, v) = v·φ(E/v, ν) | p. 139; p. 142 | unnumbered | SAME | S − S₀ = (E/βν) lg(v/v₀), repeated on p. 142 (§ 6). lg = ln. The statement's S is the print's S = vφ(ϱ, ν)dν (p. 139) at dν = 1; the difference does not depend on dν. |
| (⟹) for v ≠ v₀: if S(E, v) − S(E, v₀) = (R/N)·n·ln(v/v₀), then n = E/((R/N)βν) | pp. 142–143 | unnumbered (§ 6) | HYPOTHESIS NOT IN PRINT | The print reads the quantum size off the exponent of W: the radiation behaves «so, wie wenn sie aus voneinander unabhängigen Energiequanten von der Größe Rβν/N bestünde» (p. 143). It takes v as any part of v₀ («in dem Teilvolumen v des Volumens v₀», p. 143); the hypothesis v ≠ v₀, needed for a comparison at one v, is not stated. |
| (⟸) if n = E/((R/N)βν), then S(E, v) − S(E, v₀) = (R/N)·n·ln(v/v₀) | pp. 142–143 | unnumbered (§ 6) | SAME | S − S₀ = (R/N) lg[(v/v₀)^((N/R)(E/βν))], compared on p. 143 with S − S₀ = (R/N) lg W; with W = (v/v₀)ⁿ (p. 142) this is the clause. |

### `EqStokesRule1905` (`Statements64.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| if (R/N)βν₁ = (R/N)βν₂ + Q with Q ≥ 0, then ν₂ ≤ ν₁ | p. 144 | unnumbered (§ 7) | SAME | (R/N)βν₂ ≤ (R/N)βν₁ «oder» ν₂ ≤ ν₁, «Dies ist die bekannte Stokessche Regel». Q is not a printed symbol; the print lets other energy arise as well. |
| c/ν₁ ≤ c/ν₂ (the rule in wavelengths) | p. 144 | unnumbered (§ 7) | SAME | The printed rule ν₂ ≤ ν₁ times c/(ν₁ν₂) > 0; § 7 states the rule in frequencies only. |

### `EqPhotoelectric1905` (`Statements64.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| Π·ε = (R/N)βν − P, with Π := ((R/N)βν − P)/ε | p. 146 | unnumbered (§ 8) | SAME | Πε = (R/N)βν − P, with «ε die elektrische Masse des Elektrons». In the statement the clause holds by the definition of Π. |
| (⟹) 0 < Π implies P/((R/N)β) < ν | p. 146 | unnumbered (§ 8) | NOT IN PRINT | nearest: p. 146, Πε = (R/N)βν − P, with the body «zum positiven Potential Π geladen» and (R/N)βν − P the kinetic energy of the electrons; no threshold frequency is printed on pp. 145–147. |
| (⟸) P/((R/N)β) < ν implies 0 < Π | p. 146 | unnumbered (§ 8) | NOT IN PRINT | nearest: p. 146, Πε = (R/N)βν − P, with the body «zum positiven Potential Π geladen» and (R/N)βν − P the kinetic energy of the electrons; no threshold frequency is printed on pp. 145–147. |
| dΠ/dν = (R/N)β/ε at every ν | p. 146 | unnumbered (§ 8) | STRONGER | The print: Π as a function of the frequency is «eine Gerade …, deren Neigung von der Natur der untersuchten Substanz unabhängig ist». It gives no value of the slope; the statement names it. |

### `EqBoltzmannLog1905` (`Statements64b.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| for a φ that does not decrease, φ(W₁W₂) = φ₁(W₁) + φ₂(W₂) gives φ₁(W₁) = C·ln W₁ + c₁ | pp. 140–141 | unnumbered (§ 5) | HYPOTHESIS NOT IN PRINT | «φ₁(W₁) = C lg(W₁) + konst.» The print draws the three lines from the equation («hieraus endlich») and names no further condition there. That φ does not decrease is how the statement reads the premise of p. 140, «jede Entropiezunahme als ein Übergang zu einem wahrscheinlicheren Zustande». The print names no domain; the statement has (0, 1] and all positive W. |
| likewise φ₂(W₂) = C·ln W₂ + c₂, with the same C | pp. 140–141 | unnumbered (§ 5) | HYPOTHESIS NOT IN PRINT | «φ₂(W₂) = C lg(W₂) + konst.»; as the row above. |
| likewise φ(W) = C·ln W + a constant, with the same C | pp. 140–141 | unnumbered (§ 5) | HYPOTHESIS NOT IN PRINT | «φ(W) = C lg(W) + konst. Die Größe C ist also eine universelle Konstante»; as the rows above. The statement has one C for the three functions of one equation, not one for all systems. |
| the constant of φ is the sum of the constants of φ₁ and φ₂ | p. 141 | unnumbered (§ 5) | NOT IN PRINT | nearest: the three lines, each with «+ konst.»; no relation between the constants is printed. |
| C ≥ 0 | p. 141 | unnumbered (§ 5) | NOT IN PRINT | nearest: C has «wie aus der kinetischen Gastheorie folgt, den Wert R/N»; its sign is not mentioned. |
| φ(W) − φ(W₀) = C·ln(W/W₀) | p. 141 | unnumbered (§ 5) | WEAKER | S − S₀ = (R/N) lg W, with W «die relative Wahrscheinlichkeit» against the initial state. The statement leaves C open. |

### `EqMeanQuantum1905` (`Statements64b.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| ∫₀^∞ αν³e^(−βν/T) dν exists | p. 143 | unnumbered (§ 6) | NOT IN PRINT | nearest: the display, which writes the integral. |
| ∫₀^∞ (N/(Rβν))αν³e^(−βν/T) dν exists | p. 143 | unnumbered (§ 6) | NOT IN PRINT | as the row above. |
| ∫₀^∞ αν³e^(−βν/T) dν / ∫₀^∞ (N/(Rβν))αν³e^(−βν/T) dν = 3(R/N)T | p. 143 | unnumbered (§ 6) | SAME | The display, «für die mittlere Größe des Energiequantums unter Zugrundelegung der Wienschen Formel». The statement takes R, N, α, β and T as positive. |

### `EqAvogadroPlanck1905` (`Statements64c.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| for α, β, T, ν > 0: the ratio of αν³/(e^(βν/T) − 1) to (α/β)ν²T tends to 1 as T/ν → ∞ | p. 136 | unnumbered (§ 2) | SAME | «Für große Werte von T/ν … geht diese Formel in der Grenze in folgende über: ϱ_ν = (α/β)ν²T.» |
| (⟹) for positive constants: if the ratio of Planck's formula to the density of § 1 tends to 1 as T/ν → ∞, then (R/N)(8π/L³) = α/β | p. 137 | unnumbered (§ 2) | NOT IN PRINT | nearest: «Man erkennt, daß diese Formel mit der in § 1 … entwickelten übereinstimmt. Durch Gleichsetzung der Koeffizienten beider Formeln erhält man: (R/N)(8π/L³) = α/β». There "diese Formel" is the limit (α/β)ν²T of p. 136; the clause starts from Planck's formula itself. |
| (⟸) if (R/N)(8π/L³) = α/β, then that ratio tends to 1 | p. 137 | unnumbered (§ 2) | NOT IN PRINT | nearest: the two sentences quoted in the row above, which go from the two formulas to the equation. |
| (⟹) (R/N)(8π/L³) = α/β gives N = (β/α)(8πR/L³) | p. 137 | unnumbered (§ 2) | SAME | «oder N = (β/α)(8πR/L³)». |
| (⟸) N = (β/α)(8πR/L³) gives (R/N)(8π/L³) = α/β | p. 137 | unnumbered (§ 2) | SAME | as the row above. |
| N = (β/α)(8πR/L³) is 6,17·10²³ to three figures, for α = 6,10·10⁻⁵⁷, β = 4,866·10⁻¹¹, R = 8,31·10⁷, L = 3·10¹⁰ | pp. 136–137 | unnumbered (§ 2) | PRINT WRONG | β and N are as printed; p. 136 has α = 6,10·10⁻⁵⁶, with which the formula gives 6,17·10²² for the same R and L. The paper gives no value of R or L; both are supplied. |
| for the same N, 1/N = 1,62·10⁻²⁴ to three figures | p. 137 | unnumbered (§ 2) | HYPOTHESIS NOT IN PRINT | «d. h. ein Atom Wasserstoff wiegt 1/N Gramm = 1,62·10⁻²⁴ g.» The statement has the number, with the values of the row above. |

### `EqGasLaw1905` (`Statements64c.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| n independent points, each uniformly distributed over a region B with 0 < vol B < ∞, are all in a part A of B with the probability (vol A/vol B)ⁿ | pp. 141–142 | unnumbered (§ 5) | SAME | «alle n in einem gegebenen Volumen v₀ unabhängig voneinander beweglichen Punkte», with «kein Raumteil (und keine Richtung) von den anderen ausgezeichnet»; W = (v/v₀)ⁿ. The print asks for a moment picked at random; the statement has the positions at one moment. |
| for vol A > 0, (R/N)·ln of this probability is R(n/N)·ln(v/v₀) | pp. 141–142 | unnumbered (§ 5) | SAME | «man erhält hieraus durch Anwendung des Boltzmannschen Prinzipes: S − S₀ = R(n/N) lg(v/v₀)», with S − S₀ = (R/N) lg W of p. 141. |
| p = T·dS/dv at any v > 0, for any v₀ > 0 and any real n, if S − S₀ = R(n/N)·ln(w/v₀) at every volume w > 0, T and E are constant, and p = −d(E − TS)/dv | p. 142, footnote | unnumbered | HYPOTHESIS NOT IN PRINT | «−d(E − TS) = p dv = T dS». That T and E do not change is not said in the footnote; p. 141 has «ohne daß an dem System sonst etwas geändert wird». |
| under the same hypotheses, T·dS/dv = R(n/N)·T/v | p. 142, footnote | unnumbered | PRINT WRONG | The last member of the display is printed R(n/N)·dv/v, without T; the next display, pv = R(n/N)T, has it. |
| under the same hypotheses, p·v = R(n/N)·T | p. 142, footnote | unnumbered | HYPOTHESIS NOT IN PRINT | «also pv = R(n/N)T»; T and E constant, as above. |

**Printed results no statement covers:**

- p. 134: Ē = (R/N)T, the mean energy of a resonator per linear oscillation, from the kinetic theory of gases.
- p. 135: Planck's Ē_ν = (L³/(8πν²))ϱ_ν, and footnote 2's description of the most disordered radiation process as a Fourier series with independent amplitude and phase probabilities.
- p. 136: the equilibrium chain (R/N)T = Ē = Ē_ν = (L³/(8πν²))ϱ_ν (the statements take ϱ_ν as a definition), and the claim that it disagrees with experience and allows no definite distribution of energy between ether and matter.
- p. 137: that 1/N gram is the mass of a hydrogen atom, and the agreement with the values found in other ways; the conclusion that the theory fails for small wavelengths and densities.
- pp. 137–138 (§ 3): S = v∫₀^∞ φ(ϱ, ν) dν and the variational derivation of ∂φ/∂ϱ = 1/T through dS = (∂φ/∂ϱ)dE and dS = dE/T.
- p. 139: 1/T = −(1/βν) lg(ϱ/αν³) as an equation of its own, the integration that gives φ, and S = vφ(ϱ, ν)dν = −(E/βν){lg(E/(vαν³dν)) − 1} (the statements take it as a definition, at dν = 1).
- pp. 140–141 (§ 5): that the entropy is a function of the probability and that the probabilities of independent systems multiply (premises of the rows above); C = R/N.
- p. 142: that the law of the osmotic pressure has the same form as the gas law.
- p. 143: W = (v/v₀)^((N/R)(E/βν)), the probability that all the radiation energy is in the part v; the comparison of the mean energy quantum with (3/2)(R/N)T, the mean kinetic energy of the motion of the centre of mass of a molecule.
- p. 144: at weak illumination the emitted light is proportional to the exciting intensity, with no lower threshold of intensity (prose).
- p. 145: the two cases in which Stokes's rule may fail (prose).
- p. 146: the kinetic energy of the electrons, (R/N)βν − P, as a display of its own; the per-gram-equivalent form ΠE = Rβν − P′, with E the charge of a gram-equivalent, and the order-of-magnitude estimate of the potential in volts for P′ = 0.
- p. 147: the velocity distribution of the electrons is independent of the intensity and their number proportional to it (prose); ΠE + P′ ≤ Rβν for partial transfer; ΠE + P′ ≥ Rβν for cathode luminescence, where the energy of one electron goes into many quanta.
- p. 148 (§ 9): Rβν ≥ J; Rβν = 6,4·10¹² Erg ≥ J; the upper bound 9,6·10¹² for J from Stark's 10 Volt; j = L/(Rβν), with L the absorbed quantity of light, not the speed of light.

## Brownsche1905

Paper compared: Einstein, Annalen der Physik 17, 549–560. The print numbers two equations (1): the equilibrium condition of § 3 (p. 554) and the diffusion equation of § 4 (p. 558). In the rows below x̄² is the mean of x².

### `EqStokesEinstein1905` (`Statements65.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| (⟹) at a point x with ν′(x) ≠ 0: Kν = d/dx[(RT/N)ν] and νK/(6πkP) = D·ν′ imply D = (RT/N)/(6πkP) | pp. 554–555 | (1), (2) | HYPOTHESIS NOT IN PRINT | The print computes D = (RT/N)·1/(6πkP) «Aus den beiden für das dynamische Gleichgewicht gefundenen Bedingungen (1) und (2)» (p. 555); the statement takes (1), p. 554, in its «oder» form. That ∂ν/∂x ≠ 0 at x is added. |
| (⟸) with Kν = d/dx[(RT/N)ν], D = (RT/N)/(6πkP) implies νK/(6πkP) = D·ν′ | p. 555 | (2) | NOT IN PRINT | nearest: p. 555, (2) as the equilibrium condition, «Da dynamisches Gleichgewicht herrschen soll, so muß sein»; the converse is not printed. |

### `EqDiffusionKernel1905` (`Statements65.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| f = (n/√(4πDt))·exp(−x²/(4Dt)) satisfies ∂f/∂t = D·∂²f/∂x² for D, t > 0 | p. 558 | (1) of § 4 | WEAKER | The print gives f as the solution of (1) with the conditions at t = 0 and calls the problem «mathematisch vollkommen bestimmt». The statement gives only that f satisfies (1). |

### `EqMeanSqDisplacement1905` (`Statements65.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| ∫ f(x, t) dx = n | p. 558 | unnumbered | SAME | Printed as a condition on f at t = 0: ∫ from −∞ to +∞ of f(x, t) dx = n. The clause has it for the printed f at every t > 0. |
| ∫ x²·f(x, t) dx = 2Dtn | pp. 558–559 | unnumbered | SAME | The mean of the next row times n = ∫ f dx, which p. 558 prints; the page displays the root of the mean, λ_x = √(x̄²) = √(2Dt), and not the integral. |
| for n ≠ 0: ∫ x²f dx / ∫ f dx = 2Dt | p. 559 | unnumbered | SAME | The square of λ_x = √(x̄²) = √(2Dt), the root of the mean square displacement along the X axis. |
| √(2Dt) = √t·√((RT/N)/(3πkP)) with D = (RT/N)/(6πkP) | p. 559 | unnumbered (§ 5) | SAME | «Durch Eliminieren von D erhalten wir:» λ_x = √t·√((RT/N)·1/(3πkP)). |

### `EqTotalDisplacement1905` (`Statements65b.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| the square of the displacement along each axis is integrable, if the displacement has the density f(x, t)/n | p. 559 | unnumbered (§ 4) | NOT IN PRINT | nearest: λ_x = √(x̄²) = √(2Dt), computed from f(x, t); that x² is integrable with this density is not said. |
| the root of the mean square of the displacement along an axis is √(2Dt), if the displacement has the density f(x, t)/n | p. 559 | unnumbered (§ 4) | SAME | λ_x = √(x̄²) = √(2Dt), for the X axis. The statement has it for each axis whose displacement has this law. |
| the root of the mean square of the total displacement is λ_x√3, if the displacement along each of the three axes has the density f(x, t)/n | p. 559 | unnumbered (§ 4) | HYPOTHESIS NOT IN PRINT | «daß die Wurzel aus dem Mittelwert der Quadrate der Gesamtverschiebungen der Teilchen den Wert λ_x√3 besitzt». The print derives the law for the X axis only and does not say that the other two have it. |

### `EqAvogadroBrownian1905` (`Statements65c.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| (⟹) for positive quantities, λ_x = √(2Dt) with D = (RT/N)/(6πkP) gives N = (t/λ_x²)·RT/(3πkP) | p. 560 | unnumbered (§ 5) | SAME | «Umgekehrt läßt sich die gefundene Beziehung zur Bestimmung von N benutzen. Man erhält: N = (t/λ_x²)·RT/(3πkP).» |
| (⟸) for positive quantities and the same D, N = (t/λ_x²)·RT/(3πkP) gives λ_x = √(2Dt) | pp. 559–560 | unnumbered (§ 5) | NOT IN PRINT | nearest: p. 559 has λ_x = √t·√((RT/N)·1/(3πkP)) from λ_x = √(2Dt), and p. 560 gets N from it, the other direction. |
| λ_x = 8·10⁻⁵ cm to one figure, for t = 1 s, N = 6·10²³, T = 290, k = 1,35·10⁻², P = 5·10⁻⁵ cm, R = 8,31·10⁷ | p. 559 | unnumbered (§ 5) | HYPOTHESIS NOT IN PRINT | «λ_x = 8·10⁻⁵ cm = 0,8 Mikron», for water of 17° C (T rounded) and a diameter of 0,001 mm. The paper gives no value of R; it is supplied. |
| λ_x = 6·10⁻⁴ cm to one figure, for t = 60 s and the other values as above | p. 559 | unnumbered (§ 5) | HYPOTHESIS NOT IN PRINT | «Die mittlere Verschiebung in 1 Min. wäre also ca. 6 Mikron.» R is supplied. |

### `EqEqualCells1905` (`Statements65d.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| (⟸) the positions of the particles are independent and each is uniformly distributed over V∗: any two systems of cells in V∗, one cell for each particle, that differ only in position have the same probability | p. 553 | unnumbered (§ 2) | HYPOTHESIS NOT IN PRINT | «Sind nun die Bewegungen der einzelnen Teilchen (mit genügender Annäherung) voneinander unabhängig, ist die Flüssigkeit homogen und wirken auf die Teilchen keine Kräfte, so müssen bei gleicher Größe der Gebiete die den beiden Gebietssystemen zukommenden Wahrscheinlichkeiten einander gleich sein». The statement has the uniform distribution in place of the homogeneous liquid and the absence of forces, and positions at one moment in place of motions. |
| (⟹) if any two systems of cells in V∗ that differ only in position have the same probability, for all cells with edges below some δ > 0, the positions are independent and each is uniformly distributed over V∗ | p. 553 | unnumbered (§ 2) | NOT IN PRINT | nearest: the sentence of the row above, which has the equal probabilities as its conclusion. |

### `EqOsmotic1905` (`Statements65d.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| F = Ē − TS is −(R/N)T lg∫exp(−EN/(RT)) dp₁…dp_l, for the printed S and 2ϰN = R | p. 551 | unnumbered (§ 2) | SAME | «Für die freie Energie F erhalten wir daher: F = −(R/N)T lg∫exp(−EN/(RT)) dp₁…dp_l = −(RT/N) lg B.» F = Ē − TS is taken here as what the free energy means; the print does not write it. |
| F = Ē − TS is −(RT/N) lg B | p. 551 | unnumbered (§ 2) | SAME | the last member of the display, with F as in the row above. |
| there is one number J > 0 for all positions of the wall with dB = dx₁dy₁…dz_n·J | pp. 552–553 | unnumbered (§ 2) | GENERALIZATION | dB = dx₁dy₁…dz_n·J (p. 552) and «daß J weder von V∗ noch von x₁, y₁…z_n abhängig ist» (p. 553), for infinitely small cells; the statement has it for any measurable regions in V∗, and for volumes V∗ that lie one inside the other, with an energy and further conditions that do not depend on the wall. That J does not depend on the position of the wall is said on p. 552 with the form of dB; J = J′ on p. 553 is for two systems of cells in the same V∗. |
| B = J·V∗ⁿ | p. 553 | unnumbered (§ 2) | SAME | «Durch Integration erhält man B = ∫J dx₁…dz_n = J V∗ⁿ». |
| F = −(RT/N){lg J + n lg V∗} | p. 553 | unnumbered (§ 2) | SAME | «und daraus F = −(RT/N){lg J + n lg V∗}». |
| −∂F/∂V∗ = (RT/V∗)(n/N) | p. 553 | unnumbered (§ 2) | SAME | «p = −∂F/∂V∗ = (RT/V∗)(n/N) = (RT/N)ν». |
| (RT/V∗)(n/N) = (RT/N)ν with ν = n/V∗ | pp. 550–551, 553 | unnumbered (§§ 1, 2) | SAME | the last member of the display; ν = n/V∗ is on p. 550. |

### `EqOsmoticWall1905` (`Statements65d.lean`)

The energy and the conditions of the problem may depend on the position of the wall here; the volumes V∗ lie one inside the other, and their sizes fill an open interval. J′ is the derivative of J, not the J′ of p. 553. The print says that the wall changes the limits of integration and that J does not depend on its position (p. 552).

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| for each position of the wall dB = dx₁dy₁…dz_n·J, with J the same for all regions in V∗ | p. 553 | unnumbered (§ 2) | GENERALIZATION | «J = J′», for two systems of infinitely small cells in the same V∗; here for any measurable regions, and with an energy that may depend on the wall. |
| −∂F/∂V∗ = (RT/N)(n/V∗ + J′(V∗)/J(V∗)), where J has a derivative | p. 553 | unnumbered (§ 2) | NOT IN PRINT | nearest: p = −∂F/∂V∗, with a J that does not depend on V∗. |
| (⟹) where J has a derivative: if −∂F/∂V∗ = (RT/N)ν, then J′(V∗) = 0 | p. 553 | unnumbered (§ 2) | NOT IN PRINT | as the row above. |
| (⟸) where J has a derivative: if J′(V∗) = 0, then −∂F/∂V∗ = (RT/N)ν | p. 553 | unnumbered (§ 2) | NOT IN PRINT | as the row above. |
| (⟹) if dB is the same for every two positions of the wall, for all cells inside both, then J is constant | p. 552 | unnumbered (§ 2) | NOT IN PRINT | nearest: J is «von V∗, d. h. von der Lage der semipermeabeln Wand, unabhängig». |
| (⟸) if J is constant, then dB is the same for every two positions of the wall, for all cells inside both | p. 552 | unnumbered (§ 2) | NOT IN PRINT | as the row above. |
| (⟹) if J is constant, then J has a derivative and −∂F/∂V∗ = (RT/N)ν for all V∗ of the interval | p. 553 | unnumbered (§ 2) | NOT IN PRINT | nearest: the display for p, in the setting of `EqOsmotic1905`. |
| (⟸) if J has a derivative and −∂F/∂V∗ = (RT/N)ν for all V∗ of the interval, then J is constant | p. 553 | unnumbered (§ 2) | NOT IN PRINT | as the row above. |

### `EqForceBalance1905` (`Statements65e.lean`)

K and ν are continuous from x = 0 to x = l in the four statements of `Statements65e.lean`; the print says nothing of this, and the rows do not repeat it. A virtual displacement is a continuously differentiable δx that is zero at the planes x = 0 and x = l. The print has «für eine beliebige virtuelle Verrückung δx der suspendierten Substanz» and does not say that δx is zero there. That ν ≥ 0 is supposed in `EqColumnMinimum1905` only.

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| if ν has a derivative at every x between the planes, and ∂ν/∂x is integrable: for every continuously differentiable δx, zero at the planes or not, ∫₀ˡ R(ν/N)(∂δx/∂x) dx = (R/N)(ν(l)δx(l) − ν(0)δx(0)) − (R/N)∫₀ˡ (∂ν/∂x) δx dx | p. 554 | unnumbered (§ 3) | NOT IN PRINT | nearest: the display of the next row, which has no term from the planes. |
| under the same conditions on ν, for every virtual displacement ∫₀ˡ R(ν/N)(∂δx/∂x) dx = −(R/N)∫₀ˡ (∂ν/∂x) δx dx | p. 554 | unnumbered (§ 3) | HYPOTHESIS NOT IN PRINT | «δS = ∫₀ˡ R(ν/N)(∂δx/∂x) dx = −(R/N)∫₀ˡ (∂ν/∂x) δx dx». That δx is zero at the planes, and that ∂ν/∂x exists between them and is integrable, is added. |
| if δF = 0 for every smooth δx that vanishes near the planes, ν has a derivative at every x between them | p. 554 | (1) | NOT IN PRINT | nearest: the print writes ∂ν/∂x in (1). |
| if δF = 0 for every smooth δx that vanishes near the planes, −Kν + (RT/N)∂ν/∂x = 0 at every x between them | p. 554 | (1) | GENERALIZATION | «Die gesuchte Gleichgewichtsbedingung ist also: (1) −Kν + (RT/N)∂ν/∂x = 0», from δF = δE − TδS = 0 for every virtual displacement. δE and the first form of δS are taken as printed. The statement uses δF = 0 for a part of the virtual displacements only. |
| under the same condition, Kν − ∂p/∂x = 0 with p = (RT/N)ν | p. 554 | second form of (1) | GENERALIZATION | «oder Kν − ∂p/∂x = 0»; as the row above. |
| if ν has a derivative and (1) holds at every x between the planes, δF = 0 for every virtual displacement | p. 554 | (1) | NOT IN PRINT | nearest: (1) as «Die gesuchte Gleichgewichtsbedingung», found from δF = 0; the converse is not written. |
| (⟹) if δF = 0 for every continuously differentiable δx, zero at the planes or not, then ν = 0 from x = 0 to x = l | p. 554 | unnumbered (§ 3) | NOT IN PRINT | nearest: «für eine beliebige virtuelle Verrückung». |
| (⟸) if ν = 0 from x = 0 to x = l, then δF = 0 for all these δx | p. 554 | unnumbered (§ 3) | NOT IN PRINT | as the row above. |

### `EqDiffusionForce1905` (`Statements65e.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| (⟹) δF = 0 for every virtual displacement, and νK/(6πkP) − D ∂ν/∂x = 0 at every x between the planes, with K ≠ 0 at some x between them and ν ≠ 0 at some x between them: D = (RT/N)·1/(6πkP) | pp. 554–555 | (1), (2) | HYPOTHESIS NOT IN PRINT | «Aus den beiden für das dynamische Gleichgewicht gefundenen Bedingungen (1) und (2) kann man den Diffusionskoeffizienten berechnen.» That K ≠ 0 at some x and ν ≠ 0 at some x, which need not be the same, is added. |
| (⟸) under the same conditions on δF, K and ν, D = (RT/N)·1/(6πkP) implies νK/(6πkP) − D ∂ν/∂x = 0 at every x between the planes | p. 555 | (2) | NOT IN PRINT | nearest: p. 555, (2) as the condition of the dynamic equilibrium; the converse is not printed. |

### `EqDisplacedColumn1905` (`Statements65e.lean`)

The print gives δE and δS with the words «Man hat dann» (p. 554), and in § 3 it writes no E, S or F as an expression in ν(x). The statement takes E = −∫₀ˡ (∫₀ˣ K) ν dx and S = −(R/N)∫₀ˡ ν lg ν dx, with 0 lg 0 = 0, and moves the substance at x to x + ε δx(x). A density μ of the displaced substance is one with μ(x + ε δx(x))·(1 + ε ∂δx/∂x) = ν(x) for all x from 0 to l; the rows after the first hold for every family of such densities, one for each small ε.

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| for every virtual displacement the displaced substance has a density for all small ε | p. 554 | unnumbered (§ 3) | NOT IN PRINT | nearest: the «virtuelle Verrückung δx der suspendierten Substanz». |
| between any two displaced planes there are as many particles as before, for all small ε | p. 554 | unnumbered (§ 3) | NOT IN PRINT | as the row above. |
| S(ε) − S(0) = (R/N)∫₀ˡ ν lg(1 + ε ∂δx/∂x) dx for all small ε | pp. 553, 554 | unnumbered (§§ 2, 3) | NOT IN PRINT | nearest: the term n lg V∗ in F = −(RT/N){lg J + n lg V∗} (p. 553); applied to each layer, it gives the part −T(S(ε) − S(0)) of the change of F. |
| dE/dε = −∫₀ˡ Kν δx dx at ε = 0 | p. 554 | unnumbered (§ 3) | NOT IN PRINT | nearest: «δE = −∫₀ˡ Kν δx dx», without an expression for E. |
| dS/dε = ∫₀ˡ R(ν/N)(∂δx/∂x) dx at ε = 0 | p. 554 | unnumbered (§ 3) | NOT IN PRINT | nearest: the first form of δS, without an expression for S. |
| dF/dε = δE − TδS at ε = 0, for F = E − TS | p. 554 | unnumbered (§ 3) | NOT IN PRINT | nearest: «δF = δE − TδS = 0». |

### `EqColumnMinimum1905` (`Statements65e.lean`)

Here ν ≥ 0 from x = 0 to x = l.

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| (⟹) if δF = 0 for every virtual displacement, then ν(x) = ν(0) exp((N/(RT))∫₀ˣ K) | p. 554 | (1) | NOT IN PRINT | nearest: (1), which the print does not integrate. |
| (⟸) if ν(x) = ν(0) exp((N/(RT))∫₀ˣ K), then δF = 0 for every virtual displacement | p. 554 | (1) | NOT IN PRINT | as the row above. |
| (⟹) if δF = 0 for every virtual displacement, the free energy of ν is the least among the continuous densities ≥ 0 with the same number of particles | p. 554 | unnumbered (§ 3) | NOT IN PRINT | nearest: in equilibrium «verschwindet» the variation of the free energy; a minimum is not mentioned. |
| (⟸) if the free energy of ν is the least among them, then δF = 0 for every virtual displacement | p. 554 | unnumbered (§ 3) | NOT IN PRINT | as the row above. |
| if δF = 0 for every virtual displacement, no other of these densities has the same free energy | p. 554 | unnumbered (§ 3) | NOT IN PRINT | as the row above. |

### `EqJumpStep1905` (`Statements65f.lean`)

The number of particles in a set is taken as n > 0 times the probability for one particle. The place X at the time t has the density f(x, t)/n, the displacement J in the time τ the density φ, and f and φ are measurable.

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| for φ(Δ) = φ(−Δ), and X and J independent: the number of particles in a measurable set B at the time t + τ is ∫_B (∫ f(x + Δ, t)φ(Δ)dΔ) dx | p. 557 | unnumbered (§ 4) | HYPOTHESIS NOT IN PRINT | «Aus der Definition der Funktion φ(Δ) ergibt sich leicht die Anzahl der Teilchen», for the planes x and x + dx. That the displacement of a particle is independent of its place is added; p. 556 has the motions of different particles independent of each other, and those of one particle in different time intervals, if these are not too small. |
| without φ(Δ) = φ(−Δ), the same with f(x − Δ, t) in place of f(x + Δ, t) | p. 557 | unnumbered (§ 4) | NOT IN PRINT | nearest: the display of the row above; φ(Δ) = φ(−Δ) is a condition of p. 556. |

### `EqJumpExpansion1905` (`Statements65f.lean`)

Here φ ≥ 0, ∫φ(Δ)dΔ = 1, φ(Δ) = φ(−Δ), and φ(Δ) = 0 for \|Δ\| > δ, with some δ > 0. The print has φ different from zero «nur für sehr kleine Werte von Δ» (p. 556).

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| ∫Δᵏφ(Δ)dΔ = 0 for every odd k | p. 557 | unnumbered (§ 4) | SAME | «Auf der rechten Seite verschwindet wegen φ(x) = φ(−x) das zweite, vierte etc. Glied». |
| ∫Δ^(2j+2)φ(Δ)dΔ ≤ δ²∫Δ^(2j)φ(Δ)dΔ for j = 0, 1, 2, … | p. 557 | unnumbered (§ 4) | NOT IN PRINT | nearest: of the first, third, fifth etc. terms «jedes folgende gegen das vorhergehende sehr klein ist». The terms contain the derivatives of f too; the clause has the integrals only. |
| if g(x + Δ) is the sum of its Taylor series at x for \|Δ\| < r, with some r > δ, then ∫g(x + Δ)φ(Δ)dΔ is the sum of the series integrated term by term | p. 557 | unnumbered (§ 4) | HYPOTHESIS NOT IN PRINT | «Diese Entwicklung können wir unter dem Integral vornehmen, da zu letzterem nur sehr kleine Werte von Δ etwas beitragen.» The print writes the expansion «in inf.» and gives no condition for it. |
| under the same condition, it is the sum of the first, third, fifth etc. terms alone | p. 557 | unnumbered (§ 4) | HYPOTHESIS NOT IN PRINT | as the row above, with the sentence of the first row. |

### `EqDiffusionFromJumps1905` (`Statements65f.lean`)

A law φ is one with φ ≥ 0, ∫φ(Δ)dΔ = 1 and φ(Δ) = φ(−Δ).

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| for one τ > 0, and φ(Δ) = 0 for \|Δ\| > δ: \|∂f/∂t − D ∂²f/∂x²\| ≤ Aτ/2 + BDδ²/12 at x and t, with D = (1/τ)∫(Δ²/2)φ(Δ)dΔ, if f(x, t + τ) = ∫f(x + Δ, t)φ(Δ)dΔ, f(x, ·) is twice continuously differentiable with \|∂²f/∂t²\| ≤ A from t to t + τ, and f(·, t) four times with \|∂⁴f/∂x⁴\| ≤ B from x − δ to x + δ | pp. 557–558 | (1) of § 4 | NOT IN PRINT | nearest: «da τ sehr klein ist», for f(x, t + τ) = f(x, t) + τ ∂f/∂t, and «indem wir … nur das erste und dritte Glied der rechten Seite berücksichtigen»; the print gives no bound. |
| for laws φ_τ with ∫Δ²φ_τ(Δ)dΔ finite: ∂f/∂t = D ∂²f/∂x² at x and t, if f(x, t + τ) = ∫f(x + Δ, t)φ_τ(Δ)dΔ for all small τ > 0 and, for τ → 0, (1/τ)∫(Δ²/2)φ_τ(Δ)dΔ → D and (1/τ)∫Δ²φ_τ(Δ)dΔ over \|Δ\| > δ tends to 0 for each δ > 0 | p. 558 | (1) of § 4 | HYPOTHESIS NOT IN PRINT | The print has (1) from the same equation with one τ, «sehr klein», and D = (1/τ)∫(Δ²/2)φ(Δ)dΔ. That there is a law for each small τ, with these limits, and that f(·, t) is measurable, bounded and twice continuously differentiable at x and f(x, ·) differentiable at t, is added. |
| φ_τ(Δ) = exp(−Δ²/(4Dτ))/√(4πDτ), D > 0, is such a law for every τ > 0 | p. 558 | unnumbered (§ 4) | NOT IN PRINT | nearest: the solution f(x, t) of p. 558, which has this form. |
| ∫Δ²φ_τ(Δ)dΔ is finite for this φ_τ | p. 559 | unnumbered (§ 4) | NOT IN PRINT | nearest: λ_x = √(x̄²) = √(2Dt). |
| (1/τ)∫(Δ²/2)φ_τ(Δ)dΔ = D for this φ_τ | p. 559 | unnumbered (§ 4) | NOT IN PRINT | as the row above. |
| (1/τ)∫Δ²φ_τ(Δ)dΔ over \|Δ\| > δ tends to 0 for τ → 0, for this φ_τ and each δ > 0 | p. 556 | unnumbered (§ 4) | NOT IN PRINT | nearest: φ is different from zero «nur für sehr kleine Werte von Δ». |
| f(x, t) = (n/√(4πDt))·exp(−x²/(4Dt)) satisfies f(x, t + τ) = ∫f(x + Δ, t)φ_τ(Δ)dΔ with this φ_τ for all t, τ > 0 | pp. 557–558 | unnumbered (§ 4) | NOT IN PRINT | nearest: the equation for f(x, t + τ), p. 557, and the solution of (1), p. 558. |

### `EqManyJumps1905` (`Statements65f.lean`)

The displacements of one particle in successive times τ > 0 are independent and have the same law φ, with ∫Δ²φ(Δ)dΔ finite; D = (1/τ)∫(Δ²/2)φ(Δ)dΔ.

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| D > 0 | p. 558 | unnumbered (§ 4) | NOT IN PRINT | nearest: the definition of D. |
| the mean square of the sum of m displacements is 2D·mτ | p. 559 | unnumbered (§ 4) | NOT IN PRINT | nearest: λ_x = √(x̄²) = √(2Dt), found from the solution of (1). |
| for m → ∞, with φ and τ fixed, the mean of each bounded continuous function of the sum of m displacements divided by √(mτ) tends to its mean with the density exp(−x²/(4D))/√(4πD) | pp. 558–559 | unnumbered (§ 4) | NOT IN PRINT | nearest: «Die Häufigkeitsverteilung der in einer beliebigen Zeit t erfolgten Lagenänderungen ist also dieselbe wie die der zufälligen Fehler». |

### `EqPointSource1905` (`Statements65g.lean`)

Here n > 0 and D > 0. The conditions of p. 558 «für x ≷ 0 und t = 0» are read as follows: f(x, t) → 0 for t → 0 at each x ≠ 0, and ∫f(x, t)dx = n for every t > 0.

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| f = (n/√(4πDt))·exp(−x²/(4Dt)) has the derivatives in (1) and satisfies (1) for t > 0 | p. 558 | (1) of § 4; unnumbered | SAME | «seine Lösung ist:», with this f. |
| ∂f/∂t is continuous for t > 0, for this f | p. 558 | unnumbered (§ 4) | NOT IN PRINT | nearest: the display of f. |
| ∫f(x, t)dx = n for every t > 0, for this f | p. 558 | unnumbered (§ 4) | SAME | Printed as a condition on f, next to «t = 0». |
| f(x, t) → 0 for t → 0 at each x ≠ 0, for this f | p. 558 | unnumbered (§ 4) | SAME | «für x ≷ 0 und t = 0 f(x, t) = 0», read as a limit. |
| f ≥ 0 for t > 0, for this f | p. 558 | unnumbered (§ 4) | NOT IN PRINT | nearest: f(x, t)dx is «die Anzahl der Teilchen». |
| every f ≥ 0 that meets these conditions, with ∂f/∂t continuous for t > 0, is this f for all x and all t > 0 | p. 558 | unnumbered (§ 4) | HYPOTHESIS NOT IN PRINT | «Das Problem … ist nun mathematisch vollkommen bestimmt; seine Lösung ist:». That the derivatives in (1) exist and that ∂f/∂t is continuous is added. f ≥ 0 is not written; it is implicit, since f(x, t)dx is a number of particles. |
| without f ≥ 0, with the conditions read in this way, there is another solution | p. 558 | unnumbered (§ 4) | NOT IN PRINT | nearest: the sentence of the row above, where f(x, t)dx is a number of particles. |

**Printed results no statement covers:**

- p. 550: pV∗ = RTz (van 't Hoff's law, not named in the print), and that classical thermodynamics gives no reason to expect a force of suspended bodies on the wall.
- p. 551 (§ 2): S = Ē/T + 2ϰ lg∫exp(−E/(2ϰT)) dp₁…dp_l, for state variables with ∂p_ν/∂t = φ_ν(p₁…p_l) and Σ∂φ_ν/∂p_ν = 0, from the papers of 1902 and 1903 (the statement takes S as a hypothesis).
- p. 553: dB/dB′ = J/J′, as a step; that dB/B is the probability of the cells at a moment picked at random, from the paper of 1903; that independent motions, a homogeneous liquid and the absence of forces make the probabilities of equal cells equal, the independence being an approximation; the closing sentence of § 2, that dissolved molecules and suspended bodies of equal number behave quite alike with regard to osmotic pressure at great dilution (in the statements the number n is the only property of the particles in p; the dilution does not occur).
- p. 554: that in thermodynamic equilibrium the variation of the free energy vanishes, and that the energy and the entropy of the substance have the variations δE and δS (`EqForceBalance1905` takes these as given; `EqDisplacedColumn1905` derives δE and the first form of δS from an energy and an entropy that are not in the print).
- p. 555: the drift flux νK/(6πkP) and the diffusion flux −D ∂ν/∂x, each by itself (the statements have them in (2) only).
- p. 556 (§ 4): that the particles move independently of each other, that the motions of one particle in different times are independent if the times are not too small, and that the displacements in the time τ have a law, dn = nφ(Δ)dΔ (the statements take φ as given).
- p. 557: that of the first, third, fifth etc. terms each is very small against the one before (`EqJumpExpansion1905` has a bound for the integrals in them only).
- p. 558: that f(x, t), counted for each particle from its place at t = 0, changes according to (1) too, and that the interaction of the diffusing particles is neglected (`EqPointSource1905` takes (1) as a condition).

## Schwarzschild1916

Papers compared: Schwarzschild's two papers of 1916, Eddington (1924), Finkelstein (1958), Kruskal (1960), Szekeres (1960) and Penrose (1965). `Statements62.lean` also names Buchdahl (1959), which was not compared here. Pages without a name are Schwarzschild's, pp. 189–196 of the exterior and pp. 424–434 of the interior paper.

In the exterior statements the radial coordinate `x 0` is the print's R of (14), p. 194. The exterior paper states its field equations, (4), for coordinates with \|g_μν\| = −1, (5), p. 190, and solves them in the chart (7), p. 191; both papers print the Ricci form. The statements of `Statements61b.lean` and `Statements61c.lean` use charts that neither of Schwarzschild's papers has, and their rows rest on the later papers. There α = 2m (Finkelstein: α = 1; Kruskal: α = 2m\*). Penrose, p. 58, displays `gEF` itself; Eddington and Finkelstein display its time reverse. Kruskal's u, v are the statements' X, T, and his ds² has the opposite sign; Szekeres's u, v are 2e^(−1/2)X, 2e^(−1/2)T.

### `EqSchwarzschildMetric` (`Statements61.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| gSchw is symmetric: g_μν = g_νμ | p. 190; p. 194; p. 425 | requirement 2; (14); text under (8) | WEAKER | p. 190, requirement 2: «Die Gleichungen g_ρ4 = g_4ρ = 0 gelten exakt für ρ = 1, 2, 3»; the line element (14) is diagonal; interior paper, p. 425: «(die übrigen g_μν = 0)». The print has every off-diagonal component zero; the clause keeps only that they are equal in pairs. |
| det gSchw = −R⁴ sin²ϑ for R ≠ 0, R ≠ α | p. 190; p. 193 | (5); d) | NOT IN PRINT | nearest: p. 190, (5), and p. 193, d), the determinant −1 in the chart (7); no determinant of (14) is printed. |
| on schwChart: det gSchw ≠ 0 | p. 190; p. 193 | (5); d) | WEAKER | p. 190, (5): \|g_μν\| = −1 in the chart (7), where p. 193, d), states it for the solution. A change of chart multiplies the determinant by the square of a Jacobian, here R² sin ϑ, which does not vanish on the chart. The clause keeps only that the determinant is not 0; it has the larger domain of the row on Ricci(gSchw) as well. |
| on schwChart: the inverse of gSchw is gSchwInv | p. 189 | (3) | NOT IN PRINT | nearest: p. 189, g^αβ as «die zu g_αβ koordinierte und normierte Subdeterminante»; no inverse of (14) is printed. |

### `EqSchwarzschildVacuum` (`Statements61.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| on schwChart (R ≠ 0, R ≠ α, sin ϑ ≠ 0, every real α): Ricci(gSchw) = 0 | p. 190; p. 194 | (4), (5); (14) | GENERALIZATION | The print's field equations are (4) with (5) \|g_μν\| = −1; (14), p. 194, is «die strenge Lösung des Einsteinschen Problems». The statement holds in the R chart for every real α, and also for 0 < R < α and R < 0, which the print's final solution, with (13), does not contain. |
| Ricci scalar of gSchw = 0 | p. 190 | (4) | NOT IN PRINT | nearest: p. 190, (4); the exterior paper has no scalar curvature. |
| Einstein tensor of gSchw = 0 | p. 190; p. 194 | (4); (14) | GENERALIZATION | The field equations (4) for (14), on the larger domain of the first row. The page prints the Ricci form; R_μν − ½g_μνR does not occur in the exterior paper. |

### `EqSchwarzschildAuxCoord` (`Statements61.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| for α ≥ 0: R(0) = α, with R(r) = ∛(r³ + α³) | p. 194 | (13) | HYPOTHESIS NOT IN PRINT | «Damit diese Unstetigkeit mit dem Nullpunkt zusammenfällt, muß ρ = α³ (13) sein», and R = ∛(r³ + α³), so R = α at r = 0. The print states no sign of α; the statement needs α ≥ 0. |
| for r³ + α³ ≥ 0: R(r)³ = r³ + α³ | p. 194 | unnumbered | GENERALIZATION | R = ∛(3x₁ + ρ) = ∛(r³ + α³), in print for r ≥ 0. The clause has every r with r³ + α³ ≥ 0, which Lean's real power needs, r < 0 included. |
| for r³ + α³ > 0: R′(r) = r²/R² | p. 194 | unnumbered | NOT IN PRINT | nearest: p. 194, «und kehrt zugleich zu gewöhnlichen Polarkoordinaten zurück», which uses dx₁ = r² dr = R² dR tacitly. |
| det gSchwUnimod = −1 (for 3u₀ + α³ > 0, R(u₀) ≠ α, 1 − u₁² ≠ 0) | pp. 190–194 | (5); condition 2; d) | GENERALIZATION | p. 190, (5) \|g_μν\| = −1; p. 191, condition 2, «Die Determinantengleichung»; p. 193, d); p. 194, the f. The statement also covers x₁ < 0, which the print does not consider. |
| the Jacobian of schwCoordMap is diag(R², sin ϑ, 1, 1) | p. 191 | (7) | NOT IN PRINT | nearest: p. 191, the volume element r² dr sin ϑ dϑ dφ = dx₁dx₂dx₃ of the substitution (7). |
| the pullback of gSchwUnimod by schwCoordMap is gSchw (R > 0, R ≠ α, sin ϑ ≠ 0) | p. 194 | (9), (14) | GENERALIZATION | «Setzt man diese Werte der Funktionen f im Ausdruck (9) des Linienelements ein» and returns to polar coordinates, which gives (14). The statement also covers 0 < R < α. |

### `EqSchwarzschildKretschmann` (`Statements61.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| Kretschmann scalar of gSchw = 12α²/R⁶ on schwChart | p. 194; Finkelstein p. 966; Kruskal p. 1743 | (14); text; Table I | NOT IN PRINT | nearest: Finkelstein, p. 966, the Petrov scalars 1/2r³, 1/2r³, −1/r³ (α = 1), and Kruskal, p. 1743, Table I, on the curvature at r = 0, «Infinite as m\*/r³»; no paper prints the Kretschmann scalar. |

### `EqEddingtonFinkelsteinRegular` (`Statements61b.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| for 0 < α < R: the Jacobian of efCoordMapExt is efJac | Finkelstein p. 966 | (2.3) | NOT IN PRINT | nearest: x̄⁰ = x⁰ + ln(r − 1), x̄ⁱ = xⁱ, the map itself, time reversed and for α = 1; its derivatives are not printed. |
| for 0 < α < R: the pullback of gEF by the Eddington–Finkelstein map is gSchw | Finkelstein p. 966 | (2.1), (2.3), (2.4) | SAME | «For r>1, the coordinate transformation» (2.3) «is well defined, and transforms the line element to» (2.4), «the Schwarzschild line element»; time reversed, α = 1. Eddington, p. 192, has the same step from (1) to (3); Penrose, p. 58, prints the line element of gEF, with the advanced time v. |
| gEF is symmetric | Penrose p. 58; Szekeres p. 289 | unnumbered; text | NOT IN PRINT | nearest: Penrose, p. 58, the line element of gEF, with the cross term −2dr dv; Szekeres, p. 289, in general: «In a Riemannian manifold there is also given a symmetrical metric tensor g_μν(x)». No paper says it of this metric. |
| det gEF = −R⁴ sin²ϑ | Finkelstein p. 966 | (2.2) | NOT IN PRINT | nearest: (2.2), which gives the determinant in the coordinates x⁰, x¹, x², x³ as a constant; no determinant in polar coordinates is printed. |
| on efChart (R > 0, sin ϑ ≠ 0): det gEF ≠ 0 | Finkelstein p. 966 | (2.2) | WEAKER | (2.2) gives the determinant in the coordinates x⁰, x¹, x², x³ as a nonzero constant for all r > 0, r = 1 included. The clause keeps only that it does not vanish, and has it for every real α; sin ϑ ≠ 0 belongs to the polar coordinates. |
| on efChart: the inverse of gEF is gEFInv | Penrose p. 58 | unnumbered | NOT IN PRINT | nearest: ds² = −2drdv + dv²(1 − 2m/r) − r²(dθ² + sin²θdφ²), the line element of gEF; no inverse of it, of Eddington's (3) or of Finkelstein's (2.1) is printed. |
| on efChart, R = α included: Ricci(gEF) = 0 | Finkelstein p. 966 | text under (2.4) | GENERALIZATION | «Since R_μν is analytic on 𝔐, it follows that R_μν=0 everywhere on 𝔐»; 𝔐 contains all r > 0, r = 1 included. The print has the time-reversed form and α = 1; the clause holds for every real α. |
| Ricci scalar of gEF = 0 | Finkelstein p. 966 | text under (2.4) | NOT IN PRINT | nearest: «R_μν=0 everywhere on 𝔐»; the scalar curvature of this metric is not mentioned. |
| Einstein tensor of gEF = 0 | Finkelstein pp. 965–966 | (1.1); text under (2.4) | GENERALIZATION | «The free space equation of Einstein», R_μν(x) = 0, (1.1), shown on all of 𝔐 on p. 966. The page prints the Ricci form, for the time-reversed metric and α = 1; the clause holds for every real α. |

### `EqHorizonTrappedSurface` (`Statements61b.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| (⟹) for u₁ = u₂ = 0, a null vector of gEF has u₃ = 0 or 2u₀ = (1 − α/R)u₃ | Szekeres pp. 294–296; Kruskal p. 1743; Eddington p. 192 | (19), (20); b), h); text; (3) | GENERALIZATION | Szekeres, (19) and (20), p. 294, with h = ε = 0: every radial null geodesic of (1) has dt/dr = ±r/(r − 2m); again in b), p. 295, for r > 2m and in h), p. 296, for r < 2m. In v these are dv = 0 and 2dr = (1 − α/r)dv. The clause has r = 2m and every real α as well; at r = 2m Kruskal, p. 1743, has in his coordinates that «radial light rays everywhere have the slope» ±1. Eddington, p. 192, for the time-reversed form, has one of the two slopes and says of the other that it «depends on r». |
| (⟸) the converse | Szekeres pp. 295–296 | b), h) | GENERALIZATION | «Null arcs» φ = φ₀, dt/dr = ±r(2m − r)⁻¹, 0 < r ≤ d (h)), and for r > 2m the arcs b) at h = ε = 0: in v these are dv = 0 and 2dr = (1 − α/r)dv. The clause has r = 2m and every real α as well; for r = 2m see the previous row. |
| for 0 < α, R = α, u₃ > 0 and a causal vector: u₀ ≤ 0 | Finkelstein p. 967 | text | SAME | «The surface r=1 is thus a true unidirectional membrane: causal influences can pass through it only in one sense.» In the print's time-reversed form the sense is outward; for gEF it is inward. The clause says this of one tangent vector, as u₀ ≤ 0. |
| the same at R = α for a timelike vector: u₀ < 0 | Finkelstein p. 967 | text; Fig. 1 | STRONGER | As the previous row. The words exclude one sense of crossing; that a timelike vector cannot be tangent to r = α is not said. |
| the same for R < α: u₀ < 0 | Kruskal p. 1744; Penrose p. 58 | Fig. 2, caption; text | SAME | Kruskal: in the interior, «where r is time-like and T space-like», a test particle «can never get back out but must inevitably hit the irremovable singularity r=0». Penrose: for r = const < 2m both systems of null geodesics orthogonal to the sphere converge towards the future. |
| for 0 < α: r(τ₀ − 2α/3) = α on the infall curve | Szekeres p. 296 | (21), (22) | NOT IN PRINT | nearest: r = 2mσ², σ = (3s/4m)^(1/3), for 0 < σ ≤ d, which with s = τ₀ − τ and α = 2m is the infall curve inside r < 2m; that it has r = 2m at s = 4m/3 is not stated. |
| r(τ) → 0 as τ → τ₀⁻ | Szekeres p. 296 | text above (21); (21), (22) | SAME | «The arcs g), h), i) originate at r=0»; the infall curve is the arc g) with a = 1 run backwards, s = τ₀ − τ → 0. Kruskal, p. 1744, caption of Fig. 2: the particle «must inevitably hit the irremovable singularity r=0». |
| r(τ) > 0 for τ < τ₀ | Szekeres p. 296 | g); (21) | GENERALIZATION | The arcs g) are stated for 0 < r ≤ d and (21) for 0 < σ ≤ d, inside r < 2m. The clause has r > 0 on the whole curve, its exterior part included. |
| dr/dτ = −√(α/r) for τ < τ₀ | Szekeres pp. 294, 296; p. 433 | (20); unnumbered, above (21); unnumbered | GENERALIZATION | Szekeres, p. 296: dr/ds = (2m/r)^(1/2), with s = τ₀ − τ, inside r < 2m; (20), p. 294, at a = 1, h = 0, ε = 1, has it for r > 2m too. The clause has the whole curve, r = 2m included. Interior paper, p. 433: √(α/Rₐ) is the speed at the surface for a fall from rest at infinity. |
| the tangent (−√(α/r), 0, 0, (1 + √(α/r))⁻¹) has unit norm in gEF | Szekeres pp. 296–297 | (21); (29), (30) | GENERALIZATION | (30), g₂₂ = −1 on L, is the norm of the tangent (29) of the arc (21), ∂r/∂y₂ = 1/σ and ∂t/∂y₂ = σ²/(1 − σ²) with r = 2mσ², in the sign of (23): the clause's tangent with s = τ₀ − τ, in Schwarzschild's t and inside r < 2m. The clause has it in the chart of gEF, on the whole curve. |

### `EqKruskalSzekeres` (`Statements61b.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| h is strictly increasing on (0, ∞) | Szekeres p. 287 | (9), (11) | NOT IN PRINT | nearest: «where p is determined from» 4pe^p = u² − v², p = (r − 2m)/2m; also Kruskal, p. 1744, Table II. Monotonicity is not mentioned. |
| h(α) = 0 | Kruskal p. 1744; Szekeres p. 296 | Fig. 2, caption; text | SAME | Kruskal: r = 2m\* «corresponds to the origin u=v=0», with limit points at «u=\|v\|>0»: there u² − v² = 0. Szekeres, on the boundary points at r = 2m: «they all lie on the lines u²=v²». |
| for T² − X² < 1, exactly one r > 0 has h(r) = X² − T² | Szekeres p. 287 | (10), (11) | SAME | «where p is determined from» 4pe^p = u² − v²; (10) is regular «for u² − v² > −4/e». With u² − v² = (4/e)(X² − T²) this is T² − X² < 1. «Determined» is read as: exactly one value. |
| F(r) > 0 for 0 < α, 0 < r | Kruskal p. 1744 | Table II | WEAKER | f² = (32m\*³/r) exp(−r/2m\*) is F with α = 2m\*, and f is required «to remain finite and nonzero for u=v=0» (p. 1743). The clause keeps only the sign. |
| F(α) = 4α²/e | Kruskal p. 1744 | Table II | SPECIAL CASE | f² = (32m\*³/r) exp(−r/2m\*) at r = 2m\* is 16m\*²/e = 4α²/e. The value itself is not displayed. |
| det gKruskal = −F(r)² r⁴ sin²θ | Kruskal pp. 1743–1744 | (3); Table II | NOT IN PRINT | nearest: ds² = f²(−dv² + du²) + r²dω²; also Szekeres, p. 287, (10). No determinant of this metric is printed. |
| sin θ ≠ 0 ⟹ det gKruskal ≠ 0 | Szekeres pp. 285, 287, 289 | text; (10); text under (11); text | WEAKER | (10) «is regular» for u² − v² > −4/e; singular are, p. 285, the places where «the determinant of the metric tensor becomes zero» or components become infinite, and, p. 289, in an admissible frame the determinant «does not vanish». The clause is one half of «regular». |
| for 0 < α < R: X² − T² = h(R) under the region I map | Kruskal p. 1744 | Table II | SAME | [(r/2m\*) − 1] exp(r/2m\*) = u² − v², with u, v = X, T and α = 2m\*. Also Szekeres, p. 287, (9), (11), with u, v = 2e^(−1/2)X, 2e^(−1/2)T. |
| the Jacobian of the region I map | Kruskal p. 1744 | Table II | NOT IN PRINT | nearest: u = [(r/2m\*) − 1]^(1/2) exp(r/4m\*) cosh(T/4m\*), and v with sinh: the map. Its derivatives are not printed. |
| the pullback of gKruskal by the region I map is gSchw | Kruskal pp. 1743–1744 | (1), (3); Table II | SAME | Kruskal identifies (3) with (1) and gives in Table II the «essentially unique equations of transformation» between the exterior r > 2m\* and the quadrant u > \|v\|; ds² has the opposite sign. Also Szekeres, pp. 286–287, (8)–(10). |
| for 0 < R < α: X² − T² = h(R) under the region II map | Kruskal p. 1744 | Fig. 2, caption | SAME | «replace u by ±v, v by ±u, and r/2m\*−1 by its negative everywhere. Note that the formula for r and the final formula for T remain invariant under these substitutions.» Also Szekeres, p. 287, (8′), (9′). |
| the Jacobian of the region II map | Szekeres p. 287 | (8′), (9′) | NOT IN PRINT | nearest: u = h sinh(t/4m), v = h cosh(t/4m), h² = −4pe^p: the map; also the caption of Kruskal's Fig. 2, p. 1744. Its derivatives are not printed. |
| the pullback of gKruskal by the region II map is gSchw | Kruskal p. 1744; Szekeres p. 287 | Fig. 2, caption; (8′), (9′) | SAME | Kruskal: with the substitutions of the caption the formulas of Table II hold in the upper and lower quadrants, so (1) goes into (3) there. Szekeres: the transformation «carries the region 0<r<2m of (1) into the region 0<v²−u²<4/e of (10)». |

### `EqGeometricVacuumTransport` (`Statements61c.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| on 0 < α < R, sin ϑ ≠ 0: the pullback of gEF equals gSchw near x | Finkelstein p. 966 | (2.1), (2.3), (2.4) | SAME | «For r>1, the coordinate transformation» (2.3) «transforms the line element to» (2.4), the Schwarzschild line element; time reversed, α = 1. The clause says it on a neighbourhood of the point. |
| on 0 < α < R, sin ϑ ≠ 0: Ricci(gSchw) = 0 | p. 190; p. 194; Finkelstein p. 966 | (4), (5); (14); text under (2.4) | SAME | p. 190, (4) with (5), and p. 194, (14), «die strenge Lösung des Einsteinschen Problems», for R > α and α > 0 (the sign is used on p. 196 and not stated on p. 194). Finkelstein, in the same chart with α = 1: «This is the Schwarzschild line element and thus R̄_μν=0, r̄>1.» |
| Ricci scalar of gSchw = 0 on the same domain | Finkelstein p. 966; p. 190 | text under (2.4); (4) | NOT IN PRINT | nearest: «R̄_μν=0, r̄>1», and p. 190, (4); the scalar curvature of this metric is not mentioned. |
| Einstein tensor of gSchw = 0 on the same domain | p. 190; p. 194; Finkelstein p. 966 | (4); (14); text under (2.4) | SAME | As the row on Ricci(gSchw). The pages print the Ricci form; the interior paper, p. 424, has in words «Die Größen G_μν verschwinden, wo keine Materie vorhanden ist», G_μν being the left side of its (1), which is that of (4) of the exterior paper. |
| Einstein tensor of gEF in time-first coordinates = 0 | Finkelstein p. 966 | text under (2.4) | GENERALIZATION | «R_μν=0 everywhere on 𝔐», the Ricci form, for the time-reversed metric and α = 1; the print puts the time first, x⁰. The clause holds for every real α. |
| Einstein tensor of gSchw in time-first coordinates with signature (−, +, +, +) = 0 | p. 194; Finkelstein p. 966; Kruskal p. 1743 | (14); text under (2.4); (1) | SAME | As the Einstein-tensor clause for gSchw. Kruskal, (1), has the metric with this signature and the time first: ds² = −(1 − 2m\*/r)dT² + (1 − 2m\*/r)⁻¹dr² + r²dω². |

**Printed results of the exterior paper (pp. 189–196) no statement covers:**

- p. 189, (1)–(3): the variational principle, the geodesic equations and the Γ, the paper's law of motion.
- p. 190: requirements 1–4, among them g₄₄ → 1 and g₁₁ = g₂₂ = g₃₃ → −1 at infinity (no statement has a limit at infinity).
- p. 190: with (5) the field equations keep their form under substitutions of determinant 1.
- pp. 190–191: «das allgemeinste Linienelement» meeting requirements 1–3, with F, G, H and their values at r = ∞; (6), the same in polar coordinates.
- p. 191, (8), (9) and conditions 1, 3 and 4: the formulation in the f as a boundary-value problem.
- p. 192: the geodesic equations for (9) and the Γ components read from them; pp. 192–193: the field equations a)–c) at the equator.
- p. 193: the integration c′), c″), (10), (11), (12) with the two constants α and ρ; p. 194: (13), ρ = α³, from the continuity condition (the statements state only R = α at r = 0).
- p. 194: the remark that equation (b) is then satisfied by itself.
- p. 194 (§ 5): the uniqueness, «Die Eindeutigkeit der Lösung hat sich durch die vorstehende Rechnung von selbst ergeben».
- pp. 194–195: the expansion f₁ = (1/r⁴)[1 + α/r − (4/3)ρ/r³] and the argument that an approximation leaves α and ρ undetermined, the discontinuity lying at r = ∛(α³ − ρ).
- p. 195: (15)–(17), the integrals of the motion, and (18), the orbit equation (dx/dφ)² = (1 − h)/c² + (hα/c²)x − x² + αx³, identical with Einstein's (11) for c²/h = B, (1 − h)/h = 2A.
- pp. 195–196: Einstein's approximation for the orbit becomes the exact solution when r is replaced by R = r(1 + α³/r³)^(1/3), whose bracket differs from 1 by quantities of the order 10⁻¹² for Mercury.
- p. 196: Kepler's third law in strict form for circular orbits, n = cx²(1 − αx), α = 2c²x(1 − αx)², n² = (α/2)x³ = α/(2R³) = α/(2(r³ + α³)).
- p. 196: the limiting frequency n₀ = 1/(α√2), about 10⁴ per second for a solar mass.

### `EqSchwarzschildInterior` (`Statements62.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| on schwIntChart with κρ₀ = 3/Rc²: Einstein tensor of gSchwInt = −κ·T for the static fluid with p = pSchwInt | pp. 424–425; pp. 430–431 | (1)–(5); (29), (30), (35) | GENERALIZATION | The print's field equations are (5), G_μν = −ϰ(T_μν − ½g_μνT), with the Ricci-type G_μν of (1); the solution is (29), (30), p. 430, and (35), p. 431, in χ with the curvature radius of p. 431. The statement also holds for Ra < r < Rc, outside the sphere, where the print uses the exterior solution (36), and needs neither ρ₀ > 0 nor κ > 0. |

### `EqSchwarzschildJunction` (`Statements62.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| at r = Ra, with α = Ra³/Rc²: gSchwInt = gSchw | p. 426; p. 429; p. 432 | unnumbered; text under (24); (39), (40) | SAME | p. 426: «die Funktionen f nebst ihren ersten Derivierten müssen dort stetig in die außerhalb der Kugel geltenden Werte (9) übergehen»; p. 429: «Die Oberflächenbedingungen sind hiermit sämtlich erfüllt»; (40), p. 432, gives α from the radii. The clause is the continuity of the f; the continuity of their derivatives is the subject of the next two clauses, which state one derivative. |
| pSchwInt(Ra) = 0 | p. 426; p. 429; p. 430 | unnumbered; text under (22); (30) | SAME | «An der Kugeloberfläche muß p = 0 sein» (p. 426); p. 429, under (22), states that the condition is met; (30), p. 430, is the pressure. |
| ∂_r g₃₃ of gSchwInt at r = Ra equals α/Ra² | p. 426; p. 429 | unnumbered; text under (24) | STRONGER | p. 426: the f and their first derivatives must pass continuously into the exterior values (9); p. 429: «Die Oberflächenbedingungen sind hiermit sämtlich erfüllt». The clause adds the value, which is printed only for the exterior solution (next row). With the next clause the two g₃₃ derivatives agree at the surface, in the areal chart: one part of the printed requirement. |
| ∂_r g₃₃ of gSchw at r = Ra equals α/Ra² | p. 193 | unnumbered, above (11) | SPECIAL CASE | Exterior paper: ∂f₄/∂x₁ = αf₁f₄ = α/f₂², which with f₂ = R² and dx₁ = R²dR is ∂f₄/∂R = α/R² for every R; the clause takes R = Ra. |

### `EqBuchdahlBound` (`Statements62.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| (⟹) 0 < B(0) implies (9/8)α < Ra (α = Ra³/Rc²) | pp. 433–434 | (44); unnumbered | SAME | p. 433: «Im Kugelmittelpunkt (χ = 0) werden Lichtgeschwindigkeit und Druck unendlich» at the critical value of cos χₐ; p. 434 gives the limit nine eighths of α for a sphere of incompressible fluid. B(0) is half the denominator of (44) at χ = 0. |
| (⟸) (9/8)α < Ra implies 0 < B(0) | pp. 433–434 | (44); unnumbered | SAME | As the previous clause: for a radius above the limit of p. 434, cos χₐ > 1/3, the light speed (44) stays finite at the centre, where it equals 2/(3 cos χₐ − 1). |
| for ρ₀ > 0, 0 < Ra < Rc, (9/8)α < Ra: p ≥ 0 on [0, Ra] | pp. 429–433 | unnumbered | NOT IN PRINT | nearest: p. 433, «Die Druckgröße ρ₀ + p wächst nach (10) und (30) proportional der Lichtgeschwindigkeit», with p = 0 at the surface (p. 429); p. 430 fixes λ by «die Forderung, daß der Druck im Zentrum der Kugel endlich und positiv bleiben soll». Non-negativity on [0, Ra] is not stated. |
| p is strictly decreasing on [0, Ra] | p. 433 | (44) | SAME | ρ₀ + p grows inward in proportion to the light speed (44), which grows from 1/cos χₐ at the surface to 2/(3 cos χₐ − 1) at the centre. |
| ρ₀(1 − √(1 − u))/(3√(1 − u) − 1) → +∞ as u → (8/9)⁻ | p. 430; p. 433 | (30); unnumbered | SAME | p. 433: «Im Kugelmittelpunkt (χ = 0) werden Lichtgeschwindigkeit und Druck unendlich» at the limit. The expression is the p of (30) at χ = 0 with cos χₐ = √(1 − u), u = α/Pₐ by (40); the statement does not itself name it the central pressure. |

**Printed results of the interior paper (pp. 424–434) no statement covers:**

- pp. 424–425, (1)–(6): the field equations with matter, the energy tensor, T, κ = 8πk², and the equilibrium conditions (6) (the statements use (5) only in its Einstein-tensor form and do not state (6)).
- p. 425: the chart (7), and (8), (9), the ansatz in the f and the exterior values.
- p. 426: the G rows, the field equations (a)–(c), (d), and the equilibrium equation (e).
- p. 427: (10), (ρ₀ + p)√f₄ = γ, the integral of (e).
- pp. 427–428, (11)–(20): the reduction with the variables η, ζ to quadratures.
- p. 429, (21)–(25): the conditions at the surface, with (22) γ = ρ₀√(f₄)ₐ, and η = 0 at x = 0.
- p. 430, (26), (27): the argument that λ = 0.
- p. 430, (28), (31), (32): the variable χ, 3x = r³ as a function of χ, and the relation that fixes χₐ from ρ₀ and rₐ.
- p. 431, (33), (34): the exterior constants ρ and α in χₐ; (36) has R³ = r³ + ρ with ρ from (33), not α³, and p. 434 recovers ρ = α³ only in the limit of a point mass.
- pp. 431–432 (§ 7.1): the interior space is spherical with curvature radius √(3/ϰρ₀), about 500 solar radii for the Sun; (37)–(39), the natural lengths, the inner radius Pᵢ and the outer radius Pₐ, with Pₐ = Rₐ.
- p. 432: (40) as a result (the statements use it only to define α), the volume, and (41) M = ρ₀V.
- p. 433 (§ 7.2): the Newtonian limit, with α/(2k²) the gravitational mass; the fall speed vₐ = √(α/Rₐ) and (42) vₐ = sin χₐ, about 1/500 of the speed of light for the Sun.
- p. 433: (43), the ratio of gravitational to substantial mass, and its decrease with concentration.
- p. 433: (44), the speed of light in the sphere, from 1/cos χₐ at the surface to 2/(3 cos χₐ − 1) at the centre (the statements use only the sign of its denominator and its growth towards the centre); ρ₀ + p grows in proportion to it.
- p. 433: the fall speed √(8/9) at the limit; p. 434: for cos χₐ < 1/3 discontinuities outside the centre, and the solutions with λ ≠ 0 and K = 0.
- p. 434: the bound Pₐ = α for a given gravitational mass, for an observer outside.
- p. 434: the numbers, α about 3 km for the Sun and 1.5·10⁻²⁸ cm for 1 g.

**Printed results of the later papers no statement covers:**

- Eddington (1924), p. 192: in the field of one particle Whitehead's dJ is exactly ds, so the tracks of planets and of light are the same in both theories; with more than one attracting particle they no longer agree.
- Finkelstein (1958), pp. 965–966: the requirements (a)–(h) on the field of one point particle; (a)–(e) determine the solution except for scale, and it satisfies (f) but neither (g), invariance under time reversal, nor (h).
- Finkelstein, p. 966: the extension through r = 1 is possible in exactly two ways, each the image of the other under time reversal; the Petrov scalars 1/2r³, 1/2r³, −1/r³.
- Finkelstein, p. 967: the null geodesic with tangent −(r, x¹, x², x³) reaches r = 0, the time-reflected one becomes asymptotic to r = 1; the remarks on many bodies.
- Kruskal (1960), p. 1743: the extension is the maximal singularity-free one, since every geodesic runs into r = 0 or can be continued; its topology, a bridge or a wormhole (also p. 1745); Table I, curvature infinite as m\*/r³ at r = 0 and finite at r = 2m\*.
- Kruskal, p. 1744: T/4m\* = arctanh(v/u), Table II; the formulas for the other quadrants and the radial null geodesics at 45°, caption of Fig. 2. Pp. 1744–1745: no signal through the throat contradicts causality.
- Szekeres (1960), pp. 286–288: the substitutions (4)–(7); each point of (1) is represented exactly twice in (10), and the identification of opposite points makes u = v = 0 a singularity; de Sitter's universe, (3), (11), (12).
- Szekeres, pp. 289–294, § 2: the definition of a singularity by boundary arcs, normal coordinates, the association of arcs, (13)–(17).
- Szekeres, pp. 294–296: the geodesic equations (18)–(20) and the arcs a)–i), apart from the radial cases in the rows above; t(σ) in (21).
- Szekeres, pp. 296–301: the arcs (21) and (31) define ordinary singularities at r = 0, (23)–(36) (the tangent (29) and its norm in (30) are in a row above); the example (37)–(48).
- Penrose (1965), p. 57: to an outside observer the contraction to r = 2m takes an infinite time. Pp. 58–59: trapped surfaces without spherical symmetry, and the theorem that the assumptions (i)–(v) are together inconsistent.

## ReissnerNordstrom1916

Papers compared: Reissner (1916), Nordström (1918), Jebsen (1921) and chapter XV of Birkhoff (1923).

The statements' α is Nordström's α and twice Reissner's (Reissner, p. 120: «2α = α₁»). Q², the coefficient of 1/r² in f, is Nordström's ε² of (10), p. 1241, and Reissner's λ² of p. 111. The function f(r) = 1 − α/r + Q²/r² is Nordström's 1/u² of (11) and w²/c² of (12), in his chart p = 1 ((9), p. 1241). Reissner writes the same field in the chart g₁ = −1 (pp. 111–114) and prints it in the areal form only for λ = 0 (p. 120). Nordström's three reduced equations (8) against the 16 components are treated as notation for "this metric solves the field equations".

`EqBirkhoffTheorem` is compared with Jebsen (1921) and with chapter XV of Birkhoff (1923), each row against the nearer of the two. Jebsen's line element (1), p. 3, is the negative of the statement's: his M is 1/B, his W is ∓A and his α(l) = M·W is ∓f(t), the sign depending on whether his time l is real or imaginary, which the paper does not say. Birkhoff's (155), p. 251, is `gSchw α` with α = 2m. The prints state some of the statement's hypotheses and not others, so each hypothesis is a row: it is rated SAME when the print states the hypothesis and HYPOTHESIS NOT IN PRINT when it does not, and it counts as a clause. The conclusions B = 1 − α/r and A = f(t)(1 − α/r) are one row each: Jebsen prints their form and says that the solutions are those of the static case (p. 2); Birkhoff prints the static solution, (155), and shows that the general one goes into it by a change of variables (pp. 253–256).

### `EqBirkhoffTheorem` (`Statements66.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| hypothesis: the domain is the open rectangle (r₁, r₂) × (t₁, t₂), 0 < r₁ < r₂, t₁ < t₂ | Jebsen p. 2; Birkhoff p. 253 | unnumbered | HYPOTHESIS NOT IN PRINT | Jebsen names no domain beyond «in dem umgebenden, von Materie freien Raum» (p. 2). Birkhoff's argument is about one event: «Suppose that there is given *any* solution of the field equations R_ij = 0 for the differential form (153) at a particular event» (p. 253). |
| hypothesis: A > 0 and B > 0 on the rectangle | Jebsen pp. 1–9; Birkhoff p. 245 | (1); (153) | HYPOTHESIS NOT IN PRINT | Jebsen states no sign of M, W or α(l). Birkhoff's sign condition is on his form (153): «so that λ is positive and μ is negative in the case of interest» (p. 245). |
| hypothesis: A and B are C² on the rectangle | Jebsen pp. 5–6 | unnumbered | HYPOTHESIS NOT IN PRINT | Neither print states a regularity condition; Jebsen's R₁₁ and R₄₄ (pp. 5–6) use second derivatives of M and W. |
| hypothesis: the metric is gSphDyn A B = diag(−1/B, −r², −r² sin²θ, A) | Jebsen p. 3 | (1) | SAME | ds² = M(r,l)dr² + r²(dϑ² + sin²ϑ dφ²) + W(r,l)dl², with M = 1/B and W = ∓A. Jebsen reaches (1) from the general spherically symmetric form (p. 3); the statement assumes it. |
| hypothesis: einsteinTensor (gSphDyn A B) = 0 on the rectangle (sin θ ≠ 0) | Jebsen p. 6 | (II) | SAME | R_ik − ½g_ik R = 0, the second of the four hypotheses of Einstein that Jebsen lists, (I)–(IV). Birkhoff writes R_ij = 0 (pp. 250, 253). |
| there is f with f > 0 on (t₁, t₂) | Jebsen pp. 7–8 | unnumbered | NOT IN PRINT | nearest: Jebsen p. 7, M.W = α(l), and p. 8, dl′ = √α(l) dl; no sign of α(l) is stated. |
| B = 1 − α/r, α a constant | Birkhoff pp. 251, 253–256; Jebsen pp. 2, 8 | (155); unnumbered | SAME | Birkhoff: any solution goes, by a change of variables that keeps the function μ = −r² (pp. 253–254), into one that «can be identified with the Schwarzschild solution obtained above» (p. 253), which is (155), p. 251, ds² = (1 − 2m/r)dt² − dr²/(1 − 2m/r) − r²(dθ² + sin²θ dφ²). Jebsen: «M ist nur Funktion von r welche wir 1/β(r) nennen können» (p. 8), and the solutions are exactly those of the static case (p. 2). |
| A = f(t)(1 − α/r) | Birkhoff pp. 251, 253–256; Jebsen p. 8 | (155); (3) | SAME | As the row above: (155) up to the choice of the time. Jebsen has the form A = f(t)·B: (3), W = α(l).β(r) with M = 1/β(r) (p. 8), derived for (I) and carried over to (II)–(IV) on pp. 8–9. |
| Jᵀ (gSchw α) J = gSphDyn A B at every point, J = diag(1, 1, 1, √(f t)) | Birkhoff pp. 251, 253–256; Jebsen pp. 2, 8, 9 | (155); unnumbered | SAME | Birkhoff: the most general solution «can be obtained from the Schwarzschild solution by a proper choice of coördinates» (p. 255, once uniqueness is shown), and «Thus the Schwarzschild solution is essentially the most general solution of the field equations with spherical symmetry» (p. 256); the target is (155), p. 251. Jebsen: the change concerns the time alone, «dl′ = √α(l) dl», whereby W dl² = β(r)dl′² (p. 8; the theorem, p. 9). The statement gives the change of time only through its Jacobian; no change of coordinates is constructed. |

### `EqReissnerNordstrom` (`Statements66.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| gRN is symmetric: g_μν = g_νμ | Reissner p. 107; Birkhoff p. 252 | unnumbered | WEAKER | Reissner: g_νν = g_ν, g_μν = 0 für μ ≠ ν; Birkhoff: «Since g_ij = 0 for i ≠ j». The print has every off-diagonal component zero; the clause keeps only that they are equal in pairs. |
| on rnChart (r > 0, f(r) ≠ 0, sin θ ≠ 0): det gRN = −r⁴ sin²θ | Nordström pp. 1239, 1242 | (13), (14) | NOT IN PRINT | nearest: Nordström p. 1239, √−g = uwp², and p. 1242, (13) uw = c and (14) √−g = c, in his own coordinates; no determinant in the polar chart is printed. |
| on rnChart: det gRN ≠ 0 | Nordström p. 1242 | (14) | WEAKER | (14), √−g = c: in Nordström's own coordinates the determinant of the charged field's metric is a nonzero constant. A change of chart multiplies it by the square of a Jacobian, which does not vanish on the chart. The clause keeps only that the determinant is not 0, and has it for every real α and Q, as in the row on einsteinTensor gRN. |
| on rnChart: the inverse of gRN is gRNInv | Jebsen p. 7; Birkhoff p. 247; Nordström p. 1243 | unnumbered; (17) | NOT IN PRINT | nearest: Jebsen, g¹¹ = 1/M and g⁴⁴ = 1/W for his (1); Birkhoff, all components of the inverse of (153); Nordström (17), the spatial components at a point of his X₁ axis. No paper prints the inverse of the charged field's metric in the polar chart. |
| on rnChart, for every ν: Σ_μ ∂_μ(r² sin θ F^μν) = 0 | Reissner pp. 108–109; Nordström p. 1239 | Reissner (1); unnumbered | SPECIAL CASE | Reissner (1), p. 108, with «Für diesen Fall muß also 𝔍⁴ = 0 sein» (p. 109), and Nordström's equation for φ, p. 1239, with «Outside the body e(r) is constant»: the charge-free equation for every static spherically symmetric field; the statement has it for gRN. The other three components are covered by Reissner's «nur eine, nicht verschwindende Komponente» (p. 108). |
| on rnChart: the trace Σ g^μν T_μν of the field's stress-energy tensor is 0 | Nordström pp. 1240–1241, 1244 | footnote | SPECIAL CASE | «For the diagonal sum of the components we find identically zero» (footnote, pp. 1240–1241), identically in u, w, p; again on p. 1244. The statement has it for gRN. |
| on rnChart: the Ricci scalar of gRN is 0 | Reissner p. 110 | (8) | NOT IN PRINT | nearest: Reissner p. 110, (8), the field equations «für orthogonale Koordinaten und verschwindendem Laueschen Skalar»; Nordström's footnote, pp. 1240–1241. |
| on rnChart, every real α and Q: all 16 components of einsteinTensor gRN = −8π T | Nordström pp. 1240–1242; Reissner pp. 110–113 | (8), (11), (12); (8)–(10) | GENERALIZATION | Nordström's equations (8), p. 1240, solved by (11) and (12): «So we have calculated the gravitation field» (p. 1242), for the field outside the charged body (p. 1241; «(11) and (12) are valid outside the body», p. 1244). Reissner solves the same system, (8), p. 110, and I–IV, p. 111, by (9) and (10), p. 113, in the chart g₁ = −1. The statement holds at every point of the chart, for every real α and Q, not only outside a body. |
| on rnChart: the Kretschmann scalar is 12α²/r⁶ − 48αQ²/r⁷ + 56Q⁴/r⁸ | Nordström p. 1242 | (12) | NOT IN PRINT | nearest: (12), p. 1242; neither Reissner nor Nordström computes a scalar invariant of the curvature. |

### `EqReissnerNordstromHorizons` (`Statements66.lean`)

All clauses are for M > 0. With α = 2M and ε² = Q², f is Nordström's w²/c² of (12), and r₋, r₊ = M ∓ √(M² − Q²) are his α/2 ∓ √(α²/4 − ε²).

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| for 0 < \|Q\| < M: 0 < r₋ | Nordström p. 1242 | unnumbered, from (12) | NOT IN PRINT | nearest: p. 1242, the two roots r = α/2 ± √(α²/4 − ε²). |
| for 0 < \|Q\| < M: r₋ < M | Nordström p. 1242 | unnumbered, from (12) | NOT IN PRINT | nearest: p. 1242, the two roots. |
| for 0 < \|Q\| < M: M < r₊ | Nordström p. 1242 | unnumbered, from (12) | NOT IN PRINT | nearest: p. 1242, the two roots. |
| for 0 < \|Q\| < M: r₊ < 2M | Nordström p. 1242 | unnumbered, from (12) | NOT IN PRINT | nearest: p. 1242, the two roots. |
| for 0 < \|Q\| < M: f(r₋) = 0 | Nordström p. 1242 | unnumbered, from (12) | SPECIAL CASE | «The expression (12) shows that outside the body w² = 0 for r = α/2 ± √(α²/4 − ε²)», for every α with α²/4 > ε²; the statement has α = 2M > 0 and Q ≠ 0. |
| for 0 < \|Q\| < M: f(r₊) = 0 | Nordström p. 1242 | unnumbered, from (12) | SPECIAL CASE | as the row above. |
| for 0 < \|Q\| < M and r > 0: f(r) = 0 ⟹ r = r₋ or r = r₊ | Nordström p. 1242 | unnumbered, from (12) | NOT IN PRINT | nearest: p. 1242, the two roots, which answer «on what conditions g₄₄ = w² can become zero and negative», and the sentence after them: only when α²/4 > ε² does w² become «zero and negative for real values of r». That is a condition on the constants; that there are no other zeros is not stated. |
| for 0 < \|Q\| < M and r > 0: r = r₋ or r = r₊ ⟹ f(r) = 0 | Nordström p. 1242 | unnumbered, from (12) | SPECIAL CASE | as for f(r₋) = 0. |
| for 0 < \|Q\| < M and r > 0: f(r) < 0 ⟹ r₋ < r < r₊ | Nordström p. 1242 | unnumbered | NOT IN PRINT | nearest: p. 1242, after the two roots: «For smaller values of r w² is negative.» The page does not name the interval between the two roots; for 0 < r < r₋ f is positive. |
| for 0 < \|Q\| < M and r > 0: r₋ < r < r₊ ⟹ f(r) < 0 | Nordström p. 1242 | unnumbered | SPECIAL CASE | p. 1242, after the two roots: «For smaller values of r w² is negative.» The clause is the case of r between the two roots, for α = 2M > 0 and Q ≠ 0; for 0 < r < r₋ f is positive. |
| for \|Q\| = M and r > 0: f(r) = (1 − M/r)² | Nordström p. 1242; Reissner p. 113 | (12); (9), (10) | SPECIAL CASE | (12) at ε² = α²/4, with α/2 = M. Reissner's (10), p. 113, shows the square: h h′ = √((h − α)² + (λ² − α²)), at λ = α. The prose of p. 1242 treats α²/4 > ε² and ε² > α²/4 only. |
| for \|Q\| = M and r > 0: f(r) = 0 ⟹ r = M | Nordström p. 1242 | unnumbered, from (12) | NOT IN PRINT | nearest: p. 1242, the zero display, which at ε² = α²/4 gives the one root α/2 = M; that there is no other zero is not stated. |
| for \|Q\| = M and r > 0: r = M ⟹ f(r) = 0 | Nordström p. 1242 | unnumbered, from (12) | SPECIAL CASE | p. 1242, w² = 0 for r = α/2 ± √(α²/4 − ε²), at ε² = α²/4, where both roots are α/2 = M; the display carries no condition on α and ε, and the prose treats α²/4 > ε² and ε² > α²/4 only. |
| for \|Q\| = M: f′(M) = 0 | Nordström p. 1241 | unnumbered | SPECIAL CASE | p. 1241, last display: the numerator α/r² − 2ε²/r³ is «just the derivative of the denominator», that is, f′; at α = 2M, ε = M, r = M it is 0. |
| for M < \|Q\| and r > 0: f(r) > 0 | Nordström p. 1242 | (12) | SPECIAL CASE | «If on the contrary ε² > α²/4, then w² and u²» are «everywhere finite and positive», for every α; the statement has α = 2M > 0 and states w² > 0 only. |

**Printed results of Reissner's paper (pp. 106–120) no statement covers:**

- p. 106: gravitation distorts the field of the elementary charge but cannot cancel the repulsion of its parts.
- p. 107: the problem, the most general spherically symmetric electrostatic field in equilibrium, and the orthogonal line element with g₁, …, g₄.
- p. 108: 𝔉¹⁴ in terms of 𝔈, (1) for the current with the charge density, and the force density 𝔎_σ.
- p. 109: the theorem that equilibrium allows no charge density where g₄ and g₁ do not vanish; the field (2) of the charge e (used as the definition `emFieldRN`); the mixed energy tensor T₁¹, …, T₄⁴ of the field.
- p. 110: the electrostatic energy tensor T₁₁, …, T₄₄ and the «Gleichgewichtstensor» obtained with (2); the field equations (8) for orthogonal coordinates and vanishing Laue scalar.
- p. 111: the field equations I–IV for the static orthogonal line element, and (I), (II), (IV) in the chart g₁ = −1, with λ² = κe²/32π²c².
- p. 112: the general solution of two of the equations satisfies the third identically; the gravitational field equations alone would have given the field 𝔈.
- p. 113: the solution (11) in the chart g₁ = −1 ((9) and (10) are cited at the field-equations row).
- p. 114: the parametric form (10a), (11a), (9a); the Newtonian force K = −k m_e/r², and the same force (12) from the geodesic line.
- pp. 115–117: the constants for the electron and their numerical values; α may not vanish if the charge is to have mass (p. 115); the potential φ₄ = −e/(4π√g₂) (p. 116); (14); the case α = 0, (11b), (9b).
- p. 118: continued to the centre the solution gives 𝔈 = ∞; the field and the g differ noticeably from the Euclidean values only at radii of the order of λ, about 10⁻³⁴ cm.
- pp. 118–119: the degenerate case g₄ = 0 and its solution.
- p. 120: for λ = 0 the solution is Schwarzschild's, «wenn man 2α = α₁ setzt».

**Printed results of Nordström's paper (pp. 1238–1245) no statement covers:**

- p. 1238: (1) 𝔐 = 𝔐^(e) + 𝔐^(m), and (2).
- p. 1239: √−g = uwp²; (3), (4), (4a), the variation in φ with the charge density ϱ, and (5), with e(r) the charge inside r.
- pp. 1240–1241: the variation formulas (6), (7); (8) inside the body, with the stress-energy tensor 𝔗 of the matter; the components of the stress-energy tensor of the field in the footnote.
- p. 1241: (9) p = 1, the radial equation and its integral, (10) ε² = κe²/8π.
- p. 1242: (13) uw = c, (14) √−g = c, (15) the mass m in terms of α; for ε² > α²/4, mass and charge may be taken to be concentrated in a point.
- pp. 1243–1244: § 2, the energy of the gravitation field: (16)–(21), the theorem that for p = 1 the field has energy density zero outside the body, also when it is charged, and the remark that all its energy components vanish for p = 1, «easily proved with the aid of formula (52)» (p. 1244).
- p. 1245: for p ≠ 1 the energy components do not vanish; Droste's isotropic form (22).

**Printed results of Jebsen's paper (pp. 1–9) no statement covers:**

- pp. 2–3: the general spherically symmetric line element and its reduction to (1) by a change of r and l, with r′ = √G and the dr dl term removed (p. 3; the statement assumes (1)).
- pp. 4–6: the geodesic equations, the Christoffel symbols and the components R_ik of (1).
- pp. 6–9: the hypotheses (I) R_ik = 0, (III) and (IV), and the result under each (the statement has (II) only).
- p. 7: (2) and (MW)_r = 0, as displays; the components g¹¹ = 1/M and g⁴⁴ = 1/W for (1).
- p. 9: the theorem in its own generality, for all four hypotheses.

**Printed results of Birkhoff's chapter XV (pp. 241–256) no statement covers:**

- pp. 241–245: the definition of a solar field, the general form of p. 244 and the form (153).
- pp. 246–249: the inverse of (153) (p. 247), the components of R_ij for it and the table (154).
- pp. 249–251: the static solution and the choice of units that gives (155) (the statements use (155) only as `gSchw`).
- pp. 251–253 (§ 6): the apparent central force in the Schwarzschild field.
- pp. 253–256 (§ 7): the change of t ± r and the uniqueness argument as such (its conclusions are cited at `EqBirkhoffTheorem`), and the remark that the hypotheses that the field is static and reversible are superfluous.

## Friedmann1922

Papers compared: Friedmann (1922), Einstein's remark (1922) and note (1923), and Lemaître (1927). `Statements60.lean` also names Einstein's paper of 1917, which was not compared here. The statements put c = 1: their R is the print's R/c and their κρ the print's ϰc²ϱ. Pages without a name are Friedmann's, Z. Phys. 10. Einstein's 1922 remark and its withdrawal are described in [ERRATA-AND-DEVIATIONS.md](ERRATA-AND-DEVIATIONS.md).

### `EqFriedmannMetric` (`Statements60.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| gFLRW is symmetric | pp. 379, 381 | (D₃) | WEAKER | (D₃) has no mixed term, and p. 379 makes g₁₄, g₂₄, g₃₄ vanish by the choice of x₄: the print gives a diagonal line element, of which the clause is a part. |
| det gFLRW = −R⁶ sin⁴x₁ sin²x₂ | p. 381 | (D₃) | NOT IN PRINT | nearest: p. 381, (D₃); no determinant of (D₃) is printed (g occurs in (B), p. 378). |
| R ≠ 0 on the chart ⟹ det gFLRW ≠ 0 | p. 381 | (D₃) | NOT IN PRINT | nearest: p. 381, (D₃), with the coordinate ranges of p. 379; no determinant of (D₃) is printed. |
| R ≠ 0 on the chart ⟹ the inverse of gFLRW is gFLRWInv | p. 381 | (D₃) | NOT IN PRINT | nearest: p. 381, (D₃); g^ik is not displayed for (D₃). |

### `EqFriedmannFieldEquations` (`Statements60.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| (⟹) the 16 field equations imply (4): 2RR″ + R′² + 1 − λR² = 0 | p. 381 | (4) | SAME | «die Gleichungen (A) für i = k = 1, 2, 3 geben eine Beziehung:» (4), here multiplied by R², with c = 1 (print R/c = statement R). |
| (⟹) the 16 field equations imply (5): 3R′² + 3 − λR² = κρR² | p. 381 | (5) | SAME | «die Gleichung (A) mit i = k = 4 liefert die Beziehung:» (5), multiplied by R²; statement κρ = print ϰc²ϱ. |
| (⟸) (4) and (5) imply all 16 field equations | p. 381 | unnumbered | SAME | «Es ist klar, daß die Gleichungen (A) mit verschiedenen Indizes nichts liefern». |

### `EqFriedmannConservation` (`Statements60.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| ∇_μT^μ_ν = 0 for ν = 1, 2, 3 | Lemaître p. 52 | (4) | SPECIAL CASE | The case p = 0 of Lemaître (1927), p. 52: «Les quatre identités exprimant la conservation de la quantité de mouvement et de l'énergie se réduisent ici à» (4), the one for the energy; the three for the momentum are empty. The *Bemerkung*, Z. Phys. 11, p. 326, concerns the time component only. |
| ∇_μT^μ_4 = ρ′ + 3(R′/R)ρ | Z. Phys. 11, p. 326 | unnumbered | PRINT WRONG | The *Bemerkung* says that the vanishing divergence leads, for (C) and (D₃), to ∂ϱ/∂x₄ = 0; the statement gives the divergence ρ′ + 3(R′/R)ρ. Einstein withdrew the remark in Z. Phys. 16, p. 228, as resting «auf einem Rechenfehler». See [ERRATA-AND-DEVIATIONS.md](ERRATA-AND-DEVIATIONS.md). |
| (ρR³)′ = R³·∇_μT^μ_4 | Lemaître p. 52 | (4), (5) | SPECIAL CASE | The case p = 0 of the step from (4) to (5) in Lemaître (1927), p. 52: «Introduisant le volume de l'espace V = π²R³, elle peut s'écrire» d(Vρ) + p dV = 0. Friedmann's (8), p. 382, gives the density, not this identity. |

### `EqFriedmannBianchiMass` (`Statements60.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| κ ≠ 0; on (a, b), R C² and ≠ 0, ρ differentiable, (4) and (5) ⟹ ρR³ constant | Lemaître p. 52; pp. 381–382 | (5); (6), (8) | SPECIAL CASE | The case p = 0 of Lemaître (1927), (5), p. 52: d(Vρ) + p dV = 0, with V = π²R³. Friedmann's (8), p. 382, is ϱ = 3A/(ϰR³) with the constant A of (6), so ρR³ = 3A/ϰ; he obtains (6) under R′ ≠ 0 («Da R′ nicht = 0 ist», p. 381); the statement does not assume it. |

### `EqFriedmannStaticLimit` (`Statements60.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| (⟹) (4) and (5) at constant R₀, ρ₀ imply λ = κρ₀/2 = 1/R₀² | p. 380 | unnumbered | SAME | «so wird das bekannte Resultat Einsteins erhalten»: λ = c²/R², ϱ = 2/(ϰR²). |
| (⟸) λ = κρ₀/2 = 1/R₀² implies (4) and (5) at constant R₀ | Lemaître p. 53; p. 380 | (2), (3); unnumbered | SAME | Lemaître (1927), p. 53: «La solution d'Einstein s'obtient en posant β = 0 et R constant. Posant R′ = R″ = 0 dans (2) et (3), il vient» 1/R² = λ, 3/R² = λ + κρ: (4) and (5) at constant R, solved by these values. Friedmann, p. 380, obtains the values from the stationary world. |

### `EqFriedmannDeSitter` (`Statements60.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| for λ > 0: R = √(3/λ)·cosh(√(λ/3)·t), ρ = 0 solves the 16 field equations | Lemaître p. 53; p. 379 | (12); (D₂) | SPECIAL CASE | Lemaître (1927), (12), p. 53, at t₀ = 0: «Pour α et β égaux à zéro, nous trouvons la solution de de Sitter»; with α = β = 0 his (8) and (9) give p = ρ = 0. Friedmann's de Sitter world (D₂), p. 379, is static. |
| R(t) > 0 | Lemaître p. 53 | (12) | NOT IN PRINT | nearest: Lemaître (1927), (12), p. 53. |
| R′(t) ≠ 0 for t ≠ 0 | Lemaître pp. 50, 58 | unnumbered | NOT IN PRINT | nearest: Lemaître (1927), p. 58, «un minimum comme dans la solution (12) de de Sitter», and p. 50, footnote 2, «son rayon variable étant minimum à l'instant correspondant au plan axial»; that R′ vanishes nowhere else is not stated. |

### `EqEinstein1922Error` (`Statements60.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| for κ > 0 and every λ: some ε > 0 and R, ρ (R C², ρ differentiable, R > 0, ρ > 0 on (−ε, ε)) | p. 382 | unnumbered | STRONGER | The print has positive radii, «Beschränken wir unsere Betrachtung auf positive Krümmungsradien», the positive density ϱ = 3A/(ϰR³), (8), for A > 0, and λ arbitrary: «wir werden annehmen, daß sie beliebige Werte haben kann» (all p. 382). The clause adds the interval (−ε, ε) and the regularity of R and ρ, which the page does not state. |
| R′(0) ≠ 0 | p. 380; p. 381 | unnumbered | SAME | Friedmann's non-stationary world, «R′(x₄) nicht = 0 … dies soll die nichtstationäre Welt heißen» (p. 380); «Da R′ nicht = 0 ist» (p. 381). |
| ρ′(0) ≠ 0 | Z. Phys. 11, p. 326 | unnumbered | PRINT WRONG | The display of the row on ∇_μT^μ_4 above: the *Bemerkung* has ∂ϱ/∂x₄ = 0 for (C) and (D₃), and Einstein withdrew it in Z. Phys. 16, p. 228. The clause gives a solution with ρ′(0) ≠ 0; that the density varies with the time is printed in Lemaître (1927), p. 51. See [ERRATA-AND-DEVIATIONS.md](ERRATA-AND-DEVIATIONS.md). |
| the 16 field equations hold for x₄ ∈ (−ε, ε) | Z. Phys. 16, p. 228; pp. 381–385 | unnumbered | SAME | The *Notiz*: the field equations admit «neben den statischen dynamische (d. h. mit der Zeitkoordinate veränderliche) zentrisch-symmetrische Lösungen» (p. 228); Friedmann's solutions, pp. 381–385. |
| ∇_μT^μ_ν = 0 for every ν | Z. Phys. 11, p. 326 | unnumbered | SPECIAL CASE | «Aus jenen Feldgleichungen folgt nämlich bekanntlich, daß die Divergenz des Tensors T_ik der Materie verschwindet»: for every solution; the clause states it for the one solution it constructs. |

### `EqFriedmannCycloid` (`Statements60.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| R(η) = a(1 − cos η) > 0 for a > 0, η ∈ (0, 2π) | p. 385 | no. 6 | NOT IN PRINT | nearest: p. 385, no. 6, the periodic world, «Der Krümmungsradius variiert dabei zwischen 0 und x₀»; the cycloid is not printed. |
| t(η) = a(η − sin η) has dt/dη = R(η) | p. 385 | no. 6 | NOT IN PRINT | nearest: p. 385, no. 6; the parametrization is not printed. |
| (R′/t′)² + 1 = 2a/R | p. 381 | (6) | NOT IN PRINT | nearest: p. 381, (6) at λ = 0, with A = 2a. |
| 2R·d²R/dt² + (dR/dt)² + 1 = 0 | p. 381 | (4) | NOT IN PRINT | nearest: p. 381, (4) at λ = 0, multiplied by R². |

**Printed results of Friedmann's paper no statement covers:**

- p. 379: the general form (D) with M(x₁, …, x₄), and (D₁), (D₂) as the worlds of Einstein and de Sitter.
- p. 380 (§ 2): R′(x₄)·∂M/∂xᵢ = 0 for i = 1, 2, 3, and with it the division into stationary and non-stationary worlds (the statements fix M = 1).
- p. 380: the three equations for M in the stationary case and their integral (1), M = A(x₃, x₄) sin x₁ sin x₂ + B(x₂, x₄) sin x₁ + C(x₁, x₄).
- p. 380: (2) M = M₀ and (3) M = (A₀x₄ + B₀) cos x₁, the two stationary possibilities.
- p. 380: M̄ = 4π²R/ϰ, the total mass of Einstein's world (λ and ϱ are in `EqFriedmannStaticLimit`).
- p. 381: de Sitter's relations λ = 3c²/R², ϱ = 0, M̄ = 0, the footnote's dx̄₄ = √(A₀x₄ + B₀) dx₄, and «die stationäre Welt ist entweder die Einsteinsche Zylinderwelt oder die de Sittersche Kugelwelt».
- p. 381: M = 1 by the choice of x₄ (the statements take (D₃) as given).
- p. 381: (6), the first integral of (4) with a constant A, and (7), t as an elliptic integral in R, so that R is obtained «durch Umkehrung eines elliptischen Integrals».
- p. 382: the value 3A/ϰ of the constant ρR³ in (8) (that it is constant is `EqFriedmannBianchiMass`), and (9) A = ϰM̄/(6π²); «Ist M̄ positiv, so wird A auch positiv».
- p. 382: the family (10), yx³ − x + A = 0 with y = λ/3c², its maximum at x = 3A/2, y = 4/(27A²), and the figure.
- p. 383: the roots x₀ = Θ(λ, A) and x₀′ = ϑ(λ, A) by the sign of λ, with their intervals and monotonicity, and no positive root for λ > 4c²/(9A²); the sign of the root fixed by t → −t.
- pp. 383–384: (11), the monotone world of the first kind, R increasing for λ > 4c²/(9A²); (12), the time since creation t′, with properties 1–3, finite for A > 2R₀/3 and unbounded as λ → λ₁ = 4c²/(9A²) for A ≤ 2R₀/3.
- p. 384: R₀ between x₀ and x₀′ is impossible; (13), the monotone world of the second kind.
- p. 385: the periodic world for λ < 4c²/(9A²) and R₀ < x₀, with (14) the world period t_π, increasing with λ and unbounded as λ → λ₁, and (15) t_π = πA/c for small λ.
- p. 385: the two interpretations of periodicity.
- p. 386: with λ = 0 and M = 5·10²¹ solar masses, a world period of the order of 10 billion years; λ is left undetermined.

**Printed results of Einstein's remark and note no statement covers:**

- Z. Phys. 11, p. 326: «Die Bedeutung der Arbeit besteht also gerade darin, daß sie diese Konstanz beweist», withdrawn in Z. Phys. 16, p. 228 (see [ERRATA-AND-DEVIATIONS.md](ERRATA-AND-DEVIATIONS.md)).

## Lemaitre1927

Papers compared: Lemaître (1927) and Eddington (1930). Pages without a name are Lemaître's. The print and the statements put c = 1. The statements' R_E is the print's R₀ ((15), p. 54); the print's own R_E, (17), p. 54, is a different radius.

### `EqLemaitreFieldEqs` (`Statements63.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| (⟹) the 16 field equations of the closed perfect-fluid world imply (2): 3(R′² + 1)/R² − λ = κρ | p. 52 | (2) | SAME | «Les équations du champ de gravitation s'écrivent» (2) and (3); c = 1. |
| (⟹) the same imply (3): 2R″/R + (R′² + 1)/R² − λ = −κp | p. 52 | (3) | SAME | (3), p. 52. |
| (⟸) (2) and (3) imply all 16 field equations | p. 52 | (2), (3) | SAME | «Les équations du champ de gravitation s'écrivent» (2) and (3): the print gives the field equations of this world as the system (2), (3). |

### `EqLemaitreEnergyCons` (`Statements63.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| (ρR³)′ + p·(R³)′ = 0 | p. 52 | (5) | SAME | (5), d(Vρ) + p dV = 0: «Introduisant le volume de l'espace V = π²R³, elle peut s'écrire». |
| ρ′ + 3(R′/R)(ρ + p) = 0 | p. 52 | (4) | SAME | (4), dρ/dt + (3R′/R)(ρ + p) = 0. The print adds «Cette équation peut donc remplacer (3)», which the statement does not take up. |

### `EqLemaitreRedshift` (`Statements63.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| if ∫ from s to τ(s) of dt/R = χ near t_e, then τ′(t_e) = R(τ(t_e))/R(t_e) | pp. 54–55; Eddington p. 674 | (20), (21), (22); (9) | SAME | (20), σ₂ − σ₁ = ∫ from t₁ to t₂ of dt/R; (21), for a ray sent a little later, δt₂/δt₁ − 1 = R₂/R₁ − 1; (22) is the same quantity as v/c. Eddington (1930), (9), p. 674, prints the ratio itself, δt₀/δt = a(t₀)/a(t). |

### `EqEinsteinStaticUnstable` (`Statements63.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| for R_E, r > 0: (1/R_E²)r²/3 − 1 + 2R_E/(3r) = (r − R_E)²(r + 2R_E)/(3R_E²r) | pp. 53–54 | (11), (15), (16) | SAME | The radicand of (11), p. 53, at β = 0, α = 2R₀, λ = 1/R₀², factored as in the integrand of (16), p. 54. The statement's R_E is the print's R₀; the print's own R_E, (17), is a different radius. |
| the potential vanishes at r = R_E | p. 58; Eddington p. 672 | § 5; unnumbered | WEAKER | p. 58: (14) is «la condition pour que l'expression sous le radical … admette une racine double R₀»; Eddington (1930), p. 672: at the critical mass the two roots «coalesce to the value a_e». The clause states the zero, not its multiplicity. |
| the potential is positive for r > R_E | Eddington p. 672; pp. 54, 58 | (6); (16); conclusion 2 | NOT IN PRINT | nearest: Eddington (1930), p. 672, on the same radicand: for M < M_e it «is imaginary for values of a, intermediate between R₁ and R₂», and for M = M_e the two roots coalesce; Lemaître, p. 54, (16), and p. 58, conclusion 2, R grows from R₀ at t = −∞. The sign of the radicand at the critical mass is not stated. |
| for dust with λ = 1/R_E² and κρR³ = 2R_E: R″ = (R − R_E)(R² + RR_E + R_E²)/(3R_E²R²) | Eddington p. 670 | unnumbered | SPECIAL CASE | Eddington (1930), p. 670: 3 d²a/dt² = a(λ − 4πρ) for p = 0, with 4πρ the statement's κρ/2, here at the λ and the ρ that the clause assumes, and factored. Lemaître's paper has R″ only in general, in (3), p. 52. |
| R″ > 0 for R > R_E | Eddington p. 670 | unnumbered | SPECIAL CASE | Eddington (1930), p. 670: for ρ < λ/4π «d²a/dt² is positive and the universe accordingly expands»; with the clause's λ and ρ this is R > R_E. Lemaître's conclusion 2, p. 58, concerns R′, not R″. |
| R″ < 0 for 0 < R < R_E | Eddington p. 670 | unnumbered | SPECIAL CASE | Eddington (1930), p. 670: 3 d²a/dt² = a(λ − 4πρ), and «if there is a slight excess of mass a contraction occurs which continually increases»; with the clause's λ and ρ this is R < R_E. Lemaître's paper has nothing for R < R₀ in this case. |
| δ = A·exp(t/R_E) + B·exp(−t/R_E) solves δ″ = δ/R_E² | Eddington pp. 670, 672; pp. 54, 57 | unnumbered; (16); (30) | NOT IN PRINT | nearest: Eddington (1930), p. 670, the «slight disturbance», and p. 672, «da/dt → 0 like (a − a_e)»; Lemaître, p. 54, (16), and p. 57, (30), the closed form of (16). The exponentials are not printed. |

### `EqHubbleLemaitreLaw` (`Statements63.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| (R(t₀)/R(t_e) − 1)/(R(t₀)·∫ from t_e to t₀ of dt/R) → R′(t₀)/R(t₀) as t_e → t₀⁻ | pp. 55–56 | (23), (24) | SAME | «Lorsque la source est suffisamment proche» the print writes the first-order law (23), p. 55, with (24), p. 56; the statement makes the law an exact limit. |

**Printed results of Lemaître's paper no statement covers:**

- p. 49: elliptic space, in which a line returns after πR and the volume is π²R³ (the statements use the hyperspherical chart only).
- p. 50: a static field of spherical symmetry with uniform matter and no internal pressure or tension has only two solutions, Einstein's and de Sitter's.
- p. 52: δ = ρ − 3p and its identification with T; κ = 1,87·10⁻²⁷ in CGS units; «Cette équation peut donc remplacer (3)», the converse of `EqLemaitreEnergyCons`.
- p. 53: (6) (by number); ρ = δ + 3p; (7) 3d(pR³) + 3pR²dR = 0; (8) κp = β/R⁴; (9) κρ = α/R³ + 3β/R⁴.
- p. 53: (10) R′²/R² = λ/3 − 1/R² + α/(3R³) + β/R⁴, and (11), the general quadrature.
- p. 53: (14) α = κδR³ = 2/√λ (it enters `EqEinsteinStaticUnstable` only as a hypothesis). De Sitter's solution (12) is covered by `EqFriedmannDeSitter` and Einstein's, (13), by `EqFriedmannStaticLimit`.
- p. 54: Einstein's solution does not follow from (14) alone, «il faut en outre que la valeur initiale de R′ soit nulle».
- p. 54: (16) as a law t(R) (only its integrand is in `EqEinsteinStaticUnstable`); (17) κδ = 2/R_E²; (18) R³ = R_E²R₀; (19) R_E = 8,5·10²⁸ cm = 2,7·10¹⁰ parsecs.
- pp. 55–56: the distances, log r = 0,2m + 4,04, with weights 1/√(1 + r²); 42 nebulae at 0,95·10⁶ parsecs with 600 km/s, that is 625 km/s at 10⁶ parsecs.
- p. 56: the value R′/R = 0,68·10⁻²⁷ cm⁻¹ in (24).
- p. 56: (25) R′/R = (1/(R₀√3))·√(1 − 3y² + 2y³), (26) y = R₀/R, (27) R₀² = R_E²y³, (28); y = 0,0465, R = R_E√y = 0,215 R_E = 1,83·10²⁸ cm = 6·10⁹ parsecs, R₀ = R_E·y^(3/2) = 8,5·10²⁶ cm = 2,7·10⁸ parsecs = 9·10⁸ light years.
- p. 57: (29) x² = R/(R + 2R₀), (30) t in closed form, (31) σ = log((√3x − 1)/(√3x + 1)) + C′; the table of t/R₀, σ and v/c against R/R₀; the error of (23), «cinq millièmes pour v/c = 1».
- p. 58 (§ 5): the meaning of (14): a double root gives a logarithmic term, simple roots would give a minimum as in de Sitter's solution (12), at an epoch of the order of R₀.
- p. 58: conclusions 1–4: the mass of the universe is constant (covered by `EqFriedmannBianchiMass`) and √λ = 2π²/(κM) = 1/R₀; R grows from the asymptotic value R₀ at t = −∞; R₀ ≈ rc/(v√3); R = R_E·∛(R₀/R_E) = R_E/5.
- p. 58: the reach of the Mount Wilson telescope, 5·10⁷ parsecs or R/120, and, on the Doppler effect v/c, «Pour une distance de 0,087 R, il est égal à un»; footnote 1, the case of imaginary roots, in which the radius grows from zero.
- p. 59: radiation pressure as a possible cause of the expansion (prose).

**Printed results of Eddington's paper (1930) no statement covers:**

- p. 669: (2), (3) with pressure and (4), 6a″/a = 2λ − 8π(ρ + 3p) (the statements use it for p = 0); a galaxy at rest in the angular coordinates follows a geodesic.
- pp. 670–671: the causes that might start the expansion; equilibrium with radiation only, a² = (3/2)/λ, and the two total masses.
- p. 671, (5): (2/π)M_e = a_e = 1/√λ for Einstein's universe.
- p. 672, (6): da/dt for given M, and the three cases M > M_e, M < M_e, M = M_e.
- p. 673, (7), (8): how much of the world can be seen; the last circuit of light at a = 1·003a_e.
- p. 674, (9): δt₀/δt = a(t₀)/a(t) (the ratio of periods of `EqLemaitreRedshift`), and the rate of expansion from the nebulæ, A = 2·10⁹ light-years.
- p. 675, (10)–(13): the estimate a_e = 1200 million light-years; p. 678: the total mass, 1·1·10²² Suns.

## FLRW1935

Papers compared: Etherington (1933), Robertson (1933, 1935, 1936a, 1936b) and Walker (1937). The statements put c = 1. Their scale factor a is Robertson's ξ(τ) (ξ(τ) = R(τ)/c, Robertson 1935, p. 294) and Walker's R(t); their k is Robertson's k and Walker's K; their comoving radius χ is Robertson's η of (0.3), (0.4), p. 286 of Robertson 1935; their λ is Robertson's (Robertson 1936a, footnote 8, λ = −3K). `gRW k a` is Walker's (90), p. 121, with R = a and K = k, the radial coordinate r of the statements being Walker's r. `RWEq1` and `RWEq2` are Robertson 1933's (3.2), p. 66, at c = 1, with his R(t) for a: κρc² = −λ + 3(k + R′²/c²)/R², κp = λ − 2R″/Rc² − (k + R′²/c²)/R². Robertson 1933 states them for the line element (2.2), ds² = c²dt² − R²(t)du², with du² of (2.3) any space of constant curvature k in which du² > 0 (p. 65); the statements write it in Walker's chart (90). Robertson 1936a, p. 195, and 1936b, p. 267, refer to the field equations without displaying them. Robertson 1935, 1936a and 1936b are the three parts of *Kinematics and World-Structure*; page numbers are those of each journal.

### `EqRWEinsteinEquations` (`Statements74.lean`)

The first four clauses hold on `rwChart k x` for a that is C² at t with a(t) ≠ 0.

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| the inverse of gRW k a is gRWInv k a | Walker p. 121; Robertson 1933 p. 83 | (90); Note A | NOT IN PRINT | nearest: Walker (90), ds² = dt² − R²(dr²/(1 − Kr²) + r²dθ² + r² sin²θ dφ²), the metric itself; Robertson 1933, Note A, p. 83, defines g^μν through the cofactors of g_μν. No inverse is printed. |
| the Ricci scalar of gRW k a is 6(a″/a + (a′² + k)/a²) | Robertson 1933 p. 83; Walker p. 121 | (A.9); (90) | GENERALIZATION | Robertson 1933, Note A, p. 83, «For the line element defined by (2.2), (2.3)»: (A.9), R = 6(RR″ + R′² + kc²)/R²c², the clause at c = 1 (the print's curvature conventions, (A.2)–(A.5), are those of the statements). The statement has it in Walker's chart (90) at every point of rwChart, also where 1 − kr² < 0, outside the print's du² > 0 (p. 65). |
| all 16 components of G + λg = −κT for the perfect fluid ⟹ RWEq1 ∧ RWEq2 | Robertson 1933 pp. 63, 65–66; Walker p. 121 | (1.2), (2.2), (2.3), (3.1), (3.2); (90) | GENERALIZATION | Robertson 1933, p. 66: substituting (2.2) into the field equations (1.2), p. 63, R_μν − g_μν(R/2 − λ) = −κT_μν, «we find that the resulting stress-energy tensor may be written in the form» (3.1), T^μν = (ρ + p/c²)δ₀^μδ₀^ν − pg^μν, «where» (3.2); at c = 1 these are RWEq1 and RWEq2. The statement has them in Walker's chart (90) at every point of rwChart, also where 1 − kr² < 0, outside the print's du² > 0 (p. 65); its real k is the print's k before the scaling of R that p. 65 makes «without loss of generality». Robertson 1936a, p. 195, and 1936b, p. 267, refer to the field equations without displaying them; 1936a's (6.4), p. 197, is their empty case with λ = −3K (footnote 8), obtained by its footnote 7 from (A.7) and (B.3) of Robertson 1933 (pp. 83, 84). |
| RWEq1 ∧ RWEq2 ⟹ all 16 components | Robertson 1933 pp. 66–67; Walker p. 121 | (3.1), (3.2); (90) | GENERALIZATION | Robertson 1933, p. 66: «The general line element (2.2) is thus found to satisfy the field equations» for matter and radiation at rest with ρ, p of (3.2), «without restriction on the three arbitrary elements k, R(t) and λ». Chart and domain as the row above. |
| for a(t) ≠ 0, RWEq1 and RWEq2 ⟹ a″/a = −(κ/6)(ρ + 3p) + λ/3 | Robertson 1933 p. 66; Robertson 1936a p. 197 | (3.2); (6.4) | NOT IN PRINT | nearest: Robertson 1933 (3.2), p. 66, from which the clause follows by eliminating R′²; Robertson 1936a, the second equation of (6.4), which is the clause for ρ = p = 0 and λ = −3K, with footnote 7: «the second of our equations (6.4) is in general a consequence of the first». |
| for κ ≠ 0, a(t) ≠ 0, a C³ at t, ρ differentiable at t, RWEq1 near t and RWEq2 at t: d(ρa³)/dt + p·d(a³)/dt = 0 | Robertson 1933 p. 66; Robertson 1936b pp. 266–267 | (3.3), (3.5), (3.6); (8.7) | SAME | Robertson 1933, p. 66: «The conservation equations (1.3), which are of course automatically satisfied by (3.1), reduce to the single relation» (3.3), Rρ′ + 3R′(ρ + p/c²) = 0, which with (3.5), V = R³, E = ρc²V, «now assumes the significant form» (3.6), dE + pdV = 0: the clause at c = 1. The print does not state the regularity hypotheses; its κ = 8πG/c⁴ (p. 63) is not 0. Robertson 1936b (8.7), p. 266, is the same law, there «merely a consequence of the condition of permanence» (p. 267). |

### `EqRWCurvaturePullbacks` (`Statements74.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| for cos χ ≠ 0: Jᵀ (gRW 1 a) J = gFLRW a, with r = sin χ and J = diag(cos χ, 1, 1, 1) | Robertson 1935 pp. 286, 295; Walker pp. 121, 123; Robertson 1933 p. 84 | (0.3), (0.4), (2.1); (90), (96); (B.8) | NOT IN PRINT | nearest: Robertson 1935 (0.3), du² = dη² + σ²(η)[dθ² + sin²θ dφ²], with (0.4), σ(η) = sin η (0 ≤ η ≤ π/2) for k = +1, in (2.1): together they are gFLRW with ξ = a and η = χ; likewise Robertson 1933 (B.8), p. 84, du² = ρ²(dχ² + sin²χ dθ² + sin²χ sin²θ dφ²). Walker (90) and his radial integral (96), σ(r) = ∫₀^r dr/(1 − Kr²)^½. The clause allows every χ with cos χ ≠ 0. |
| gRW 0 a = gRWFlat a | Walker p. 121; Robertson 1935 p. 286; Robertson 1933 p. 84 | (90); (0.3), (0.4); (B.4) | SPECIAL CASE | Walker (90) at K = 0. Robertson 1935, p. 286, prints the flat form: (0.3) with (0.4), σ(η) = η for k = 0. Robertson 1933 (B.4), p. 84, has it at k = 0 in Cartesian coordinates. |
| for a₀, t₀, t > 0 and κ ≠ 0: a = a₀(t/t₀)^(2/3) and κρ = 4/(3t²) satisfy RWEq1 with k = λ = 0 | Robertson 1933 pp. 66, 78; Robertson 1935 pp. 297, 300 | (3.5), (8.8), (8.9); footnote 13 | NOT IN PRINT | nearest: Robertson 1933, p. 78, «Einstein's and de Sitter's case k = 0, λ = 0»: (8.8), R = (0.75κE)^(1/3)(ct)^(2/3), «where t is measured from the time at which R = 0», the statement's a with a₀t₀^(−2/3) = (0.75κE)^(1/3) at c = 1, and (8.9), R′/R = c(κc²ρ/3)^½, which is RWEq1 for k = λ = 0. The density κρ = 4/(3t²) follows from (8.8) and (3.5), E = ρc²V with V = R³ (p. 66), and is not printed. Robertson 1935, p. 300, names «the so-called Einstein–De Sitter universe»; its footnote 13, p. 297, has ξ(τ) ~ τ^(2/3) for all Friedmann universes. |
| the same a with p = 0 satisfies RWEq2 | Robertson 1933 pp. 76–78 | Table II; (8.8) | SAME | Robertson 1933 prints (8.8) among the «Universes in which energy is conserved» (§ 8; Table II, p. 77, row k = 0, E > 0, λ = 0: «Einstein's and de Sitter's case (8.8)»), those in which the pressure vanishes (p. 76, with (3.6)). RWEq2 with k = 0 is homogeneous in a, so the coefficient of (8.8) does not enter; c = 1. |
| Jᵀ (gRW (−1) a) J = gRWOpen a, with r = sinh χ and J = diag(cosh χ, 1, 1, 1) | Robertson 1935 p. 286; Walker pp. 121, 123–124; Robertson 1933 p. 87 | (0.4); (90), (96), (98), (101); (E.7) | NOT IN PRINT | nearest: Robertson 1935 (0.4), σ(η) = sinh η (0 ≤ η) for k = −1; Walker (90) at K = −1, and (98), p. 123, with (101), p. 124, which give sinh σ(r) = r for K = −1, the substitution of the clause; Robertson 1933 (E.7), p. 87, d = R(t) sinh u for k = −1. |
| for every κ and t ≠ 0: a = t, k = −1, ρ = 0, λ = 0 satisfy RWEq1 | Robertson 1933 pp. 66, 77; Robertson 1935 pp. 287, 298; Robertson 1936a p. 197; Robertson 1936b p. 268; Walker p. 121 | Table II, (3.5); (0.7), (2.1); (6.4); unnumbered; (92) | SAME | Robertson 1933, Table II, p. 77, «Universes in which energy is conserved», row k = −1, E = 0, λ = 0: «Minkowski space R = ct.» With E = 0, ρ = 0 by (3.5), p. 66; at c = 1 this is the clause. Its t < 0 (a < 0) is rated as in Friedmann1922's field-equation rows, whose scale factor is only nonzero: for ρ = p = 0, RWEq1 and RWEq2 are unchanged under a(t) ↦ −a(−t), which takes a = t at t < 0 to a = t at t > 0. Robertson 1933 does not call this case Milne's. Robertson 1936a, p. 197, calls the case k = −1, K = 0 of (6.4) «the form of the Minkowski world implied by Milne's kinematical theory», and its footnote 8 places the empty space-times of (6.4) under E = 0 in Table II of Robertson 1933; Robertson 1936b, p. 268, has «the unique solution k = −1, ξ(τ) = τ». The model is Milne's in Robertson 1935, p. 287, after (0.7), «contained in (0.1) as the special case R(T) = cT, k = −1», and p. 298, «the special case ξ(τ) = τ, k = −1 of (2.1)»; Walker (92), p. 121, has R(t) ≡ t under Milne's hypothesis. |
| the same with p = 0 satisfies RWEq2 | Robertson 1933 pp. 76–77 | Table II | SAME | as the row above; the universes of Table II are those of vanishing pressure (p. 76, with (3.6)). |

### `EqRWRedshiftAndEtherington` (`Statements74.lean`)

In the last six clauses a is C² and positive with a′(t₀) > 0, H₀ = a′(t₀)/a(t₀) and q₀ = −a″(t₀)a(t₀)/a′(t₀)²; z and d_L are functions of the time of emission at fixed t₀, differentiated at t₀.

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| for a(tₑ), a(t₀) ≠ 0: luminosityDist = (1 + z)² angularDiamDist | Etherington pp. 763, 764, 770–771; Robertson 1936a p. 199 | (1), (23); (6.8) | DIFFERS | (23), p. 770, Δ = (1 + δλ/λ)Δ′, between Etherington's distance from apparent brightness Δ ((1), p. 763) and his distance from estimates of size Δ′, has the first power. P. 771, (a), on Tolman: «He found the ratio proportional to (1+δλ/λ)², the discrepancy being due to his different interpretation of "absolute brightness"»; the ratio is that of (ii), p. 770, of the apparent diameter to the square root of the apparent brightness, which is proportional to d_L/d_A. The statement's luminosityDist is (1 + z)·a(t₀)S_k(χ). Read as Etherington's Δ, its relation has the square where (23) has the first power; the square follows from (23) only with d_L = (1 + z)Δ and d_A = Δ′, which the paper does not state (its § 2, p. 764, describes Tolman's procedure in words). Etherington gives no FLRW form of Δ or Δ′. The nearest in the other papers: Robertson 1936a, p. 199, where the denominator of (6.8) is «precisely that distance function of the two events defined by Tolman and by Whittaker»; Robertson 1933's distance d, (4.12), p. 69, d = R(t) sin u for k = +1, and (E.6), (E.7), p. 87, d = R(t)u, d = R(t) sinh u, with R(t) «computed at the time t of reception» (p. 87): a(t₀)S_k(χ), with no factor 1 + z. |
| for a continuous and nowhere 0, t₀ differentiable at tₑ, and ∫ from s to t₀(s) of dt/a equal to χ₀ for s near tₑ: dt₀/dtₑ = a(t₀(tₑ))/a(tₑ) | Robertson 1935 pp. 291–292, 297; Robertson 1933 p. 68 | (1.5), (1.8); footnote 13; (4.7) | SAME | (1.8), p. 292, s(t₂) = dt₂/dt′₂ = ξ(t₂)/ξ(t′₂), «where F(t₂) = F(t′₂) + u», with F(z) = ∫ dz/ξ(z) of (1.5), p. 291: a = ξ, tₑ = t′₂, t₀ = t₂, χ₀ = u. (1.8) is stated in § 1, the kinematics of collinear observers; footnote 13, p. 297, carries the u-interval F(τ) − F(τ₀) to light in the space-time (2.1). The print takes ξ positive for t > 0 (p. 291); the clause asks a continuous and nowhere 0, and the print does not state its other regularity hypotheses. A nowhere-zero a is rated as in Friedmann1922's field-equation rows: a ↦ −a, with χ₀ ↦ −χ₀, leaves the clause unchanged. Earlier, Robertson 1933, p. 68: with (4.7), ∫ from t₁ to t₀ of dt/R(t) = u/c, light emitted «in the time interval Δt₁ is received at P₀ in the interval Δt₀ = Δt₁·R₀/R₁». |
| the same derivative equals 1 + z | Robertson 1935 p. 292; Robertson 1933 p. 68; Etherington p. 769 | (1.8); (4.7); unnumbered, above (21) | SAME | (1.8), with 1 + z for s(t₂), «the "Doppler shift-ratio"»; the statement defines 1 + z as a(t₀)/a(tₑ), so that the clause is the row above (Robertson 1933, p. 68, likewise). Etherington, p. 769, has 1 + δλ/λ as the ratio of the two time intervals in a general space-time. |
| z′(t₀) = −H₀ | Robertson 1935 p. 292; Robertson 1933 p. 68 | unnumbered, (1.9); (4.8)–(4.10) | NOT IN PRINT | nearest: Robertson 1935, p. 292, for the infinitesimal transformation, s = 1 + ξ′(t₂)δu, and (1.9), v = cξ′(t₂)δu, first order in the u-interval δu; Robertson 1933, p. 68, (4.8), (4.9) and (4.10), h = (R′/R)₀, in the distance l of (4.5). Neither prints an expansion in the time of emission: Robertson 1933 expands R₁ about t₀ (p. 68) but displays only (4.9), in l. |
| z″(t₀) = (2 + q₀)H₀² | Robertson 1933 p. 68; Robertson 1935 p. 292 | (4.8), (4.9); (1.8) | NOT IN PRINT | nearest: Robertson 1933 (4.9), p. 68, c(Δλ/λ) = v₀ − (1/2c)(v₀² + v₀′l) + ⋯, «correct to terms of order higher than the second», in the distance l of (4.5) and the velocity v of (4.6); it expands (4.8), 1 − R₁/R₀, not z = R₀/R₁ − 1, and the two agree to first order only. Robertson 1935 (1.8). No deceleration parameter appears in the six papers. |
| d_L′(t₀) = −1 | Etherington pp. 770–773; Robertson 1936a p. 199; Robertson 1933 pp. 68–69 | (23); § 6; (6.8); (4.9), (4.12) | NOT IN PRINT | nearest: (23), p. 770, and § 6, pp. 771–773, Δ and Δ′ in de Sitter's world (pp. 772–773); Robertson 1936a, p. 199, the Tolman–Whittaker distance R(τ)σ(u) in the denominator of (6.8); Robertson 1933 (4.9), p. 68, and (4.12), p. 69. |
| d_L″(t₀) = 3H₀ | Etherington pp. 770–773; Robertson 1936a p. 199; Robertson 1933 pp. 68–69 | (23); § 6; (6.8); (4.9), (4.12) | NOT IN PRINT | nearest: as the row above. |
| d_L′/z′ = 1/H₀ | Robertson 1935 p. 292; Robertson 1933 pp. 68–69 | (1.9); (4.9), (4.10), (4.12) | NOT IN PRINT | nearest: Robertson 1935 (1.9), v = cξ′(t₂)δu, a velocity linear in δu; Robertson 1933 (4.9) to first order, c(Δλ/λ) = v₀, with v₀ = hl by (4.6), (4.10), and p. 69, (4.12) with the sentence after it (next row). |
| (d_L″z′ − d_L′z″)/z′³ = (1 − q₀)/H₀ | Robertson 1933 pp. 68–69; Robertson 1935 p. 292 | (4.9), (4.12); (1.8), (1.9) | NOT IN PRINT | nearest: Robertson 1933 (4.9), p. 68, to second order in l, for 1 − R₁/R₀ and not for z (see z″(t₀)), and p. 69, where for k = +1 the distance (4.12), defined by intensity, «differs from (4.5) only in terms of third and higher orders in u and will therefore lead to an expression for Δλ/λ which differs from (4.9) only in terms of order higher than the second»; (4.12) is R(t) sin u, without the factor 1 + z of d_L. Robertson 1935 (1.8), (1.9). The clause holds for every k. |

### `EqFLRWLorentzianDomain` (`Statements74b.lean`)

The nearest printed material for every clause: Walker (90), p. 121, with its factor 1/(1 − Kr²), and (91), p. 121, with (1 − Kr²)^(−½); Walker (96), p. 123, whose integrand (1 − Kr²)^(−½) is real only for 1 − Kr² > 0 on [0, r]; Robertson 1935 (0.4), p. 286, 0 ≤ η ≤ π/2 for k = +1. On the signature: Robertson 1933, p. 65, takes the g_αβ of (2.1) «such that ds² < 0 for any two neighboring points in the same space t = const.», and (2.3) a space of constant curvature k «in which du² > 0 for any two distinct neighboring points»; Note A, p. 83, has «g = |g_μν| < 0» for its metrics; Robertson 1936a, p. 196, applies the Helmholtz–Lie problem «to a four-space of signature −2»; Walker, p. 110, shows that «the metric of V₃ is positive definite», before (65). None of the six papers considers 1 − Kr² < 0.

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| rwLorentzianChart k a x ⟹ rwChart k x | Walker pp. 121, 123 | (90), (96) | NOT IN PRINT | nearest: as above. |
| for a(t), r, sin θ ≠ 0: gRW k a x Lorentzian ⟹ 0 < 1 − kr² | Walker pp. 121, 123 | (90), (96) | NOT IN PRINT | nearest: as above. |
| for a(t), r, sin θ ≠ 0: 0 < 1 − kr² ⟹ gRW k a x Lorentzian | Walker pp. 121, 123 | (90), (96) | NOT IN PRINT | nearest: as above; the general conventions quoted there do not mention 1 − Kr². |
| for a(t), r, sin θ ≠ 0: 0 < 1 − kr² ⟹ det gRW k a x < 0 | Walker p. 121 | (90) | NOT IN PRINT | nearest: as above; Robertson's «g = \|g_μν\| < 0» is a convention for all his metrics. |
| at x₀ = (2, π/2, 0, 0): rwChart 1 x₀ | Walker p. 121; Robertson 1935 p. 286 | (90); (0.4) | NOT IN PRINT | nearest: as above. |
| gRW 1 1 x₀ = diag(1/3, −4, −4, 1) | Walker p. 121 | (90) | NOT IN PRINT | nearest: as above. |
| 0 < (gRW 1 1 x₀)₀₀ | Walker p. 121 | (90) | NOT IN PRINT | nearest: as above. |
| 0 < det gRW 1 1 x₀ | Walker p. 121 | (90) | NOT IN PRINT | nearest: as above. |
| gRW 1 1 x₀ is not Lorentzian | Walker p. 121 | (90) | NOT IN PRINT | nearest: as above. |

**Printed results of Robertson 1933 (pp. 62–90) no statement covers:**

- pp. 63–64: the field equations (1.2) as such, the conservation laws (1.3), the geodesics and light rays (1.4)–(1.6), the tensors of a fluid (1.7) and of radiation (1.8), Hubble's density (1.9).
- §§ 2–3, pp. 64–67, and Note C, pp. 84–86: the line element (2.2), (2.3) from the uniformity assumptions, the stationary cases (2.4), (2.5), and the periodic universes (C.8)–(C.13), pp. 85–86; matter and radiation (3.4); the quadrature (3.7), (3.8).
- § 4, pp. 67–69: the projected geodesics (4.1)–(4.4); the distance l (4.5) and the apparent velocity (4.6); the frequency shift (4.8), the red-shift law (4.9) and h (4.10); the radius of the observable universe (4.11); the distance (4.12), with (E.1)–(E.7), p. 87.
- §§ 5–6, pp. 69–72: the Einstein universe (5.2)–(5.5) ((5.1) is (3.2) for constant R); the de Sitter universe (6.1)–(6.4); the empty universes (6.5)–(6.8).
- §§ 7–9, pp. 72–80: the classification by the critical curve D(R, λ) = 0, (7.1)–(7.7), Table I; the universes of conserved energy, (8.1)–(8.7), Tables II and III (Table II's rows for k = 0, E > 0, λ = 0, with (8.8) and (8.9), and for k = −1, E = 0, λ = 0 are in rows above); the universes of conserved matter and of annihilation, (9.1)–(9.9).
- § 10, pp. 80–82: the perturbed Einstein universe, (10.1), (10.2); § 11, the summary.
- Notes A, B, D, F, pp. 83–88: the Christoffel symbols (A.6) and the curvature components (A.7), (A.8) of (2.2); Riemannian curvature and Schur's theorem, (B.1)–(B.8); the five-dimensional representations (D.1)–(D.11); Tolman's thermodynamics (F.1)–(F.3).

**Printed results of Robertson 1935 (pp. 284–301) no statement covers:**

- pp. 284–287: the line element (0.1) and (0.2); (0.3), (0.4), the auxiliary metric du² for k = −1, 0, +1 (the statements use it only through definitions); Milne's map (0.5)–(0.7), with (0.7), p. 287, giving it as the case R(T) = cT, k = −1 of (0.1); (0.8), Milne's transformation between collinear observers.
- pp. 288–294, § 1: the transformation (1.1) and the group (1.2)–(1.3) of collinear observers, fixed by one function ξ; (1.6), (1.7); the radial velocity (1.9); the one-dimensional metric (1.10); the forms (1.11), (1.12) in the epoch τ and the u-interval η, proposed in place of Milne's epoch T and distance X (footnote 10).
- pp. 294–298, § 2: (2.1) from the cosmological principle; light paths as null geodesics; the theorem of p. 297 that every space-time satisfying the cosmological principle admits a metric of the form (2.1); footnote 13, the u-intervals beyond which an observer cannot see particles or can never be aware of events.
- pp. 298–301, § 3: Milne's solution, the conformally flat forms (3.1)–(3.3); the conclusion.

**Printed results of Robertson 1936a (pp. 187–201) no statement covers:**

- §§ 4–5: the equations of motion of a test particle, (4.1)–(5.6).
- p. 195: (6.1), n = d/R³; the dust tensor (6.2). P. 196: (6.3), Γ(τ, ω) = 0, ω = const.
- § 6 b), pp. 196–201, (6.4)–(6.12): the relativistic extension of the Newtonian theory, with (6.4), footnotes 7 and 8, the six types of motion and the six empty space-times (one of them, k = −1, K = 0, is the case of the Milne rows above); (6.5), Lanczos's form; the field equation (6.7) of the potential.

**Printed results of Robertson 1936b (pp. 257–271) no statement covers:**

- § 7, (7.1)–(7.18): the statistical system that satisfies the cosmological postulate.
- (8.1)–(8.6): the matter-energy tensor, and ρ and p from the distribution; the derivation of (8.7) from the permanence of the particles, p. 267; radiation, (8.8), (8.9).
- (8.10)–(8.15): the Newtonian extension; Milne's kinematical-statistical theory (its k = −1, ξ(τ) = τ, p. 268, is the case of the Milne rows above).

**Printed results of Walker's paper (pp. 90–127) no statement covers:**

- (1)–(50): the derivation of the models from Milne's principles by groups of transformations.
- (51)–(65), § 10: the invariant quadratic form; the space V₃ of constant curvature, positive definite, (64), p. 110; ds² = L(τ)dτ² − M(τ)dσ², (65).
- (66)–(85): the distribution of particles, the free paths, light paths and the conditions (83)–(85); p. 115, the cosmological principle and the principle of symmetry together imply the principle of least action.
- (86)–(89): the Riemannian map ds² = dt² − R²(t)dσ² and the free paths.
- (90) as a result (`gRW` is a definition), (91), (92).
- (93)–(100): the light-path and finite-time conditions; the transformation (96)–(100) to Milne's coordinates.
- § 19, (101)–(104): K = −1 gives Milne's system; (105)–(109), the statistical systems, and γ = (2 + G(1))/((4/3)πρt²), p. 126.

**Printed results of Etherington's paper (pp. 761–773) no statement covers:**

- p. 763: (1), the distance from apparent brightness.
- (2)–(21): the pencil of rays and its area element; Δ in invariant form; the Doppler ratio 1 + δλ/λ = dτ/dτ̄.
- (22), (23): the distance from estimates of size, and (23) with its conclusions (i), (ii), pp. 770–771 (the first clause of `EqRWRedshiftAndEtherington` differs from it).
- § 6, pp. 771–773, (24)–(27): de Sitter's world.

## OppenheimerSnyder1939

Paper compared: Oppenheimer and Snyder (1939). The print's gravitational radius r₀ is the statements' 2M (κ = 8π). The statements use a closed (k = +1) dust interior; the print chooses f² = 1 (p. 457), so its interior is a different solution, and it matches interior and exterior by continuity (p. 458). The print's L and M of (32) and (36) are functions, not the statements' mass M.

### `EqOSCycloidInterior` (`Statements68.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| a(0) = a₀ | p. 458 | (27), (23) | NOT IN PRINT | nearest: p. 458, (27) with (23), for the print's interior with f² = 1; the closed interior a(η) = (a₀/2)(1 + cos η) is not printed. |
| τ(0) = 0 | p. 458 | unnumbered | NOT IN PRINT | nearest: p. 458, “At a particular time, say τ equal zero”. |
| a(π) = 0 | p. 458; p. 456 | (27); unnumbered | NOT IN PRINT | nearest: p. 458, (27), e^(ω/2) = (Fτ + G)^(2/3) = r; p. 456, of the time t: “it is impossible for a singularity to develop in a finite time”. |
| τ(π) = πa₀/2 | p. 455; p. 459 | abstract; unnumbered | NOT IN PRINT | nearest: the abstract, p. 455, and the finite time τ₀ of p. 459; the value πa₀/2 belongs to the closed interior. |
| τ is strictly increasing on [0, π] | p. 457 | (19) | NOT IN PRINT | nearest: p. 457, (19) and the choice f² = 1. |
| a is strictly decreasing on [0, π] | p. 456; p. 458; p. 455 | unnumbered; (27); abstract | NOT IN PRINT | nearest: p. 456, of a star whose pressure cannot support it: “the star will contract, and its boundary r_b will necessarily approach the gravitational radius r₀”; abstract: “this contraction will continue indefinitely”; and (27), p. 458, for f² = 1. The print has the star approach r₀; the clause follows the closed dust ball, which is not the print's solution, down to a = 0. |
| a > 0 on (0, π) | p. 457 | (19) | NOT IN PRINT | nearest: p. 457, (19) and the choice f² = 1. |
| dτ/dη = a | p. 457 | (19) | NOT IN PRINT | nearest: p. 457, (19) and the choice f² = 1. |
| da/dη = a·ȧ | p. 457 | (19) | NOT IN PRINT | nearest: p. 457, (19) and the choice f² = 1. |
| dȧ/dη = a·ä | p. 457 | (19) | NOT IN PRINT | nearest: p. 457, (19) and the choice f² = 1. |
| ȧ² + 1 = a₀/a | p. 457 | (19) | NOT IN PRINT | nearest: p. 457, (19), Tolman's integral, and the choice f² = 1. |
| 3(ȧ² + 1)/a² = κρ | pp. 457–458 | (17); (22) | NOT IN PRINT | nearest: p. 457, (17), and p. 458, (22), the density for f² = 1. (17) is printed for general ω and ω̄; with e^ω = a² sin²χ and e^ω̄ = a² it becomes the clause, a substitution the print does not make. |
| 2aä + ȧ² + 1 = 0 | p. 457 | (15), (20) | NOT IN PRINT | nearest: p. 457, (15) and (20). (15) is printed for general ω and ω̄; the substitution is that of the row above. |
| ρa³ = 3a₀/κ | pp. 457–458 | (22), (24) | NOT IN PRINT | nearest: p. 458, (22), the density as a function of τ, and (24), its initial value; p. 457, “since the mass is constant”. |

### `EqOSJunctionMatching` (`Statements68.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| 0 < M | p. 456; p. 458 | unnumbered; (25), (26) | NOT IN PRINT | nearest: p. 456, r₀ = 2mg/c², and p. 458, r₀ in (26), with the constant of (25) marked “const. > 0”. |
| 2M < R₀ | p. 455; p. 456 | abstract; unnumbered | NOT IN PRINT | nearest: p. 455, the star “asymptotically shrinking to its gravitational radius”; p. 456, the boundary “will necessarily approach the gravitational radius r₀”. |
| √(1 − 2M/R₀) = cos χ₀ | p. 457 | (19) | NOT IN PRINT | nearest: p. 457, (19) and “we put f²(R) = 1”; the statement's surface has the energy cos χ₀ of a closed interior. |
| R_s > 0 on (0, π) | p. 458 | (27) | NOT IN PRINT | nearest: p. 458, (27) at R = R_b. |
| Ṙ² = 2M/R − 2M/R₀ | p. 458 | (29), (33) | NOT IN PRINT | nearest: p. 458, (29) and (33), which together give Ṙ² = r₀/R, the case f² = 1, without the term −2M/R₀. |
| R·√(1 − 2M/R + Ṙ²) = a·sin χ₀·cos χ₀ | p. 458 | unnumbered | NOT IN PRINT | nearest: p. 458, “At the surface of the star, R equal R_b, we must have L equal to M for all τ”; the print matches by continuity and computes no extrinsic curvature. |
| (1 − 2M/R)·ṫ² − (1 − 2M/R)⁻¹·Ṙ² = 1 for R > 2M | p. 458 | (28)–(30), (33), (34) | NOT IN PRINT | nearest: p. 458, (28), (29), (30), (33) and (34). |

### `EqOSHorizonFormation` (`Statements68.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| η_h = π − 2χ₀ ∈ (0, π) | p. 455; p. 456 | abstract; unnumbered | NOT IN PRINT | nearest: p. 455, “the radius of the star approaches asymptotically its gravitational radius”; p. 456, for a distant observer an infinite time; no crossing angle is printed. |
| R_s(η_h) = 2M (r = 2M reached at a finite η) | p. 455; p. 456; p. 459 | abstract; unnumbered | DIFFERS | The print states an approach, not a crossing: “the radius of the star approaches asymptotically its gravitational radius” (p. 455), in an infinite time for a distant observer (p. 456), and “for a fixed value of R as t tends toward infinity, τ tends to a finite limit” (p. 459). The statement has r = 2M reached at a finite η, for the closed interior. |
| 0 < τ(η_h) | p. 456; p. 459 | unnumbered | NOT IN PRINT | nearest: p. 456, “for an observer comoving with the stellar matter this time is finite”; p. 459, τ₀. |
| τ(η_h) < τ(π) | p. 459 | unnumbered | NOT IN PRINT | nearest: p. 459, “After this time τ₀ …”. |
| 2M < R_s on (0, η_h) | p. 455; p. 456 | abstract; unnumbered | NOT IN PRINT | nearest: p. 455, “an external observer sees the star asymptotically shrinking to its gravitational radius”; p. 456. |
| R_s > 0 on (η_h, π) | p. 458 | (27) | NOT IN PRINT | nearest: p. 458, (27). |
| R_s < 2M on (η_h, π) | p. 459 | unnumbered | NOT IN PRINT | nearest: p. 459, “After this time τ₀ …”, the cone within which a signal can escape “has closed entirely”, and the prose on λ for r < r₀. |
| cos χ₀ − Ṙ > 0 on (0, π) | p. 456; p. 458 | (1); (33), (34) | NOT IN PRINT | nearest: p. 456, (1), and p. 458, (33), (34); the paper has no null coordinate. |
| dv/dτ = 1/(cos χ₀ − Ṙ) > 0 | p. 456; p. 458 | (1); (33), (34) | NOT IN PRINT | nearest: p. 456, (1), and p. 458, (33), (34); the paper has no null coordinate. |
| the surface velocity has unit norm in gEF(2M), across R_s = 2M | p. 456; p. 458 | (1); (33), (34) | NOT IN PRINT | nearest: p. 456, (1), and p. 458, (33), (34); the paper has no null coordinate. |
| dv/dτ at η_h equals 1/(2 cos χ₀) | p. 456; p. 458 | (1); (33), (34) | NOT IN PRINT | nearest: p. 456, (1), and p. 458, (33), (34); the paper has no null coordinate. |
| dt/dτ → +∞ as η → η_h⁻ | p. 456; p. 459 | unnumbered | DIFFERS | The print: the boundary needs “an infinite time for this asymptotic isolation to be established” in the exterior time t (p. 456), while τ tends to a finite limit (p. 459); to a distant observer the motion “will be slowed up by a factor (1 − r₀/r_b)” (p. 456), a ratio of two speeds, not dt/dτ. The statement gives a divergent rate dt/dτ at η_h, for the closed interior. Neither implies the other: a divergent rate can have a finite integral, and t can be unbounded without the rate tending to infinity. |

**Printed results no statement covers:**

- p. 456, (1): the exterior line element ds² = e^ν dt² − e^λ dr² − r²(dθ² + sin²θ dφ²), with e^ν = 1 − r₀/r, e^λ = (1 − r₀/r)⁻¹, r₀ = 2mg/c² (no statement asserts it; `EqOSJunctionMatching` writes its components out).
- p. 455: the limit of about 0.7 solar masses, quoted from Oppenheimer and Volkoff.
- p. 456 (Sect. I) and the abstract: for a distant observer the slow-down factor (1 − r₀/r_b), the red shift (1 − r₀/r_b)^(1/2), the shrinking cone of escape, “only its gravitational field persists”.
- p. 456, (2)–(5): the field equations for (1) with λ and ν depending on r and t.
- p. 456: from (2), (3), T₄⁴ becomes singular “unless λ vanishes at least as rapidly as r² when r→0”; a singularity cannot develop in a finite time, hence λ(r = 0) = 0.
- p. 456, (6) λ = −ln{1 − (8π/r)∫₀^r T₄⁴ r² dr}, and λ ≥ 0 since T₄⁴ ≥ 0.
- p. 456, (7) ν′ ≥ 0 and (8) ν ≤ 0.
- p. 457, (9)–(11): the relation (9) and its consequences (10) λ′ + ν′ ≥ 0 and (11) λ + ν ≤ 0.
- p. 457: λ̇ > 0 for the collapsing parts, from (5); the alternatives (a) and (b); (12) V = 4π ∫ from 0 to r_b of e^(λ/2) r² dr; “for all values of r except r₀, λ approaches a finite limiting value”.
- p. 457 (Sect. II): with p = 0 there are no static solutions unless all the T vanish.
- p. 457, (13) ds² = dτ² − e^ω̄ dR² − e^ω(dθ² + sin²θ dφ²) and (14) T₄⁴ = ρ, the comoving form for dust; (15)–(18), the comoving field equations.
- p. 457, (19): Tolman's integral of (18), with f²(R) arbitrary and positive, and the choice f² = 1; (20) ω̈ + ¾ω̇² = 0.
- p. 458, (21) e^ω = (Fτ + G)^(4/3) with F, G arbitrary, the solution of the field equations; (19) in (16) gives a result equivalent to (20).
- p. 458, (22), the density; (23) G = R^(3/2), by the freedom R → R∗.
- p. 458, (24) FF′ = 9πR²ρ₀(R), and the remark that f² = 1 leaves only a one-parameter family for the initial ρ̇₀.
- p. 458, (25) FF′ = const·R² for R < R_b and 0 for R > R_b; (26) F = −(3/2)r₀^(1/2)(R/R_b)^(3/2) for R < R_b and −(3/2)r₀^(1/2) for R > R_b, with r₀ the gravitational radius.
- p. 458, (27) e^(ω/2) = (Fτ + G)^(2/3) = r.
- p. 458, (28)–(30): the contravariant conditions for the form (1) in (r, t); (31) t′/ṫ = ṙr′ in two branches.
- p. 458, (32): the general solution, with x for R > R_b and y for R < R_b.
- p. 458, (33)–(35): the conditions for the exterior solution and t = x; (36): M(y), fixed by L = M at R = R_b for all τ; together with (27) it “defines the transformation from R, τ to r and t”.
- p. 459, (37): the relation for large t.
- p. 459, (38) e^(−λ) ≃ 1 − (R/R_b)²{e^(−t/r₀) + ½[3 − (R/R_b)²]}⁻¹ and (39) e^ν ≃ e^(λ − 2t/r₀){e^(−t/r₀) + ½[3 − (R/R_b)²]}.
- p. 459: e^λ tends to a finite limit for R < R_b and grows like e^(t/r₀) at R = R_b; e^ν tends to 0 like e^(−2t/r₀) for R < R_b and like e^(−t/r₀) at R = R_b; λ stays finite for r < r₀, and ν → −∞ for r ≤ r₀.
- p. 459: τ tends to a finite limit as t → ∞, increasing with R; after the time τ₀ no light signal escapes; τ₀ is about a day for an initial density of one gram per cubic centimeter and a mass of 10³³ grams; the expectation that collapsing stars behave so in general.

## Hawking1975

Paper compared: Hawking (1975), with its erratum. The print uses G = c = ℏ = 1 (p. 201) and gives the temperature in geometric units, κ/2π (pp. 201, 211), except in the abstract and in its order-of-magnitude figures; the statements keep ℏ, k_B and σ and write α = 2M. In `EqHawkingPlanckSpectrumAndEvaporation` and the first clause of `EqHorizonPeelingAndRedshift`, κ is the closed form `bhSurfaceGravity` of `Hawking1974`; in the peeling clauses of `EqHorizonPeelingAndRedshift` and in `EqBogoliubovThermalRatio` it is a free parameter. The print's κ is defined on p. 208 by K^a_{;b}K^b = −κK^a on the horizon, K^a the time translation Killing vector. In the rows on Bogoliubov coefficients, ‖α‖² and ‖β‖² stand for the print's ∫₀^∞ \|α^(2)_jnω′\|² dω′ and ∫₀^∞ \|β^(2)_jnω′\|² dω′ of (2.27), p. 210, and Γ for Γ_jn; the ratio of the two integrals is a hypothesis of the statements. The print states the relation \|α^(2)_jnω′\| = exp(πωκ⁻¹)\|β^(2)_jnω′\| of the moduli at each large ω′ ((2.28), p. 210, from (2.21), p. 209, «still valid for large ω′», p. 210) and does not display the ratio of the integrals; nor does it state that the ∫₀^∞ \|β_jnω′\|² dω′ of (2.26), p. 210, whose value (2.29) gives, is the integral of (2.27) (p. 207 says only that the part p^(1) «will give a δ(ω′ − ω) term in α_ωω′»).

### `EqHorizonPeelingAndRedshift` (`Statements73.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| for M > 0: bhSurfaceGravity M 0 0 = 1/(4M) | p. 209 | unnumbered | SAME | «(For a Schwarzchild black hole κ = 1/4M)», the first line of p. 209, with κ as defined on p. 208. |
| for 0 < α < r: T − X = kruskalNullU α r t | pp. 204–205 | (2.1); Fig. 1 | NOT IN PRINT | nearest: (2.1), p. 204, and Fig. 1, p. 205, «The Penrose diagram for the analytically extended Schwarzschild solution»; the paper has no Kruskal coordinates. They are in Kruskal (1960), Table II (see Schwarzschild1916). |
| T + X = kruskalNullV α r t | pp. 204–205 | (2.1); Fig. 1 | NOT IN PRINT | nearest: as the row above. |
| U·V = −(r/α − 1)e^(r/α) | pp. 204–205 | (2.1); Fig. 1 | NOT IN PRINT | nearest: as the row above; the relation is Kruskal's, [(r/2m\*) − 1] exp(r/2m\*) = u² − v², Table II. |
| U = −exp(−(t − r_\*)/(2α)), r_\* = r + α log(r/α − 1) | pp. 207–208 | (2.14); (2.16) | NOT IN PRINT | nearest: (2.14), p. 207, u = t − r − 2M log\|r/2M − 1\|, with which the clause reads U = −e^(−κu), κ = 1/4M; (2.16), p. 208, λ = −Ce^(−κu), is the affine parameter on the past horizon. Kruskal's Table II has u and v of the same coordinates. |
| V = exp((t + r_\*)/(2α)) | p. 207 | (2.13) | NOT IN PRINT | nearest: (2.13), p. 207, v = t + r + 2M log\|r/2M − 1\|; Kruskal's Table II, as the row above. |
| for κ > 0, C > 0 and v < v₀: v(u(v)) = v, with u(v) = v₀ − κ⁻¹ log((v₀ − v)/C) and v(u) = v₀ − Ce^(−κ(u − v₀)) | pp. 207–209 | (2.12), (2.16); (2.17), (2.18) | NOT IN PRINT | nearest: the phase (2.17), p. 209, −(ω/κ)(log(v₀ − v) − log D − log C), «for v₀ − v small and positive»; with the e^(iωu) of (2.12), p. 207, it gives u = −κ⁻¹ log((v₀ − v)/(CD)), the statement's map with its C equal to CDe^(−κv₀). The inverse relation is (2.16), p. 208, λ = −Ce^(−κu), in the affine parameter. The statement's map is exact for every v < v₀. |
| for every u: v(u) < v₀ | p. 208 | unnumbered | SAME | p. 208: v₀ «is the latest time that a null geodesic could leave ℐ⁻, pass through the centre of the body and escape to ℐ⁺ before being trapped by the event horizon.» The exponential form of v(u) is the print's only near v₀. |
| for every u: u(v(u)) = u | pp. 208–209 | (2.16); (2.17), (2.18) | NOT IN PRINT | nearest: (2.16), (2.17), (2.18); the print does not state the map as a bijection. |
| for v < v₀: du/dv = 1/(κ(v₀ − v)) | p. 209 | (2.17) | NOT IN PRINT | nearest: (2.17), whose derivative in v, divided by ω, the clause is. |
| ω·u′(v(u)) = (ω/(κC))e^(κ(u − v₀)) | p. 210; p. 208 | text under (2.25); unnumbered | STRONGER | p. 210: the main contribution comes «from very high frequencies ω′ of the order of exp(2πnκε⁻¹)», for packets «peaked around retarded time u = 2πnε⁻¹»: the order e^(κu). The clause gives the value, with the factor ω/(κC). P. 208, in words: «a very large blue-shift». |
| v₀ − v(u) → 0 as u → +∞ | p. 208 | unnumbered; Fig. 4 | SAME | p. 208: «On ℐ⁻ p^(2)_ω would have an infinite number of cycles just before the advanced time v = v₀»; Fig. 4: «an infinite number of cycles near the event horizon and near the surface v = v₀». The phase is ωu, so the cycles are those of u → ∞. |

### `EqBogoliubovThermalRatio` (`Statements73.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| for κ ≠ 0, v > 0: hawkingModeAnalyticCont ω κ v = e^(πω/κ)·hawkingModeUpper ω κ v | p. 209 | (2.19)–(2.21) | NOT IN PRINT | nearest: p. 209, «one has to analytically continue α^(2)_ωω′ anticlockwise round this singularity», and (2.21), \|α^(2)_ωω′\| = exp(πω/κ)\|β^(2)_ωω′\|. The print continues a coefficient in the frequency ω′, analytic in the upper half ω′ plane; the statement's continued mode is a function of v with the rule log(−v) ↦ log v − iπ built into its definition. |
| ‖hawkingModeUpper ω κ v‖ = 1 | p. 209 | (2.18) | NOT IN PRINT | nearest: (2.18), p. 209, whose exponential factor is a pure phase. |
| ‖hawkingModeAnalyticCont ω κ v‖ = e^(πω/κ) | p. 209 | (2.21) | NOT IN PRINT | nearest: (2.21), the same factor between two Bogoliubov coefficients. |
| ‖hawkingModeAnalyticCont ω κ v‖² = e^(2πω/κ) | p. 210 | (2.28) | NOT IN PRINT | nearest: (2.28), p. 210, squared in the passage to (2.29). |
| for ω, κ > 0: ‖α‖² − ‖β‖² = 1 and ‖β‖² = e^(−2πω/κ)‖α‖² ⟹ ‖β‖² = (e^(2πω/κ) − 1)⁻¹ | pp. 210–211, 218 | (2.27)–(2.29); (4.9) | SPECIAL CASE | (2.27), Γ_jn = ∫₀^∞(\|α^(2)_jnω′\|² − \|β^(2)_jnω′\|²)dω′, and (2.28), p. 210, give (2.29), Γ_jn(exp(2πωκ⁻¹) − 1)⁻¹, «the total number of particles created in the mode p_jn» (p. 211); the clause is the case Γ_jn = 1. The same value is printed for the modes x_jn of p. 218: «each x_jn mode will contain {exp(2πωκ⁻¹) − 1}⁻¹ particles», and (4.9). |
| same hypotheses ⟹ ‖α‖² = e^(2πω/κ)(e^(2πω/κ) − 1)⁻¹ | pp. 210–211 | (2.28), (2.29) | NOT IN PRINT | nearest: (2.28), (2.29). |
| 0 < (e^(2πω/κ) − 1)⁻¹ | p. 211; p. 214 | (2.29); text under (3.4) | NOT IN PRINT | nearest: (2.29); p. 214 speaks of the sign of the factor in (3.4) only: it «is negative for ω < mΩ». |
| for ω, κ > 0: ‖α‖² + ‖β‖² = 1 and the same ratio ⟹ ‖β‖² = (e^(2πω/κ) + 1)⁻¹ | p. 211 | unnumbered | SPECIAL CASE | p. 211: for fermions «the term \|β\|² in (2.27) now has the opposite sign», and the number of particles emitted in an outgoing wave packet mode «is (exp(2πωκ⁻¹) + 1)⁻¹ times the fraction of that wave packet that would have been absorbed by the black hole»; the clause is the case of fraction 1. |
| 0 < (e^(2πω/κ) + 1)⁻¹ | p. 211 | unnumbered | NOT IN PRINT | nearest: p. 211, as the row above. |
| (e^(2πω/κ) + 1)⁻¹ < 1/2 | pp. 211, 214 | unnumbered | NOT IN PRINT | nearest: p. 211; p. 214, the Exclusion Principle «does not allow more than one particle in each outgoing wave packet mode». |
| for ω, κ > 0 and 0 ≤ Γ ≤ 1: ‖α‖² − ‖β‖² = Γ and the same ratio ⟹ ‖β‖² = Γ·(e^(2πω/κ) − 1)⁻¹ | pp. 210–211 | (2.27)–(2.29) | SAME | (2.27) and (2.28), p. 210, give (2.29), p. 211, with Γ = Γ_jn, which p. 210 calls a fraction: «a fraction Γ_jn will enter the collapsing body». The print states the relation (2.28) of the moduli at each large ω′ and says that (2.29) follows («Thus», p. 211); the statement supposes the ratio of the integrals. |
| same hypotheses ⟹ ‖β‖² ≤ (e^(2πω/κ) − 1)⁻¹ | p. 218; pp. 210–211 | unnumbered; (2.29) | WEAKER | p. 218: each mode «will contain {exp(2πωκ⁻¹) − 1}⁻¹ particles», of which «A fraction Γ_jn will penetrate through the potential barrier». The emitted number is that fraction of it, as in (2.29); the clause keeps only that it is not larger. |

### `EqHawkingPlanckSpectrumAndEvaporation` (`Statements73.lean`)

| Clause | Page | Display | Verdict | Note |
|---|---|---|---|---|
| for M > 0, a² + Q² < M², ℏ, k_B, ω > 0: 2πω/κ = ℏω/(k_B T_H), with κ = bhSurfaceGravity M a Q and T_H = ℏκ/(2πk_B) | p. 199; p. 211 | abstract; unnumbered | SAME | The abstract's temperature ħκ/2πk, «where κ is the surface gravity of the black hole», with its factors moved; p. 211 has κ/2π in geometric units. The closed form of κ for a or Q ≠ 0 is not in the paper; the clause does not depend on it. |
| bosonOccupation ω κ = planckOccupation (ℏω) k_B T_H, same hypotheses | pp. 211, 214–215 | unnumbered; (3.4) | SAME | p. 211: «The relation between emission and absorption cross-section is therefore exactly that for a body with a temperature, in geometric units, of κ/2π.» For a rotating or charged black hole the print's factor is in ω − mΩ ((3.4), p. 214) and ω − eΦ (p. 215), so the clause is that factor only for mΩ = 0 and eΦ = 0. |
| for ℏ, k_B, T > 0: exp(ℏω/(k_B T))·N(ℏω) → 1 as ω → +∞ | p. 211 | unnumbered | NOT IN PRINT | nearest: p. 211, «there will not be much emission of particles of rest mass m unless the temperature κ/2π is greater than m». |
| (ℏω/(k_B T))·N(ℏω) → 1 as ω → 0⁺ | p. 211 | (2.29) | NOT IN PRINT | nearest: (2.29). |
| for σ, ℏ, k_B, M > 0: σAT_H⁴ = (σℏ⁴/(256π³k_B⁴))/M², with A = 16πM² and T_H = ℏ/(8πk_B M) | pp. 202, 218 | unnumbered; (4.10) | NOT IN PRINT | nearest: (4.10), p. 218, the energy flux as an integral over ω of Γ_ω ω{exp(2πωκ⁻¹) − 1}⁻¹, which carries the absorption fraction Γ_ω; p. 202, «they would get hotter and so would radiate faster», with a lifetime of the order of 10⁻²⁸M³ s. |
| for M₀, γ, ℏ, k_B > 0: 0 < t_evap = M₀³/(3γ) | p. 202 | unnumbered | WEAKER | p. 202: «the black hole would radiate away all its mass in the order of 10⁻²⁸ M³ s», a finite time proportional to M³, with the order of its constant (the statement's 1/(3γ)). M₀³/(3γ) is the statement's definition of t_evap; the clause keeps only that it is positive. |
| M(0) = M₀, with M(t) = (M₀³ − 3γt)^(1/3) | p. 202 | unnumbered | NOT IN PRINT | nearest: p. 202; the paper states no mass-loss equation. |
| for t ∈ [0, t_evap): 0 < M(t) | p. 202 | unnumbered | NOT IN PRINT | nearest: p. 202; the paper states no mass-loss equation. |
| for t ∈ [0, t_evap): dM/dt = −γ/M(t)² | p. 202 | unnumbered | STRONGER | p. 202: «They would therefore presumably decrease in mass. As they got smaller, they would get hotter and so would radiate faster.» The clause gives the law of the loss, with a free constant γ; the paper states no mass-loss equation. |
| M is strictly decreasing on [0, t_evap) | p. 199; p. 202 | abstract; unnumbered | SAME | In words: the abstract, «a slow decrease in the mass of the black hole»; p. 202, «They would therefore presumably decrease in mass.» The function M(t) is not printed. |
| M(t) → 0 as t → t_evap⁻ | p. 202; p. 199; p. 219 | unnumbered; abstract | SAME | In words: p. 202, «the black hole would radiate away all its mass in the order of 10⁻²⁸ M³ s»; the abstract, «its eventual disappearance». P. 219: at 10⁻⁵ g «the quasi-stationary approximation will break down». |
| T_H(M(t), 0, 0) → +∞ as t → t_evap⁻ | p. 202; p. 201 | unnumbered | STRONGER | p. 202: «As they got smaller, they would get hotter and so would radiate faster»; p. 201 has the temperature of the order of 10²⁶ M⁻¹ °K. The clause gives the limit, which goes beyond the 10⁻⁵ g of p. 219. |

**Printed results no statement covers:**

- Abstract and p. 203: primordial black holes; the generalized second law, S + ¼A never decreases, with ¼A as the entropy.
- pp. 199–203: the mode decomposition (1.1), (1.2); the order-of-magnitude figures for temperatures, lifetimes and energies; the first law dM = (κ/8π)dA + ΩdJ as quoted on p. 203.
- pp. 204–207: the metric (2.1), the wave equation (2.2), the decompositions and Bogoliubov relations (2.3)–(2.8), and (2.10), the number of created particles as Σ_j\|β_ij\|².
- pp. 207–209: (2.11)–(2.14), the modes and the advanced and retarded coordinates; the expansion (2.15); (2.16); the asymptotic forms (2.17)–(2.21), with the ratio derived by the continuation in ω′.
- p. 210: \|β_ωω′\| ∼ (ω′)^(−½), so that the total number diverges, read as a steady rate for an infinite time; the wave packets and the number of particles, (2.22)–(2.26); the coefficients come from frequencies of the order of exp(2πnκε⁻¹) and do not depend on the details of the collapse.
- p. 211: Γ_jn is the fraction that would be absorbed (the temperature κ/2π is in rows above); photons and gravitons; massive fields, with the factor (exp(2πωκ⁻¹) ∓ 1)⁻¹.
- pp. 212–213: (2.30)–(2.35), the same emission without spherical symmetry; at late times it depends only on the final quasi-stationary state.
- pp. 213–215: (3.1)–(3.3), the first law with ΦdQ and superradiance; no superradiance for half-integer spin; (3.4) and its low-temperature limit; (3.5)–(3.8), the charged field with ω replaced by ω − eΦ.
- pp. 215–219: (4.1)–(4.10) ((4.9) is cited at the bosonic clause above): an observer falling through the horizon; the energy flux equal to the thermal emission; a negative energy flux into the horizon and the decrease of the area; the quasi-stationary evolution down to 10⁻⁵ g; Fig. 5 and p. 219, the black hole leaves empty space; the baryons and leptons of the body do not reappear.

## Counts

Clauses by verdict and directory.

| Directory | Props | SAME | SPECIAL CASE | GENERALIZATION | WEAKER | STRONGER | DIFFERS | HYPOTHESIS NOT IN PRINT | NOT IN PRINT | PRINT WRONG | Total |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| Lichtquanten1905 | 8 | 12 | 0 | 0 | 2 | 1 | 0 | 7 | 9 | 2 | 33 |
| Brownsche1905 | 17 | 16 | 0 | 4 | 1 | 0 | 0 | 12 | 42 | 0 | 75 |
| Schwarzschild1916 | 11 | 20 | 2 | 14 | 5 | 2 | 0 | 1 | 18 | 0 | 62 |
| ReissnerNordstrom1916 | 3 | 5 | 10 | 1 | 2 | 0 | 0 | 3 | 12 | 0 | 33 |
| Friedmann1922 | 8 | 7 | 5 | 0 | 1 | 1 | 0 | 0 | 9 | 2 | 25 |
| Lemaitre1927 | 5 | 8 | 3 | 0 | 1 | 0 | 0 | 0 | 2 | 0 | 14 |
| FLRW1935 | 4 | 6 | 1 | 3 | 0 | 0 | 1 | 0 | 20 | 0 | 31 |
| OppenheimerSnyder1939 | 3 | 0 | 0 | 0 | 0 | 0 | 2 | 0 | 31 | 0 | 33 |
| Hawking1975 | 3 | 8 | 2 | 0 | 2 | 3 | 0 | 0 | 21 | 0 | 36 |
| **Total** | **62** | **82** | **23** | **22** | **14** | **7** | **3** | **23** | **164** | **4** | **342** |
