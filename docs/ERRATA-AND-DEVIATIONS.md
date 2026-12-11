# Errata and deviations

This record lists where the Lean statements depart from the thirty-three historical works as first printed, and why. An **erratum** is
a defect of the printed paper: a misprint or letter slip (a wrong symbol, index, factor or number, M in the tables), or
an argument slip (S): a claim in the prose that Lean refutes in a case the passage covers (a premise that repairs it may
be stated as well). A **deviation** is an entry where the print is not shown wrong but its literal text is not what
Lean states: the claim is not refuted in any case that the passage is shown to cover and Lean adds a premise that the paper does not
give or gives elsewhere, a convention (an orientation, a sign, a normalization, the meaning of
"statisch") is left unstated, a step is asserted without derivation, only a literal reading of a phrase fails and the
context gives one that holds, or a notation that is correct as written is changed (four entries: a summed index
renamed, an index order immaterial by symmetry, pairs counted once in rows whose members are all 0, a sum named by
its transpose). So a gap in an argument is an erratum only where a printed claim is refuted in a case the passage
covers; where only its argument needs a premise, the premise is listed as a deviation.

Locations are page numbers of the first printings listed in each section, with the equation number where the print has
one. Quotations are Einstein's German. The record counts entries, not occurrences: one entry per finding; where one
passage has two separate defects they are entries a and b, a misprint repeated in the next line counts once, and a
slip that is only a consequence of another is listed with it. Slips in a German word and points of equation numbering
(25 entries) are left out, since no Lean statement depends on them. That leaves 93 misprint and 54
argument-slip entries; 8 of them are marked "not stated in Lean" (prose, an inline formula, a term of a display or an
inference that is not formalized); for these the Effect column names any related declaration.

No erratum touches the soundness of the formalization: every declaration of the library depends only on the
axioms `propext`, `Classical.choice` and `Quot.sound` (checked by [`scripts/Axioms.lean`](../scripts/Axioms.lean)).
An entry only means that the Lean statement of that passage is not the printed text, or that the passage is not
stated in Lean.

**Kinds.** A misprint has a *wrong value* (the print has a coherent reading, and it is false), is *ill-formed* (free
and summed indices clash, so the print has no reading), or is *notation* (a letter, index or glyph whose intended
reading is plain and changes no value; *notation, no change of value* where the print is also correct as written). An
argument slip is *false as stated*, has its *premise absent* from the print, has a *premise stated elsewhere* in the paper, rests on a
*convention unstated*, has its *derivation omitted*, or is a point of *wording*. A finding with defects of two
kinds is listed under the first in that order.

**Lean and Effect columns.** The Lean column links the declarations that state the passage. A `def … : Prop` in a
`Statements*.lean` file is a statement; [`STATEMENTS.md`](../STATEMENTS.md) names the theorem that proves it. Other
names are theorems or definitions. The Effect column says in a few words what the linked declarations do with
the finding: state the corrected form, show the printed form false at an explicit witness, add a missing premise
as a hypothesis, prove an omitted step, or state the reading that the context gives. Each statement's docstring
names the passage it states, quotes the print where there is one, and says what is changed; statements marked
unprinted go beyond the print.

| Source | Errata | Deviations |
|---|---|---|
| Über einen die Erzeugung und Verwandlung des Lichtes betreffenden heuristischen Gesichtspunkt (1905) § | 0 | 0 |
| Über die von der molekularkinetischen Theorie der Wärme geforderte Bewegung (1905) § | 0 | 0 |
| Zur Elektrodynamik bewegter Körper (1905) | 9 | 9 |
| Ist die Trägheit eines Körpers von seinem Energieinhalt abhängig? (1905) | 0 | 0 |
| Über den Einfluß der Schwerkraft auf die Ausbreitung des Lichtes (1911) † | 0 | 0 |
| Zur allgemeinen Relativitätstheorie (4 November 1915) | 6 | 1 |
| Zur allgemeinen Relativitätstheorie, Nachtrag (11 November 1915) | 1 | 2 |
| Erklärung der Perihelbewegung des Merkur aus der allgemeinen Relativitätstheorie (18 November 1915) | 11 | 2 |
| Die Feldgleichungen der Gravitation (25 November 1915) | 0 | 0 |
| Über das Gravitationsfeld eines Massenpunktes & einer Kugel aus inkompressibler Flüssigkeit (1916; horizons 1924/1960) §‖ | 0 | 0 |
| Reissner–Nordström Charged Black Hole & Jebsen–Birkhoff Uniqueness Theorem (1916–1923) ‖ | 0 | 0 |
| Die Grundlage der allgemeinen Relativitätstheorie (1916) | 29 | 11 |
| Näherungsweise Integration der Feldgleichungen der Gravitation (1916) | 17 | 2 |
| Hamiltonsches Prinzip und allgemeine Relativitätstheorie (1916) † | 5 | 0 |
| Kosmologische Betrachtungen zur allgemeinen Relativitätstheorie (1917) | 2 | 8 |
| Über Gravitationswellen (1918) | 14 | 4 |
| Prinzipielles zur allgemeinen Relativitätstheorie (1918) † | 1 | 1 |
| Kritisches zu einer von Hrn. de Sitter gegebenen Lösung der Gravitationsgleichungen (1918) † | 3 | 0 |
| Der Energiesatz in der allgemeinen Relativitätstheorie (1918) † | 3 | 5 |
| Über die Krümmung des Raumes & Bemerkung / Notiz (1922–1923) ‡ | 1 | 0 |
| Un Univers homogène de masse constante et de rayon croissant (1927) § | 0 | 0 |
| Kinematics and World-Structure & Etherington Reciprocity (1933–1937) ∗ | 0 | 0 |
| EPR Paradox, Bell–CHSH Inequalities & Tsirelson Bound (1935–1980) ¶ | 0 | 0 |
| The Particle Problem in the General Theory of Relativity (Einstein & Rosen, 1935) ◊ | 0 | 0 |
| Static Solutions, Massive Neutron Cores & Buchdahl Bound (1939/1959) ∗ | 0 | 0 |
| On Continued Gravitational Contraction (Oppenheimer & Snyder, 1939) ¶ | 0 | 0 |
| Dynamical Structure and 3+1 Hamiltonian Formulation of General Relativity (ADM, 1959–1962) ◊ | 0 | 0 |
| Weyl Conformal Curvature & Penrose Conformal Compactification (1918/1963–1965) ◊ | 0 | 0 |
| Gravitational Field of a Spinning Mass & Penrose Process (Kerr 1963–1971) ¶ | 0 | 0 |
| Raychaudhuri Focusing & Penrose Singularity Theorem (1955/1965) # | 0 | 0 |
| Metric of a Rotating, Charged Mass (Kerr–Newman, 1965) # | 0 | 0 |
| Four Laws of Black Hole Mechanics & Hawking Thermodynamics (1971–1974) # | 0 | 0 |
| Particle Creation by Black Holes (Hawking 1975) ∗ | 0 | 0 |
| **Total** | **102** | **45** |

The five papers marked † were added in release v1.1; the Friedmann (1922) / Einstein (1922–1923) cosmological exchange marked ‡ was added in release v1.3.0; the four works marked § (Schwarzschild 1916, Lemaître 1927, and Einstein's two remaining 1905 *Annus Mirabilis* papers) were added in release v1.4.0; the horizon extension and Reissner–Nordström / Jebsen–Birkhoff work marked ‖ were added in release v1.5.0; the three works marked ¶ (EPR–Bell–CHSH–Tsirelson 1935–1980, Oppenheimer–Snyder 1939, and Kerr 1963–1971) were added in release v1.6.0; the three works marked # (Raychaudhuri–Penrose 1955/1965, Kerr–Newman 1965, and Black-Hole Mechanics & Hawking Thermodynamics 1971–1974) were added in release v1.7.0; the three works marked ∗ (Robertson–Walker–Etherington unified FLRW cosmology 1933–1937, Tolman–Oppenheimer–Volkoff relativistic stars & Buchdahl compactness bound 1939/1959, and Hawking 1975 Bogoliubov radiation & evaporation) were added in release v1.8.0; and the three works marked ◊ (Einstein–Rosen bridge & Kruskal non-traversability 1935/1962, ADM 3+1 Hamiltonian decomposition & Painlevé–Gullstrand foliation 1959–1962, and Weyl conformal curvature & Penrose conformal infinity 1918/1963–1965) were added in release v1.9.0; release v2.0.0 adds 8 scope-sharpening & bridge statements across 6 new sub-legs without changing the errata ledger. The original ten papers account for 89 errata and 39
deviations (release v1.0 listed 40 deviations; one entry is withdrawn, see the record's last section), the five
v1.1 papers for 12 and 6, the 1922–1923 exchange for 1 erratum and 0 deviations, and the v1.4.0–v2.0.0 works for 0 and 0.

## Zur Elektrodynamik bewegter Körper (1905)

*Annalen der Physik* (4) 17 (1905), 891–921. Lean namespace `Einstein1905.Elektrodynamik`, directory `EinsteinFormal/Elektrodynamik1905`.

### Errata

| # | Location | Kind | Finding | Lean | Effect |
|---|---|---|---|---|---|
| M1 | p. 905 | notation | arctg w_y/w_x: Latin subscripts for w_eta/w_xi | [`Eq905U`](../EinsteinFormal/Elektrodynamik1905/Statements13.lean) | intended symbol used |
| M2 | p. 909 | notation | phi for psi in the three rows of p. 909 | [`Eq909Inverse`](../EinsteinFormal/Elektrodynamik1905/Statements15.lean), [`Eq909Even`](../EinsteinFormal/Elektrodynamik1905/Statements15.lean), [`Eq909One`](../EinsteinFormal/Elektrodynamik1905/Statements15.lean) | intended symbol used |
| M3a | p. 912 | wrong value | 'v = −∞' for v = −V in 'für v = −∞; ν = ∞' | [`Eq912DopplerZero`](../EinsteinFormal/Elektrodynamik1905/Statements16.lean) | corrected form stated |
| M3b | p. 912 | wrong value | ν for ν′ in the same line | [`Eq912DopplerZero`](../EinsteinFormal/Elektrodynamik1905/Statements16.lean) | corrected form stated |
| M4 | p. 915 | wrong value | last denominator of ν‴ (1 − v/V)² for 1 − (v/V)² | [`nu3_printed_false`](../EinsteinFormal/Elektrodynamik1905/Proofs17.lean) | printed form shown false |
| M5 | p. 916 | wrong value | the three magnetic rows lack the factor 1/V | [`printed_magnetic_rows_false`](../EinsteinFormal/Elektrodynamik1905/Proofs18.lean) | printed form shown false |
| M6 | p. 920 | wrong value | middle member of W lacks μ | [`energy_printed_false`](../EinsteinFormal/Elektrodynamik1905/Proofs19.lean) | printed form shown false |
| S1 | pp. 899–900 | false as stated | a = φ(v) where the display needs a = φ(v)/β: two functions under one letter | [`Eq900Lorentz`](../EinsteinFormal/Elektrodynamik1905/Statements12.lean) | corrected relation stated |
| S3 | p. 905 | false as stated | arctg(w_η/w_ξ) is the angle only for w_ξ > 0 | [`arctg_needs_positive_wxi`](../EinsteinFormal/Elektrodynamik1905/Proofs13.lean), [`Eq905U`](../EinsteinFormal/Elektrodynamik1905/Statements13.lean) | printed claim shown false for w_ξ < 0; premise w_ξ > 0 stated |

### Deviations

| # | Location | Kind | Finding | Lean | Effect |
|---|---|---|---|---|---|
| S2 | p. 902 | premise stated elsewhere | φ(v) = 1 from φ(v)² = 1: the two relations do not fix the sign; the rod length l/φ(v) of p. 902 does | [`Eq902One`](../EinsteinFormal/Elektrodynamik1905/Statements12.lean), [`phi_neg_one`](../EinsteinFormal/Elektrodynamik1905/Proofs12.lean) | premise stated at the step |
| S4 | p. 905 | premise stated elsewhere | 1 + v w_ξ/V² ≠ 0 not stated at the step; p. 903 excludes speeds above V | [`Eq905Motion`](../EinsteinFormal/Elektrodynamik1905/Statements13.lean) | premise stated at the step |
| S5 | p. 909 | premise absent | ψ(v) = 1: the sign gap of S2 again | [`Eq909One`](../EinsteinFormal/Elektrodynamik1905/Statements15.lean), [`psi_neg_one`](../EinsteinFormal/Elektrodynamik1905/Proofs15.lean), [`psi_one_of_pos`](../EinsteinFormal/Elektrodynamik1905/Proofs15.lean) | premise added as hypothesis |
| S6 | p. 915 | wording | 'in erster Annäherung' P is the zeroth order | [`pressure_first_order`](../EinsteinFormal/Elektrodynamik1905/Proofs17.lean), [`Eq915Pressure`](../EinsteinFormal/Elektrodynamik1905/Statements17.lean) | exact expansion proved |
| S7 | p. 916 | premise stated elsewhere | 1 − u_x v/V² ≠ 0 not stated at the step; p. 903 excludes speeds above V | [`Eq916Transformed`](../EinsteinFormal/Elektrodynamik1905/Statements18.lean), [`uk_den_neg`](../EinsteinFormal/Elektrodynamik1905/Proofs18.lean) | premise stated at the step |
| S8 | p. 917 | derivation omitted | the charge theorem 'leicht gefolgert' with no derivation | [`Eq917Charge`](../EinsteinFormal/Elektrodynamik1905/Statements18.lean), [`continuity`](../EinsteinFormal/Elektrodynamik1905/Proofs18.lean) | proved for a body at rest in k, with the continuity equation; arbitrary motion not formalized |
| S9 | p. 918 | derivation omitted | the transformation of the equations of motion is not displayed | [`Eq918Chain`](../EinsteinFormal/Elektrodynamik1905/Statements19.lean) | step proved |
| S10 | pp. 917–918 | premise stated elsewhere | the law in k is a premise and its condition x′ = v is load-bearing; p. 918 states the premise | [`ConditionalLaw`](../EinsteinFormal/Elektrodynamik1905/Proofs19.lean), [`eqA_of_conditional_law`](../EinsteinFormal/Elektrodynamik1905/Proofs19.lean), [`rest_needs_velocity`](../EinsteinFormal/Elektrodynamik1905/Proofs19.lean) | premise stated at the step |
| S12 | p. 921 | convention unstated | the radius of curvature is signed | [`curvRadius`](../EinsteinFormal/Elektrodynamik1905/Defs19.lean), [`Eq921Radius`](../EinsteinFormal/Elektrodynamik1905/Statements19.lean) | sign convention stated |

## Ist die Trägheit eines Körpers von seinem Energieinhalt abhängig? (1905)

*Annalen der Physik* (4) 18 (1905), 639–641.

None: no misprint and no argument slip was found. The statements and proofs are in
[`EinsteinFormal/Traegheit1905.lean`](../EinsteinFormal/Traegheit1905.lean).

## Über den Einfluß der Schwerkraft auf die Ausbreitung des Lichtes (1911)

*Annalen der Physik* (4) 35 (1911), 898–908. Lean namespace `Einstein1911.Schwerkraft`, directory `EinsteinFormal/Schwerkraft1911`.

### Errata

None.

### Deviations

None.

## Zur allgemeinen Relativitätstheorie (4 November 1915)

*Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften* 1915, 778–786. Lean namespace `Einstein1915.Nov4`, directory `EinsteinFormal/Nov1915`.

### Errata

| # | Location | Kind | Finding | Lean | Effect |
|---|---|---|---|---|---|
| M1 | p. 780 | ill-formed | (5a): Σ without index; Σ_στ; a dash in α₁−α_{l−1} | [`Eq5_5a`](../EinsteinFormal/Nov1915/Statements2.lean) | well-formed reading stated |
| M2 | p. 780 | ill-formed | (6): Σ_σ for Σ_s | [`Eq6`](../EinsteinFormal/Nov1915/Statements.lean) | well-formed reading stated |
| M3 | pp. 782–783 | ill-formed | (14): K_ν for K_σ in the display and in the prose line after it, and again in the prose of the next page ('so verschwindet K_ν') | not stated in Lean | none: the force term is not formalized; its zero-force case is [`Eq14a`](../EinsteinFormal/Nov1915/Statements2.lean) |
| M4 | p. 783 | ill-formed | (14a): T^α_τ for T^α_σ | [`Eq14a`](../EinsteinFormal/Nov1915/Statements2.lean) | well-formed reading stated |
| M5 | p. 785 | wrong value | (20b): t^λ_σ for κ t^λ_σ | [`Eq20b`](../EinsteinFormal/Nov1915/Statements3.lean), [`Nov25.Eq8a`](../EinsteinFormal/Nov1915/Statements5.lean) | corrected form stated |
| M16 | p. 782 | notation | (13b) lacks the Σ_ρ that (13a) prints for the like term; the contraction over l is left unwritten throughout (13)–(13b) and the 25 November paper writes it | [`Eq12_13`](../EinsteinFormal/Nov1915/Statements.lean) | the sums over l and ρ written out |

### Deviations

| # | Location | Kind | Finding | Lean | Effect |
|---|---|---|---|---|---|
| M6 | p. 785 | notation, no change of value | the display after (20b) uses μ free and as the dummy of an explicit Σ (renaming changes no value) | [`Eq785b`](../EinsteinFormal/Nov1915/Statements3.lean) | summed index renamed; no change of value |

## Zur allgemeinen Relativitätstheorie, Nachtrag (11 November 1915)

*Sitzungsberichte* 1915, 799–801. Lean namespace `Einstein1915.Nov11`, directory `EinsteinFormal/Nov1915`.

### Errata

| # | Location | Kind | Finding | Lean | Effect |
|---|---|---|---|---|---|
| M8 | p. 801 | wrong value | (21a): ∂x_α for ∂x_β | [`lhs21aP`](../EinsteinFormal/Nov1915/Defs6.lean), [`Eq21a_const`](../EinsteinFormal/Nov1915/Statements6.lean), [`eqScalar_printed`](../EinsteinFormal/Nov1915/Proofs6.lean) | consequence proved for both forms |

### Deviations

| # | Location | Kind | Finding | Lean | Effect |
|---|---|---|---|---|---|
| S1 | p. 801 | convention unstated | 'nur Transformationen von der Determinante 1': det J = ±1 | [`EqDet1`](../EinsteinFormal/Nov1915/Statements6.lean), [`eqDet1_reflection`](../EinsteinFormal/Nov1915/Proofs6.lean) | det J = ±1 stated; a reflection keeps √−g = 1 |
| S2 | p. 801 | premise stated elsewhere | Σ T = 0 'folgt' from (16b) needs (22a) of 4 November | [`EqScalar`](../EinsteinFormal/Nov1915/Statements6.lean), [`eqScalar_follows`](../EinsteinFormal/Nov1915/Proofs6.lean) | premise stated at the step |

## Erklärung der Perihelbewegung des Merkur aus der allgemeinen Relativitätstheorie (18 November 1915)

*Sitzungsberichte* 1915, 831–839. Lean namespace `Einstein1915.Nov18`, directory `EinsteinFormal/Nov1915`.

### Errata

| # | Location | Kind | Finding | Lean | Effect |
|---|---|---|---|---|---|
| M9 | p. 832 | wrong value | (2): ∂x_α for ∂x_β in the last denominator | [`Nov4.br`](../EinsteinFormal/Nov1915/Defs.lean) | corrected form defined |
| M10 | p. 832 | wrong value | (4a): δ_ρσ for −δ_ρσ | [`eta4`](../EinsteinFormal/Nov1915/Defs8.lean) | corrected form defined |
| M11 | p. 834 | wrong value | (6a): x_τ/r² for x_τ/r³ | [`Eq6a`](../EinsteinFormal/Nov1915/Statements8.lean) | corrected form stated |
| M12a | p. 835 | wrong value | +α²/2r⁴ for −α²/2r⁴ | [`Eq6c`](../EinsteinFormal/Nov1915/Statements8.lean), [`Eq835`](../EinsteinFormal/Nov1915/Statements8.lean) | corrected divergence stated; the quadratic term to second order in Eq835 |
| M12b | p. 835 | ill-formed | no ∂ before Γ^σ_44 | [`Eq6c`](../EinsteinFormal/Nov1915/Statements8.lean) | the divergence, with its ∂, stated |
| M13 | p. 836 | wrong value | dx_τ/ds for dx_σ/ds | [`Eq836`](../EinsteinFormal/Nov1915/Statements9.lean) | corrected form stated |
| M14 | p. 837 | wrong value | (7c) lacks 1/r | [`Eq7c`](../EinsteinFormal/Nov1915/Statements8.lean) | corrected form stated |
| M15 | p. 838 | wrong value | the prefactor α for α/2 in two displays | [`prefactor_printed_false`](../EinsteinFormal/Nov1915/Proofs10.lean), [`phi_printed_false`](../EinsteinFormal/Nov1915/Proofs10.lean) | printed form shown false |
| M17 | p. 833 | notation | 'ν bedeutet' for r | not stated in Lean | none (not formalized) |
| M18 | p. 834 | notation | 'Komponenten T^α_μν' for Γ | not stated in Lean | none (not formalized) |
| M19 | p. 836 | notation | dx_r/ds for dx_τ/ds on line b) | [`Eq7b`](../EinsteinFormal/Nov1915/Statements9.lean) | intended symbol used |

### Deviations

| # | Location | Kind | Finding | Lean | Effect |
|---|---|---|---|---|---|
| S3 | p. 836 | convention unstated | (9): the integration constant set to 1 unstated | [`Eq9`](../EinsteinFormal/Nov1915/Statements9.lean), [`g4b_norm`](../EinsteinFormal/Nov1915/Proofs9.lean) | constant of integration kept general |
| S4 | p. 839 | premise stated elsewhere | (14) uses Kepler's third law unstated at this step | [`Eq14`](../EinsteinFormal/Nov1915/Statements10.lean) | premise added as hypothesis |

## Die Feldgleichungen der Gravitation (25 November 1915)

*Sitzungsberichte* 1915, 844–847. Lean namespace `Einstein1915.Nov25`, directory `EinsteinFormal/Nov1915`.

### Errata

None.

### Deviations

None.

## Die Grundlage der allgemeinen Relativitätstheorie (1916)

*Annalen der Physik* (4) 49 (1916), 769–822. Lean namespace `Einstein1916.Grundlage`, directory `EinsteinFormal/Grundlage1916`.

### Errata

| # | Location | Kind | Finding | Lean | Effect |
|---|---|---|---|---|---|
| M2 | p. 787 | notation | 'μ = ν oder μ ν': no ≠ | [`delta`](../EinsteinFormal/Grundlage1916/Defs24.lean) | intended symbol used |
| M3 | p. 788 | notation | dτ′: a stray prime | [`Eq788Jacobi`](../EinsteinFormal/Grundlage1916/Statements24.lean) | intended symbol used |
| M4 | p. 791 | notation | ∂λ for dλ in (20b) | [`Eq20b`](../EinsteinFormal/Grundlage1916/Statements25.lean) | intended symbol used |
| M5 | p. 791 | ill-formed | g_μν for g_μσ in (20b) and after (20c); x_σ for x_ν; λ for s | [`Eq20b`](../EinsteinFormal/Grundlage1916/Statements25.lean) | well-formed reading stated |
| M8 | p. 796 | wrong value | (34): ∂g_μν for ∂g^μν | [`Eq34`](../EinsteinFormal/Grundlage1916/Statements27.lean), [`Eq34Printed`](../EinsteinFormal/Grundlage1916/Statements27.lean) | corrected form stated; printed form shown false |
| M9 | p. 797 | wrong value | first row: ∂g^μα for ∂g_μα | [`EqDivFormPrinted`](../EinsteinFormal/Grundlage1916/Statements27.lean) | printed form shown false |
| M10 | p. 797 | ill-formed | second row ends g^μν A_τ for g^τα A_τ | [`EqDivLastTerm`](../EinsteinFormal/Grundlage1916/Statements27.lean) | well-formed reading stated |
| M11 | p. 799 | notation | (41): ∂z_σ for ∂x_σ | [`Eq41`](../EinsteinFormal/Grundlage1916/Statements27.lean) | intended symbol used |
| M12 | p. 800 | notation | R^ϱ_μστ for B^ϱ_μστ twice in the prose | [`EqFlatNecessary`](../EinsteinFormal/Grundlage1916/Statements28.lean) | intended symbol used |
| M13 | p. 801 | ill-formed | (44): one ∂ for ∂² in S_μν | [`Eq44`](../EinsteinFormal/Grundlage1916/Statements28.lean) | well-formed reading stated |
| M14 | p. 802 | ill-formed | (46): dx_ν/ds dx_ν/ds for dx_μ/ds dx_ν/ds | [`Eq46`](../EinsteinFormal/Grundlage1916/Statements29.lean), [`printed46_false`](../EinsteinFormal/Grundlage1916/Proofs29.lean) | corrected form stated; the print read as a double sum shown false |
| M15 | p. 804 | wrong value | the bracket: ∂g^αλ for ∂g_αλ | [`EqDeltaGGam`](../EinsteinFormal/Grundlage1916/Statements31.lean) | corrected form stated; printed form shown false |
| M16 | p. 805 | wrong value | δH with − for + before Γ^α_μβ δg^μβ_α | [`EqDeltaH805`](../EinsteinFormal/Grundlage1916/Statements31.lean) | corrected form stated; printed form shown false |
| M17 | p. 806 | ill-formed | (50): α both free and summed | [`Eq50`](../EinsteinFormal/Grundlage1916/Statements31.lean) | well-formed reading stated |
| M18 | p. 807 | wrong value | κ for Newton's K in Δφ = 4πκϱ | [`EqPoisson807`](../EinsteinFormal/Grundlage1916/Statements37.lean) | printed factor compared with Newton's |
| M19 | p. 807 | ill-formed | footnote: g_στ for g_ατ | [`EqFootnote807`](../EinsteinFormal/Grundlage1916/Statements32.lean) | well-formed reading stated |
| M20 | p. 809 | wrong value | ∂t/∂x + ½∂gT = 0 for ∂t/∂x = ½∂gT | [`EqRow809Printed`](../EinsteinFormal/Grundlage1916/Statements34.lean) | printed form shown false |
| M21 | p. 811 | ill-formed | (58a): g_μβ for g_νβ | [`Eq58a`](../EinsteinFormal/Grundlage1916/Statements35.lean) | well-formed reading stated |
| M23 | p. 812 | wrong value | (60): ∂x_ϱ for ∂x_σ | [`Eq60`](../EinsteinFormal/Grundlage1916/Statements36.lean) | corrected form stated |
| M24 | p. 813 | notation | (62): q^νβ for g^νβ | [`Eq63`](../EinsteinFormal/Grundlage1916/Statements36.lean) | intended symbol used |
| M25 | p. 813 | notation | an italic h_x for 𝔥_x | [`Eq63a`](../EinsteinFormal/Grundlage1916/Statements36.lean) | intended symbol used |
| M26 | p. 815 | wrong value | ∂g_στ for ∂g_ϱτ | [`row815P_unrepairable`](../EinsteinFormal/Grundlage1916/Proofs36.lean) | printed form shown false |
| M27 | p. 816 | wrong value | v: dx₄ unsquared in three denominators | [`EqVPrinted816`](../EinsteinFormal/Grundlage1916/Statements37.lean) | corrected form stated; printed form shown false |
| M28 | p. 819 | wrong value | (70a): α = ϰM/8π for ϰM/4π | [`EqAlpha70a`](../EinsteinFormal/Grundlage1916/Statements38.lean) | corrected form stated |
| M29 | p. 819 | notation | 'ϱ = σ oder ϱ σ': no ≠ | [`Eq70`](../EinsteinFormal/Grundlage1916/Statements38.lean) | intended symbol used |
| M31 | p. 821 | notation | '− dγ/∂n': d for ∂ | [`Eq74`](../EinsteinFormal/Grundlage1916/Statements38.lean) | intended symbol used |
| M32 | p. 822 | wrong value | the γ row: + for − in its last member | [`EqGamma822`](../EinsteinFormal/Grundlage1916/Statements38.lean) | corrected form stated |
| S1 | p. 784 | false as stated | last sentence of § 6: 'Symmetrische' for 'antisymmetrische' | [`printed_symmetric_rank5_false`](../EinsteinFormal/Grundlage1916/Proofs22.lean) | printed claim shown false |
| S10 | p. 804 | false as stated | the footnote's second sentence false at λ = −¼ | [`EqFootnoteLam`](../EinsteinFormal/Grundlage1916/Statements30.lean) | printed claim shown false |

### Deviations

| # | Location | Kind | Finding | Lean | Effect |
|---|---|---|---|---|---|
| M6 | p. 794 | notation, no change of value | the product term ∂ψ/∂x_μ ∂φ/∂x_ν makes the sum the transpose of the array named; both are tensors and the conclusion holds | [`EqPsiPhi`](../EinsteinFormal/Grundlage1916/Statements26.lean), [`Eq24`](../EinsteinFormal/Grundlage1916/Statements26.lean), [`Eq26`](../EinsteinFormal/Grundlage1916/Statements26.lean) | product rule and transpose relation stated; the printed sum and the array named differ at ψ = x₁, φ = x₂; the tensor laws of (24) and (26) stated |
| S2 | p. 788 | convention unstated | √g′ = \|∂x_μ/∂x′_σ\|√g with the signed determinant: true for orientation-preserving changes; a reflection needs its absolute value | [`Eq788SqrtLaw`](../EinsteinFormal/Grundlage1916/Statements24.lean) | absolute-value law stated; the signed law refuted (an invertible J for which it fails exists) |
| S3 | p. 789 | convention unstated | 'nur Substitutionen von der Determinante 1' | [`Eq19Reflection`](../EinsteinFormal/Grundlage1916/Statements24.lean) | a substitution with det J = −1 keeping −g = 1 exhibited |
| S4 | p. 787 | premise stated elsewhere | 'Unterdeterminante' without the sign of its place; (16) right after fixes it | [`Eq16UnsignedMinor`](../EinsteinFormal/Grundlage1916/Statements24.lean) | literal reading shown false |
| S5 | p. 790 | wording | 'Extremum' for a stationary value | [`stationary_not_extremum`](../EinsteinFormal/Grundlage1916/Proofs25.lean) | a stationary line with longer and shorter neighbours exhibited |
| S6 | p. 791 | premise stated elsewhere | 'nicht ds = 0' named two displays after it is first needed | [`EqNullNotStationary`](../EinsteinFormal/Grundlage1916/Statements25.lean) | premise shown necessary |
| S7 | p. 793 | convention unstated | 'frei wählbarem Verhältnis der Komponenten' too broad for real ds | [`EqDirectionsControl`](../EinsteinFormal/Grundlage1916/Statements26.lean), [`unit_direction_iff`](../EinsteinFormal/Grundlage1916/Proofs26.lean) | directions with real ds/dλ = 1 characterized as the timelike ones (flat metric); e₁ excluded |
| S8 | p. 795 | wording | the footnote's factor order against its array | [`EqFootnote`](../EinsteinFormal/Grundlage1916/Statements26.lean) | contextual reading stated |
| S9 | p. 800 | wording | 'nicht Konstanten sein' for every new system | [`EqFlatNecessary`](../EinsteinFormal/Grundlage1916/Statements28.lean) | contextual reading stated |
| S11 | pp. 803–804 | premise stated elsewhere | 'keinen Tensor zweiten Ranges' omits c g_μν; p. 803's condition (constant g a solution) excludes it | [`EqCosmoTerm`](../EinsteinFormal/Grundlage1916/Statements30.lean) | literal reading shown false |
| S12 | p. 807 | wording | 'die Tensorgleichung': the left side of (52) alone is no mixed tensor | [`EqTensorGl`](../EinsteinFormal/Grundlage1916/Statements32.lean) | contextual reading stated |

## Näherungsweise Integration der Feldgleichungen der Gravitation (1916)

*Sitzungsberichte* 1916, 688–696. Lean namespace `Einstein1916.Naeherung`, directory `EinsteinFormal/Naeherung1916`.

### Errata

| # | Location | Kind | Finding | Lean | Effect |
|---|---|---|---|---|---|
| M2 | p. 689 | wrong value | S_μν: ∂ for ∂² and no − before Σ_α | [`S1N`](../EinsteinFormal/Naeherung1916/Defs45.lean), [`EqField689`](../EinsteinFormal/Naeherung1916/Statements45.lean) | corrected form stated |
| M3 | p. 689 | ill-formed | the substituted row: ∂γ′ for ∂²γ′ | [`row689`](../EinsteinFormal/Naeherung1916/Defs45.lean), [`Eq3`](../EinsteinFormal/Naeherung1916/Statements45.lean) | well-formed reading stated |
| M5 | p. 690 | notation | z − z for z − z₀ | not stated in Lean | none (not formalized) |
| M6a | p. 690 | ill-formed | the bracket: no Σ_α; ∂_σα for δ_σα | [`brk690`](../EinsteinFormal/Naeherung1916/Defs45.lean), [`EqEnergy690`](../EinsteinFormal/Naeherung1916/Statements45.lean) | bracket defined with δ_σα; its divergence, with Σ_α, stated in EqEnergy690 |
| M6b | p. 690 | ill-formed | the bracket: ∂x_τ for ∂x_σ in the first factor | [`brk690`](../EinsteinFormal/Naeherung1916/Defs45.lean) | well-formed reading stated |
| M7 | p. 691 | ill-formed | the −4ϰ row: free index μ for σ | [`EqEnergy690`](../EinsteinFormal/Naeherung1916/Statements45.lean) | well-formed reading stated |
| M8 | p. 691 | wrong value | (13): −ϰM/2πr for +ϰM/2πr | [`Eq13`](../EinsteinFormal/Naeherung1916/Statements45.lean) | corrected form stated; printed form shown false |
| M9 | p. 692 | wrong value | (14): the 44 entry | [`Eq14`](../EinsteinFormal/Naeherung1916/Statements45.lean), [`det_printed14`](../EinsteinFormal/Naeherung1916/Proofs45.lean) | corrected form stated; printed form shown false |
| M10 | p. 693 | wrong value | rows d)-f): t₂₂; t₂₃; t₃₃ for t₄₁ | [`EqRows693`](../EinsteinFormal/Naeherung1916/Statements46.lean), [`EqCurrent693`](../EinsteinFormal/Naeherung1916/Statements46.lean) | corrected form stated |
| M11 | p. 693 | wrong value | row e): 1/4ϰ for 1/2ϰ | [`EqRows693`](../EinsteinFormal/Naeherung1916/Statements46.lean) | corrected form stated |
| M13 | p. 695 | wrong value | (23b): ∫ρy² dV for ∫ρyz dV | [`Eq23`](../EinsteinFormal/Naeherung1916/Statements47.lean) | corrected form stated |
| M15 | p. 695 | wrong value | the units sentence: 1/c⁴ for 1/c³ | [`EqUnits695`](../EinsteinFormal/Naeherung1916/Statements47.lean) | corrected form stated |
| S1 | pp. 690–691 | false as stated | the γ′-for-γ error of the energy law (the footnote of 1918 p. 157); with it (18) on p. 693 gives energy to waves that carry none | [`EqEnergy690`](../EinsteinFormal/Naeherung1916/Statements45.lean), [`Eq10`](../EinsteinFormal/Naeherung1916/Statements45.lean), [`witness_t9_conserved`](../EinsteinFormal/Naeherung1916/Proofs45.lean), [`EqErr693`](../EinsteinFormal/Naeherung1916/Statements46.lean), [`Eq18`](../EinsteinFormal/Naeherung1916/Statements46.lean) | printed claim shown false; its consequence for (18) stated |
| S3 | p. 693 | false as stated | 'drei wesentlich verschiedene Wellentypen': by the print's own test (orientation) the six types fall into four classes: a; b and c; d and f; e ('ebenso … d e f' fails for e); three is right as a count of sectors | [`EqTypes693`](../EinsteinFormal/Naeherung1916/Statements46.lean), [`types693_four_classes`](../EinsteinFormal/Naeherung1916/Proofs46.lean) | four classes under rotations proved for nonzero waves; e turns into d − f |
| S4 | p. 695 | false as stated | the mean ⅔ΣJ⃛² is not fixed by its two reasons; the mean of (20) is (7ΣJ⃛² + (ΣJ⃛_αα)²)/15 | [`EqMean695`](../EinsteinFormal/Naeherung1916/Statements47.lean) | printed claim shown false |
| S5 | p. 695 | false as stated | (21) exceeds the total of the true mean unless J⃛ is a multiple of 1: by ϰ/80π[ΣJ⃛² − ⅓(ΣJ⃛_αα)²] (symmetric J⃛; ϰ > 0) | [`EqTotal695`](../EinsteinFormal/Naeherung1916/Statements47.lean) | the difference stated: ϰ/80π times the bracket (symmetric J⃛, R ≠ 0), which is zero only when J⃛ is a multiple of 1; positive otherwise for ϰ > 0 |
| S6 | p. 696 | false as stated | Nachtrag: '√g = 1 leaves only α₂₂; α₃₃; α₂₃' is false: a; b; c survive | [`EqField696`](../EinsteinFormal/Naeherung1916/Statements47.lean), [`EqTen696`](../EinsteinFormal/Naeherung1916/Statements47.lean), [`EqGauge696`](../EinsteinFormal/Naeherung1916/Statements47.lean), [`nachtrag_representative`](../EinsteinFormal/Naeherung1916/Proofs47.lean), [`nachtrag_gauge4`](../EinsteinFormal/Naeherung1916/Proofs47.lean), [`nachtrag_gauge4_conv`](../EinsteinFormal/Naeherung1916/Proofs47.lean), [`no_shift_typE_typDF`](../EinsteinFormal/Naeherung1916/Proofs47.lean), [`lin_shift_controls`](../EinsteinFormal/Naeherung1916/Proofs47.lean) | printed claim shown false; true modulo a, b, c or with α_μ4 = 0 added (both proved) |

### Deviations

| # | Location | Kind | Finding | Lean | Effect |
|---|---|---|---|---|---|
| M4 | p. 690 | notation, no change of value | (9): γ′_νμ for γ′_μν | [`Eq9`](../EinsteinFormal/Naeherung1916/Statements45.lean) | stated for the static homogeneous sphere with γ′_μν; the transposition for a general symmetric source not stated |
| M12 | p. 693 | notation, no change of value | rows b); c): each pair counted once | [`EqRows693`](../EinsteinFormal/Naeherung1916/Statements46.lean) | pair counts made explicit; printed rows hold |

## Hamiltonsches Prinzip und allgemeine Relativitätstheorie (1916)

*Sitzungsberichte* 1916, 1111–1116. Lean namespace `Einstein1916.Hamilton`, directory `EinsteinFormal/Hamilton1916`.

### Errata

| # | Location | Kind | Finding | Lean | Effect |
|---|---|---|---|---|---|
| M1 | p. 1111 | notation | q^μν_στ (= ∂²q^μν/∂x_σ∂x_τ): q for g, twice | [`h2nd`](../EinsteinFormal/Hamilton1916/Defs51.lean), [`Eq2`](../EinsteinFormal/Hamilton1916/Statements51.lean) | intended symbol used |
| M2 | p. 1112 | notation | 'g_μν und q_(σ)': q_(σ) for q_(ϱ) | not stated in Lean | none (not formalized) |
| M4 | p. 1112 | notation | 'die Koeffizienten der q^μν_στ': q for g | [`Eq2`](../EinsteinFormal/Hamilton1916/Statements51.lean) | intended symbol used |
| M6 | p. 1113 | notation | 'nach den q^μν': q for g | not stated in Lean | none (not formalized) |
| M11 | p. 1116 | wrong value | (22): − for + before ½ g^μν_σ 𝔗_μν | [`Eq22`](../EinsteinFormal/Hamilton1916/Statements51b.lean) | corrected form stated; the printed one holds only where g^μν_σ 𝔗_μν = 0 and fails for an explicit field |

### Deviations

None.

## Kosmologische Betrachtungen zur allgemeinen Relativitätstheorie (1917)

*Sitzungsberichte* 1917, 142–152. Lean namespace `Einstein1917.Kosmologie`, directory `EinsteinFormal/Kosmologie1917`.

### Errata

| # | Location | Kind | Finding | Lean | Effect |
|---|---|---|---|---|---|
| M1 | p. 144 | notation | λ_φ for λφ | [`Eq3`](../EinsteinFormal/Kosmologie1917/Statements48.lean) | intended symbol used |
| M6 | p. 152 | wrong value | (15): π short in the last member | [`Eq15`](../EinsteinFormal/Kosmologie1917/Statements50.lean) | corrected form stated; printed form shown false |

### Deviations

| # | Location | Kind | Finding | Lean | Effect |
|---|---|---|---|---|---|
| S1 | pp. 142–143 | premise absent | 'die mittlere Dichte ρ … rascher als 1/r²' read as: a finite limit of φ requires ρr² → 0 (ρ a local mean over stars by footnote 1): true if ρ is nonincreasing beyond some radius; for every nonnegative density a finite limit gives only liminf ρr² = 0; ρr² → 0 is not sufficient for one; for a continuous function ρ the requirement fails (`EqShells143`, `EqShells143Mean`), and it also fails for an explicit discrete system of equal-mass point stars in cubic-lattice shells (`EqStars143`, where the exact discrete cube mean over side `2^(11n)` satisfies ρ̄r² ≥ 1/2 while the 3D discrete Newtonian potential tends to `0` outside excluded balls of radius `2^n` around shell stars and the radial Gauss potential converges to a finite limit at infinity, whereas over wider cubes of side `2^(14n)` the discrete mean times r² tends to 0: footnote 1 does not fix the region size; dynamical equilibrium is not formalized) | [`Eq1`](../EinsteinFormal/Kosmologie1917/Statements48.lean), [`eq1_monotone_necessity`](../EinsteinFormal/Kosmologie1917/Proofs48.lean), [`EqShells143`](../EinsteinFormal/Kosmologie1917/Statements59.lean), [`EqShells143Mean`](../EinsteinFormal/Kosmologie1917/Statements59b.lean), [`eqMean_wide_ball`](../EinsteinFormal/Kosmologie1917/Proofs59b.lean), [`EqStars143`](../EinsteinFormal/Kosmologie1917/Statements59c.lean) | for φ to have a finite limit: ρr² → 0 proved necessary for nonnegative densities nonincreasing beyond some radius, liminf ρr² = 0 for every nonnegative density; non-sufficiency proved; refuted for continuous densities (`EqShells143`, `EqShells143Mean`) and for an explicit discrete system of equal-mass point stars (`EqStars143`, exact discrete cube average on side `2^(11n)` gives ρ̄r² ≥ 1/2 while the 3D discrete Newtonian potential tends to 0 outside balls of radius `2^n` and the radial Gauss potential has a finite limit; wider cubes of side `2^(14n)` give ρ̄r² → 0); dynamical equilibrium of the stars is not formalized |
| S2 | p. 149 | wording | 'nur dann in Ruhe' holds for a region; not a particle | [`EqMotion149`](../EinsteinFormal/Kosmologie1917/Statements49.lean), [`rest_point_not_region`](../EinsteinFormal/Kosmologie1917/Proofs49.lean) | regional reading proved; one resting particle does not force it |
| S3 | p. 149 | convention unstated | (8) is not implied by x₄-independence | [`Eq8`](../EinsteinFormal/Kosmologie1917/Statements49.lean), [`shear_stationary`](../EinsteinFormal/Kosmologie1917/Proofs49.lean) | time-reversal criterion stated; x₄-independence alone shown insufficient |
| S4 | p. 149 | derivation omitted | constant curvature: no argument printed | not stated in Lean | none: the inference is not formalized; constant curvature is computed for the chosen metric in [`EqCurv150`](../EinsteinFormal/Kosmologie1917/Statements49.lean) |
| S5 | p. 149 | premise absent | 'ein sphärischer Raum': the elliptic space (antipodal points identified) has the same metric (11); the sphere needs simple connectedness (not stated); (15) uses the sphere's volume 2π²R³ | [`Eq11`](../EinsteinFormal/Kosmologie1917/Statements49.lean), [`EqEllipticQuotient149`](../EinsteinFormal/Kosmologie1917/Statements59d.lean), [`EqEllipticVolume152`](../EinsteinFormal/Kosmologie1917/Statements59d.lean) | 2-to-1 antipodal quotient `S³ → ℝP³` (continuous projection, compactness), antipodal invariance of `(11)`, non-null-homotopic half-meridian loop, and hemisphere coordinate volume `π²R³` vs `2π²R³` stated (global Riemannian quotient measure not formalized) |
| S6 | p. 151 | wording | 'so müßten wir wohl schließen' excludes only the static ansatz | [`Eq13`](../EinsteinFormal/Kosmologie1917/Statements50.lean) | stated for the static ansatz; the broader inference not formalized |
| S7 | p. 152 | wording | 'auch dann resultiert' (λ = 0): the spatial rows of the static ansatz give it (its 44 row then forces ϰρ = 0); a flat dust solution of (13) has none | [`EqEnd152`](../EinsteinFormal/Kosmologie1917/Statements50.lean) | static ansatz, λ = 0: the spatial rows give 1/R² = ϰρ/4 and the 44 row forces ϰρ = 0; outside it a flat dust solution of (13), ρ > 0 for ϰ > 0 |
| S8 | pp. 144, 151 | wording | 'vollkommen analog' holds in purpose (for ϰ > 0 and λ > 0 a uniform static dust solution exists on the ball) and not as a constant-field analogy: (2) has the constant solution (3) for λ ≠ 0; with uniform dust (13a) holds in the flat metric only for λ = ρ = 0 (ϰ ≠ 0) | [`Eq13a`](../EinsteinFormal/Kosmologie1917/Statements50.lean), [`flat_source_witness`](../EinsteinFormal/Kosmologie1917/Proofs50.lean), [`Eq3`](../EinsteinFormal/Kosmologie1917/Statements48.lean), [`EqEnd152`](../EinsteinFormal/Kosmologie1917/Statements50.lean) | for ϰ ≠ 0 the flat metric with uniform dust solves (13a) only for λ = ρ = 0, and a constant stressed source for every λ; (3) solves (2) for λ ≠ 0; a uniform static dust solution of (13a) on the ball for ϰ, λ > 0 |

## Über Gravitationswellen (1918)

*Sitzungsberichte* 1918, 154–167. Lean namespace `Einstein1918.Gravitationswellen`, directory `EinsteinFormal/Gravitationswellen1918`.

### Errata

| # | Location | Kind | Finding | Lean | Effect |
|---|---|---|---|---|---|
| M1 | p. 157 | notation | 𝔱_μ without the upper σ | [`EqEnergy157`](../EinsteinFormal/Gravitationswellen1918/Statements40.lean) | intended symbol used |
| M2 | p. 157 | ill-formed | no Σ_λ before ½(∂γ′/∂x_λ)² in the last row; the term before it prints Σ_αβλ and (9) prints Σ_λ | [`brk157`](../EinsteinFormal/Gravitationswellen1918/Defs40.lean), [`Eq8`](../EinsteinFormal/Gravitationswellen1918/Statements40.lean), [`brk157lit`](../EinsteinFormal/Gravitationswellen1918/Defs40.lean), [`hW157`](../EinsteinFormal/Gravitationswellen1918/Defs40.lean), [`eq8_iii_gauge`](../EinsteinFormal/Gravitationswellen1918/Proofs40.lean) | summed form stated; the single-λ reading refuted |
| M3 | p. 159 | ill-formed | δ_ϱσ for δ_μσ | [`Eq159`](../EinsteinFormal/Gravitationswellen1918/Statements40.lean) | well-formed reading stated |
| M4 | p. 160 | notation | γ¹ for γ′ and '(15)' for '(14) und (15)' | [`wave14`](../EinsteinFormal/Gravitationswellen1918/Defs41.lean), [`Eq16`](../EinsteinFormal/Gravitationswellen1918/Statements41.lean) | intended symbol used |
| M5 | p. 160 | wrong value | (16): 1/4ϰ for 1/2ϰ | [`Eq16`](../EinsteinFormal/Gravitationswellen1918/Statements41.lean), [`once_not_bracket`](../EinsteinFormal/Gravitationswellen1918/Proofs43.lean) | corrected form stated; printed form shown false |
| M6 | p. 161 | wrong value | (20): iλ₂ for iλ₁ | [`Eq20`](../EinsteinFormal/Gravitationswellen1918/Statements41.lean), [`Eq21`](../EinsteinFormal/Gravitationswellen1918/Statements41.lean) | corrected array stated; the printed one agrees only where λ₁ = λ₂ |
| M7 | p. 162 | notation | '2₀' for z₀ | [`EqFar162`](../EinsteinFormal/Gravitationswellen1918/Statements42.lean), [`far7a`](../EinsteinFormal/Gravitationswellen1918/Defs42.lean) | intended symbol used |
| M8 | p. 162 | notation | '= σ' for 0 in both momentum rows | [`EqMom162`](../EinsteinFormal/Gravitationswellen1918/Statements42.lean) | intended symbol used |
| M9 | p. 162 | notation | ∂z₃ for ∂x₃ | [`EqMom162`](../EinsteinFormal/Gravitationswellen1918/Statements42.lean) | intended symbol used |
| M10 | p. 163 | wrong value | (27): 64π²R² for 32π²R² | [`Eq27`](../EinsteinFormal/Gravitationswellen1918/Statements42.lean) | corrected form stated; the printed one holds only where the bracket vanishes |
| M11 | p. 164 | notation | (28): the first Σ without index | [`Eq28`](../EinsteinFormal/Gravitationswellen1918/Statements42.lean), [`S28`](../EinsteinFormal/Gravitationswellen1918/Defs42.lean) | intended symbol used |
| M12a | p. 164 | wrong value | (30): 80π for 40π | [`Eq29`](../EinsteinFormal/Gravitationswellen1918/Statements42.lean), [`Eq30`](../EinsteinFormal/Gravitationswellen1918/Statements42.lean) | printed and corrected forms both derived |
| M12b | p. 164 | wrong value | (29): √ϰ/8πR for √(2ϰ)/8πR | [`Eq29`](../EinsteinFormal/Gravitationswellen1918/Statements42.lean), [`Eq30`](../EinsteinFormal/Gravitationswellen1918/Statements42.lean) | printed and corrected forms both derived |
| M13 | p. 166 | notation | (36): 𝔱^3_43 for 𝔱_4^3 | [`Eq36`](../EinsteinFormal/Gravitationswellen1918/Statements44.lean) | intended symbol used |

### Deviations

| # | Location | Kind | Finding | Lean | Effect |
|---|---|---|---|---|---|
| S1 | p. 156 | wording | 'vier willkürlich vorgeschriebenen Beziehungen' read literally | [`four_relations_not_free`](../EinsteinFormal/Gravitationswellen1918/Proofs39.lean), [`Eq5`](../EinsteinFormal/Gravitationswellen1918/Statements39.lean) | literal reading shown false |
| S2 | p. 160 | premise stated elsewhere | 'reelle Konstanten' literally false; consistent under p. 158's convention | [`EqReal160`](../EinsteinFormal/Gravitationswellen1918/Statements41.lean) | premise stated at the step |
| S3 | p. 167 | premise absent | 'Verlust an materieller Energie' as a rate needs the field energy's rate of change small; small field energy does not give it | [`EqLoss167`](../EinsteinFormal/Gravitationswellen1918/Statements44.lean), [`loss_witness`](../EinsteinFormal/Gravitationswellen1918/Proofs44.lean) | flux over an interval equals the loss of total energy; with field energy ≤ η × material energy at both ends the material loss is within η(‖E_m(s₀)‖ + ‖E_m(s₁)‖); the rate claim fails for conserved arrays not shown to come from a metric |
| S4 | p. 167 | premise absent | '(im Gegensatz zu den Gleichungen (35))' needs total energy ≠ 0 | [`EqNichts167`](../EinsteinFormal/Gravitationswellen1918/Statements44.lean), [`vanish35_zero_energy`](../EinsteinFormal/Gravitationswellen1918/Proofs44.lean), [`dissolving_violates35`](../EinsteinFormal/Gravitationswellen1918/Proofs44.lean) | under (35) vanishing forces zero total energy; zero-energy conserved arrays given (not from a metric) |

## Prinzipielles zur allgemeinen Relativitätstheorie (1918)

*Annalen der Physik* (4) 55 (1918), 241–244. Lean namespace `Einstein1918.Prinzipielles`, directory `EinsteinFormal/Prinzipielles1918`.

### Errata

| # | Location | Kind | Finding | Lean | Effect |
|---|---|---|---|---|---|
| S1 | p. 243 | false as stated | 'singularitätenfreies Raum-Zeit-Kontinuum … scheint es nach (2) nicht zu geben': de Sitter's world, regular at every point of ℝ⁴, solves (2) with T_μν = 0 and λ = 3/R² | [`EqVac243`](../EinsteinFormal/Prinzipielles1918/Statements57.lean) | printed claim shown false: a regular solution of (2) with T_μν = 0 on all of ℝ⁴, for every λ > 0 |

### Deviations

| # | Location | Kind | Finding | Lean | Effect |
|---|---|---|---|---|---|
| S2 | pp. 243–244 | wording | 'müssen die Gleichungen (1) durch ein Zusatzglied … ergänzt werden' rests on a density constant in time, a static world, which 'nahezu konstante Größe in der Welt' can be read to state; a flat dust world with density the same along each slice x₄ = const solves (1) | [`EqMuss244`](../EinsteinFormal/Prinzipielles1918/Statements57.lean), [`field1_gE_false`](../EinsteinFormal/Prinzipielles1918/Proofs57b.lean), [`rhoDust_lt`](../EinsteinFormal/Prinzipielles1918/Proofs57b.lean) | for the static ansatz of 1917 (1) holds at no point; a flat dust solution of (1) without the λ-term, density positive and the same on each slice x₄ = const, falling in time |

## Kritisches zu einer von Hrn. de Sitter gegebenen Lösung der Gravitationsgleichungen (1918)

*Sitzungsberichte* 1918, 270–272. Lean namespace `Einstein1918.DeSitter`, directory `EinsteinFormal/DeSitter1918`.

### Errata

| # | Location | Kind | Finding | Lean | Effect |
|---|---|---|---|---|---|
| M1 | p. 270 | notation | (2) and p. 271 write the third coordinate Θ (dΘ² in (2)), the line after (2) names it θ: one coordinate | [`Eq2`](../EinsteinFormal/DeSitter1918/Statements56.lean) | one coordinate stated |
| M2 | p. 271 | wrong value | g = −R⁴ sin⁴(r/R) sin²ψ cos²(r/R) lacks the factor c² that (2) gives; for c ≠ 0 the zeros are the same | [`EqDet271`](../EinsteinFormal/DeSitter1918/Statements56.lean) | corrected form stated; the printed one holds only where c² = 1 or g = 0 |
| S1 | pp. 271–272 | false as stated | 'Bis zum Beweise des Gegenteils … eine echte Singularität … bei keiner Wahl der Koordinaten': at every point of r = πR/2 another chart is regular, and for ϰ ≠ 0 (1) with λ = 3/R² holds there for T = 0 only; so also p. 272's matter on the surface | [`EqEcht`](../EinsteinFormal/DeSitter1918/Statements56.lean), [`eqEcht_surface`](../EinsteinFormal/DeSitter1918/Proofs56b.lean) | printed claim shown false: a regular chart at every point of the surface (cos ψ ≠ 0 in the statement, the remaining points by a further theorem), where (1) holds, for ϰ ≠ 0, only with T = 0 |

### Deviations

None.

## Der Energiesatz in der allgemeinen Relativitätstheorie (1918)

*Sitzungsberichte* 1918, 448–459. Lean namespace `Einstein1918.Energiesatz`, directory `EinsteinFormal/Energiesatz1918`.

### Errata

| # | Location | Kind | Finding | Lean | Effect |
|---|---|---|---|---|---|
| M3 | p. 456 | notation | (17): '(𝔗^ν_o =)', the lower index a round o for σ | [`Eq17`](../EinsteinFormal/Energiesatz1918/Statements52.lean) | intended symbol used |
| M7 | p. 458 | wrong value | (24): 𝔉₃ cos nx₂ for 𝔉₃ cos nx₃ | [`Eq24`](../EinsteinFormal/Energiesatz1918/Statements54.lean), [`Eq24pr`](../EinsteinFormal/Energiesatz1918/Statements54.lean) | corrected form stated; printed form shown false |
| S6 | p. 459 | false as stated | 'Auch bei dieser Koordinatenwahl trägt das Gravitationsfeld … nichts zur Energie der Welt bei': in the Nachtrag's chart J₄ = 0, and the field's share is −ρ₀V (−(3/2)ρ₀V without the λ-term) | [`NachLast459`](../EinsteinFormal/Energiesatz1918/Statements52.lean), [`EqNachE459`](../EinsteinFormal/Energiesatz1918/Statements52.lean) | printed claim shown false in the Nachtrag's chart, with J₄ the integral of 𝔘⁴₄ over that chart |

### Deviations

| # | Location | Kind | Finding | Lean | Effect |
|---|---|---|---|---|---|
| S1 | p. 451 | derivation omitted | 'es läßt sich nach den Methoden der speziellen Relativitätstheorie dartun, daß (J_σ) ein Vierervektor ist': asserted without the derivation (p. 457 refers to it as proved) | [`EqVec451`](../EinsteinFormal/Energiesatz1918/Statements55.lean) | proved for a conserved C¹ array that vanishes where r > R + c|t| (some R, 0 ≤ c < 1) and Lorentz transformations keeping the direction of time; that the complex of § 2 is such an array is not stated |
| S2 | p. 451 | convention unstated | (6) J_σ = E₀ dx_σ/ds holds with the velocity lowered by the Galilean g_σα; with the components dx_i/ds as they stand it holds for i = 1, 2, 3 only where E₀ dx_i/ds = 0 | [`Eq6`](../EinsteinFormal/Energiesatz1918/Statements55.lean) | lowered form stated; with the components as they stand J′_i = E₀u′_i holds only where E₀u′_i = 0; a conserved array and a Lorentz transformation with E₀u′₁ ≠ 0 exhibited (the array is not derived from a metric) |
| S3 | p. 455 | premise stated elsewhere | 'der Wert der Gesamtenergie ist … von der Koordinatenwahl unabhängig', read chart by chart, fails for the world of § 4: two charts that both meet the »Randbedingung« give J₄ = ρ₀V and 0; footnote 2 of p. 453 states the condition, one »Randbedingung«-preserving transition | [`Eq453main`](../EinsteinFormal/Energiesatz1918/Statements53.lean), [`EqFn453`](../EinsteinFormal/Energiesatz1918/Statements53.lean) | chart-by-chart reading shown false (J₄ = ρ₀V and 0); footnote 2's transition form stated |
| S4 | p. 457 | wording | 'Die Gravitation liefert also … keinen Beitrag': true with the λ-term counted with the field, as (16) counts it; (𝔱⁴₄)₂ alone gives −½ρ₀V | [`Eq21`](../EinsteinFormal/Energiesatz1918/Statements52.lean) | contextual reading stated: with the λ-term in 𝔱 the field gives 0, (𝔱⁴₄)₂ alone −½ρ₀V |
| S5 | p. 458 | premise stated elsewhere | 'sie liefert mit Rücksicht auf (22) den Wert −M': (22) displays g₄₄ only; the value uses the spatial components as well, those of the field of a mass point, which the sentence before (22) names: g₁₁ = g₂₂ = g₃₃ = −1 − ϰM/4πr in the first approximation ((11a) of Über Gravitationswellen) | [`EqSurf25`](../EinsteinFormal/Energiesatz1918/Statements54.lean) | for ϰ, M > 0: −M computed as the limit over cubes for the mass-point field of (11a); with (22) and Galilean spatial components every 𝔉_α is 0 where r > ϰM/4π |

## Über die Krümmung des Raumes & Bemerkung / Notiz (1922–1923)

A. Friedmann, *Zeitschrift für Physik* **10** (1922), 377–386; A. Einstein, *Bemerkung zu der Arbeit von A. Friedmann „Über die Krümmung des Raumes“*, *Zeitschrift für Physik* **11** (1922), 326; A. Einstein, *Notiz zu der Arbeit von A. Friedmann „Über die Krümmung des Raumes“*, *Zeitschrift für Physik* **16** (1923), 228. Lean namespace `Einstein1922.Friedmann`, directory `EinsteinFormal/Friedmann1922`.

### Errata

| # | Location | Kind | Finding | Lean | Effect |
|---|---|---|---|---|---|
| S1 | Z. Phys. 11 (1922), p. 326 | false as stated | Einstein argues that the vanishing divergence `Div T = 0` applied to Friedmann's comoving dust tensor forces `∂ρ/∂x₄ = 0` and hence a static universe `R'(t) = 0`, declaring Friedmann's non-stationary solutions suspect (*„Die in der zitierten Arbeit enthaltenen Resultate bezüglich einer nichtstationären Welt schienen mir verdächtig“*); retracted by Einstein in Z. Phys. 16 (1923), p. 228 | [`EqEinstein1922Error`](../EinsteinFormal/Friedmann1922/Statements60.lean), [`EqFriedmannConservation`](../EinsteinFormal/Friedmann1922/Statements60.lean), [`EqFriedmannFieldEquations`](../EinsteinFormal/Friedmann1922/Statements60.lean) | `EqFriedmannConservation` proves `∇_μ T^μ_3 = ρ' + 3(R'/R)ρ = (ρR³)'/R³` (comoving mass conservation, not `ρ' = 0`); `EqEinstein1922Error` exhibited an expanding positive-density closed universe `(R, ρ)` for every `κ > 0` and `λ ∈ ℝ` with `R'(0) ≠ 0` and `ρ'(0) ≠ 0` solving all 16 field equations and `∇_μ T^μ_ν = 0`, so Einstein's 1922 claim is shown false |

## How the Lean proofs differ from the papers

The Lean proofs do not follow the papers' derivations step by step. Each displayed equation is a separate statement
whose hypotheses are explicit: smoothness of the fields, the open set on which they are defined, a nonzero determinant,
the range of a parameter. Conventions the papers leave tacit, such as summation over repeated indices and the index
order of a sum, are written out. These hypotheses are explained in each statement's docstring and are not listed here
one by one; only differences from the printed text that the print gets wrong, or states elsewhere or not at all, are
listed above. Where a paper works to first order and says so, the Lean statement gives the first-order form (the value
where the field vanishes plus the parameter times the derivative there, or an explicit error bound); these readings are
not listed either. The proofs use Mathlib's analysis and linear algebra on `Fin 4 → ℝ`; a statement about a field holds
for every field satisfying its hypotheses, and a statement that a printed formula is false gives one explicit field or
value at which it fails.

## Scope

Stated in Lean: the displayed equations of the twenty-four works, and the prose claims named in the docstrings, 661
statements in all (listed in [`STATEMENTS.md`](../STATEMENTS.md)) plus the theorems of
[`EinsteinFormal/Traegheit1905.lean`](../EinsteinFormal/Traegheit1905.lean). Not stated: the physics the equations are
meant to describe (Lean proves the mathematics only), and the entries marked "not stated in Lean" above.

## Changes since release v1.0

Release v1.1 adds the five papers marked † in the table above. For the other ten papers this record differs from the
record of release v1.0 in five entries; no Lean file of those papers changed.

- *Zur Elektrodynamik bewegter Körper*, p. 919: the entry on the definition of the two masses (mass × acceleration in
  the system at rest = force in the system moving with the electron) is withdrawn. The print states that convention
  in the sentence itself and adds that another definition gives other values, and the Lean statement `Eq919Mass`
  states the print, so there is no departure to list.
- The same paper, p. 909, M2: listed as notation, where v1.0 had wrong value. The three rows are true of φ, since
  φ(v) = 1; the argument needs them of ψ.
- *Die Grundlage*, (46), M14: listed as ill-formed, where v1.0 had wrong value. The print has ν three times and μ
  once, which the summation convention does not read.
- *Die Grundlage*, S12: "die Tensorgleichung" is on p. 807; v1.0 gave p. 808.
- *Kosmologische Betrachtungen*, S1: reworded and listed as premise absent, where v1.0 had wording. Footnote 1 makes
  ρ a local mean density, so the mean density inside the radius r is not a reading of the sentence.

## Changes since release v1.1

Release v1.2 adds two statements on one sentence of *Kosmologische Betrachtungen* (pp. 142–143, "rascher als 1/r²"),
`EqShells143` and `EqShells143Mean`, with their definitions and proofs (six new files, and two import lines in
`EinsteinFormal.lean`). No other Lean file changed. Two entries of this record changed:

- *Kosmologische Betrachtungen*, S1: the finding and the effect now name what the two statements and
  `eqMean_wide_ball` show. Read for a continuous function ρ, "a finite limit of φ requires ρr² → 0" is false as
  stated: each statement gives a positive continuous density with φ finite at infinity for which ρr² does not tend
  to 0. For the second density ρ(s)s² ≥ 1/10 holds at every radius s within r^(3/4) of shell radii r at arbitrarily
  large r, while its mean over balls of radius r^(19/20), times r², tends to 0 (`eqMean_wide_ball`); footnote 1
  does not fix the size of the region of the mean. The entry stays premise absent for another reason: the ρ of the
  passage is a mean over stars, no system of stars is formalized, and these densities are not shown to be the mean
  of one, so the refuting case is not shown to be one that the passage covers. A density nonincreasing beyond some
  radius is a premise that completes the argument.
- *Zur allgemeinen Relativitätstheorie* (4 November 1915), M3: the entry now gives both pages, 782 and 783, and
  names the second place ("so verschwindet K_ν", p. 783).

## Changes since release v1.2

Release v1.2.1 changes no Lean file, and adds or withdraws no entry. It corrects wording in this record:

- *Kritisches zu einer von Hrn. de Sitter gegebenen Lösung*, M2: "the zeros are the same" holds for c ≠ 0, as in
  `EqDet271`.
- The same paper, S1: (1) with λ = 3/R² holds on the surface for T = 0 only when ϰ ≠ 0, as in `EqEcht`.
- The opening section: an entry means that the Lean statement of the passage is not the printed text, or that the
  passage is not stated in Lean.
- The section on release v1.2 above: it now names the two import lines in `EinsteinFormal.lean` that the release
  added besides its six new files.

## Changes since release v1.2.1

Release v1.3.0 adds 18 strictly proof-isolated `Prop` statements (bringing the corpus from 602 to 620 `Prop`
statements + 9 `Traegheit1905` theorems = 629 targets), four reusable GR core modules (`EinsteinFormal/Core/`),
and one new historical erratum (bringing the catalogue to 102 errata and 45 deviations):

- **Discrete point-star system for 1917 S1 (`Kosmologie1917` leg `59c`, 1 statement):** adds `EqStars143`
  (`Defs59c.lean`, `Statements59c.lean`, `Proofs59c.lean`), an explicit countable configuration of equal-mass point
  stars in cubic-lattice shells refuting the `ρr² → 0` decay claim at the discrete footnote-1 level on cubes of side
  `2^(11n)` while satisfying `ρ̄r² → 0` on wider cubes of side `2^(14n)`.

- **Phase 3 mathematical gap closures (9 statements):**
  - `Nov1915` leg `20b` (`PlanarMotion`, `HalfOrbitUnique`, `GlobalOrbitExists`): proves central-force planarity,
    uniqueness of the perihelion–aphelion orbit arc, and global `2L`-periodic continuation across all revolutions.
  - `Grundlage1916` leg `29b` (`EqGeodesicInDirection`, `Eq25RouteUnconditional`, `EqNoRelationsDiffeo`): proves
    globally `C²` local geodesic existence in every timelike direction, an unconditional geodesic route to `(25)`,
    and a genuine local diffeomorphism (`OpenPartialHomeomorph` with `C^∞` inverse) upgrading `EqNoRelations`.
  - `Grundlage1916` leg `38b` (`EqSphericalWave`, `EqBallPotIntegral`, `EqRetardedBallPot`): derives `ballPot` from
    the genuine 3D Lebesgue integral (Newton's Shell Theorem) and proves the exact 3D Kirchhoff retarded-potential
    integral solves the wave equation `(Δ − ∂²/∂t²) u = g(t)` inside the ball and `0` outside.
- **Phase 4 reusable GR core & Mathlib manifold bridge (`EinsteinFormal/Core/`):** `CoordinateGR`, `LinearizedGR`,
  `ManifoldBridge` (bridging Einstein's `(11)` chart-overlap transformation law and `ds²/dλ²` to Mathlib's
  `IsManifold`, `TangentSpace`, and `mfderiv`), and `PaperBridge`.
- **Phase 5 Friedmann (1922) & Einstein (1922–1923) exchange (`Friedmann1922`, leg 60, 8 statements):** derives
  Friedmann's `(4)` and `(5)` from all 16 cosmological field equations for closed FLRW spacetime, proves exact
  covariant conservation `∇_μ T^μ_3 = (ρR³)'/R³`, recovers Einstein's 1917 static universe, de Sitter's closed
  slicing, and Friedmann's `λ = 0` cycloid, and exhibits a formal counterexample (`EqEinstein1922Error`, erratum S1)
  refuting Einstein's published 1922 *Bemerkung* claim and confirming his 1923 *Notiz* retraction.

## Changes since release v1.3.0

Release v1.4.0 adds 25 strictly proof-isolated `Prop` statements across seven new legs (bringing the corpus from
620 to 645 `Prop` statements + 9 `Traegheit1905` theorems = 654 targets across 20 historical works, 1905–1927),
closes three major remaining mathematical depth gaps, and completes all four of Einstein's 1905 *Annus Mirabilis*
papers while keeping the errata ledger unchanged at 102 errata and 45 deviations:

- **Riemann flatness sufficiency (`Grundlage1916` leg `28b`, 2 statements):** proves `EqFlatParallelFrame` and
  `EqFlatSufficient` (*Die Grundlage* § 12, p. 799 fn. 1): vanishing Riemann tensor `B43 = 0` on a star-shaped
  open neighborhood implies local existence of a `C²` parallel frame and a local diffeomorphism pulling back the
  metric to a constant tensor (via Frobenius integrability / Picard–Lindelöf iteration).
- **Spherical vs. elliptic 3-space topology (`Kosmologie1917` leg `59d`, 2 statements):** proves
  `EqEllipticQuotient149` and `EqEllipticVolume152` (*Kosmologie* § 5): constructs the free antipodal `ℤ/2ℤ`
  quotient `S³ → ℝP³`, proves it is a 2-to-1 local isometry, and proves the exact elliptic spatial volume
  `π² R³ = ½ (2 π² R³)`.
- **Integral variational Euler–Lagrange derivations (`Hamilton1916` leg `51c`, 2 statements):** proves
  `EqEulerLagrangeIntegral` and `EqHamiltonIntegralGstar` (*Hamiltonsches Prinzip* 1916): derives Euler–Lagrange
  and Einstein's `(2)` / `(6)` field equations from genuine 4D Lebesgue integration over compactly supported
  variations `δ ∫ G* dτ = 0` via the fundamental lemma of the calculus of variations.
- **Schwarzschild (1916) exterior and interior solutions (`Schwarzschild1916` legs `61`–`62`, 7 statements):**
  formalizes both Schwarzschild (1916) papers over `Core.CoordinateGR`: 16-component exterior vacuum solution,
  unimodular auxiliary coordinate transform, exact Kretschmann scalar `K = 12 α²/r⁶`, incompressible-fluid
  interior solution, `C¹` boundary junction matching at `r = R_a`, and the Schwarzschild/Buchdahl compactness bound
  `R_a > (9/8) α` with central pressure blow-up `p(0) → +∞` as `R_a²/R_c² → (8/9)⁻`.
- **Lemaître (1927) expanding universe & redshift (`Lemaitre1927` leg `63`, 5 statements):** formalizes Lemaître's
  pressure-coupled closed FLRW field equations, adiabatic energy conservation `d(ρR³)/dt + p d(R³)/dt = 0`, exact
  null-geodesic cosmological redshift `1 + z = R(t₀)/R(t_e)`, nonlinear and linearized instability of Einstein's
  static universe, and the small-distance Hubble–Lemaître law `z / d → R'(t₀)/R(t₀)`.
- **1905 *Annus Mirabilis* completion (`Lichtquanten1905` leg `64` and `Brownsche1905` leg `65`, 7 statements):**
  formalizes the photoelectric / light-quantum paper (Rayleigh–Jeans UV divergence, Wien radiation entropy &
  ideal-gas volume equivalence, Stokes fluorescence rule, photoelectric stopping potential & universal slope) and
  the Brownian motion paper (Stokes–Einstein relation `D = (RT/N)/(6πkP)`, 1D Gaussian diffusion PDE, and exact
  Lebesgue Gaussian normalization `∫ f = n` and mean-squared displacement `⟨x²⟩ = 2Dt`).

## Changes since release v1.4.0

Release v1.5.0 adds 6 strictly proof-isolated `Prop` statements across two deep black-hole legs (bringing the corpus
from 645 to 651 `Prop` statements + 9 `Traegheit1905` theorems = 660 targets across 21 historical works, 1905–1927),
adds a stdlib-only multi-provider LLM/agent evaluation harness (`scripts/eval_llm.py`), and polishes the monochrome
explorer UI while keeping the errata ledger unchanged at 102 errata and 45 deviations:

- **Eddington–Finkelstein (1924) & Kruskal–Szekeres (1960) black-hole horizons (`Schwarzschild1916` leg `61b`, 3
  statements):** proves `EqEddingtonFinkelsteinRegular` (smooth determinant `−r⁴ sin² θ ≠ 0`, exact inverse,
  coordinate pullback from `gSchw` on `r > α`, and all 16 vacuum Einstein equations directly across `r = α`),
  `EqHorizonTrappedSurface` (outgoing null rays `dr/dv = ½(1 − α/r)` freeze at `r = α` and point inward for
  `0 < r < α`, every causal vector inside `r < α` has `dr/dv < 0`, and radial free fall from rest crosses `r = α`
  to `r = 0` in finite proper time `Δτ = (2/3) α`), and `EqKruskalSzekeres` (unique smooth radius on `X² − T² > −1`,
  strictly positive conformal factor `F(α) = 4 α² e⁻¹`, and exact Jacobian pullbacks on Regions I and II).
- **Jebsen–Birkhoff (1921/1923) uniqueness & Reissner–Nordström (1916/1918) charged black holes
  (`ReissnerNordstrom1916` leg `66`, 3 statements):** proves `EqBirkhoffTheorem` (any `C²` dynamical spherically
  symmetric vacuum metric `gSphDyn A B` on `(r₁, r₂) × (t₁, t₂)` is locally static and isometric to `gSchw α` up to
  pure time reparameterization `dt̃/dt = √(f t)`, proved via Schwarz mixed-partial symmetry), `EqReissnerNordstrom`
  (all 16 coupled Einstein–Maxwell equations `G_{μν} = −8π T^{EM}_{μν}`, source-free covariant Maxwell divergence,
  trace-free `T^{EM}`, vanishing Ricci scalar, and exact Kretschmann invariant
  `K = 12 α²/r⁶ − 48 α Q²/r⁷ + 56 Q⁴/r⁸`), and `EqReissnerNordstromHorizons` (sub-extremal `0 < |Q| < M` two-horizon
  structure `0 < r_- < M < r_+ < 2M`, extremal `|Q| = M` degenerate double horizon with `f'(M) = 0`, and
  super-extremal `|Q| > M` naked singularity with `f > 0` everywhere).

## Changes since release v1.5.0

Release v1.6.0 adds 10 strictly proof-isolated `Prop` statements across three landmark physics works (bringing the
corpus from 651 to 661 `Prop` statements + 9 `Traegheit1905` theorems = 670 targets across 24 historical works,
1905–1963), archives live frontier Gemini evaluations on `EinsteinBench` (`benchmark/llm_eval_v1.5.0.json` and
`benchmark/BASELINES.md`), and polishes the monochrome explorer UI while keeping the errata ledger unchanged at 102
errata and 45 deviations:

- **Kerr (1963) rotating black hole, Boyer–Lindquist (1967) & Penrose (1969) (`Kerr1963` leg `67`, 4 statements):**
  proves `EqKerrMetricAndLimits` (symmetry, exact determinant `−Σ² sin² θ ≠ 0`, exact inverse, `a = 0` Schwarzschild
  reduction, and `M = 0` oblate-spheroidal Minkowski pullback), `EqKerrVacuum` (all 16 vacuum Einstein equations
  `R_{μν} = 0`, `R = 0`, `G_{μν} = 0` of the full rotating Kerr metric in Boyer–Lindquist coordinates),
  `EqKerrHorizonsAndErgosphere` (sub-extremal horizons `r_±`, outer ergosurface `r_E(θ) = M + √(M² − a² cos² θ)` with
  `g_{tt} < 0` on `(r_+, r_E(θ))`, extremal `|a| = M`, and super-extremal `|a| > M`), and `EqKerrFrameDraggingAndPenrose`
  (ZAMO frame dragging `ω = 2Mra/A`, null Killing horizon generator `ξ_H = ∂_t + Ω_H ∂_φ`, forced corotation `Ω > 0`
  inside the ergosphere, explicit strictly timelike future-directed negative-energy Penrose orbit `E < 0, L < 0`,
  rotational energy extraction, area-law spin-down `δJ ≤ δM / Ω_H < 0`, and Christodoulou–Ruffini irreducible mass
  `M²/2 < M_irr² < M²`).
- **Oppenheimer & Snyder (1939) gravitational collapse (`OppenheimerSnyder1939` leg `68`, 3 statements):** proves
  `EqOSCycloidInterior` (parametric closed `k = +1, λ = 0` dust FLRW collapse to `a(π) = 0` in finite proper time
  `τ(π) = (π/2) a₀`), `EqOSJunctionMatching` (Darmois–Israel smooth boundary matching at `χ₀ ∈ (0, π/2)` to exterior
  Schwarzschild mass `M = (a₀/2) sin³ χ₀` with zero surface shell and free-fall energy `E_s = cos χ₀`), and
  `EqOSHorizonFormation` (exact horizon crossing at `η_h = π − 2χ₀`, smooth ingoing Eddington–Finkelstein unit-timelike
  crossing across `R_s = 2M`, and exterior Schwarzschild redshift divergence `dt/dτ → +∞` as `η → η_h⁻`).
- **EPR (1935), Bell (1964), CHSH (1969) & Tsirelson (1980) (`EPR1935` leg `69`, 3 statements):** proves
  `EqEPRSingletCorrelations` (spin-½ singlet `|ψ⁻⟩`, Pauli involutions, `E_QM(a, b) = −cos(a − b)`, rotational
  invariance, EPR anti-correlation, zero marginals), `EqBellCHSHBound` (pointwise and measure-theoretic CHSH `|S| ≤ 2`
  and original Bell 3-angle inequality over any probability space `(Ω, μ)`), and `EqBellViolationAndTsirelson` (quantum
  CHSH violation `2√2 > 2`, Bell 3-angle violation at `(0, π/3, 2π/3)`, impossibility of any LHV probability-space
  model reproducing `singletCorr`, and Tsirelson's universal upper bound `|S| ≤ 2√2`).

## Changes since release v1.6.0

Release v1.7.0 adds 9 strictly proof-isolated `Prop` statements across three landmark black-hole physics works
(bringing the corpus from 661 to 670 `Prop` statements + 9 `Traegheit1905` theorems = 679 targets across 27 historical
works, 1905–1974), upgrades the web explorer with an interactive `EinsteinBench` leaderboard and 6-column 27-work
dependency graph, and expands live frontier LLM evaluations while keeping the errata ledger unchanged at 102 errata and
45 deviations:

- **Raychaudhuri (1955) focusing & Penrose (1965) closed trapped surfaces (`Penrose1965` leg `70`, 3 statements):**
  proves `EqRaychaudhuriDecomposition` (exact optical-scalar decomposition `B = (θ/d) I + σ + ω` on any `d ≥ 1`
  transverse screen, `tr(B²) = θ²/d + ‖σ‖² − ‖ω‖²`, and irrotational focusing inequality `−tr(B²) − Rkk ≤ −θ²/d`),
  `EqConjugatePointFocusing` (sharp Riccati comparison bound `θ(s) ≤ focusingModel d θ₀ s`, impossibility of smooth
  continuation to finite affine parameter `L_* = −d/θ₀`, and exact blow-up `focusingModel d θ₀ → −∞` as `s → (−d/θ₀)⁻`),
  and `EqPenroseTrappedFocusing` (exact future-directed null frame `(efNullIn, efNullOut)` in Eddington–Finkelstein
  `gEF`, exact null expansions `θ_- = −2/r`, `θ_+ = (1 − α/r)/r`, closed trapped surface characterization
  `IsTrappedSphere α r ↔ 0 < r < α` with finite null focusing bound `2 r² / (α − r)`, and dynamical trapped-surface
  formation across `η_h = π − 2χ₀` in Oppenheimer–Snyder dust collapse).
- **Kerr–Newman (1965) charged rotating black hole (`KerrNewman1965` leg `72`, 3 statements):** proves
  `EqKerrNewmanMetricAndLimits` (symmetry, determinant `−Σ² sin² θ ≠ 0`, exact inverse `gKNInv`, exact Kerr `Q = 0`
  and Reissner–Nordström `a = 0` limits, and sub-extremal/extremal/super-extremal horizon classification),
  `EqKerrNewmanMaxwell` (antisymmetry, exact exterior derivative `F_{μν} = ∂_μ A_ν − ∂_ν A_μ`, all 64 homogeneous
  Bianchi identities, Voss–Weyl divergence `∑_μ ∂_μ (Σ sin θ · F^{μν}) = 0`, and full Christoffel covariant divergence
  `∇_μ F^{μν} = 0`), and `EqKerrNewmanEinsteinMaxwell` (trace-free `T^{EM}`, vanishing Ricci scalar `R = 0`, and all
  16 coupled rotating Boyer–Lindquist Einstein–Maxwell field equations `G_{μν} = R_{μν} = −8π T^{EM}_{μν}`).
- **Four Laws of Black Hole Mechanics & Hawking Thermodynamics (1971–1974, `Hawking1974` leg `71`, 3 statements):**
  proves `EqSmarrAndChristodoulouRuffini` (exact Christodoulou–Ruffini mass identity `crMass A (M a) Q = M`, exact
  Smarr formula `κ A / (4π) + 2 Ω_H J + Φ_H Q = M`, universal Schwarzschild area ceiling `A ≤ 16 π M²`, and Kerr/RN
  limits), `EqFirstLawBlackHoleMechanics` (exact multivariate Fréchet derivative `HasFDerivAt crMassVec (firstLawLinearMap M a Q) ![A, J, Q]` giving `dM = (κ/8π) dA + Ω_H dJ + Φ_H dQ = T_H dS_BH + Ω_H dJ + Φ_H dQ` and sub-extremal area
  non-decrease under physical absorption), and `EqHawkingAreaTempAndLaws` (Hawking 1971 binary-merger area bound
  `M_f ≥ √(M₁² + M₂²)` and efficiency ceiling `≤ 1 − 1/√2 < 29.3%`, Bekenstein–Hawking entropy, Hawking 1974
  temperature `T_H = ℏκ / (2π k_B)` with exact Schwarzschild formula `ℏ / (8π k_B M)` and negative heat capacity
  `dT_H/dM = −ℏ / (8π k_B M²) < 0`, and Third-Law extremal vanishing `κ = 0, T_H = 0` at `a² + Q² = M²`).

## Changes since release v1.7.0

Release v1.8.0 adds 9 strictly proof-isolated `Prop` statements across three foundational works completing the
1905–1975 physics arc (bringing the corpus from 670 to 679 `Prop` statements + 9 `Traegheit1905` theorems = 688
targets across 30 historical works), expands the reusable `EinsteinFormal/Core/` library to 5 modules (`Core/Interop`
and `C²` parallel transport / geodesics in `Core/ManifoldBridge`), archives expanded live Gemini frontier evaluations
across all 19 post-1927 showcase targets (`benchmark/llm_eval_v1.7.0.json`), and upgrades the Audit leaderboard with a
side-by-side Flash vs. Pro kernel-verified pass matrix while keeping the errata ledger unchanged at 102 errata and 45
deviations:

- **Robertson (1935–1936), Walker (1937) & Etherington (1933) Unified FLRW Cosmology (`FLRW1935` leg `74`, 3 statements):**
  proves `EqRWEinsteinEquations` (exact 16-component Einstein equations for arbitrary spatial curvature `k ∈ ℝ` over
  `Core.CoordinateGR`, universal acceleration equation, and covariant fluid energy conservation `d(ρa³)/dt + p d(a³)/dt = 0`),
  `EqRWCurvaturePullbacks` (exact metric pullbacks to closed `Friedmann1922` `k = +1`, flat Einstein–de Sitter
  `a(t) = a₀(t/t₀)^(2/3)`, and open Milne `k = −1, a(t) = t` universes), and `EqRWRedshiftAndEtherington` (exact
  Etherington distance-duality reciprocity `d_L = (1 + z)² d_A`, radial null-geodesic cosmological redshift
  `dt₀/dt_e = 1 + z`, and second-order Hubble–deceleration luminosity-distance expansion `d²d_L/dz²|_{z=0} = (1 − q₀)/H₀`
  independent of `k` through `O(z²)`).
- **Tolman (1939), Oppenheimer–Volkoff (1939) & Buchdahl (1959) Relativistic Stars (`TOV1939` leg `75`, 3 statements):**
  proves `EqTOVFieldEquationsAndODE` (exact 16-component static spherically symmetric perfect-fluid Einstein equations
  deriving the TOV mass integral `dm/dr = 4π r² ρ`, potential equation, and hydrostatic-equilibrium ODE
  `dp/dr = −(ρ + p)(m + 4π r³ p)/(r(r − 2m))`), `EqTOVSchwarzschildInteriorMatch` (exact recovery of Schwarzschild's 1916
  constant-density relativistic star with `1 − 2m/r = cos² χ` and the central-pressure pole at `2M/R = 8/9`), and
  `EqBuchdahlCompactnessBound` (Buchdahl's 1959 universal theorem: for any smooth non-increasing density profile
  `ρ'(r) ≤ 0` with nonnegative central pressure and positive regular lapse `y(0) > 0`, `2M/R < 8/9`, proved via exact
  monotonicity of `y'(r)/(r √(1 − 2m/r))`).
- **Hawking (1975) Particle Creation by Black Holes (`Hawking1975` leg `73`, 3 statements):** proves
  `EqHorizonPeelingAndRedshift` (exact exponential null-ray peeling `U(u) = −exp(−κ u)` with `U'(u) = −κ U(u)` and
  diverging gravitational redshift), `EqBogoliubovThermalRatio` (exact lower-half-plane complex analytic continuation
  `(-U)^(-iω/κ)` giving the thermal Bogoliubov amplitude ratio `|α_ω|² = exp(2πω/κ) |β_ω|²`, Bose–Einstein
  `|β_ω|² = 1/(exp(2πω/κ) − 1)`, Fermi–Dirac `1/(exp(2πω/κ) + 1)`, and greybody-modulated emission spectra), and
  `EqHawkingPlanckSpectrumAndEvaporation` (exact equivalence with the Planck blackbody distribution at
  `T_H = ℏκ/(2π k_B)`, Wien and Rayleigh–Jeans asymptotics, exact Schwarzschild Stefan–Boltzmann power
  `P(M) = γ ℏ⁴/(256 π³ k_B⁴ M²)`, and closed-form cubic evaporation `M(t) = M₀(1 − t/t_evap)^(1/3)` with finite lifetime
  `t_evap = M₀³/(3 C)` and runaway heating `T_H(M(t)) → +∞`).
- **Ecosystem Interoperability (`Core/ManifoldBridge` expansion + `Core/Interop`, 5 Core modules total):** adds `C²`
  inhomogeneous Christoffel connections (`ChartConnection`), covariant derivatives along curves (`covDerivAlong`,
  `covAccel`), and chart-independence of parallel transport and geodesics on arbitrary `C²` Mathlib manifolds
  (`parallelTransport_chart_indep`, `geodesic_chart_indep`), plus `Core/Interop.lean` bridging Einstein's `(-,-,-,+)`
  time-last convention with PhysLib `(+,-,-,-)` and MTW `(-,+,+,+)` conventions via `timePerm03` / `reindexMetric`
  (preserving `invMetric` and `christoffel1`) and Mathlib's `LinearMap.BilinForm` (`IsSymm` + `Nondegenerate`).

## Changes since release v1.8.0

Release v1.9.0 adds 9 strictly proof-isolated `Prop` statements across three foundational works deepening the
wormhole, Hamiltonian, and conformal-infinity pillars of general relativity (bringing the corpus from 679 to 688
`Prop` statements + 9 `Traegheit1905` theorems = 697 targets across 33 historical work groups, 276 Lean library files (275 under `EinsteinFormal/` + `EinsteinFormal.lean`), and 99,184 LOC),
archives live `v1.8.0` Gemini evaluations (`benchmark/llm_eval_v1.8.0.json`: 0/9 on `FLRW1935` + `TOV1939` +
`Hawking1975`, 0/28 passes on the post-1927 showcase targets), introduces a 46-run Lean 4 compiler
failure-mode taxonomy in `scripts/eval_llm.py`, validates benchmark artifacts against Draft 2020-12 `benchmark/schema.json`,
and upgrades the Explorer UI with per-statement benchmark provenance badges and a 33-node transitive dependency graph while
keeping the errata ledger unchanged at 102 errata and 45 deviations:

- **Einstein & Rosen (1935) Bridge Metric & Fuller–Wheeler (1962) Non-Traversability (`EinsteinRosen1935` leg `76`, 3 statements):**
  proves `EqEinsteinRosenBridgeMetric` (`ℤ₂` sheet reflection invariance `u ↦ −u`, smooth throat values `g_uu = −4α`
  and `g_tt = 0` at `u = 0`, exact determinant `−4(u² + α)⁴ u² sin² θ`, inverse `gERInv α`, and isometric pullback
  from Schwarzschild `gSchw α` on both exterior sheets `u > 0` and `u < 0`), `EqEinsteinRosenVacuumAndThroat` (all 16
  vacuum Einstein equations `ricci = 0`, `ricciScalar = 0`, `einsteinTensor = 0` for `gER α` on `erChart` where `u ≠ 0`, minimal 2-sphere throat
  area `A(u) = 4π(u² + α)² ≥ 4πα²`, and strict flare-out `A'(0) = 0, A''(0) = 16πα > 0`), and
  `EqEinsteinRosenKruskalNonTraversable` (global `C^∞` coordinate map / metric pullback from `gKruskal` covering Region I `u > 0`, bifurcation
  sphere `u = 0`, and Region III `u < 0`, plus the Fuller–Wheeler theorem that no differentiable causal curve
  `|X'(s)| ≤ T'(s)` starting in Region I can reach Region III).
- **Arnowitt, Deser, & Misner (1959–1962) 3+1 Hamiltonian GR (`ADM1959` leg `77`, 3 statements):** proves
  `EqADMLapseShiftDecomposition` (exact symmetry, upper-unitriangular block Schur/Cholesky congruence
  `Lᵀ · admBlockDiag N γ · L = gADM N β γ`, exact 4×4 determinant `−N² det γ`, explicit block inverse `gADMInv`, and
  unit timelike hypersurface normal `n^μ` orthogonal to `Σ_t`), `EqADMExtrinsicCurvatureAndConstraints` (Legendre
  duality between extrinsic curvature `K_{ij}` and canonical momentum `π^{ij} = √γ (K^{ij} − K γ^{ij})`, DeWitt
  supermetric kinetic equivalence, and the Gauss–Codazzi vacuum Hamiltonian constraint `−2 G_{μν} n^μ n^ν = K² − K_{ij} K^{ij}`
  evaluated for arbitrary `C²` Bianchi I / Kasner foliations), and `EqADMSchwarzschildAndFLRWFoliations` (recovery of
  static exterior Schwarzschild, horizon-regular Painlevé–Gullstrand flat-slice `gPG α` with `det = −r⁴ sin² θ ≠ 0` at
  `r = α`, and arbitrary-curvature FLRW `gRW k a`).
- **Weyl (1918) Conformal Curvature & Penrose (1963/1965) Conformal Infinity (`WeylPenrose1963` leg `78`, 3 statements):**
  proves `EqWeylTensorSymmetriesAndTraceFree` (algebraic skew-symmetry, exact vanishing traces `g^{ρν} C_{ρσμν} = 0` and
  `g^{ρμ} C_{ρσμν} = 0` for every symmetric non-degenerate 4D metric with symmetric Ricci tensor, and Ricci-flat
  `weylLow = riemannLow, weylSq = kretschmann`), `EqWeylFLRWFlatAndSchwarzschildTidal` (vanishing of all 256 Weyl
  components and `weylSq = 0` across EVERY FLRW cosmology `gRW k a`, contrasting with exterior Schwarzschild's Petrov
  Type D tidal field `C_{0303} = α/r³` and `C_{abcd} C^{abcd} = 12α²/r⁶ ≠ 0`), and `EqPenroseConformalCompactification`
  (conformal embedding of 4D Minkowski space onto Einstein's static cylinder with `Ω = cos T + cos χ`, Jacobian pullback
  `Jᵀ gMink J = Ω⁻² gEinstein`, non-degenerate future null infinity `ℐ⁺` where `Ω = 0, ∂_T Ω = −sin χ ≠ 0`, and outgoing
  radial null-ray limit `(r, u + r) → (π/2 + arctan u, π/2 − arctan u)` as `r → +∞`).

## Changes since release v1.9.0

Release v2.0.0 adds 8 strictly proof-isolated `Prop` statements across 6 new sub-legs (bringing the corpus from 688 to
696 `Prop` statements + 9 `Traegheit1905` theorems = 705 targets across 33 historical work groups, 294 Lean library files
[293 under `EinsteinFormal/` + root `EinsteinFormal.lean`], 103,214 LOC [295 first-party `.lean` files / 103,237 LOC
including `scripts/Axioms.lean`], and 11,762 audited constants), deepens `EinsteinFormal/Core/Interop.lean` (`2,058` LOC,
`59` public declarations) to full nonlinear curvature pullback covariance, adds `EinsteinBench` Track 3 Blind Referee
(`88` paper-stratified primary-source passages across 13 works [1905–1922]: `44` controls + `44` balanced defects),
upgrades `scripts/eval_llm.py` to transitive `Defs*`/`Core.*` context resolution, updates Track 2 `S5` (`140` stated in
Lean out of 102 errata + 45 deviations), and documents formal scope explicitly across seven flagship theorems:

- **Nonlinear Curvature Pullback & Schwarzschild Pure-Pullback Vacuum (`Core/Interop`, `Schwarzschild1916` leg `61c`):**
  completes `pullbackMetric_christoffel2`, `pullbackMetric_covDerivTensor2`, `pullbackMetric_riemann`,
  `pullbackMetric_ricci`, `pullbackMetric_ricciScalar`, `pullbackMetric_einsteinTensor`,
  `einsteinToPhysLib_einsteinTensor`, `einsteinToMTW_einsteinTensor`, and `ChartCovTensor2.toLeviCivitaConnection` in
  `Core/Interop.lean`; `EqGeometricVacuumTransport` proves exterior Schwarzschild `gSchw α` vacuum on `schwExtDomain`
  purely by curvature pullback from `gEF α` (`Proofs61b`) without importing `Proofs61`, plus PhysLib/MTW transport.
- **`Kosmologie1917` Continuous Averaging-Scale Phase Transition (`Kosmologie1917` leg `59e`, 2 statements):**
  `EqStarsScaleRegimes` characterizes the power-law family `L_n = R_n^β` across `2/3 < β < 1` on `shellStars m n`
  (uniform limit `1` for `2/3 < β < 4/5` vs. uniform quantitative decay `≤ 112 R_n^{4/5 − β}` to `0` for `4/5 < β < 1`),
  and `EqStarsCriticalScaleBoundary` proves center-dependent splitting (`1` vs. `3/4` along named center sequences) at `β = 4/5`.
- **Mathlib Ordered `★`-Algebra CHSH Bridge (`EPR1935` leg `69b`, 2 statements):**
  `EqGeneralStarAlgebraTsirelson` instantiates Mathlib's abstract `tsirelson_inequality` and `CHSH_inequality_of_comm`
  over arbitrary `StarOrderedRing` observables, while `EqMatrixCHSHTupleAndSingletRecovery` specializes to `Matrix (Fin 4) (Fin 4) ℝ`,
  real unit four-vectors `ψ : Fin 4 → ℝ`, planar Pauli directions `pauliDir`, and the spin-½ singlet correlation.
- **Explicit Domain & Margin Sharpenings (`76b`, `74b`, `75b`):**
  `EqEinsteinRosenThroatDegeneracyAndSliceEmbedding` proves `det J₄ = 0` and `(0, θ, φ, t) ↦ (0, θ, φ, 0)` throat collapse at `u = 0`
  alongside coordinate-injective fixed-`t` 3D slice maps (`0 < det J₃`); `EqFLRWLorentzianDomain` proves that for
  `a(t) ≠ 0, r ≠ 0, sin θ ≠ 0`, diagonal Lorentzian signature `(−,−,−,+)` holds iff `0 < 1 − k r²` (`|r| < 1/√k` for `k > 0`)
  with a split-signature `(+,−,−,+)` algebraic extension witness at `k = 1, r = 2, a = 1`; and
  `EqBuchdahlQuantitativeMargin` proves the sharp quadratic central-lapse margin `2M/R ≤ 8/9 − (4/9) ζ₀ (1 + ζ₀)` and
  exact saturation by Schwarzschild's constant-density interior sphere.

### Formal Scope & Supplied Premises Summary

1. **Einstein–Rosen Bridge (`76` / `76b`):** global smooth 4D map / metric pullback (`erKruskalMap`, vacuum on `u ≠ 0`), proving non-injectivity at `u = 0` (`(0, θ, φ, t) ↦ (0, θ, φ, 0)`, `det J₄ = 0`) alongside coordinate-injective fixed-`t` 3D slice maps with `0 < det J₃`.
2. **FLRW Radial Domain (`74` / `74b`):** for `a(t) ≠ 0`, `r ≠ 0`, `sin θ ≠ 0`, diagonal Lorentzian signature `(−,−,−,+)` holds iff `0 < 1 − k r²` (`|r| < 1/√k` for `k > 0`), with algebraic split-signature extension witness at `k = 1, r = 2, a = 1`.
3. **Buchdahl Compactness (`75` / `75b`):** `ζ` continuous on `[0, R]`, positive and `C²` on `(0, R]`, `m` differentiable on `(0, R]` with `(m(r)/r³)' ≤ 0`, the isotropic Buchdahl ODE, and both surface matching conditions at `R`, yielding quadratic central-lapse margin `2M/R ≤ 8/9 − (4/9) ζ₀ (1 + ζ₀)` (strict `< 8/9` when `ζ₀ > 0`).
4. **Birkhoff Vacuum Reduction (`66`):** within a supplied diagonal areal-radius ansatz (`A, B > 0`, `C²` on a `(t, r)` rectangle), vacuum derives `f(t) > 0` and constant `α` with `B = 1 − α/r`, `A = f(t) B`, and pointwise matrix congruence by `diag(1, 1, 1, √f)`.
5. **Oppenheimer–Snyder Collapse (`68`):** scalar junction identities (mass/radius, boundary radial speed, angular extrinsic-curvature scalar, exterior 4-velocity normalization) and horizon/redshift bounds in the supplied cycloidal parametrization.
6. **Penrose Conformal Infinity (`78`):** conformal metric pullback `Jᵀ g_Mink J = Ω⁻² g_cyl`, `ℐ⁺` regularity (`Ω = 0, ∂_T Ω ≠ 0`), and outgoing radial null-ray (`t = u + r`) endpoint limits on Minkowski space.
7. **EPR–Bell–Tsirelson (`69` / `69b`):** general `StarOrderedRing` Tsirelson/classical theorem (`EqGeneralStarAlgebraTsirelson`) paired with concrete `Matrix (Fin 4) (Fin 4) ℝ`, real `Fin 4 → ℝ` unit vectors, and planar Pauli directions (`EqMatrixCHSHTupleAndSingletRecovery`).
