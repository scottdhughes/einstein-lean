"""Shared parser for the EinsteinFormal Lean 4 corpus and errata catalogue.

Python 3 standard library only. Extracts structured metadata directly from:
  - EinsteinFormal/<dir>/Statements*.lean, Proofs*.lean, Defs*.lean
  - EinsteinFormal/Traegheit1905.lean
  - docs/ERRATA-AND-DEVIATIONS.md

Used by scripts/build_site.py and scripts/export_benchmark.py so the static site
and benchmark exports stay strictly synchronized with the Lean source files.
"""

from __future__ import annotations

import os
import re
from dataclasses import dataclass, field, asdict
from typing import Dict, List, Optional, Tuple

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
REPO_URL = "https://github.com/scottdhughes/einstein-lean"
RELEASE_VERSION = "2.19.0"

PAPERS_META = [
    {
        "id": "lichtquanten-1905",
        "namespace": "Einstein1905.Lichtquanten",
        "short_title": "Lichtquanten (1905)",
        "title": "Über einen die Erzeugung und Verwandlung des Lichtes betreffenden heuristischen Gesichtspunkt",
        "year": 1905,
        "date_sort": "1905-03-18",
        "citation": "Annalen der Physik 17 (1905), 132–148",
        "dir": "Lichtquanten1905",
        "release": "v1.4 + v2.12 + v2.13",
        "errata_heading": "Über einen die Erzeugung und Verwandlung des Lichtes betreffenden heuristischen Gesichtspunkt (1905)",
        "topic": "Quantum & Statistical",
    },
    {
        "id": "brownsche-1905",
        "namespace": "Einstein1905.Brownsche",
        "short_title": "Brownsche Bewegung (1905)",
        "title": "Über die von der molekularkinetischen Theorie der Wärme geforderte Bewegung von in ruhenden Flüssigkeiten suspendierten Teilchen",
        "year": 1905,
        "date_sort": "1905-05-11",
        "citation": "Annalen der Physik 17 (1905), 549–560",
        "dir": "Brownsche1905",
        "release": "v1.4 + v2.12 + v2.13 + v2.14 + v2.15 + v2.16",
        "errata_heading": "Über die von der molekularkinetischen Theorie der Wärme geforderte Bewegung von in ruhenden Flüssigkeiten suspendierten Teilchen (1905)",
        "topic": "Quantum & Statistical",
    },
    {
        "id": "elektrodynamik-1905",
        "namespace": "Einstein1905.Elektrodynamik",
        "short_title": "Elektrodynamik (1905)",
        "title": "Zur Elektrodynamik bewegter Körper",
        "year": 1905,
        "date_sort": "1905-06-30",
        "citation": "Annalen der Physik 17 (1905), 891–921",
        "dir": "Elektrodynamik1905",
        "release": "v1.0 + v2.12",
        "errata_heading": "Zur Elektrodynamik bewegter Körper (1905)",
        "topic": "Special Relativity",
    },
    {
        "id": "traegheit-1905",
        "namespace": "Einstein1905.Traegheit",
        "short_title": "Trägheit / E = mc² (1905)",
        "title": "Ist die Trägheit eines Körpers von seinem Energieinhalt abhängig?",
        "year": 1905,
        "date_sort": "1905-09-27",
        "citation": "Annalen der Physik 18 (1905), 639–641",
        "dir": "Traegheit1905.lean",
        "release": "v1.0",
        "errata_heading": "Ist die Trägheit eines Körpers von seinem Energieinhalt abhängig? (1905)",
        "topic": "Special Relativity",
    },
    {
        "id": "schwerkraft-1911",
        "namespace": "Einstein1911.Schwerkraft",
        "short_title": "Schwerkraft & Licht (1911)",
        "title": "Über den Einfluß der Schwerkraft auf die Ausbreitung des Lichtes",
        "year": 1911,
        "date_sort": "1911-06-21",
        "citation": "Annalen der Physik 35 (1911), 898–908",
        "dir": "Schwerkraft1911",
        "release": "v1.1",
        "errata_heading": "Über den Einfluß der Schwerkraft auf die Ausbreitung des Lichtes (1911)",
        "topic": "Equivalence & Light",
    },
    {
        "id": "nov4-1915",
        "namespace": "Einstein1915.Nov4",
        "short_title": "Nov 4 (1915)",
        "title": "Zur allgemeinen Relativitätstheorie",
        "year": 1915,
        "date_sort": "1915-11-04",
        "citation": "Sitzungsberichte 1915, 778–786 (4 Nov 1915)",
        "dir": "Nov1915",
        "release": "v1.0 + v2.3",
        "errata_heading": "Zur allgemeinen Relativitätstheorie (4 November 1915)",
        "topic": "Field Equations",
    },
    {
        "id": "nov11-1915",
        "namespace": "Einstein1915.Nov11",
        "short_title": "Nov 11 Nachtrag (1915)",
        "title": "Zur allgemeinen Relativitätstheorie, Nachtrag",
        "year": 1915,
        "date_sort": "1915-11-11",
        "citation": "Sitzungsberichte 1915, 799–801 (11 Nov 1915)",
        "dir": "Nov1915",
        "release": "v1.0 + v2.3",
        "errata_heading": "Zur allgemeinen Relativitätstheorie, Nachtrag (11 November 1915)",
        "topic": "Field Equations",
    },
    {
        "id": "nov18-1915",
        "namespace": "Einstein1915.Nov18",
        "short_title": "Merkur Perihel (1915)",
        "title": "Erklärung der Perihelbewegung des Merkur aus der allgemeinen Relativitätstheorie",
        "year": 1915,
        "date_sort": "1915-11-18",
        "citation": "Sitzungsberichte 1915, 831–839 (18 Nov 1915)",
        "dir": "Nov1915",
        "release": "v1.0",
        "errata_heading": "Erklärung der Perihelbewegung des Merkur aus der allgemeinen Relativitätstheorie (18 November 1915)",
        "topic": "Mercury & Light",
    },
    {
        "id": "nov25-1915",
        "namespace": "Einstein1915.Nov25",
        "short_title": "Feldgleichungen (1915)",
        "title": "Die Feldgleichungen der Gravitation",
        "year": 1915,
        "date_sort": "1915-11-25",
        "citation": "Sitzungsberichte 1915, 844–847 (25 Nov 1915)",
        "dir": "Nov1915",
        "release": "v1.0 + v2.3 + v2.7 + v2.10 + v2.11 + v2.13 + v2.19",
        "errata_heading": "Die Feldgleichungen der Gravitation (25 November 1915)",
        "topic": "Field Equations",
    },
    {
        "id": "schwarzschild-1916",
        "namespace": "Einstein1916.Schwarzschild",
        "short_title": "Schwarzschild (1916)",
        "title": "Über das Gravitationsfeld eines Massenpunktes & einer Kugel aus inkompressibler Flüssigkeit (+ Eddington–Finkelstein and Kruskal–Szekeres coordinates)",
        "year": 1916,
        "date_sort": "1916-01-13",
        "citation": "Sitzungsberichte 1916, 189–196 & 424–434 (+ Eddington 1924, Finkelstein 1958, Kruskal 1960, Szekeres 1960, Penrose 1965)",
        "dir": "Schwarzschild1916",
        "release": "v1.4–v1.5 + v2.0",
        "errata_heading": "Über das Gravitationsfeld eines Massenpunktes & einer Kugel aus inkompressibler Flüssigkeit (1916)",
        "topic": "Exact Solutions",
    },
    {
        "id": "reissner-nordstrom-1916",
        "namespace": "Einstein1916.ReissnerNordstrom",
        "short_title": "Reissner–Nordström (1916–23)",
        "title": "Über die Eigengravitation des elektrischen Feldes nach der Einsteinschen Theorie (+ a vacuum reduction toward Birkhoff's theorem)",
        "year": 1916,
        "date_sort": "1916-01-20",
        "citation": "Ann. Phys. 50 (1916), 106–120; Nordström 1918; Jebsen 1921; Birkhoff 1923",
        "dir": "ReissnerNordstrom1916",
        "release": "v1.5",
        "errata_heading": "Über die Eigengravitation des elektrischen Feldes nach der Einsteinschen Theorie (1916)",
        "topic": "Exact Solutions",
    },
    {
        "id": "grundlage-1916",
        "namespace": "Einstein1916.Grundlage",
        "short_title": "Grundlage (1916)",
        "title": "Die Grundlage der allgemeinen Relativitätstheorie",
        "year": 1916,
        "date_sort": "1916-03-20",
        "citation": "Annalen der Physik 49 (1916), 769–822",
        "dir": "Grundlage1916",
        "release": "v1.0–v1.4 + v2.4",
        "errata_heading": "Die Grundlage der allgemeinen Relativitätstheorie (1916)",
        "topic": "Foundations of GR",
    },
    {
        "id": "naeherung-1916",
        "namespace": "Einstein1916.Naeherung",
        "short_title": "Näherung / Waves (1916)",
        "title": "Näherungsweise Integration der Feldgleichungen der Gravitation",
        "year": 1916,
        "date_sort": "1916-06-22",
        "citation": "Sitzungsberichte 1916, 688–696",
        "dir": "Naeherung1916",
        "release": "v1.0",
        "errata_heading": "Näherungsweise Integration der Feldgleichungen der Gravitation (1916)",
        "topic": "Gravitational Waves",
    },
    {
        "id": "hamilton-1916",
        "namespace": "Einstein1916.Hamilton",
        "short_title": "Hamiltonsches Prinzip (1916)",
        "title": "Hamiltonsches Prinzip und allgemeine Relativitätstheorie",
        "year": 1916,
        "date_sort": "1916-10-26",
        "citation": "Sitzungsberichte 1916, 1111–1116",
        "dir": "Hamilton1916",
        "release": "v1.1 + v1.4 + v2.7–v2.9 + v2.12 + v2.14",
        "errata_heading": "Hamiltonsches Prinzip und allgemeine Relativitätstheorie (1916)",
        "topic": "Variational & Energy",
    },
    {
        "id": "kosmologie-1917",
        "namespace": "Einstein1917.Kosmologie",
        "short_title": "Kosmologie (1917)",
        "title": "Kosmologische Betrachtungen zur allgemeinen Relativitätstheorie",
        "year": 1917,
        "date_sort": "1917-02-08",
        "citation": "Sitzungsberichte 1917, 142–152",
        "dir": "Kosmologie1917",
        "release": "v1.0–v1.4 + v2.0 + v2.6",
        "errata_heading": "Kosmologische Betrachtungen zur allgemeinen Relativitätstheorie (1917)",
        "topic": "Cosmology",
    },
    {
        "id": "gravitationswellen-1918",
        "namespace": "Einstein1918.Gravitationswellen",
        "short_title": "Gravitationswellen (1918)",
        "title": "Über Gravitationswellen",
        "year": 1918,
        "date_sort": "1918-01-31",
        "citation": "Sitzungsberichte 1918, 154–167",
        "dir": "Gravitationswellen1918",
        "release": "v1.0",
        "errata_heading": "Über Gravitationswellen (1918)",
        "topic": "Gravitational Waves",
    },
    {
        "id": "prinzipielles-1918",
        "namespace": "Einstein1918.Prinzipielles",
        "short_title": "Prinzipielles (1918)",
        "title": "Prinzipielles zur allgemeinen Relativitätstheorie",
        "year": 1918,
        "date_sort": "1918-03-01",
        "citation": "Annalen der Physik 55 (1918), 241–244",
        "dir": "Prinzipielles1918",
        "release": "v1.1",
        "errata_heading": "Prinzipielles zur allgemeinen Relativitätstheorie (1918)",
        "topic": "Cosmology",
    },
    {
        "id": "desitter-1918",
        "namespace": "Einstein1918.DeSitter",
        "short_title": "Kritisches / de Sitter (1918)",
        "title": "Kritisches zu einer von Hrn. de Sitter gegebenen Lösung der Gravitationsgleichungen",
        "year": 1918,
        "date_sort": "1918-03-07",
        "citation": "Sitzungsberichte 1918, 270–272",
        "dir": "DeSitter1918",
        "release": "v1.1",
        "errata_heading": "Kritisches zu einer von Hrn. de Sitter gegebenen Lösung der Gravitationsgleichungen (1918)",
        "topic": "Cosmology",
    },
    {
        "id": "energiesatz-1918",
        "namespace": "Einstein1918.Energiesatz",
        "short_title": "Energiesatz (1918)",
        "title": "Der Energiesatz in der allgemeinen Relativitätstheorie",
        "year": 1918,
        "date_sort": "1918-05-16",
        "citation": "Sitzungsberichte 1918, 448–459",
        "dir": "Energiesatz1918",
        "release": "v1.1 + v2.4",
        "errata_heading": "Der Energiesatz in der allgemeinen Relativitätstheorie (1918)",
        "topic": "Variational & Energy",
    },
    {
        "id": "friedmann-1922",
        "namespace": "Einstein1922.Friedmann",
        "short_title": "Friedmann & Einstein (1922–23)",
        "title": "Über die Krümmung des Raumes & Bemerkung / Notiz",
        "year": 1922,
        "date_sort": "1922-06-29",
        "citation": "Z. Phys. 10 (1922), 377–386; 11 (1922), 326; 16 (1923), 228",
        "dir": "Friedmann1922",
        "release": "v1.3",
        "errata_heading": "Über die Krümmung des Raumes & Bemerkung / Notiz (1922–1923)",
        "topic": "Cosmology",
    },
    {
        "id": "lemaitre-1927",
        "namespace": "Einstein1927.Lemaitre",
        "short_title": "Lemaître (1927)",
        "title": "Un Univers homogène de masse constante et de rayon croissant",
        "year": 1927,
        "date_sort": "1927-04-25",
        "citation": "Ann. Soc. Sci. Bruxelles 47A (1927), 49–59; Eddington, MNRAS 90 (1930), 668–678",
        "dir": "Lemaitre1927",
        "release": "v1.4",
        "errata_heading": "Un Univers homogène de masse constante et de rayon croissant (1927)",
        "topic": "Cosmology",
    },
    {
        "id": "epr-1935",
        "namespace": "Einstein1935.EPR",
        "short_title": "EPR & Bell–CHSH (1935–80)",
        "title": "Can Quantum-Mechanical Description of Physical Reality Be Considered Complete? (+ Bohm 1951, Bell 1964, CHSH 1969, Tsirelson 1980)",
        "year": 1935,
        "date_sort": "1935-05-15",
        "citation": "Phys. Rev. 47 (1935), 777–780; Bohm 1951; Bell 1964; CHSH 1969; Tsirelson 1980",
        "dir": "EPR1935",
        "release": "v1.6 + v2.0–v2.1 + v2.17",
        "errata_heading": "Can Quantum-Mechanical Description of Physical Reality Be Considered Complete? (1935)",
        "topic": "Quantum & Statistical",
    },
    {
        "id": "einstein-rosen-1935",
        "namespace": "Einstein1935.EinsteinRosen",
        "short_title": "Einstein–Rosen (1935)",
        "title": "The Particle Problem in the General Theory of Relativity (+ a light-cone lemma in Kruskal coordinates)",
        "year": 1935,
        "date_sort": "1935-07-01",
        "citation": "Phys. Rev. 48 (1935), 73–77; Kruskal, Phys. Rev. 119 (1960), 1743–1745; Fuller & Wheeler, Phys. Rev. 128 (1962), 919–929",
        "dir": "EinsteinRosen1935",
        "release": "v1.9 + v2.0 + v2.17–v2.18",
        "errata_heading": "The Particle Problem in the General Theory of Relativity (Einstein & Rosen, 1935)",
        "topic": "Exact Solutions",
    },
    {
        "id": "flrw-1935",
        "namespace": "Einstein1935.FLRW",
        "short_title": "Robertson–Walker (1935–37)",
        "title": "Kinematics and World-Structure (+ Walker 1937; luminosity and angular-diameter distances)",
        "year": 1935,
        "date_sort": "1935-10-01",
        "citation": "Robertson, RMP 5 (1933), 62; ApJ 82 (1935), 284; 83 (1936), 187/257; Walker, PLMS 42 (1937), 90; Etherington, Phil. Mag. 15 (1933), 761",
        "dir": "FLRW1935",
        "release": "v1.8 + v2.0",
        "errata_heading": "Kinematics and World-Structure (1935–1937)",
        "topic": "Cosmology",
    },
    {
        "id": "tov-1939",
        "namespace": "Einstein1939.TOV",
        "short_title": "TOV & Buchdahl (1939/59)",
        "title": "Static Solutions of Einstein's Field Equations for Spheres of Fluid & On Massive Neutron Cores (+ Buchdahl's 1959 bound under supplied hypotheses)",
        "year": 1939,
        "date_sort": "1939-02-15",
        "citation": "Tolman, Phys. Rev. 55 (1939), 364; Oppenheimer & Volkoff, Phys. Rev. 55 (1939), 374; Buchdahl, Phys. Rev. 116 (1959), 1027",
        "dir": "TOV1939",
        "release": "v1.8 + v2.0",
        "errata_heading": "On Massive Neutron Cores (1939)",
        "topic": "Exact Solutions",
    },
    {
        "id": "oppenheimer-snyder-1939",
        "namespace": "Einstein1939.OppenheimerSnyder",
        "short_title": "Oppenheimer–Snyder (1939)",
        "title": "On Continued Gravitational Contraction",
        "year": 1939,
        "date_sort": "1939-09-01",
        "citation": "Phys. Rev. 56 (1939), 455–459",
        "dir": "OppenheimerSnyder1939",
        "release": "v1.6",
        "errata_heading": "On Continued Gravitational Contraction (Oppenheimer & Snyder, 1939)",
        "topic": "Exact Solutions",
    },
    {
        "id": "adm-1959",
        "namespace": "Einstein1959.ADM",
        "short_title": "ADM lapse and shift (1959)",
        "title": "Dynamical Structure and Definition of Energy in General Relativity (lapse and shift algebra only)",
        "year": 1959,
        "date_sort": "1959-11-15",
        "citation": "Phys. Rev. 116 (1959), 1322–1330; Gravitation: An Introduction to Current Research (1962), 227–265",
        "dir": "ADM1959",
        "release": "v1.9",
        "errata_heading": "Dynamical Structure and Definition of Energy in General Relativity (1959)",
        "topic": "Foundations of GR",
    },
    {
        "id": "weyl-penrose-1963",
        "namespace": "Einstein1963.WeylPenrose",
        "short_title": "Weyl & Penrose (1963)",
        "title": "Asymptotic Properties of Fields and Space-Times (+ Weyl 1918 conformal curvature)",
        "year": 1963,
        "date_sort": "1963-01-15",
        "citation": "Weyl, Math. Z. 2 (1918), 384–411; Penrose, Phys. Rev. Lett. 10 (1963), 66–68; Proc. Roy. Soc. A 284 (1965), 159",
        "dir": "WeylPenrose1963",
        "release": "v1.9 + v2.3",
        "errata_heading": "Asymptotic Properties of Fields and Space-Times (1963)",
        "topic": "Foundations of GR",
    },
    {
        "id": "kerr-1963",
        "namespace": "Einstein1963.Kerr",
        "short_title": "Kerr (1963)",
        "title": "Gravitational Field of a Spinning Mass as an Example of Algebraically Special Metrics (in Boyer–Lindquist 1967 coordinates)",
        "year": 1963,
        "date_sort": "1963-09-01",
        "citation": "Phys. Rev. Lett. 11 (1963), 237–238; Boyer–Lindquist 1967; Penrose 1969; Christodoulou 1970; Christodoulou–Ruffini 1971",
        "dir": "Kerr1963",
        "release": "v1.6",
        "errata_heading": "Gravitational Field of a Spinning Mass as an Example of Algebraically Special Metrics (1963)",
        "topic": "Exact Solutions",
    },
    {
        "id": "penrose-1965",
        "namespace": "Einstein1965.Penrose",
        "short_title": "Penrose (1965)",
        "title": "Gravitational Collapse and Space-Time Singularities (a focusing comparison and trapped round spheres; + Raychaudhuri 1955)",
        "year": 1965,
        "date_sort": "1965-01-18",
        "citation": "Phys. Rev. Lett. 14 (1965), 57–59; Raychaudhuri, Phys. Rev. 98 (1955), 1123–1126",
        "dir": "Penrose1965",
        "release": "v1.7",
        "errata_heading": "Gravitational Collapse and Space-Time Singularities (1965)",
        "topic": "Exact Solutions",
    },
    {
        "id": "kerr-newman-1965",
        "namespace": "Einstein1965.KerrNewman",
        "short_title": "Kerr–Newman (1965)",
        "title": "Metric of a Rotating, Charged Mass (in Boyer–Lindquist coordinates)",
        "year": 1965,
        "date_sort": "1965-06-01",
        "citation": "Newman, Couch, Chinnapared, Exton, Prakash & Torrence, J. Math. Phys. 6 (1965), 918–919",
        "dir": "KerrNewman1965",
        "release": "v1.7",
        "errata_heading": "Metric of a Rotating, Charged Mass (1965)",
        "topic": "Exact Solutions",
    },
    {
        "id": "hawking-1974",
        "namespace": "Einstein1974.Hawking",
        "short_title": "Horizon formulas (1971–74)",
        "title": "Identities among the Kerr–Newman horizon formulas (Christodoulou–Ruffini 1971; Hawking 1971/1974; Smarr 1973; Bardeen–Carter–Hawking 1973)",
        "year": 1974,
        "date_sort": "1974-03-01",
        "citation": "Nature 248 (1974), 30–31; Commun. Math. Phys. 31 (1973), 161–170; Phys. Rev. Lett. 26 (1971), 1344; 30 (1973), 71",
        "dir": "Hawking1974",
        "release": "v1.7 + v2.1",
        "errata_heading": "Kerr–Newman horizon formulas (1971–1974)",
        "topic": "Exact Solutions",
    },
    {
        "id": "hawking-1975",
        "namespace": "Einstein1975.HawkingRadiation",
        "short_title": "Hawking (1975)",
        "title": "Particle Creation by Black Holes (occupation numbers from supplied Bogoliubov relations)",
        "year": 1975,
        "date_sort": "1975-08-01",
        "citation": "Commun. Math. Phys. 43 (1975), 199–220",
        "dir": "Hawking1975",
        "release": "v1.8",
        "errata_heading": "Particle Creation by Black Holes (1975)",
        "topic": "Quantum & Statistical",
    },
]

TRAEGHEIT_THEOREMS = [
    "energy_ratio_section8",
    "two_complexes",
    "balance_difference",
    "kinetic_difference",
    "second_order",
    "second_order_isBigO",
    "coeff_eq_zero_of_isBigO",
    "mass_decrease",
    "traegheit",
]

DIRS = [
    "Nov1915",
    "Elektrodynamik1905",
    "Lichtquanten1905",
    "Brownsche1905",
    "Grundlage1916",
    "Schwarzschild1916",
    "ReissnerNordstrom1916",
    "Gravitationswellen1918",
    "Naeherung1916",
    "Kosmologie1917",
    "Energiesatz1918",
    "Hamilton1916",
    "DeSitter1918",
    "Prinzipielles1918",
    "Schwerkraft1911",
    "Friedmann1922",
    "Lemaitre1927",
    "EPR1935",
    "OppenheimerSnyder1939",
    "Kerr1963",
    "Penrose1965",
    "KerrNewman1965",
    "Hawking1974",
    "Hawking1975",
    "FLRW1935",
    "TOV1939",
    "EinsteinRosen1935",
    "ADM1959",
    "WeylPenrose1963",
]

SUPPLEMENT_DIRS = ["FLRWSingularity"]

CORE_FILES = [
    {
        "id": "coordinate-gr",
        "file": "EinsteinFormal/Core/CoordinateGR.lean",
        "module": "EinsteinFormal.Core.CoordinateGR",
        "title": "Coordinate-Chart General Relativity Core",
        "subtitle": "Dimension-parametric Fin n → ℝ differential geometry, curvature identities & signature-flip invariance",
    },
    {
        "id": "linearized-gr",
        "file": "EinsteinFormal/Core/LinearizedGR.lean",
        "module": "EinsteinFormal.Core.LinearizedGR",
        "title": "Linearized GR & Diffeomorphism Gauge Invariance",
        "subtitle": "Trace-reversed perturbations, harmonic gauge wave operator □, and exact gauge invariance of R⁽¹⁾ and G⁽¹⁾",
    },
    {
        "id": "manifold-bridge",
        "file": "EinsteinFormal/Core/ManifoldBridge.lean",
        "module": "EinsteinFormal.Core.ManifoldBridge",
        "title": "Mathlib Smooth-Manifold Bridge",
        "subtitle": "Chart-overlap (0,2) tensor law (11), intrinsic bilinear forms, Christoffel law (22), parallel transport & geodesic chart invariance",
    },
    {
        "id": "interop",
        "file": "EinsteinFormal/Core/Interop.lean",
        "module": "EinsteinFormal.Core.Interop",
        "title": "Interop (Mathlib BilinForm & signature conventions)",
        "subtitle": "Convention bridges between Einstein's (−,−,−,+) form and the time-first (+,−,−,−) and MTW (−,+,+,+) forms (no PhysLib dependency), linear pullback invariance & CoordMetricAdapter to Mathlib BilinForm",
    },
    {
        "id": "paper-bridge",
        "file": "EinsteinFormal/Core/PaperBridge.lean",
        "module": "EinsteinFormal.Core.PaperBridge",
        "title": "Historical Paper Equivalence Bridge",
        "subtitle": "Exact definitional & theorem bridges linking Core primitives to Nov1915 and Grundlage1916 without modifying frozen files",
    },
]


def _read(path: str) -> str:
    with open(path, encoding="utf-8") as fh:
        return fh.read()


def _leg_of(fname: str) -> int:
    m = re.search(r"(\d*)[a-z]?\.lean$", fname)
    return int(m.group(1) or 1)


def _leg_label_of(fname: str) -> str:
    m = re.search(r"(\d+[a-z]?)\.lean$", fname)
    return m.group(1) if m else "1"


def _namespace_of(text: str) -> str:
    m = re.search(r"^namespace (\S+)", text, re.M)
    return m.group(1) if m else ""


def _imports_of(text: str) -> List[str]:
    return re.findall(r"^import (\S+)", text, re.M)


def _module_of_relpath(relpath: str) -> str:
    return relpath[:-5].replace("/", ".")


def _line_number(text: str, pos: int) -> int:
    return text.count("\n", 0, pos) + 1


def _extract_module_doc(text: str) -> str:
    m = re.search(r"/-!\s*(.*?)-/", text, re.S)
    return m.group(1).strip() if m else ""


def _extract_not_formalized(mod_doc: str) -> str:
    m = re.search(r"(Not formalized(?:\s+here)?:.*)", mod_doc, re.S)
    if not m:
        return ""
    return " ".join(m.group(1).split())


def _extract_decl_block(lines: List[str], start_idx: int) -> Tuple[str, int]:
    """Return (block_text, end_line_1based) for a top-level declaration starting at start_idx (0-based)."""
    end_idx = start_idx + 1
    in_block_comment = False
    while end_idx < len(lines):
        ln = lines[end_idx]
        stripped = ln.strip()
        if in_block_comment:
            if "-/" in ln:
                in_block_comment = False
            end_idx += 1
            continue
        if stripped.startswith("/--") or stripped.startswith("/-!"):
            break
        if stripped.startswith("/-"):
            if "-/" not in ln:
                in_block_comment = True
            end_idx += 1
            continue
        if re.match(
            r"^(?:def |theorem |lemma |noncomputable |private |protected |abbrev |structure |inductive |section |end |namespace |#)",
            ln,
        ):
            break
        end_idx += 1
    while end_idx > start_idx + 1 and not lines[end_idx - 1].strip():
        end_idx -= 1
    return "\n".join(lines[start_idx:end_idx]), end_idx


def _parse_statements_and_proofs(root: str) -> Tuple[List[dict], Dict[str, dict]]:
    """Extract all Prop statements + 9 Traegheit theorems and pair with proofs."""
    ns_to_paper = {p["namespace"]: p for p in PAPERS_META}

    # Index all theorems in Proofs*.lean
    proof_map: Dict[Tuple[str, str], dict] = {}
    for d in DIRS:
        dpath = os.path.join(root, "EinsteinFormal", d)
        for fname in sorted(os.listdir(dpath)):
            if not re.match(r"Proofs\d*[a-z]?\.lean$", fname):
                continue
            fpath = os.path.join(dpath, fname)
            relpath = f"EinsteinFormal/{d}/{fname}"
            text = _read(fpath)
            lines = text.splitlines()
            file_loc = len(lines)
            ns = _namespace_of(text)
            for m in re.finditer(r"^theorem (\w+) : (\w+) :=", text, re.M):
                thm_name, prop_name = m.group(1), m.group(2)
                start_line = _line_number(text, m.start())
                block, end_line = _extract_decl_block(lines, start_line - 1)
                proof_map[(ns, prop_name)] = {
                    "theorem": thm_name,
                    "proof_file": relpath,
                    "proof_module": _module_of_relpath(relpath),
                    "proof_line": start_line,
                    "proof_end_line": end_line,
                    "proof_loc": end_line - start_line + 1,
                    "proof_file_loc": file_loc,
                }

    # Extract all Statements*.lean
    stmt_files: List[Tuple[int, str, str]] = []
    for d in DIRS:
        dpath = os.path.join(root, "EinsteinFormal", d)
        for fname in os.listdir(dpath):
            if re.match(r"Statements\d*[a-z]?\.lean$", fname):
                stmt_files.append((_leg_of(fname), d, fname))
    stmt_files.sort(key=lambda x: (x[0], x[2]))

    statements: List[dict] = []
    leg_docs: Dict[str, dict] = {}

    for leg, d, fname in stmt_files:
        leg_label = _leg_label_of(fname)
        fpath = os.path.join(root, "EinsteinFormal", d, fname)
        relpath = f"EinsteinFormal/{d}/{fname}"
        text = _read(fpath)
        lines = text.splitlines()
        ns = _namespace_of(text)
        paper = ns_to_paper[ns]
        mod_doc = _extract_module_doc(text)
        imports = _imports_of(text)
        leg_docs[relpath] = {
            "file": relpath,
            "module": _module_of_relpath(relpath),
            "leg": leg,
            "leg_label": leg_label,
            "namespace": ns,
            "paper_id": paper["id"],
            "not_formalized": _extract_not_formalized(mod_doc),
            "imports": imports,
        }

        for m in re.finditer(r"(?:/--((?:(?!-/).)*)-/\s*)?^def (\w+) : Prop", text, re.S | re.M):
            doc_raw = m.group(1) or ""
            doc = " ".join(doc_raw.split())
            prop_name = m.group(2)
            def_pos = text.find(f"def {prop_name} : Prop", m.start())
            start_line = _line_number(text, def_pos)
            decl_code, end_line = _extract_decl_block(lines, start_line - 1)
            pinfo = proof_map.get((ns, prop_name), {})
            statements.append(
                {
                    "id": f"{ns}.{prop_name}",
                    "kind": "prop_statement",
                    "paper_id": paper["id"],
                    "paper_title": paper["title"],
                    "year": paper["year"],
                    "namespace": ns,
                    "leg": leg,
                    "leg_label": leg_label,
                    "statement": prop_name,
                    "theorem": pinfo.get("theorem", ""),
                    "statement_file": relpath,
                    "statement_module": _module_of_relpath(relpath),
                    "statement_line": start_line,
                    "statement_end_line": end_line,
                    "proof_file": pinfo.get("proof_file", ""),
                    "proof_module": pinfo.get("proof_module", ""),
                    "proof_line": pinfo.get("proof_line", 0),
                    "proof_end_line": pinfo.get("proof_end_line", 0),
                    "proof_loc": pinfo.get("proof_loc", 0),
                    "proof_file_loc": pinfo.get("proof_file_loc", 0),
                    "docstring": doc,
                    "lean_code": decl_code,
                    "imports": imports,
                    "errata_ids": [],
                }
            )

    # Extract the 9 indexed theorems of Traegheit1905.lean
    tr_rel = "EinsteinFormal/Traegheit1905.lean"
    tr_text = _read(os.path.join(root, tr_rel))
    tr_lines = tr_text.splitlines()
    tr_ns = _namespace_of(tr_text)
    tr_paper = ns_to_paper[tr_ns]
    tr_imports = _imports_of(tr_text)
    for tname in TRAEGHEIT_THEOREMS:
        pat = re.compile(
            rf"(?:/--((?:(?!-/).)*)-/\s*)?^(?:theorem|lemma) ({re.escape(tname)})(?![\w'])",
            re.S | re.M,
        )
        m = pat.search(tr_text)
        if not m:
            raise ValueError(f"Could not find {tname} in {tr_rel}")
        doc = " ".join((m.group(1) or "").split())
        decl_pos = tr_text.find(f" {tname}", m.start())
        start_line = _line_number(tr_text, decl_pos)
        full_block, end_line = _extract_decl_block(tr_lines, start_line - 1)
        # Split signature before `:= by` or `:=`
        sig_split = re.split(r":=\s*(?:by\b)?", full_block, maxsplit=1)
        sig_code = sig_split[0].rstrip() + " := by sorry"
        proof_loc = full_block.count("\n") + 1
        statements.append(
            {
                "id": f"{tr_ns}.{tname}",
                "kind": "indexed_theorem",
                "paper_id": tr_paper["id"],
                "paper_title": tr_paper["title"],
                "year": tr_paper["year"],
                "namespace": tr_ns,
                "leg": 0,
                "leg_label": "0",
                "statement": tname,
                "theorem": tname,
                "statement_file": tr_rel,
                "statement_module": _module_of_relpath(tr_rel),
                "statement_line": start_line,
                "statement_end_line": end_line,
                "proof_file": tr_rel,
                "proof_module": _module_of_relpath(tr_rel),
                "proof_line": start_line,
                "proof_end_line": end_line,
                "proof_loc": proof_loc,
                "proof_file_loc": len(tr_lines),
                "docstring": doc,
                "lean_code": sig_code,
                "imports": tr_imports,
                "errata_ids": [],
            }
        )

    # Compute amortized proof LOC (helper lemmas in Proofs*.lean share credit across the file's theorems)
    pf_counts: Dict[str, int] = {}
    for s in statements:
        pf = s["proof_file"]
        pf_counts[pf] = pf_counts.get(pf, 0) + 1
    for s in statements:
        cnt = max(pf_counts.get(s["proof_file"], 1), 1)
        s["proof_file_statements"] = cnt
        s["amortized_proof_loc"] = max(s["proof_loc"], round(s["proof_file_loc"] / cnt))

    return statements, leg_docs


def _split_markdown_row(line: str) -> List[str]:
    """Split a 6-column Markdown table row, preserving escaped `\\|` and unescaped `|` in column 6."""
    inner = line.strip()
    if inner.startswith("|"):
        inner = inner[1:]
    if inner.endswith("|"):
        inner = inner[:-1]
    parts = re.split(r"(?<!\\)\|", inner)
    parts = [p.replace(r"\|", "|").strip() for p in parts]
    if len(parts) > 6:
        parts = parts[:5] + ["|".join(parts[5:])]
    if len(parts) != 6:
        raise ValueError(f"Expected 6 columns, got {len(parts)} in row: {line!r}")
    return parts


def _gold_verdict(category: str, kind: str) -> str:
    if kind == "false as stated" or kind == "wrong value":
        return "false_as_printed"
    if kind == "ill-formed":
        return "ill_formed"
    if kind in ("premise absent", "premise stated elsewhere", "convention unstated", "derivation omitted"):
        return "needs_premise_or_convention"
    return "notation_or_wording"


def _has_refutation_witness(effect: str, lean_decls: List[dict]) -> bool:
    eff = effect.lower()
    if any(tok in eff for tok in ("shown false", "refuted", "exhibited", "fails for")):
        return True
    if any("_false" in d["name"].lower() or "unrepairable" in d["name"].lower() for d in lean_decls):
        return True
    return False


def _parse_errata(root: str) -> List[dict]:
    """Parse all 102 errata and 45 deviations from docs/ERRATA-AND-DEVIATIONS.md."""
    heading_to_paper = {p["errata_heading"]: p for p in PAPERS_META}
    md_path = os.path.join(root, "docs", "ERRATA-AND-DEVIATIONS.md")
    text = _read(md_path)

    findings: List[dict] = []
    cur_paper: Optional[dict] = None
    cur_cat: Optional[str] = None

    for line_no, line in enumerate(text.splitlines(), 1):
        if line.startswith("## "):
            heading = line[3:].strip()
            cur_paper = heading_to_paper.get(heading)
            cur_cat = None
        elif cur_paper is not None and line.startswith("### Errata"):
            cur_cat = "erratum"
        elif cur_paper is not None and line.startswith("### Deviations"):
            cur_cat = "deviation"
        elif cur_paper is not None and cur_cat is not None and line.startswith("| "):
            if line.startswith("| # ") or line.startswith("|---"):
                continue
            code, location, kind, finding, lean_cell, effect = _split_markdown_row(line)
            lean_decls = []
            for m in re.finditer(r"\[`([^`]+)`\]\(\.\./([^)]+)\)", lean_cell):
                name, relpath = m.group(1), m.group(2)
                abs_path = os.path.join(root, relpath)
                if not os.path.exists(abs_path):
                    raise FileNotFoundError(f"Errata link target missing: {relpath} (line {line_no})")
                lean_decls.append({"name": name, "file": relpath})
            stated_in_lean = "not stated in lean" not in lean_cell.lower()
            fid = f"{cur_paper['id']}:{cur_cat[0].upper()}:{code}"
            findings.append(
                {
                    "id": fid,
                    "code": code,
                    "paper_id": cur_paper["id"],
                    "paper_title": cur_paper["title"],
                    "namespace": cur_paper["namespace"],
                    "year": cur_paper["year"],
                    "category": cur_cat,
                    "kind": kind,
                    "gold_verdict": _gold_verdict(cur_cat, kind),
                    "location": location,
                    "finding": finding,
                    "effect": effect,
                    "lean_decls": lean_decls,
                    "stated_in_lean": stated_in_lean,
                    "has_refutation_witness": _has_refutation_witness(effect, lean_decls),
                    "source_line": line_no,
                }
            )
    return findings


def _compute_file_metrics_and_deps(root: str) -> Tuple[Dict[str, dict], List[dict], dict]:
    """Compute per-paper LOC/file counts and paper-to-paper dependency edges."""
    ns_to_paper = {p["namespace"]: p for p in PAPERS_META}
    dir_counts: Dict[str, int] = {}
    for p in PAPERS_META:
        dir_counts[p["dir"]] = dir_counts.get(p["dir"], 0) + 1
    dir_to_unique_paper = {p["dir"]: p for p in PAPERS_META if dir_counts[p["dir"]] == 1}
    module_to_paper: Dict[str, str] = {}
    file_imports: List[Tuple[str, str, List[str]]] = []

    per_paper_files: Dict[str, int] = {p["id"]: 0 for p in PAPERS_META}
    per_paper_loc: Dict[str, int] = {p["id"]: 0 for p in PAPERS_META}

    all_files: List[Tuple[str, str]] = []
    # Root + Traegheit
    tr_rel = "EinsteinFormal/Traegheit1905.lean"
    all_files.append((tr_rel, os.path.join(root, tr_rel)))
    for d in DIRS:
        dpath = os.path.join(root, "EinsteinFormal", d)
        for fname in sorted(os.listdir(dpath)):
            if fname.endswith(".lean"):
                rel = f"EinsteinFormal/{d}/{fname}"
                all_files.append((rel, os.path.join(dpath, fname)))

    total_loc = 0
    for rel, fpath in all_files:
        text = _read(fpath)
        loc = text.count("\n") + (0 if text.endswith("\n") else 1)
        total_loc += loc
        ns = _namespace_of(text)
        paper = ns_to_paper.get(ns)
        if not paper:
            parts = rel.split("/")
            if len(parts) >= 3:
                paper = dir_to_unique_paper.get(parts[1])
        if not paper:
            continue
        pid = paper["id"]
        mod = _module_of_relpath(rel)
        module_to_paper[mod] = pid
        per_paper_files[pid] += 1
        per_paper_loc[pid] += loc
        imps = [imp for imp in _imports_of(text) if imp.startswith("EinsteinFormal.")]
        file_imports.append((pid, mod, imps))

    # Include root EinsteinFormal.lean in library file and LOC totals
    root_lean = _read(os.path.join(root, "EinsteinFormal.lean"))
    root_loc = root_lean.count("\n") + (0 if root_lean.endswith("\n") else 1)
    total_loc += root_loc

    edge_map: Dict[Tuple[str, str], set] = {}
    for src_pid, src_mod, imps in file_imports:
        for imp in imps:
            dst_pid = module_to_paper.get(imp)
            if dst_pid and dst_pid != src_pid:
                edge_map.setdefault((src_pid, dst_pid), set()).add(imp)

    edges = [
        {"from": src, "to": dst, "weight": len(mods), "modules": sorted(mods)}
        for (src, dst), mods in sorted(edge_map.items())
    ]

    metrics = {
        pid: {"files": per_paper_files[pid], "loc": per_paper_loc[pid]}
        for pid in per_paper_files
    }
    totals = {
        "subdir_lean_files": len(all_files),
        "lean_files": len(all_files) + 1,
        "subdir_loc": total_loc - root_loc,
        "root_loc": root_loc,
        "total_loc": total_loc,
    }
    return metrics, edges, totals


def _parse_core_modules(root: str) -> List[dict]:
    """Extract structured declaration catalogues from EinsteinFormal/Core/*.lean."""
    modules = []
    decl_pat = re.compile(
        r"(?:/--((?:(?!-/).)*)-/\s*)?^(?:noncomputable\s+)?(def|abbrev|structure|theorem|lemma)\s+(\w+)",
        re.S | re.M,
    )
    for meta in CORE_FILES:
        fpath = os.path.join(root, meta["file"])
        if not os.path.exists(fpath):
            continue
        text = _read(fpath)
        lines = text.splitlines()
        loc = len(lines)
        mod_doc = _extract_module_doc(text)
        imports = _imports_of(text)
        decls = []
        for m in decl_pat.finditer(text):
            kind = m.group(2)
            name = m.group(3)
            # Find the actual declaration line (skip docstring lines)
            sig_search = re.search(
                rf"^(?:noncomputable\s+)?{re.escape(kind)}\s+{re.escape(name)}\b",
                text[m.start():],
                re.M,
            )
            if not sig_search:
                continue
            decl_pos = m.start() + sig_search.start()
            # Skip private declarations
            line_text = text[decl_pos:text.find("\n", decl_pos)]
            if line_text.startswith("private "):
                continue
            start_line = _line_number(text, decl_pos)
            full_block, end_line = _extract_decl_block(lines, start_line - 1)
            # Keep full def/structure/abbrev bodies (up to 18 lines) or signature for theorems
            if kind in ("theorem", "lemma"):
                sig_only = re.split(r":=\s*(?:by\b)?", full_block, maxsplit=1)[0].rstrip()
                code_preview = sig_only
            else:
                preview_lines = full_block.splitlines()[:22]
                code_preview = "\n".join(preview_lines)
                if len(full_block.splitlines()) > 22:
                    code_preview += "\n  -- …"
            doc = " ".join((m.group(1) or "").split())
            decls.append(
                {
                    "name": name,
                    "kind": kind,
                    "line": start_line,
                    "end_line": end_line,
                    "docstring": doc,
                    "code": code_preview,
                }
            )
        modules.append(
            {
                **meta,
                "loc": loc,
                "imports": imports,
                "module_doc": mod_doc,
                "declarations": decls,
                "def_count": sum(1 for d in decls if d["kind"] in ("def", "abbrev", "structure")),
                "theorem_count": sum(1 for d in decls if d["kind"] in ("theorem", "lemma")),
            }
        )
    return modules


def load_corpus(root: str = ROOT) -> dict:
    """Load the entire EinsteinFormal corpus into a single verified dictionary."""
    statements, leg_docs = _parse_statements_and_proofs(root)
    findings = _parse_errata(root)
    metrics, edges, totals = _compute_file_metrics_and_deps(root)
    core_modules = _parse_core_modules(root)

    # Cross-link statements <-> findings
    stmt_by_file_and_name: Dict[Tuple[str, str], dict] = {}
    stmt_by_ns_and_name: Dict[Tuple[str, str], dict] = {}
    for s in statements:
        stmt_by_file_and_name[(s["statement_file"], s["statement"])] = s
        stmt_by_ns_and_name[(s["namespace"], s["statement"])] = s

    for f in findings:
        linked_stmt_ids = []
        for d in f["lean_decls"]:
            # Exact match on statement file + name
            s = stmt_by_file_and_name.get((d["file"], d["name"]))
            if not s:
                # Handle qualified names like Nov25.Eq8a
                short = d["name"].split(".")[-1]
                s = stmt_by_file_and_name.get((d["file"], short))
            if not s:
                s = stmt_by_ns_and_name.get((f["namespace"], d["name"]))
            if s:
                if f["id"] not in s["errata_ids"]:
                    s["errata_ids"].append(f["id"])
                if s["id"] not in linked_stmt_ids:
                    linked_stmt_ids.append(s["id"])
        f["statement_ids"] = linked_stmt_ids

    # Build enriched paper list
    papers = []
    for p in PAPERS_META:
        pid = p["id"]
        p_stmts = [s for s in statements if s["paper_id"] == pid]
        p_errata = [f for f in findings if f["paper_id"] == pid and f["category"] == "erratum"]
        p_devs = [f for f in findings if f["paper_id"] == pid and f["category"] == "deviation"]
        p_entry = dict(p)
        p_entry.update(
            {
                "statement_count": len(p_stmts),
                "prop_statement_count": sum(1 for s in p_stmts if s["kind"] == "prop_statement"),
                "errata_count": len(p_errata),
                "deviation_count": len(p_devs),
                "files": metrics[pid]["files"],
                "loc": metrics[pid]["loc"],
                "depends_on": sorted({e["to"] for e in edges if e["from"] == pid}),
                "depended_by": sorted({e["from"] for e in edges if e["to"] == pid}),
            }
        )
        papers.append(p_entry)

    prop_count = sum(1 for s in statements if s["kind"] == "prop_statement")
    thm_count = sum(1 for s in statements if s["kind"] == "indexed_theorem")
    errata_count = sum(1 for f in findings if f["category"] == "erratum")
    dev_count = sum(1 for f in findings if f["category"] == "deviation")

    core_loc = sum(m["loc"] for m in core_modules)
    core_files = len(core_modules)
    core_decls = sum(len(m["declarations"]) for m in core_modules)
    # Library files outside the papers and the listed Core modules: the other Core modules and the modern supplement.
    listed = {os.path.basename(m["file"]) for m in CORE_FILES}
    cpath = os.path.join(root, "EinsteinFormal", "Core")
    other = [os.path.join(cpath, f) for f in sorted(os.listdir(cpath)) if f.endswith(".lean") and f not in listed]
    for d in SUPPLEMENT_DIRS:
        dpath = os.path.join(root, "EinsteinFormal", d)
        other += [os.path.join(dpath, f) for f in sorted(os.listdir(dpath)) if f.endswith(".lean")]
    other_files = len(other)
    other_loc = sum(len(_read(f).splitlines()) for f in other)

    return {
        "version": RELEASE_VERSION,
        "repo_url": REPO_URL,
        "summary": {
            "papers": len(papers),
            "prop_statements": prop_count,
            "indexed_theorems": thm_count,
            "total_targets": len(statements),
            "errata": errata_count,
            "deviations": dev_count,
            "total_findings": len(findings),
            "refutation_witnesses": sum(1 for f in findings if f["has_refutation_witness"]),
            "lean_files": totals["lean_files"] + core_files + other_files,
            "subdir_lean_files": totals["subdir_lean_files"] + core_files + other_files,
            "total_loc": totals["total_loc"] + core_loc + other_loc,
            "subdir_loc": totals["subdir_loc"] + core_loc + other_loc,
            "core_files": core_files,
            "core_loc": core_loc,
            "core_declarations": core_decls,
        },
        "papers": papers,
        "statements": statements,
        "findings": findings,
        "dependencies": edges,
        "legs": list(leg_docs.values()),
        "core_modules": core_modules,
    }


if __name__ == "__main__":
    data = load_corpus()
    s = data["summary"]
    print(
        f"Loaded v{data['version']}: {s['papers']} papers, {s['prop_statements']} Prop statements + "
        f"{s['indexed_theorems']} Traegheit theorems, {s['errata']} errata + {s['deviations']} deviations "
        f"({s['refutation_witnesses']} with refutation witnesses), {s['lean_files']} files, "
        f"{s['total_loc']} LOC, {len(data['dependencies'])} cross-paper edges."
    )
