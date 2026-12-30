"""Generate the interactive 'Annotated Einstein' static web explorer.

Python 3 standard library only. Reads live metadata directly from the Lean 4
sources and docs/ERRATA-AND-DEVIATIONS.md via scripts/corpus_parser.py.

Usage:
    python3 scripts/build_site.py                  # builds into _site/
    python3 scripts/build_site.py --out _site --verify
"""

from __future__ import annotations

import argparse
import json
import os
import re
import sys
from pathlib import Path

SCRIPT_DIR = os.path.dirname(os.path.abspath(__file__))
if SCRIPT_DIR not in sys.path:
    sys.path.insert(0, SCRIPT_DIR)

from corpus_parser import ROOT, load_corpus  # noqa: E402

FLAGSHIP_HIGHLIGHTS = [
    {
        "title": "1916 Gravitational-Wave Directional Mean",
        "tag": "Erratum · Refuted",
        "paper_id": "naeherung-1916",
        "finding_id": "naeherung-1916:E:S4",
        "statement_id": "Einstein1916.Naeherung.EqMean695",
        "summary": (
            "Einstein asserts the directional average of (20) is ⅔ ΣJ⃛² from rotational invariance "
            "and radial symmetry. Lean proves those two conditions do not fix it: the true average is "
            "(7 ΣJ⃛² + (ΣJ⃛_αα)²)/15, and total (21) exceeds the true total by ϰ/80π · [ΣJ⃛² − ⅓(ΣJ⃛_αα)²]."
        ),
        "latex": r"\langle (20)\rangle = \frac{7\,\sum \dddot{J}_{\alpha\beta}^2 + (\sum \dddot{J}_{\alpha\alpha})^2}{15}",
        "formula_fallback": "⟨(20)⟩ = (7 ΣJ⃛² + (ΣJ⃛_αα)²) / 15",
    },
    {
        "title": "1916 Nachtrag Count of Plane-Wave Constants",
        "tag": "Erratum · Refuted",
        "paper_id": "naeherung-1916",
        "finding_id": "naeherung-1916:E:S6",
        "statement_id": "Einstein1916.Naeherung.EqTen696",
        "summary": (
            "The Nachtrag claims √g = 1 leaves only α₂₂, α₃₃, α₂₃. Lean proves the first-order "
            "solution space has dimension five—coordinate wave types a, b, c survive—and proves the "
            "claim holds modulo those waves or with α_μ4 = 0 added."
        ),
    },
    {
        "title": "1916 Grundlage (70a): Factor of Two in α",
        "tag": "Erratum · Wrong Value",
        "paper_id": "grundlage-1916",
        "finding_id": "grundlage-1916:E:M28",
        "statement_id": "Einstein1916.Grundlage.EqAlpha70a",
        "summary": (
            "The Annalen first printing gives α = ϰM/8π instead of ϰM/4π, halving the light-deflection "
            "constant in (74). Lean states and proves α = ϰM/4π outside a homogeneous sphere."
        ),
    },
    {
        "title": "1916 Radiation Units: 1/c⁴ vs 1/c³",
        "tag": "Erratum · Dimensional Slip",
        "paper_id": "naeherung-1916",
        "finding_id": "naeherung-1916:E:M15",
        "statement_id": "Einstein1916.Naeherung.EqUnits695",
        "summary": (
            "Converting (21) to seconds and erg, p. 695 prints 1/c⁴ where dimensional conversion "
            "from Einstein's c = 1 units requires 1/c³—off by a factor of c (~3×10¹⁰)."
        ),
    },
    {
        "title": "1918 de Sitter Horizon: Not a True Singularity",
        "tag": "Erratum · Refuted",
        "paper_id": "desitter-1918",
        "finding_id": "desitter-1918:E:S1",
        "statement_id": "Einstein1918.DeSitter.EqEcht",
        "summary": (
            "Einstein argues r = πR/2 is a genuine singularity requiring surface matter. Lean exhibits "
            "a regular chart at every point of r = πR/2 in which, for ϰ ≠ 0, the field equations with "
            "λ = 3/R² hold only with T = 0."
        ),
    },
    {
        "title": "1918 Prinzipielles: Vacuum Solution with λ > 0",
        "tag": "Erratum · Refuted",
        "paper_id": "prinzipielles-1918",
        "finding_id": "prinzipielles-1918:E:S1",
        "statement_id": "Einstein1918.Prinzipielles.EqVac243",
        "summary": (
            "Responding to Mach's principle, Einstein states there appears to be no singularity-free "
            "vacuum solution of the λ-modified field equations. Lean constructs de Sitter's regular "
            "solution on all of ℝ⁴ with T_μν = 0 for every λ > 0."
        ),
    },
    {
        "title": "1918 Energiesatz Nachtrag: Field Energy Share",
        "tag": "Erratum · Refuted",
        "paper_id": "energiesatz-1918",
        "finding_id": "energiesatz-1918:E:S6",
        "statement_id": "Einstein1918.Energiesatz.NachLast459",
        "summary": (
            "The Nachtrag claims the gravitational field contributes nothing to the total energy in "
            "the alternative coordinates. Lean proves J₄ = 0 in that chart and the field share is "
            "−ρ₀V (or −(3/2)ρ₀V without the λ-term)."
        ),
    },
    {
        "title": "1917 Cosmology: Discrete Star-System Counterexample",
        "tag": "Leg 59c · Discrete Stars",
        "paper_id": "kosmologie-1917",
        "finding_id": "kosmologie-1917:D:S1",
        "statement_id": "Einstein1917.Kosmologie.EqStars143",
        "summary": (
            "Einstein claims Poisson's equation forces the local star-average density ρ to drop faster "
            "than 1/r² for φ to have a finite limit at infinity. Leg 59c constructs an explicit infinite "
            "discrete system of equal-mass point stars in cubic-lattice shells whose exact discrete cube "
            "mean satisfies ρ̄r² ≥ 1/2, while the 3D discrete Newtonian potential tends to 0 at infinity at "
            "points at distance at least 2^n from every star of shell n, and the radial Gauss potential has a "
            "limit (wider cubes of side 2^(14n) give ρ̄r² → 0)."
        ),
    },
    {
        "title": "1918 Quadrupole Flux Chain: Equation (29)",
        "tag": "Erratum · Factor of √2",
        "paper_id": "gravitationswellen-1918",
        "finding_id": "gravitationswellen-1918:E:M12b",
        "statement_id": "Einstein1918.Gravitationswellen.Eq29",
        "summary": (
            "Tracing Einstein's famous factor-of-two slip from (16) → (27) → (29) → (30): Lean "
            "derives both the printed √ϰ/8πR and the corrected √(2ϰ)/8πR needed for (28) to match (9)."
        ),
    },
    {
        "title": "1922 Friedmann–Einstein Non-Stationary Universe",
        "tag": "Erratum · Retracted 1923",
        "paper_id": "friedmann-1922",
        "finding_id": "friedmann-1922:E:S1",
        "statement_id": "Einstein1922.Friedmann.EqEinstein1922Error",
        "summary": (
            "In his 1922 Bemerkung (Z. Phys. 11, 326), Einstein argued Div T = 0 forces ∂ρ/∂x₄ = 0 and R' = "
            "0. Lean proves ∇_μ T^μ_3 = (ρR³)'/R³ and that a closed solution of the field equations with "
            "positive density, R'(0) ≠ 0 and ρ'(0) ≠ 0 exists, in line with Einstein's 1923 Notiz withdrawing "
            "the remark."
        ),
    },
    {
        "title": "1916 Grundlage Footnote on B_μν + λ g_μν B",
        "tag": "Erratum · Witness λ = −¼",
        "paper_id": "grundlage-1916",
        "finding_id": "grundlage-1916:E:S10",
        "statement_id": "Einstein1916.Grundlage.EqFootnoteLam",
        "summary": (
            "Footnote 1 of p. 804 says that setting B_μν + λ g_μν (g^αβ B_αβ) = 0 leads back to "
            "B_μν = 0; Lean shows that this second sentence is false at λ = −¼."
        ),
    },
    {
        "title": "1916 Grundlage Uniqueness & the λ g_μν Term",
        "tag": "Deviation · Cosmology Seed",
        "paper_id": "grundlage-1916",
        "finding_id": "grundlage-1916:D:S11",
        "statement_id": "Einstein1916.Grundlage.EqCosmoTerm",
        "summary": (
            "The uniqueness remark 'keinen Tensor zweiten Ranges' on pp. 803–804 omits c g_μν—the exact "
            "cosmological term Einstein introduced in 1917—which is excluded only by p. 803's "
            "condition that constant Minkowski metrics solve the vacuum equations."
        ),
        "latex": r"G_{\mu\nu} + \lambda\,g_{\mu\nu} = -\kappa\,T_{\mu\nu}",
        "formula_fallback": "G_μν + λ g_μν = −ϰ T_μν",
    },
    {
        "title": "1916 Schwarzschild: Exterior, Interior & the 9/8 Limit",
        "tag": "v1.4 · Exact Solutions",
        "paper_id": "schwarzschild-1916",
        "finding_id": "",
        "statement_id": "Einstein1916.Schwarzschild.EqBuchdahlBound",
        "summary": (
            "Both Schwarzschild (1916) solutions over Core.CoordinateGR: the 16 vacuum equations of the "
            "exterior metric, the transformation to Schwarzschild's auxiliary coordinates, the Kretschmann "
            "scalar K = 12 α²/r⁶ (not in the print), the interior solution of uniform density with the metric "
            "values matched at the surface, and Schwarzschild's limit R_a > (9/8) α."
        ),
        "latex": r"K = \frac{12\alpha^2}{r^6}, \qquad R_a > \frac{9}{8}\,\alpha",
        "formula_fallback": "K = 12 α² / r⁶,   R_a > (9/8) α",
    },
    {
        "title": "1927 Lemaître: Field Equations, Redshift & the Velocity–Distance Law",
        "tag": "v1.4 · Cosmology",
        "paper_id": "lemaitre-1927",
        "finding_id": "",
        "statement_id": "Einstein1927.Lemaitre.EqHubbleLemaitreLaw",
        "summary": (
            "Lemaître's field equations with pressure for the closed model, the conservation law d(ρR³)/dt + "
            "p d(R³)/dt = 0, the redshift relation 1 + z = R(t₀)/R(t_e) for rays with a fixed value of "
            "∫dt/R, the sign of R'' on either side of Einstein's static radius R_E for dust with its λ and mass (the instability is not stated as a statement about solutions), and "
            "the small-distance limit z / d → R'(t₀)/R(t₀) = H(t₀)."
        ),
        "latex": r"\lim_{t_e \to t_0^-}\frac{R(t_0)/R(t_e) - 1}{R(t_0)\int_{t_e}^{t_0} dt/R(t)} = \frac{R'(t_0)}{R(t_0)}",
        "formula_fallback": "lim (z / d) = R'(t₀) / R(t₀)",
    },
    {
        "title": "1905 Light Quanta & Brownian Motion: Selected Results",
        "tag": "v1.4 · 1905",
        "paper_id": "brownsche-1905",
        "finding_id": "",
        "statement_id": "Einstein1905.Brownsche.EqMeanSqDisplacement1905",
        "summary": (
            "Selected results of Einstein's two other 1905 papers: the divergence of the Rayleigh–Jeans "
            "energy, the volume dependence of the entropy in Wien's regime, Stokes's rule, the relation Π ε = "
            "(R/N) β ν − P (true here by the definition of Π), D = (RT/N)/(6πkP), the 1D diffusion equation, "
            "and the Lebesgue integrals ∫ f = n and ⟨x²⟩ = 2Dt. The counting argument for light quanta is not "
            "formalized."
        ),
        "latex": r"\Pi\,\varepsilon = \frac{R}{N}\beta\nu - P, \qquad \langle x^2 \rangle = 2Dt = \frac{RT}{N}\frac{t}{3\pi k P}",
        "formula_fallback": "Π ε = (R/N) β ν − P,   ⟨x²⟩ = 2 D t = (RT/N) t / (3 π k P)",
    },
    {
        "title": "Schwarzschild in Eddington–Finkelstein & Kruskal–Szekeres Coordinates",
        "tag": "v1.5 · Coordinates",
        "paper_id": "schwarzschild-1916",
        "finding_id": "",
        "statement_id": "Einstein1916.Schwarzschild.EqKruskalSzekeres",
        "summary": (
            "In ingoing Eddington–Finkelstein coordinates the metric satisfies the 16 vacuum equations at "
            "every point with r > 0 and sin θ ≠ 0, including r = α; at and inside r = α every future-directed causal vector "
            "has dr ≤ 0; and the closed-form curve of radial infall passes r = α at finite proper time (its "
            "geodesic equation is not stated). The Kruskal–Szekeres map is given on regions I and II with its "
            "pullback identity; the maximal extension is not stated."
        ),
        "latex": r"X^2 - T^2 = \left(\frac{r}{\alpha} - 1\right)e^{r/\alpha} > -1, \qquad \tau_{\mathrm{infall}} = \frac{2}{3}\alpha",
        "formula_fallback": "X² − T² = (r/α − 1) exp(r/α) > −1,   τ_infall = (2/3) α",
    },
    {
        "title": "Reissner–Nordström Metric & a Vacuum Reduction toward Birkhoff's Theorem",
        "tag": "v1.5 · Exact Solutions",
        "paper_id": "reissner-nordstrom-1916",
        "finding_id": "",
        "statement_id": "Einstein1916.ReissnerNordstrom.EqBirkhoffTheorem",
        "summary": (
            "Inside a supplied diagonal ansatz in the areal radius, a C² vacuum solution has B = 1 − α/r and "
            "A = f(t) B (Birkhoff's theorem for a general spherically symmetric metric is not stated). The "
            "Reissner–Nordström metric satisfies the 16 Einstein–Maxwell equations, with Kretschmann scalar K "
            "= 12α²/r⁶ − 48αQ²/r⁷ + 56Q⁴/r⁸, and the zeros of f are worked out for M > 0, Q ≠ 0. Nordström (1918) "
            "prints the solution and its two zeros (p. 1242); the curvature invariant and the bounds on the zeros are "
            "not in the prints."
        ),
        "latex": r"f(r) = 1 - \frac{2M}{r} + \frac{Q^2}{r^2}, \qquad r_\pm = M \pm \sqrt{M^2 - Q^2}",
        "formula_fallback": "f(r) = 1 − 2M/r + Q²/r²,   r_± = M ± √(M² − Q²)",
    },
    {
        "title": "1963 Kerr Metric in Boyer–Lindquist Coordinates",
        "tag": "v1.6 · Kerr",
        "paper_id": "kerr-1963",
        "finding_id": "",
        "statement_id": "Einstein1963.Kerr.EqKerrVacuum",
        "summary": (
            "The 16 vacuum equations of the Kerr metric in Boyer–Lindquist coordinates over "
            "Core.CoordinateGR, its determinant −Σ² sin² θ, the limits a = 0 (Schwarzschild) and M = 0 "
            "(flat), the roots of Δ and the ergosurface r_E(θ) = M + √(M² − a² cos² θ), the angular velocity "
            "Ω_H for which ∂_t + Ω_H ∂_φ is null at r₊, and a timelike vector of negative Killing energy in "
            "the ergoregion. The Penrose process itself is not stated."
        ),
        "latex": r"R_{\mu\nu}(g_{\mathrm{Kerr}}) = 0, \qquad \Omega_H = \frac{a}{2 M r_+}, \qquad M_{\mathrm{irr}}^2 = \frac{M r_+}{2}",
        "formula_fallback": "R_μν(g_Kerr) = 0,   Ω_H = a / (2 M r_+),   M_irr² = M r_+ / 2",
    },
    {
        "title": "1939 Oppenheimer–Snyder: Dust Surface Reaching r = 2M",
        "tag": "v1.6 · Collapse",
        "paper_id": "oppenheimer-snyder-1939",
        "finding_id": "",
        "statement_id": "Einstein1939.OppenheimerSnyder.EqOSHorizonFormation",
        "summary": (
            "A closed (k = +1, λ = 0) dust interior in cycloid form with boundary χ₀ ∈ (0, π/2) and exterior "
            "Schwarzschild mass M = (a₀/2) sin³ χ₀: scalar identities at the boundary (mass, speed, one "
            "component of the extrinsic curvature), the surface reaching R_s = 2 M at finite proper time, and "
            "dt/dτ → +∞ there. The 1939 paper treats the marginally bound case (f² = 1), not this closed interior, "
            "matches the two sides by continuity (p. 458) and states the approach to r = 2M only as a limit "
            "(pp. 455, 456, 459); none of these statements is printed there. No glued spacetime and no event horizon is stated."
        ),
        "latex": r"M = \frac{a_0}{2}\sin^3\chi_0, \qquad \eta_h = \pi - 2\chi_0, \qquad \frac{dt}{d\tau}\xrightarrow{\eta\to\eta_h^-}+\infty",
        "formula_fallback": "M = (a₀/2) sin³ χ₀,   η_h = π − 2χ₀,   dt/dτ → +∞",
    },
    {
        "title": "Singlet Correlations, Bell–CHSH Bounds & the 2√2 Bound",
        "tag": "v1.6 · Quantum Foundations",
        "paper_id": "epr-1935",
        "finding_id": "",
        "statement_id": "Einstein1935.EPR.EqBellViolationAndTsirelson",
        "summary": (
            "The singlet correlation E_QM(a, b) = −cos(a − b) in Bohm's spin form, the CHSH bound |S| ≤ 2 and "
            "over any probability space (Ω, μ), Bell's three-angle inequality for perfectly anticorrelated "
            "responses (B = −A), the violations 2√2 > 2 and 3/2 "
            "> 1 by the singlet (so no local hidden-variable model reproduces it), and |S| ≤ 2√2 for the "
            "singlet with spin directions in one plane. The argument of the 1935 paper is not formalized."
        ),
        "latex": r"|S_{\mathrm{LHV}}| \le 2 \;<\; 2\sqrt{2} = \max_{a,a',b,b'} |S_{\mathrm{QM}}|",
        "formula_fallback": "|S_LHV| ≤ 2 < 2√2 = max |S_QM|",
    },
    {
        "title": "1965 Focusing Comparison & Trapped Round Spheres",
        "tag": "v1.7 · Focusing",
        "paper_id": "penrose-1965",
        "finding_id": "",
        "statement_id": "Einstein1965.Penrose.EqPenroseTrappedFocusing",
        "summary": (
            "The algebraic decomposition tr(B²) = θ²/d + ‖σ‖² − ‖ω‖² for d ≥ 1, a comparison lemma (a real "
            "function with θ' ≤ −θ²/d and θ₀ < 0 on [0, L] has L < −d/θ₀), and the signs of the two null "
            "expansions of round spheres in Eddington–Finkelstein coordinates (both negative for r < α). "
            "Penrose's singularity theorem is not stated."
        ),
        "latex": r"\frac{d\theta}{d\lambda} \le -\frac{\theta^2}{d} \;\Longrightarrow\; \lambda_* \le -\frac{d}{\theta_0}, \qquad \theta_+ = \frac{1 - \alpha/r}{r} < 0",
        "formula_fallback": "dθ/dλ ≤ −θ²/d ⇒ λ_* ≤ −d/θ₀,   θ_+ = (1 − α/r)/r < 0",
    },
    {
        "title": "1965 Kerr–Newman Metric: Einstein–Maxwell Equations",
        "tag": "v1.7 · Einstein–Maxwell",
        "paper_id": "kerr-newman-1965",
        "finding_id": "",
        "statement_id": "Einstein1965.KerrNewman.EqKerrNewmanEinsteinMaxwell",
        "summary": (
            "In Boyer–Lindquist coordinates: F_μν = ∂_μ A_ν − ∂_ν A_μ, dF = 0 for all 64 index triples, ∇_μ "
            "F^μν = 0, a trace-free stress tensor, vanishing Ricci scalar, and the 16 equations G_μν = −8π "
            "T^EM_μν, with the limits Q = 0 (Kerr) and a = 0 (Reissner–Nordström)."
        ),
        "latex": r"G_{\mu\nu}(g_{\mathrm{KN}}) = -8\pi\,T^{\mathrm{EM}}_{\mu\nu}, \qquad \nabla_\mu F^{\mu\nu} = 0, \qquad \Delta = r^2 - 2Mr + a^2 + Q^2",
        "formula_fallback": "G_μν(g_KN) = −8π T^EM_μν,   ∇_μ F^μν = 0,   Δ = r² − 2Mr + a² + Q²",
    },
    {
        "title": "1971–1974 Identities among the Kerr–Newman Horizon Formulas",
        "tag": "v1.7 · Horizon formulas",
        "paper_id": "hawking-1974",
        "finding_id": "",
        "statement_id": "Einstein1974.Hawking.EqFirstLawBlackHoleMechanics",
        "summary": (
            "For the closed-form horizon quantities of Kerr–Newman: the Christodoulou–Ruffini mass formula "
            "and Smarr's formula, the differential dM = (κ/8π)dA + Ω_H dJ + Φ_H dQ of the mass formula "
            "(HasFDerivAt), the 29.3% bound on the energy radiated when two Schwarzschild black holes merge, "
            "under the hypothesis that the "
            "area does not decrease, T_H = ℏκ/(2π k_B) with dT_H/dM < 0 for Schwarzschild, and κ = 0 at "
            "extremality. The quantities are not computed from the metric, and the laws of black-hole "
            "mechanics are not proved."
        ),
        "latex": r"dM = \frac{\kappa}{8\pi}\,dA + \Omega_H\,dJ + \Phi_H\,dQ = T_H\,dS_{\mathrm{BH}} + \Omega_H\,dJ + \Phi_H\,dQ \quad (\ell_P^2 = \hbar)",
        "formula_fallback": "dM = (κ/8π) dA + Ω_H dJ + Φ_H dQ = T_H dS_BH + Ω_H dJ + Φ_H dQ   (ℓ_P² = ℏ)",
    },
    {
        "title": "1975 Occupation Numbers from Supplied Bogoliubov Relations",
        "tag": "v1.8 · Occupation numbers",
        "paper_id": "hawking-1975",
        "finding_id": "",
        "statement_id": "Einstein1975.HawkingRadiation.EqBogoliubovThermalRatio",
        "summary": (
            "Identities for the Kruskal null coordinates of Schwarzschild (U = −e^{−κ u}); from a supplied "
            "normalization and a supplied ratio ‖α‖²/‖β‖² = e^{2π ω/κ}, the Bose–Einstein occupation number "
            "and its Fermi–Dirac and greybody variants; the Wien and Rayleigh–Jeans limits; P(M) ∝ M⁻²; and "
            "the lifetime M₀³/(3γ) for a supplied law dM/dt = −γ/M². No quantum field is defined, and the "
            "ratio is not derived. Of the 36 clauses 15 are in the paper wholly or in part, about half of them in words only."
        ),
        "latex": r"|\alpha_\omega|^2 - |\beta_\omega|^2 = 1,\; |\alpha_\omega|^2 = e^{\hbar\omega/(k_B T_H)}|\beta_\omega|^2 \;\Longrightarrow\; |\beta_\omega|^2 = \frac{1}{e^{\hbar\omega/(k_B T_H)} - 1}",
        "formula_fallback": "|α|² − |β|² = 1 and |α|² = exp(ℏω/(k_B T_H)) |β|² ⇒ |β|² = (exp(ℏω/(k_B T_H)) − 1)⁻¹",
    },
    {
        "title": "1935–1937 Robertson–Walker Metric: Field Equations & Distances",
        "tag": "v1.8 · Cosmology",
        "paper_id": "flrw-1935",
        "finding_id": "",
        "statement_id": "Einstein1935.FLRW.EqRWEinsteinEquations",
        "summary": (
            "For the Robertson–Walker metric with any real k, the 16 field equations computed over "
            "Core.CoordinateGR are equivalent to the two Friedmann equations (closed, flat and open cases at "
            "once); dt₀/dt_e = 1 + z for rays with a fixed value of ∫dt/a; d_L = (1 + z)² d_A for the closed "
            "forms, by their definitions; and d²d_L/dz²|_{z=0} = (1 − q₀)/H₀. That the symmetry forces this "
            "metric, and Etherington's theorem for a general spacetime, are not stated."
        ),
        "latex": r"3\frac{\dot{a}^2 + k}{a^2} - \lambda = \kappa\rho, \qquad d_L = (1 + z)^2 d_A, \qquad \left.\frac{d^2 d_L}{dz^2}\right|_{z=0} = \frac{1 - q_0}{H_0}",
        "formula_fallback": "3(a'² + k)/a² − λ = κρ,   d_L = (1 + z)² d_A,   d²d_L/dz²|_{z=0} = (1 − q₀)/H₀",
    },
    {
        "title": "1939 Tolman–Oppenheimer–Volkoff Equations & the 8/9 Bound",
        "tag": "v1.8 · Relativistic Stars",
        "paper_id": "tov-1939",
        "finding_id": "",
        "statement_id": "Einstein1939.TOV.EqBuchdahlCompactnessBound",
        "summary": (
            "The Tolman–Oppenheimer–Volkoff equations derived from the 16 components of Core.einsteinTensor, "
            "Schwarzschild's 1916 interior solution as a solution of them, and 2M/R < 8/9 for supplied "
            "profiles under the statement's hypotheses, among them Buchdahl's identity, (m/r³)' ≤ 0, ζ "
            "continuous on [0, R], matching at the surface and ζ(0) > 0."
        ),
        "latex": r"\frac{dp}{dr} = -\frac{(\rho + p)(m + 4\pi r^3 p)}{r(r - 2m)}, \qquad \zeta(0) > 0 \;\Longrightarrow\; \frac{2M}{R} < \frac{8}{9}",
        "formula_fallback": "dp/dr = −(ρ + p)(m + 4πr³p)/(r(r − 2m)),   ζ(0) > 0 ⇒ 2M/R < 8/9",
    },
    {
        "title": "1935 Einstein–Rosen Bridge & a Light-Cone Lemma",
        "tag": "v1.9 · Bridge",
        "paper_id": "einstein-rosen-1935",
        "finding_id": "",
        "statement_id": "Einstein1935.EinsteinRosen.EqEinsteinRosenKruskalNonTraversable",
        "summary": (
            "The two-sheeted metric gER (g_uu = −4α and g_tt = 0 at u = 0), its 16 vacuum equations on u ≠ 0, "
            "A''(0) = 16πα > 0 for the area of the throat, its pullback from the Kruskal form on both sheets, "
            "and a lemma in the (X, T) plane: a differentiable curve with |X'| ≤ T' that starts in X > |T| "
            "does not reach X < −|T|. That no causal curve of the metric crosses the bridge is not stated."
        ),
        "latex": r"ds^2_{\mathrm{ER}} = \frac{u^2}{u^2+\alpha}dt^2 - 4(u^2+\alpha)du^2 - (u^2+\alpha)^2 d\Omega^2, \qquad |X'(s)| \le T'(s) \implies \neg(X(s_1) < -|T(s_1)|)",
        "formula_fallback": "ds²_ER = (u²/(u²+α))dt² − 4(u²+α)du² − (u²+α)²dΩ²,   |X'| ≤ T' ⇒ not X(s₁) < −|T(s₁)|",
    },
    {
        "title": "1959 Lapse and Shift: Determinant, Inverse & −2 G_nn",
        "tag": "v1.9 · Lapse and shift",
        "paper_id": "adm-1959",
        "finding_id": "",
        "statement_id": "Einstein1959.ADM.EqADMExtrinsicCurvatureAndConstraints",
        "summary": (
            "For a metric in lapse and shift form with constant coefficients: det(gADM) = −N² det γ and the "
            "block inverse gADMInv; π^{ij} = √γ(K^{ij} − Kγ^{ij}) and its inversion; −2 G_μν n^μ n^ν = "
            "(H₁ + H₂ + H₃)² − (H₁² + H₂² + H₃²) with H_i = a_i′/(N a_i) for a diagonal homogeneous metric "
            "(no K_ij is computed there); and identities for Painlevé–Gullstrand slices with "
            "supplied extrinsic curvature. No action, Hamiltonian or evolution equation is stated."
        ),
        "latex": r"\pi^{ij} = \sqrt{\gamma}(K^{ij} - K\gamma^{ij}), \qquad -2\,G_{\mu\nu}n^\mu n^\nu = (H_1+H_2+H_3)^2 - (H_1^2+H_2^2+H_3^2)",
        "formula_fallback": "π^{ij} = √γ (K^{ij} − K γ^{ij}),   −2 G_μν n^μ n^ν = (H₁+H₂+H₃)² − (H₁²+H₂²+H₃²)",
    },
    {
        "title": "1918/1963 Weyl Tensor & the Conformal Map of Minkowski Space",
        "tag": "v1.9 · Conformal map",
        "paper_id": "weyl-penrose-1963",
        "finding_id": "",
        "statement_id": "Einstein1963.WeylPenrose.EqPenroseConformalCompactification",
        "summary": (
            "The traces of the Weyl tensor vanish for a symmetric invertible metric with symmetric Ricci "
            "tensor; all components of C_ρσμν vanish for the Robertson–Walker metric, while C² = 12α²/r⁶ for "
            "Schwarzschild; and for Minkowski space the conformal pullback identity holds on the open "
            "diamond, with Ω = 0 on T = π − χ (0 < χ < π) and limits along outgoing rays. That the map is a bijection and "
            "that the boundary is null are not stated."
        ),
        "latex": r"J^\top g_{\mathrm{Mink}} J = \Omega^{-2} g_{\mathrm{cyl}}, \qquad \Omega(T,\chi) = \cos T + \cos\chi, \qquad (T,\chi)(r,\,u+r) \xrightarrow{r\to\infty} (\tfrac{\pi}{2}+\arctan u,\, \tfrac{\pi}{2}-\arctan u)",
        "formula_fallback": "Jᵀ g_Mink J = Ω⁻² g_cyl,   Ω = cos T + cos χ,   (T, χ)(r, u+r) → (π/2 + arctan u, π/2 − arctan u)",
    },
    {
        "title": "Curvature under a Change of Coordinates & Schwarzschild by Pullback",
        "tag": "v2.0 · Core/Interop",
        "paper_id": "schwarzschild-1916",
        "finding_id": "",
        "statement_id": "Einstein1916.Schwarzschild.EqGeometricVacuumTransport",
        "summary": (
            "Core/Interop proves how the Christoffel symbols and the Riemann, Ricci and Einstein tensors "
            "transform under a change of coordinates. The 16 vacuum equations of gSchw then follow by "
            "pullback from the Eddington–Finkelstein form gEF without importing Proofs61, and carry over to "
            "the time-first (+,−,−,−) and the (−,+,+,+) sign conventions."
        ),
        "latex": r"G_{\mu\nu}(\varphi^* g_{\mathrm{EF}})(x) = \bigl(J(x)^\top G(g_{\mathrm{EF}})(\varphi(x))\, J(x)\bigr)_{\mu\nu} = 0",
        "formula_fallback": "G_μν(φ* g_EF)(x) = (J(x)ᵀ G(g_EF)(φ(x)) J(x))_μν = 0,   G = 0 in the (+,−,−,−) and (−,+,+,+) conventions",
    },
    {
        "title": "1917 Discrete Stars: Averaging Scale and the Threshold β = 4/5",
        "tag": "v2.0 · Averaging scale",
        "paper_id": "kosmologie-1917",
        "finding_id": "kosmologie-1917:D:S1",
        "statement_id": "Einstein1917.Kosmologie.EqStarsScaleRegimes",
        "summary": (
            "For cubes of side L_n = R_n^β with β ∈ (2/3, 1) on shellStars m n: the middle-half density "
            "|x_n|² ρ̄(x_n) converges uniformly to 1 for β < 4/5, is at most 112 R_n^{4/5−β} → 0 for β > 4/5, "
            "and at β = 4/5 tends to 1 along critMidCenter and to 3/4 along critOuterCenter."
        ),
        "latex": r"\lim_{n\to\infty} |x_n|^2 \bar{\rho}_{R_n^\beta}(x_n) = \begin{cases}1 & \tfrac{2}{3} < \beta < \tfrac{4}{5},\\ 1 \text{ vs.\ } \tfrac{3}{4} & \beta = \tfrac{4}{5},\\ 0 & \tfrac{4}{5} < \beta < 1.\end{cases}",
        "formula_fallback": "lim |x_n|² ρ̄(R_n^β, x_n) = 1 (β < 4/5), 1 vs. 3/4 (β = 4/5), 0 (β > 4/5)",
    },
    {
        "title": "Mathlib's ★-Algebra CHSH & Tsirelson Inequalities",
        "tag": "v2.0 · Mathlib CHSH",
        "paper_id": "epr-1935",
        "finding_id": "",
        "statement_id": "Einstein1935.EPR.EqGeneralStarAlgebraTsirelson",
        "summary": (
            "Mathlib's tsirelson_inequality for ordered ★-algebras and CHSH_inequality_of_comm for commuting "
            "observables (EqGeneralStarAlgebraTsirelson), with the instance of real 4×4 matrices, real unit "
            "vectors and spin directions in one plane that recovers the singlet correlation "
            "(EqMatrixCHSHTupleAndSingletRecovery)."
        ),
        "latex": r"-(2\sqrt{2}\cdot 1) \le S_{\mathrm{CHSH}} \le 2\sqrt{2}\cdot 1 \quad (\text{StarOrderedRing}), \qquad |\omega(S_{\mathrm{comm}})| \le 2",
        "formula_fallback": "−2√2·1 ≤ S_CHSH ≤ 2√2·1 (StarOrderedRing),   |ω(S_comm)| ≤ 2",
    },
]

INDEX_HTML = r"""<!DOCTYPE html>
<html lang="en" data-theme="light">
<head>
  <meta charset="utf-8" />
  <meta name="viewport" content="width=device-width, initial-scale=1" />
  <title>Annotated Einstein in Lean 4: fifteen papers (1905–1918) and selected later results</title>
  <meta name="description" content="Fifteen of Einstein&#39;s relativity papers (1905–1918) equation by equation in Lean 4: 660 statements and 9 E=mc² theorems, 602 of the statements from a comparison with the first prints (101 errata and 45 deviations, and one erratum in Einstein&#39;s 1922 remark), and 114 statements of selected results from eighteen further works (to 1975); the statements of seventeen of these works were compared with the prints as well." />
  <link rel="stylesheet" href="style.css" />
  <link rel="stylesheet" href="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.css" crossorigin="anonymous" />
  <script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/katex.min.js" crossorigin="anonymous"></script>
  <script defer src="https://cdn.jsdelivr.net/npm/katex@0.16.11/dist/contrib/auto-render.min.js" crossorigin="anonymous"></script>
</head>
<body>
  <header class="topbar">
    <div class="topbar-inner">
      <div class="brand" id="brand-home" role="button" tabindex="0">
        <span class="brand-mark">G<sub>μν</sub></span>
        <div class="brand-text">
          <div class="brand-title">Annotated Einstein</div>
          <div class="brand-sub" id="brand-sub">Lean 4 · 1905–1975 · v2.19.0</div>
        </div>
      </div>
      <nav class="nav-tabs" aria-label="Primary views">
        <button class="nav-tab active" data-tab="overview">Overview</button>
        <button class="nav-tab" data-tab="statements">Statements <span class="tab-count" id="count-statements">783</span></button>
        <button class="nav-tab" data-tab="errata">Errata <span class="tab-count" id="count-errata">147</span></button>
        <button class="nav-tab" data-tab="core">Core <span class="tab-count" id="count-core">5</span></button>
        <button class="nav-tab" data-tab="graph">Graph</button>
        <button class="nav-tab" data-tab="audit">Audit</button>
      </nav>
      <div class="topbar-actions">
        <button id="theme-toggle" class="icon-btn" title="Switch light / dark monochrome" aria-label="Toggle theme">◐</button>
        <a id="repo-link" class="gh-btn" href="https://github.com/scottdhughes/einstein-lean" target="_blank" rel="noopener">GitHub ↗</a>
      </div>
    </div>
  </header>

  <main class="container">
    <!-- OVERVIEW TAB -->
    <section id="tab-overview" class="tab-panel active">
      <header class="masthead">
        <div class="masthead-meta">
          <span>FORMALIZED HISTORICAL PHYSICS</span>
          <span class="meta-sep">/</span>
          <span>LEAN v4.37.1 + MATHLIB</span>
          <span class="meta-sep">/</span>
          <span>0 SORRY · STANDARD AXIOMS</span>
        </div>
        <h1>Einstein's Relativity Papers, 1905–1918,<br />Equation by Equation in Lean 4</h1>
        <p class="masthead-lead">
          Fifteen of Einstein's papers on special and general relativity (1905–1918), worked through equation by equation in
          Lean 4 and proved: nearly all their displayed equations, 602 statements from a comparison with the papers as first printed, and 47 later additions.
          Where the print is wrong, a corrected form is proved, or an example against the printed one; the errata tab lists the findings, conventions and wording included. Eighteen
          further directories hold a smaller set of selected results from two more of his 1905 papers and from later works (to 1975), in modern notation and
          often narrower than the theorem their directory is named after; the repository's README says for each what is
          stated and what is not. Sixteen further statements, a modern supplement on the initial singularity of
          Robertson–Walker universes (<code>FLRWSingularity</code>), are in the repository and are not listed here.
          Everything is proved with zero <code>sorry</code>.
        </p>
        <div class="kpi-strip" id="kpi-grid"></div>
      </header>

      <div class="section-head">
        <div>
          <div class="section-kicker">01 · SELECTED ENTRIES</div>
          <h2>Selected Entries</h2>
        </div>
        <span class="section-note">Misprints and argument slips in the fifteen papers, and selected later results</span>
      </div>
      <div class="highlights-grid" id="highlights-grid"></div>

      <div class="section-head">
        <div>
          <div class="section-kicker">02 · ALL WORKS</div>
          <h2>Fifteen Papers Compared with the Prints, Eighteen Further Works</h2>
        </div>
        <span class="section-note">Select a work to see its statements; “n/c” marks a work not compared with its print; “s/c”, a work whose statements were compared with it and whose misprints are not listed</span>
      </div>
      <div class="table-wrap">
        <table class="papers-table" id="papers-table">
          <thead>
            <tr>
              <th>Year</th>
              <th>Paper &amp; First Printing</th>
              <th>Rel.</th>
              <th class="num">Stmts</th>
              <th class="num">Errata</th>
              <th class="num">Dev.</th>
              <th class="num">LOC</th>
              <th class="actions-col">Explore</th>
            </tr>
          </thead>
          <tbody id="papers-tbody"></tbody>
        </table>
      </div>
    </section>

    <!-- STATEMENTS TAB -->
    <section id="tab-statements" class="tab-panel">
      <div class="page-head">
        <div class="section-kicker">FORMAL ARCHIVE</div>
        <h2>Statements &amp; Proofs</h2>
      </div>
      <div class="controls-bar">
        <input type="search" id="stmt-search" class="search-input" placeholder="Search statement, German quotation, page, equation, or Lean term… (press /)" />
        <select id="stmt-paper-filter" class="select-input">
          <option value="">All 33 works</option>
        </select>
        <select id="stmt-flag-filter" class="select-input">
          <option value="">All statements</option>
          <option value="has-errata">Linked to erratum / deviation</option>
          <option value="has-witness">Linked to refutation witness</option>
          <option value="v1.1">Added in v1.1 (74 · 5 works including Hamilton 51/51b)</option>
          <option value="v1.2">Added in v1.2 (2 · legs 59 &amp; 59b)</option>
          <option value="v1.3">Added in v1.3 (18 · legs 20b/29b/38b/59c/60)</option>
          <option value="v1.4">Added in v1.4 (legs 28b/59d/51c/61–65)</option>
          <option value="v1.5">Added in v1.5 (legs 61b &amp; 66)</option>
          <option value="v1.6">Added in v1.6 (legs 67–69)</option>
          <option value="v1.7">Added in v1.7 (legs 70–72)</option>
          <option value="v1.8">Added in v1.8 (legs 73–75)</option>
          <option value="v1.9">Added in v1.9 (legs 76–78)</option>
          <option value="v2.0">Added in v2.0 (legs 59e/61c/69b/74b/75b/76b)</option>
          <option value="v2.1">Added in v2.1 (legs 69c &amp; 71b)</option>
          <option value="v2.3">Added in v2.3 (legs 78b/80/80b/80c)</option>
          <option value="v2.4">Added in v2.4 (legs 28c/30b/53c/81)</option>
          <option value="v2.6">Added in v2.6 (leg 59f)</option>
          <option value="v2.7">Added in v2.7 (legs 51d/80d/80e)</option>
          <option value="v2.8">Added in v2.8 (leg 51e)</option>
          <option value="v2.9">Added in v2.9 (leg 51f)</option>
          <option value="v2.10">Added in v2.10 (leg 80f)</option>
          <option value="v2.11">Added in v2.11 (leg 80g)</option>
          <option value="v2.12">Added in v2.12 (legs 13b, 51g, 64b, 65b)</option>
          <option value="v2.13">Added in v2.13 (legs 64c, 65c, 80h)</option>
          <option value="v2.14">Added in v2.14 (legs 51h, 65d)</option>
          <option value="v2.15">Added in v2.15 (leg 65e)</option>
          <option value="v2.16">Added in v2.16 (legs 65f, 65g)</option>
          <option value="v2.17">Added in v2.17 (legs 69d, 76c, 76d)</option>
          <option value="v2.18">Added in v2.18 (leg 76e)</option>
          <option value="v2.19">Added in v2.19 (legs 80i, 80j)</option>
        </select>
        <select id="stmt-sort" class="select-input">
          <option value="order">Chronological &amp; leg order</option>
          <option value="proof-desc">Longest proof first</option>
          <option value="name">Alphabetical</option>
        </select>
      </div>
      <div class="results-meta">
        <span id="stmt-count-label">Showing 0 statements</span>
        <button id="stmt-reset" class="link-btn hidden">Reset filters</button>
      </div>
      <div class="split-frame">
        <div class="list-pane" id="stmt-list"></div>
        <aside class="detail-pane" id="stmt-detail">
          <div class="empty-detail">Select a statement to see its docstring, Lean 4 definition, proof location, BibTeX citation, and linked errata.</div>
        </aside>
      </div>
    </section>

    <!-- ERRATA TAB -->
    <section id="tab-errata" class="tab-panel">
      <div class="page-head">
        <div class="section-kicker">TEXTUAL &amp; LOGICAL AUDIT</div>
        <h2>Errata &amp; Deviations Ledger</h2>
      </div>
      <div class="ratio-bar-wrap" id="err-ratio-bar"></div>
      <div class="controls-bar">
        <input type="search" id="err-search" class="search-input" placeholder="Search errata, pages, symbols, Lean declarations, or effects… (press /)" />
        <select id="err-paper-filter" class="select-input">
          <option value="">All works</option>
        </select>
        <select id="err-cat-filter" class="select-input">
          <option value="">All findings (147)</option>
          <option value="erratum">Errata only (102)</option>
          <option value="deviation">Deviations only (45)</option>
        </select>
        <select id="err-kind-filter" class="select-input">
          <option value="">All kinds</option>
        </select>
        <label class="checkbox-pill">
          <input type="checkbox" id="err-witness-only" />
          <span>Witness only</span>
        </label>
      </div>
      <div class="kind-bars" id="err-kind-bars"></div>
      <div class="results-meta">
        <span id="err-count-label">Showing 0 entries</span>
        <button id="err-reset" class="link-btn hidden">Reset filters</button>
      </div>
      <div class="errata-list" id="err-list"></div>
    </section>

    <!-- CORE & MANIFOLD BRIDGE TAB -->
    <section id="tab-core" class="tab-panel">
      <div class="page-head">
        <div class="section-kicker">REUSABLE GEOMETRY INFRASTRUCTURE</div>
        <h2>Core GR &amp; Mathlib Smooth-Manifold Bridge</h2>
      </div>
      <div class="core-module-grid" id="core-module-grid"></div>
      <div class="controls-bar">
        <input type="search" id="core-search" class="search-input" placeholder="Search Core definitions, theorems, Mathlib bridge lemmas, or docstrings…" />
        <select id="core-kind-filter" class="select-input">
          <option value="">All declarations</option>
          <option value="def">Definitions &amp; structures</option>
          <option value="theorem">Theorems &amp; lemmas</option>
        </select>
      </div>
      <div class="core-banner" id="core-banner"></div>
      <div class="results-meta">
        <span id="core-count-label">Showing 0 declarations</span>
      </div>
      <div class="core-decl-list" id="core-decl-list"></div>
    </section>

    <!-- DEPENDENCY GRAPH TAB -->
    <section id="tab-graph" class="tab-panel">
      <div class="page-head">
        <div class="section-kicker">ARCHITECTURE</div>
        <h2>Cross-Paper Import Graph</h2>
      </div>
      <div class="graph-layout">
        <div class="graph-canvas-wrap">
          <svg id="dep-svg" viewBox="0 0 1480 760" role="img" aria-label="Cross-paper dependency graph"></svg>
          <div class="graph-legend">
            <span><i class="swatch swatch-selected"></i> Selected / Hover</span>
            <span><i class="swatch swatch-upstream"></i> Imports (1-hop &amp; transitive)</span>
            <span><i class="swatch swatch-downstream"></i> Imported by (1-hop &amp; transitive)</span>
            <span class="legend-note">Arrow <code>A → B</code> means <code>A</code> imports modules from <code>B</code> · hover any node to preview BFS closure</span>
          </div>
        </div>
        <aside class="graph-sidebar" id="graph-sidebar">
          <div class="empty-detail">Select any node to inspect its module imports and dependents.</div>
        </aside>
      </div>
    </section>

    <!-- AUDIT & BENCHMARK TAB -->
    <section id="tab-audit" class="tab-panel">
      <div class="page-head">
        <div class="section-kicker">REPRODUCIBILITY &amp; EVALUATION</div>
        <h2>Audit &amp; EinsteinBench</h2>
      </div>
      <div class="audit-grid">
        <div class="card">
          <div class="card-kicker">KERNEL VERIFICATION</div>
          <h3>Verification &amp; Axiom Policy</h3>
          <p>
            Every statement in <code>EinsteinFormal/*/Statements*.lean</code> is a standalone <code>def X : Prop</code>
            proved by exactly one <code>theorem x : X</code> in the corresponding <code>Proofs*.lean</code> file.
            <code>scripts/Axioms.lean</code> executes <code>Lean.collectAxioms</code> across every constant in the library.
          </p>
          <ul class="clean-list">
            <li><strong>Toolchain:</strong> Lean <code>v4.37.1</code> + Mathlib <code>v4.37.1</code></li>
            <li><strong>Allowed axioms:</strong> <code>propext</code>, <code>Classical.choice</code>, <code>Quot.sound</code></li>
            <li><strong><code>sorry</code> count:</strong> 0 across all 424 Lean library files (423 under <code>EinsteinFormal/</code> + root <code>EinsteinFormal.lean</code>; 126,534 LOC)</li>
            <li><strong>Multi-kernel &amp; bridge audit:</strong> <code>scripts/verify_kernels.py</code> checks 100% module reachability, external statement bridges (<code>bridges/InteropAndCHSHBridge.lean</code>), <code>ComparatorChallenges/</code> &amp; <code>formalization.yaml</code> (<code>v0.4</code>), verifies the 783 theorems and the 16 of the modern supplement <code>FLRWSingularity</code> (not listed on this page) across Lean <code>v4.37.1</code> (<code>CoreM</code> + <code>Axioms.lean</code>), Rust <code>nanoda-check</code>, and Rocq-extracted <code>con-leche --verified</code>, and replays 8 theorems across 6 modules through Lean's kernel in Wolfram <code>LeanLink</code></li>
            <li><strong>Proof isolation:</strong> 0 <code>Defs*</code> or <code>Statements*</code> files import any <code>Proofs*</code> module</li>
            <li><strong>Reusable GR core:</strong> 5 of the 18 modules in <code>EinsteinFormal/Core/</code> (coordinate curvature, linearized gravity, a bridge to the definitions of the fifteen papers, a bridge to Mathlib's manifolds, and conversions between index orders and signature conventions with the behaviour of curvature under a change of coordinates); 12 of the others hold lemmas on polynomial changes of coordinates (<code>Nov1915</code> legs 80i, 80j)</li>
            <li><strong>License:</strong> Apache License 2.0 (original prints not bundled)</li>
          </ul>
          <pre class="code-block"><code>lake exe cache get
lake build
python3 scripts/lean_audit.py --lean</code></pre>
        </div>

        <div class="card">
          <div class="card-kicker">BENCHMARK SUITE</div>
          <h3>EinsteinBench (v2.19.0)</h3>
          <p>
            Three machine-checkable JSONL tracks exported directly from the corpus with an isolated Lean 4 verifier
            (<code>scripts/grade_benchmark.py</code>), Draft 2020-12 schema validation (<code>benchmark/schema.json</code>),
            a stdlib-only multi-provider LLM evaluation harness supporting transitive <code>Defs*</code>/<code>Core.*</code> context,
            two-stage helper-lemma decomposition (<code>--proving-strategy decompose</code>), and symmetric proof-or-counterexample
            refereeing (<code>--referee-mode balanced</code>), plus archived Gemini evaluations (measured on the v1.8.0 files) + compiler failure
            diagnostics (see full leaderboard below):
          </p>
          <ul class="clean-list">
            <li><strong>Track 1 — Physics Proving (<code>einstein_proving_v2.19.0.jsonl</code>):</strong> 783 targets (774 strictly isolated <code>Prop</code> statements + 9 <em>E = mc²</em> theorems) across 33 historical works (1905–1975).</li>
            <li><strong>Track 2 — Formal Referee (<code>einstein_referee_v2.19.0.jsonl</code>):</strong> 147 findings (102 errata + 45 deviations); an archived run of <code>gemini-3.1-pro-preview</code> on the <code>v1.8.0</code> file reached 78.2% 4-class accuracy (0.771 macro-F₁) vs. 49.0% for the lexical rubric on the <code>v2.19.0</code> file.</li>
            <li><strong>Track 3 — Blind Referee (<code>einstein_blind_referee_v2.19.0.jsonl</code>):</strong> 88 passages written for the benchmark as English paraphrases of 13 works (1905–1922), not quotations of the prints: 44 <code>correct_as_printed</code> controls + 44 defects across 4 verdict classes, using neutral declarative claims and opaque hash IDs.</li>
          </ul>
          <pre class="code-block"><code>python3 scripts/export_benchmark.py --check
python3 scripts/grade_benchmark.py --self-test
python3 scripts/eval_llm.py --self-test</code></pre>
        </div>

        <div class="card full-span" id="scope-disclosure-card">
          <div class="card-kicker">FORMAL SCOPE &amp; SUPPLIED PREMISES</div>
          <h3>Seven Examples from the Further Works</h3>
          <p style="color:var(--ink-2);font-size:0.88rem;margin-bottom:0.8rem">
            The statements of the eighteen further works are often narrower than the theorem their directory is
            named after. The README lists for each work what is stated and what is not; seven examples:
          </p>
          <div class="table-wrap">
            <table class="lb-table">
              <thead>
                <tr>
                  <th>Area</th>
                  <th>Leg(s)</th>
                  <th>What Is Stated</th>
                  <th>Primary Statement</th>
                </tr>
              </thead>
              <tbody>
                <tr>
                  <td><strong>Einstein–Rosen Bridge</strong></td>
                  <td><code>76</code>, <code>76b</code></td>
                  <td><code>erKruskalMap</code> is a 4D map with a metric pullback identity (non-injective at <code>u = 0</code>: <code>(0, θ, φ, t) ↦ (0, θ, φ, 0)</code>, <code>det J₄ = 0</code>; 16 vacuum eqs on <code>erChart</code> with <code>α &gt; 0, u ≠ 0, sin θ ≠ 0</code>), while every fixed-<code>t</code> 3D slice map is injective with <code>0 &lt; det J₃</code> across <code>u = 0</code>.</td>
                  <td><button class="pill-btn" data-scope-stmt="Einstein1935.EinsteinRosen.EqEinsteinRosenThroatDegeneracyAndSliceEmbedding">EqEinsteinRosenThroatDegeneracyAndSliceEmbedding →</button></td>
                </tr>
                <tr>
                  <td><strong>FLRW Radial Domain</strong></td>
                  <td><code>74</code>, <code>74b</code></td>
                  <td>For <code>a(t) ≠ 0, r ≠ 0, sin θ ≠ 0</code>, reduced-circumference FLRW coordinates carry signature <code>(−,−,−,+)</code> iff <code>0 &lt; 1 − k r²</code> (<code>|r| &lt; 1/√k</code> for <code>k &gt; 0</code>), with an algebraic exterior witness at <code>k = 1, r = 2, a = 1</code> beyond <code>1 − k r² = 0</code>.</td>
                  <td><button class="pill-btn" data-scope-stmt="Einstein1935.FLRW.EqFLRWLorentzianDomain">EqFLRWLorentzianDomain →</button></td>
                </tr>
                <tr>
                  <td><strong>The 8/9 Bound</strong></td>
                  <td><code>75</code>, <code>75b</code></td>
                  <td>Assumes <code>ζ</code> continuous on <code>[0, R]</code> and positive <code>C²</code> on <code>(0, R]</code>, differentiable <code>m</code> with <code>(m/r³)' ≤ 0</code>, the isotropic Buchdahl ODE, and both boundary matchings at <code>R</code>; yields <code>2M/R ≤ 8/9 − (4/9) ζ₀(1 + ζ₀)</code> (strictly <code>&lt; 8/9</code> when <code>ζ₀ &gt; 0</code>; equality holds in constant-density interiors).</td>
                  <td><button class="pill-btn" data-scope-stmt="Einstein1939.TOV.EqBuchdahlQuantitativeMargin">EqBuchdahlQuantitativeMargin →</button></td>
                </tr>
                <tr>
                  <td><strong>Birkhoff Reduction</strong></td>
                  <td><code>66</code></td>
                  <td>Vacuum reduction within a supplied diagonal areal-radius ansatz (<code>A, B &gt; 0</code>, <code>C²</code> on a <code>(t, r)</code> rectangle), deriving <code>f(t) &gt; 0</code> and constant <code>α</code> with <code>B = 1 − α/r</code>, <code>A = f(t) B</code>, and pointwise congruence by <code>diag(1,1,1,√f)</code>.</td>
                  <td><button class="pill-btn" data-scope-stmt="Einstein1916.ReissnerNordstrom.EqBirkhoffTheorem">EqBirkhoffTheorem →</button></td>
                </tr>
                <tr>
                  <td><strong>Oppenheimer–Snyder Surface</strong></td>
                  <td><code>68</code></td>
                  <td>Proves scalar matching identities (mass/radius, boundary speed, angular extrinsic-curvature scalar, exterior 4-velocity normalization), the crossing of <code>r = 2M</code> and the divergence of <code>dt/dτ</code> in the supplied cycloidal parametrization. No glued spacetime or event horizon is stated.</td>
                  <td><div style="display:flex;flex-wrap:wrap;gap:0.35rem"><button class="pill-btn" data-scope-stmt="Einstein1939.OppenheimerSnyder.EqOSJunctionMatching">EqOSJunctionMatching →</button><button class="pill-btn" data-scope-stmt="Einstein1939.OppenheimerSnyder.EqOSHorizonFormation">EqOSHorizonFormation →</button></div></td>
                </tr>
                <tr>
                  <td><strong>Conformal Map of Minkowski Space</strong></td>
                  <td><code>78</code>, <code>78b</code></td>
                  <td>The conformal pullback identity <code>Jᵀ g_Mink J = Ω⁻² g_cyl</code> on the open diamond, <code>Ω = 0</code> with <code>∂_T Ω ≠ 0</code> on <code>T = π − χ</code> for <code>0 &lt; χ &lt; π</code>, and limits along outgoing rays (<code>t = u + r</code>). Leg <code>78b</code> adds that the map is one to one onto the points <code>r &gt; 0</code> and that past and future null infinity are null. The axis <code>r = 0</code> and the topology of the boundary are not stated.</td>
                  <td><button class="pill-btn" data-scope-stmt="Einstein1963.WeylPenrose.EqPenroseConformalCompactification">EqPenroseConformalCompactification →</button></td>
                </tr>
                <tr>
                  <td><strong>CHSH and Tsirelson Inequalities</strong></td>
                  <td><code>69</code>, <code>69b</code></td>
                  <td>Abstract <code>StarOrderedRing</code> <code>tsirelson_inequality</code> &amp; commutative <code>≤ 2</code> specialization paired with concrete <code>Matrix (Fin 4) (Fin 4) ℝ</code>, real unit vectors <code>ψ : Fin 4 → ℝ</code>, and planar Pauli directions.</td>
                  <td><button class="pill-btn" data-scope-stmt="Einstein1935.EPR.EqGeneralStarAlgebraTsirelson">EqGeneralStarAlgebraTsirelson →</button></td>
                </tr>
              </tbody>
            </table>
          </div>
        </div>

        <div class="card full-span" id="bench-leaderboard-card">
          <div class="card-kicker">LIVE EVALUATION LEADERBOARD</div>
          <h3>EinsteinBench Results (Deterministic Baselines &amp; Frontier LLMs)</h3>
          <div id="bench-leaderboard-body"></div>
        </div>

        <div class="card full-span">
          <div class="card-kicker">STATIC GENERATION</div>
          <h3>Regenerate This Explorer Locally</h3>
          <p>
            Generated directly from <code>EinsteinFormal/</code> and <code>docs/ERRATA-AND-DEVIATIONS.md</code>
            using Python 3's standard library alone—no bundler or Node runtime required (KaTeX loads progressively with full offline fallback).
          </p>
          <pre class="code-block"><code>python3 scripts/build_site.py --out _site --verify
python3 -m http.server --directory _site 8000</code></pre>
        </div>
      </div>
    </section>
  </main>

  <footer class="footer">
    <div class="footer-inner">
      <span><code>scottdhughes/einstein-lean</code> · Apache-2.0 · Monochrome Edition</span>
      <span id="footer-stats"></span>
    </div>
  </footer>

  <script src="app.js"></script>
</body>
</html>
"""

STYLE_CSS = r""":root {
  --bg: #ffffff;
  --surface: #ffffff;
  --surface-subtle: #f7f7f8;
  --surface-hover: #f1f1f3;
  --ink: #0a0a0a;
  --ink-2: #3f3f46;
  --ink-muted: #71717a;
  --ink-faint: #a1a1aa;
  --inv-bg: #0a0a0a;
  --inv-fg: #ffffff;
  --border: #e4e4e7;
  --border-strong: #18181b;
  --border-mid: #a1a1aa;
  --code-bg: #f8f8f9;
  --dot-color: #d4d4d8;
  --font-serif: "Iowan Old Style", "Baskerville", "Palatino Linotype", Georgia, serif;
  --font-sans: -apple-system, BlinkMacSystemFont, "Helvetica Neue", "Inter", Arial, sans-serif;
  --font-mono: ui-monospace, "SF Mono", SFMono-Regular, Menlo, Monaco, Consolas, monospace;
}

[data-theme="dark"] {
  --bg: #09090b;
  --surface: #0e0e11;
  --surface-subtle: #141418;
  --surface-hover: #1c1c21;
  --ink: #fafafa;
  --ink-2: #d4d4d8;
  --ink-muted: #a1a1aa;
  --ink-faint: #71717a;
  --inv-bg: #fafafa;
  --inv-fg: #09090b;
  --border: #27272a;
  --border-strong: #fafafa;
  --border-mid: #52525b;
  --code-bg: #111114;
  --dot-color: #27272a;
}

* { box-sizing: border-box; }
html { scroll-behavior: smooth; }

body {
  margin: 0;
  background: var(--bg);
  color: var(--ink);
  font-family: var(--font-sans);
  font-size: 15px;
  line-height: 1.55;
  -webkit-font-smoothing: antialiased;
  text-rendering: optimizeLegibility;
}

a { color: var(--ink); text-decoration: underline; text-decoration-color: var(--border-mid); text-underline-offset: 3px; }
a:hover { text-decoration-color: var(--ink); }

code {
  font-family: var(--font-mono);
  font-size: 0.85em;
  background: var(--surface-subtle);
  border: 1px solid var(--border);
  padding: 0.08em 0.34em;
  border-radius: 3px;
}

/* Top bar — crisp single-row editorial navigation */
.topbar {
  position: sticky;
  top: 0;
  z-index: 50;
  background: color-mix(in srgb, var(--bg) 92%, transparent);
  backdrop-filter: blur(12px);
  border-bottom: 1px solid var(--border);
}
.topbar-inner {
  max-width: 1320px;
  margin: 0 auto;
  padding: 0 1.5rem;
  min-height: 60px;
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 1.25rem;
}
.brand {
  display: flex;
  align-items: center;
  gap: 0.7rem;
  cursor: pointer;
  flex-shrink: 0;
}
.brand-mark {
  width: 36px;
  height: 36px;
  border-radius: 5px;
  background: var(--inv-bg);
  color: var(--inv-fg);
  display: inline-flex;
  align-items: center;
  justify-content: center;
  white-space: nowrap;
  font-family: var(--font-serif);
  font-weight: 700;
  font-size: 0.92rem;
  line-height: 1;
  letter-spacing: -0.02em;
  flex-shrink: 0;
}
.brand-mark sub { font-size: 0.64em; position: relative; top: 0.24em; }
.brand-title {
  font-family: var(--font-serif);
  font-weight: 700;
  font-size: 1.02rem;
  line-height: 1.15;
  letter-spacing: -0.015em;
}
.brand-sub {
  font-family: var(--font-mono);
  font-size: 0.69rem;
  color: var(--ink-muted);
  letter-spacing: 0.02em;
}

.nav-tabs {
  display: flex;
  align-items: stretch;
  gap: 0.2rem;
  align-self: stretch;
}
.nav-tab {
  position: relative;
  background: transparent;
  border: none;
  color: var(--ink-muted);
  padding: 0 0.75rem;
  font-size: 0.85rem;
  font-weight: 500;
  cursor: pointer;
  display: inline-flex;
  align-items: center;
  gap: 0.4rem;
  white-space: nowrap;
  transition: color 0.15s ease;
}
.nav-tab::after {
  content: "";
  position: absolute;
  left: 0.55rem;
  right: 0.55rem;
  bottom: -1px;
  height: 2px;
  background: transparent;
  transition: background 0.15s ease;
}
.nav-tab:hover { color: var(--ink); }
.nav-tab:focus:not(:focus-visible) { outline: none; }
.nav-tab:focus-visible { outline: 1.5px solid var(--ink); outline-offset: -2px; }
.nav-tab.active { color: var(--ink); font-weight: 600; }
.nav-tab.active::after { background: var(--ink); }

.tab-count {
  font-family: var(--font-mono);
  font-size: 0.7rem;
  color: var(--ink-muted);
  font-variant-numeric: tabular-nums;
}
.nav-tab.active .tab-count { color: var(--ink); }

.topbar-actions { display: flex; align-items: center; gap: 0.45rem; flex-shrink: 0; }
.icon-btn, .gh-btn {
  border: 1px solid var(--border);
  background: var(--surface);
  color: var(--ink);
  height: 32px;
  padding: 0 0.68rem;
  border-radius: 5px;
  font-size: 0.8rem;
  font-weight: 500;
  cursor: pointer;
  display: inline-flex;
  align-items: center;
  justify-content: center;
  text-decoration: none;
  white-space: nowrap;
  transition: border-color 0.15s ease, background 0.15s ease;
}
.icon-btn { width: 32px; padding: 0; font-size: 0.92rem; }
.icon-btn:hover, .gh-btn:hover { border-color: var(--border-strong); background: var(--surface-subtle); text-decoration: none; }

@media (max-width: 960px) {
  .topbar-inner { padding: 0 1rem; gap: 0.65rem; }
  .brand-sub { display: none; }
  .nav-tab { padding: 0 0.48rem; font-size: 0.82rem; }
  .nav-tab::after { left: 0.35rem; right: 0.35rem; }
}
@media (max-width: 660px) {
  .topbar-inner { padding: 0.6rem 1rem; flex-wrap: wrap; row-gap: 0.4rem; }
  .nav-tabs { order: 3; width: 100%; overflow-x: auto; border-top: 1px solid var(--border); padding-top: 0.35rem; margin-top: 0.15rem; }
  .nav-tab { padding: 0.45rem 0.6rem; }
}

/* Main container */
.container { max-width: 1320px; margin: 0 auto; padding: 2.25rem 1.5rem 4rem; }
.tab-panel { display: none; }
.tab-panel.active { display: block; animation: fadeIn 0.16s ease; }
@keyframes fadeIn { from { opacity: 0; transform: translateY(2px); } to { opacity: 1; transform: none; } }

/* Masthead / Hero — architectural monochrome monograph header */
.masthead {
  padding-bottom: 2.25rem;
  border-bottom: 1px solid var(--border);
  margin-bottom: 2.75rem;
}
.masthead-meta {
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 0.55rem;
  font-family: var(--font-mono);
  font-size: 0.7rem;
  letter-spacing: 0.11em;
  color: var(--ink-muted);
  margin-bottom: 1rem;
}
.meta-sep { color: var(--ink-faint); }
.masthead h1 {
  font-family: var(--font-serif);
  font-size: clamp(1.95rem, 3.8vw, 3.15rem);
  font-weight: 400;
  line-height: 1.1;
  letter-spacing: -0.025em;
  margin: 0 0 1.1rem;
  max-width: 30ch;
}
.masthead-lead {
  max-width: 68ch;
  color: var(--ink-2);
  font-size: 1.02rem;
  line-height: 1.65;
  margin: 0 0 2rem;
}

/* Swiss 6-cell hairline KPI strip */
.kpi-strip {
  display: grid;
  grid-template-columns: repeat(6, 1fr);
  border-top: 2px solid var(--border-strong);
  border-bottom: 1px solid var(--border);
  border-left: 1px solid var(--border);
  background: var(--surface);
}
@media (max-width: 980px) { .kpi-strip { grid-template-columns: repeat(3, 1fr); } }
@media (max-width: 560px) { .kpi-strip { grid-template-columns: repeat(2, 1fr); } }

.kpi-cell {
  padding: 1.15rem 1.1rem 1.1rem;
  border-right: 1px solid var(--border);
  border-bottom: 1px solid var(--border);
  margin-bottom: -1px;
  display: flex;
  flex-direction: column;
  justify-content: space-between;
  transition: background 0.15s ease;
}
.kpi-cell:hover { background: var(--surface-subtle); }
.kpi-val {
  font-family: var(--font-serif);
  font-size: 1.75rem;
  font-weight: 400;
  letter-spacing: -0.02em;
  line-height: 1.05;
  font-variant-numeric: tabular-nums;
  color: var(--ink);
}
.kpi-val.emphasis { font-weight: 700; }
.kpi-label {
  font-size: 0.74rem;
  color: var(--ink-muted);
  margin-top: 0.45rem;
  line-height: 1.3;
}

/* Section & page headers */
.section-head {
  display: flex;
  align-items: flex-end;
  justify-content: space-between;
  gap: 1rem;
  flex-wrap: wrap;
  padding-bottom: 0.75rem;
  border-bottom: 1px solid var(--border-strong);
  margin: 2.75rem 0 1.25rem;
}
.section-kicker, .card-kicker {
  font-family: var(--font-mono);
  font-size: 0.68rem;
  letter-spacing: 0.12em;
  color: var(--ink-muted);
  margin-bottom: 0.25rem;
}
.section-head h2, .page-head h2 {
  font-family: var(--font-serif);
  font-weight: 400;
  font-size: 1.55rem;
  letter-spacing: -0.015em;
  margin: 0;
  line-height: 1.15;
}
.page-head {
  padding-bottom: 0.9rem;
  border-bottom: 1px solid var(--border-strong);
  margin-bottom: 1.25rem;
}
.section-note { font-size: 0.82rem; color: var(--ink-muted); }

/* Flagship Findings — numbered Swiss editorial grid */
.highlights-grid {
  display: grid;
  grid-template-columns: repeat(auto-fill, minmax(350px, 1fr));
  gap: 0;
  border-top: 1px solid var(--border);
  border-left: 1px solid var(--border);
}
.highlight-card {
  background: var(--surface);
  border-right: 1px solid var(--border);
  border-bottom: 1px solid var(--border);
  padding: 1.35rem 1.4rem 1.25rem;
  display: flex;
  flex-direction: column;
  gap: 0.55rem;
  transition: background 0.15s ease;
}
.highlight-card:hover { background: var(--surface-subtle); }
.highlight-top {
  display: flex;
  align-items: center;
  justify-content: space-between;
  gap: 0.75rem;
}
.highlight-num {
  font-family: var(--font-mono);
  font-size: 0.72rem;
  color: var(--ink-faint);
  letter-spacing: 0.08em;
}
.highlight-tag {
  font-family: var(--font-mono);
  font-size: 0.67rem;
  font-weight: 600;
  text-transform: uppercase;
  letter-spacing: 0.06em;
  padding: 0.12rem 0.45rem;
  border-radius: 3px;
  border: 1px solid var(--border-strong);
  color: var(--ink);
}
.highlight-tag.solid {
  background: var(--inv-bg);
  color: var(--inv-fg);
  border-color: var(--inv-bg);
}
.highlight-card h3 {
  font-family: var(--font-serif);
  font-weight: 600;
  font-size: 1.08rem;
  line-height: 1.28;
  margin: 0.1rem 0 0;
}
.highlight-card p {
  margin: 0;
  font-size: 0.87rem;
  color: var(--ink-2);
  line-height: 1.55;
  flex: 1;
}
.highlight-actions {
  display: flex;
  gap: 0.5rem;
  flex-wrap: wrap;
  padding-top: 0.55rem;
  margin-top: 0.25rem;
  border-top: 1px solid var(--border);
}

/* Monochrome triple-dot overbar (replaces missing U+20DB glyph cleanly) */
.dddot {
  position: relative;
  display: inline-block;
  margin-top: 0.18em;
  margin-right: -0.04em;
}
.dddot::before {
  content: "···";
  position: absolute;
  top: -0.5em;
  left: 52%;
  transform: translateX(-50%);
  font-size: 0.7em;
  letter-spacing: -0.09em;
  line-height: 1;
  pointer-events: none;
}

/* Buttons & Badges — pure black / white / gray hierarchy */
.pill-btn {
  border: 1px solid var(--border);
  background: var(--surface);
  color: var(--ink);
  padding: 0.28rem 0.65rem;
  border-radius: 4px;
  font-size: 0.77rem;
  font-weight: 500;
  cursor: pointer;
  text-decoration: none;
  display: inline-flex;
  align-items: center;
  gap: 0.25rem;
  transition: background 0.12s ease, border-color 0.12s ease, color 0.12s ease;
}
.pill-btn:hover {
  background: var(--inv-bg);
  color: var(--inv-fg);
  border-color: var(--inv-bg);
  text-decoration: none;
}
.pill-btn.primary {
  background: var(--inv-bg);
  color: var(--inv-fg);
  border-color: var(--inv-bg);
}
.pill-btn.primary:hover { opacity: 0.85; }

.link-btn {
  background: none;
  border: none;
  color: var(--ink);
  text-decoration: underline;
  text-decoration-color: var(--border-mid);
  text-underline-offset: 3px;
  cursor: pointer;
  font-size: 0.82rem;
  padding: 0;
}
.link-btn:hover { text-decoration-color: var(--ink); }
.hidden { display: none !important; }

.badge {
  display: inline-block;
  font-family: var(--font-mono);
  font-size: 0.68rem;
  font-weight: 600;
  padding: 0.12rem 0.45rem;
  border-radius: 3px;
  border: 1px solid var(--border);
  white-space: nowrap;
  letter-spacing: 0.02em;
}
.badge-err {
  background: var(--inv-bg);
  color: var(--inv-fg);
  border-color: var(--inv-bg);
}
.badge-dev {
  background: var(--surface);
  color: var(--ink);
  border: 1px dashed var(--border-strong);
}
.badge-ok {
  background: var(--surface-subtle);
  color: var(--ink);
  border-color: var(--border-mid);
}
.badge-neutral {
  background: var(--surface-subtle);
  color: var(--ink-muted);
  border-color: var(--border);
}

/* Fifteen Papers Ledger Table */
.table-wrap {
  border: 1px solid var(--border);
  background: var(--surface);
  overflow-x: auto;
}
.papers-table { width: 100%; border-collapse: collapse; font-size: 0.85rem; }
.papers-table th {
  text-align: left;
  padding: 0.7rem 0.8rem;
  background: var(--surface-subtle);
  border-bottom: 1px solid var(--border-strong);
  font-family: var(--font-mono);
  font-size: 0.68rem;
  text-transform: uppercase;
  letter-spacing: 0.08em;
  color: var(--ink-muted);
  white-space: nowrap;
}
.papers-table td {
  padding: 0.72rem 0.8rem;
  border-bottom: 1px solid var(--border);
  vertical-align: middle;
}
.papers-table tr:last-child td { border-bottom: none; }
.papers-table tr:hover td { background: var(--surface-subtle); }
.papers-table .num { text-align: right; font-variant-numeric: tabular-nums; font-family: var(--font-mono); font-size: 0.81rem; }
.papers-table .actions-col { white-space: nowrap; }
.paper-title-cell {
  font-family: var(--font-serif);
  font-weight: 600;
  font-size: 0.94rem;
  line-height: 1.25;
  cursor: pointer;
}
.paper-title-cell:hover { text-decoration: underline; }
.paper-cite { font-size: 0.75rem; color: var(--ink-muted); margin-top: 0.12rem; }
.paper-cite code { font-size: 0.72rem; background: none; border: none; padding: 0; color: var(--ink-muted); }
.bar-track {
  width: 56px;
  height: 3px;
  background: var(--border);
  margin-left: auto;
  margin-top: 4px;
  overflow: hidden;
}
.bar-fill { height: 100%; background: var(--ink); }

/* Controls & Search */
.controls-bar {
  display: flex;
  gap: 0.5rem;
  flex-wrap: wrap;
  align-items: center;
  margin-bottom: 0.75rem;
}
.search-input {
  flex: 1 1 280px;
  height: 38px;
  padding: 0 0.85rem;
  border: 1px solid var(--border-mid);
  border-radius: 5px;
  background: var(--surface);
  color: var(--ink);
  font-size: 0.88rem;
  transition: border-color 0.15s ease;
}
.search-input:focus, .select-input:focus {
  outline: none;
  border-color: var(--border-strong);
  box-shadow: 0 0 0 2px color-mix(in srgb, var(--ink) 10%, transparent);
}
.select-input {
  height: 38px;
  padding: 0 0.7rem;
  border: 1px solid var(--border);
  border-radius: 5px;
  background: var(--surface);
  color: var(--ink);
  font-size: 0.83rem;
}
.checkbox-pill {
  display: inline-flex;
  align-items: center;
  gap: 0.4rem;
  height: 38px;
  padding: 0 0.75rem;
  border: 1px solid var(--border);
  border-radius: 5px;
  background: var(--surface);
  font-size: 0.82rem;
  cursor: pointer;
  user-select: none;
}
.checkbox-pill input { accent-color: var(--ink); }

.results-meta {
  display: flex;
  justify-content: space-between;
  align-items: center;
  font-family: var(--font-mono);
  font-size: 0.75rem;
  color: var(--ink-muted);
  margin-bottom: 0.75rem;
}

/* Split frame for Statements (unified hairline IDE-like reader) */
.split-frame {
  display: grid;
  grid-template-columns: minmax(320px, 0.9fr) minmax(400px, 1.4fr);
  border: 1px solid var(--border);
  background: var(--surface);
  align-items: start;
}
@media (max-width: 920px) { .split-frame { grid-template-columns: 1fr; } }

.list-pane {
  border-right: 1px solid var(--border);
  max-height: calc(100vh - 210px);
  overflow-y: auto;
}
@media (max-width: 920px) { .list-pane { border-right: none; border-bottom: 1px solid var(--border); max-height: 360px; } }

.stmt-row {
  position: relative;
  padding: 0.8rem 1rem;
  border-bottom: 1px solid var(--border);
  cursor: pointer;
  transition: background 0.1s ease;
}
.stmt-row:last-child { border-bottom: none; }
.stmt-row:hover { background: var(--surface-subtle); }
.stmt-row.selected {
  background: var(--surface-hover);
  box-shadow: inset 3px 0 0 var(--ink);
}
.stmt-row-head {
  display: flex;
  justify-content: space-between;
  align-items: center;
  gap: 0.5rem;
  margin-bottom: 0.22rem;
}
.stmt-name { font-family: var(--font-mono); font-weight: 700; font-size: 0.86rem; color: var(--ink); }
.stmt-paper-tag { font-family: var(--font-mono); font-size: 0.7rem; color: var(--ink-muted); margin-bottom: 0.22rem; }
.stmt-snippet {
  font-size: 0.8rem;
  color: var(--ink-2);
  display: -webkit-box;
  -webkit-line-clamp: 2;
  -webkit-box-orient: vertical;
  overflow: hidden;
}

.detail-pane {
  position: sticky;
  top: 64px;
  padding: 1.5rem 1.65rem;
  max-height: calc(100vh - 80px);
  overflow-y: auto;
}
.empty-detail { color: var(--ink-muted); font-size: 0.88rem; padding: 2rem 1rem; text-align: center; }

.detail-title {
  font-family: var(--font-mono);
  font-size: 1.12rem;
  font-weight: 700;
  letter-spacing: -0.01em;
  margin: 0 0 0.55rem;
  word-break: break-word;
}
.detail-meta {
  display: flex;
  flex-wrap: wrap;
  gap: 0.45rem 0.65rem;
  align-items: center;
  padding-bottom: 1rem;
  margin-bottom: 1.1rem;
  border-bottom: 1px solid var(--border);
  font-size: 0.78rem;
  color: var(--ink-muted);
}
.detail-doc {
  background: var(--surface-subtle);
  border-left: 2px solid var(--border-strong);
  padding: 0.95rem 1.15rem;
  font-family: var(--font-serif);
  font-size: 0.98rem;
  line-height: 1.62;
  color: var(--ink);
  margin-bottom: 1.15rem;
  white-space: pre-wrap;
}
.code-header {
  display: flex;
  flex-wrap: wrap;
  justify-content: space-between;
  align-items: center;
  gap: 0.5rem 0.75rem;
  font-family: var(--font-mono);
  font-size: 0.73rem;
  color: var(--ink-muted);
  padding: 0.45rem 0.85rem;
  background: var(--surface-subtle);
  border: 1px solid var(--border);
  border-bottom: none;
}
.code-loc {
  white-space: nowrap;
  overflow: hidden;
  text-overflow: ellipsis;
  min-width: 0;
}
.code-actions {
  display: flex;
  align-items: center;
  gap: 0.35rem;
  flex-shrink: 0;
  flex-wrap: nowrap;
}
.code-block {
  background: var(--code-bg);
  border: 1px solid var(--border);
  padding: 0.95rem 1.05rem;
  overflow-x: auto;
  font-family: var(--font-mono);
  font-size: 0.8rem;
  line-height: 1.55;
  margin: 0 0 1.15rem;
  color: var(--ink);
}
.code-block code { background: none; border: none; padding: 0; font-size: inherit; }
/* Monochrome typographic syntax highlighting */
.kw { color: var(--ink); font-weight: 700; }
.ty { color: var(--ink-2); text-decoration: underline; text-decoration-style: dotted; text-decoration-color: var(--border-mid); text-underline-offset: 2px; }

.linked-box {
  border-top: 1px solid var(--border-strong);
  padding-top: 1rem;
  margin-top: 1.1rem;
}
.linked-box h4 {
  font-family: var(--font-mono);
  margin: 0 0 0.7rem;
  font-size: 0.72rem;
  text-transform: uppercase;
  letter-spacing: 0.1em;
  color: var(--ink-muted);
}

/* Errata proportional bar & chips */
.ratio-bar-wrap { margin-bottom: 1rem; }
.ratio-track {
  display: flex;
  height: 8px;
  border: 1px solid var(--border-strong);
  overflow: hidden;
  background: var(--surface);
}
.ratio-err { background: var(--inv-bg); }
.ratio-dev {
  background: repeating-linear-gradient(
    -45deg,
    var(--surface-subtle),
    var(--surface-subtle) 4px,
    var(--border-mid) 4px,
    var(--border-mid) 5px
  );
}
.ratio-legend {
  display: flex;
  justify-content: space-between;
  flex-wrap: wrap;
  gap: 0.5rem;
  font-family: var(--font-mono);
  font-size: 0.72rem;
  color: var(--ink-muted);
  margin-top: 0.35rem;
}

.kind-bars {
  display: flex;
  flex-wrap: wrap;
  gap: 0.4rem;
  margin-bottom: 0.9rem;
}
.kind-chip {
  border: 1px solid var(--border);
  background: var(--surface);
  color: var(--ink-2);
  padding: 0.25rem 0.6rem;
  border-radius: 4px;
  font-family: var(--font-mono);
  font-size: 0.72rem;
  cursor: pointer;
  transition: all 0.12s ease;
}
.kind-chip:hover { border-color: var(--border-strong); color: var(--ink); }
.kind-chip.active {
  background: var(--inv-bg);
  color: var(--inv-fg);
  border-color: var(--inv-bg);
}

.errata-list {
  display: flex;
  flex-direction: column;
  border-top: 1px solid var(--border);
}
.err-card {
  background: var(--surface);
  border-bottom: 1px solid var(--border);
  border-left: 3px solid var(--ink);
  border-right: 1px solid var(--border);
  padding: 1rem 1.2rem;
  transition: background 0.12s ease;
}
.err-card:hover { background: var(--surface-subtle); }
.err-card.deviation { border-left: 3px solid var(--border-mid); }
.err-card-top {
  display: flex;
  flex-wrap: wrap;
  gap: 0.45rem;
  align-items: center;
  margin-bottom: 0.5rem;
}
.err-code { font-family: var(--font-mono); font-weight: 700; font-size: 0.86rem; }
.err-loc { font-size: 0.8rem; color: var(--ink-muted); margin-left: auto; }
.err-finding { font-family: var(--font-serif); font-size: 0.98rem; line-height: 1.5; margin: 0 0 0.45rem; color: var(--ink); }
.err-effect { font-size: 0.83rem; color: var(--ink-2); margin: 0 0 0.65rem; }
.err-decls { display: flex; flex-wrap: wrap; gap: 0.4rem; }

/* Architectural Dependency Graph */
.graph-layout {
  display: grid;
  grid-template-columns: minmax(0, 1.8fr) minmax(290px, 0.9fr);
  border: 1px solid var(--border);
  background: var(--surface);
  align-items: stretch;
}
@media (max-width: 980px) { .graph-layout { grid-template-columns: 1fr; } }

.graph-canvas-wrap {
  border-right: 1px solid var(--border);
  background-color: var(--surface);
  background-image: radial-gradient(var(--dot-color) 1px, transparent 1px);
  background-size: 20px 20px;
  padding: 1rem 1rem 0.75rem;
  display: flex;
  flex-direction: column;
  justify-content: space-between;
}
@media (max-width: 980px) { .graph-canvas-wrap { border-right: none; border-bottom: 1px solid var(--border); } }
#dep-svg { width: 100%; height: auto; display: block; }
.graph-legend {
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 1.1rem;
  font-family: var(--font-mono);
  font-size: 0.72rem;
  color: var(--ink-muted);
  background: var(--surface);
  border-top: 1px solid var(--border);
  margin: 0.75rem -1rem -0.75rem;
  padding: 0.7rem 1rem;
}
.swatch {
  display: inline-block;
  width: 12px;
  height: 12px;
  border-radius: 2px;
  margin-right: 0.35rem;
  vertical-align: -2px;
}
.swatch-selected { background: var(--inv-bg); border: 1px solid var(--inv-bg); }
.swatch-upstream { background: #52525b; border: 1px solid #52525b; }
.swatch-downstream { background: var(--surface-subtle); border: 1.5px dashed var(--border-strong); }

.graph-sidebar {
  padding: 1.4rem;
  background: var(--surface);
}

/* Audit Grid */
.audit-grid {
  display: grid;
  grid-template-columns: repeat(2, minmax(0, 1fr));
  border-top: 1px solid var(--border);
  border-left: 1px solid var(--border);
}
@media (max-width: 820px) { .audit-grid { grid-template-columns: 1fr; } }
.card {
  background: var(--surface);
  border-right: 1px solid var(--border);
  border-bottom: 1px solid var(--border);
  padding: 1.5rem 1.6rem;
}
.card.full-span { grid-column: 1 / -1; }
.card h3 { font-family: var(--font-serif); font-weight: 600; margin: 0 0 0.7rem; font-size: 1.18rem; }
.card p { font-size: 0.88rem; color: var(--ink-2); }
.clean-list { padding-left: 1.15rem; margin: 0.7rem 0 1.1rem; font-size: 0.87rem; color: var(--ink-2); }
.clean-list li { margin-bottom: 0.4rem; }

/* EinsteinBench Leaderboard inside Audit tab */
.lb-subhead {
  display: flex;
  flex-wrap: wrap;
  align-items: baseline;
  justify-content: space-between;
  gap: 0.5rem;
  margin: 1.35rem 0 0.65rem;
  padding-bottom: 0.4rem;
  border-bottom: 1px solid var(--border);
}
.lb-subhead:first-child { margin-top: 0.5rem; }
.lb-subhead h4 {
  font-family: var(--font-serif);
  font-size: 1.02rem;
  font-weight: 600;
  margin: 0;
}
.lb-subhead span {
  font-family: var(--font-mono);
  font-size: 0.72rem;
  color: var(--ink-muted);
}
.lb-table {
  width: 100%;
  border-collapse: collapse;
  font-size: 0.82rem;
  font-variant-numeric: tabular-nums;
}
.lb-table th {
  font-family: var(--font-mono);
  font-size: 0.68rem;
  font-weight: 600;
  text-transform: uppercase;
  letter-spacing: 0.06em;
  color: var(--ink-muted);
  text-align: left;
  padding: 0.55rem 0.65rem;
  border-bottom: 1px solid var(--border-strong);
  background: var(--surface-subtle);
  white-space: nowrap;
}
.lb-table td {
  padding: 0.6rem 0.65rem;
  border-bottom: 1px solid var(--border);
  vertical-align: middle;
}
.lb-table tr:hover td { background: var(--surface-subtle); }
.lb-table .num { text-align: right; white-space: nowrap; }
.lb-bar-wrap {
  display: flex;
  align-items: center;
  justify-content: flex-end;
  gap: 0.5rem;
}
.lb-bar {
  width: 68px;
  height: 5px;
  background: var(--border);
  overflow: hidden;
  flex-shrink: 0;
}
.lb-bar-fill {
  height: 100%;
  background: var(--ink);
}
.lb-bar-fill.muted { opacity: 0.42; }
.lb-buckets {
  display: inline-flex;
  gap: 0.25rem;
  flex-wrap: wrap;
  justify-content: flex-end;
}
.lb-bchip {
  font-family: var(--font-mono);
  font-size: 0.67rem;
  padding: 0.08rem 0.35rem;
  border: 1px solid var(--border);
  background: var(--surface-subtle);
  color: var(--ink-2);
}
.lb-bchip.nonzero {
  border-color: var(--border-strong);
  color: var(--ink);
  font-weight: 600;
}
.lb-passes {
  margin-top: 0.75rem;
  padding: 0.75rem 0.9rem;
  background: var(--surface-subtle);
  border: 1px solid var(--border);
}
.lb-passes-title {
  font-family: var(--font-mono);
  font-size: 0.7rem;
  letter-spacing: 0.08em;
  color: var(--ink-muted);
  text-transform: uppercase;
  margin-bottom: 0.45rem;
}
.lb-passes-list {
  display: flex;
  flex-wrap: wrap;
  gap: 0.35rem;
}
.lb-note {
  margin-top: 0.9rem;
  font-size: 0.78rem;
  color: var(--ink-muted);
  line-height: 1.5;
}
.lb-row-union td {
  background: var(--surface-subtle);
  border-top: 1px dashed var(--border-strong);
}
.lb-cell-pass {
  font-family: var(--font-mono);
  font-weight: 700;
  color: var(--ink);
}
.lb-cell-miss {
  font-family: var(--font-mono);
  color: var(--ink-muted);
  opacity: 0.55;
}

/* Per-statement EinsteinBench provenance strip */
.bench-strip {
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 0.4rem 0.55rem;
  padding: 0.5rem 0.72rem;
  margin: -0.5rem 0 1rem;
  background: var(--surface-subtle);
  border: 1px solid var(--border);
  font-family: var(--font-mono);
  font-size: 0.72rem;
  color: var(--ink-2);
}
.bench-strip-label {
  font-size: 0.65rem;
  letter-spacing: 0.09em;
  text-transform: uppercase;
  color: var(--ink-muted);
  font-weight: 600;
  margin-right: 0.15rem;
}
.bench-pill {
  display: inline-flex;
  align-items: center;
  padding: 0.12rem 0.45rem;
  border: 1px solid var(--border);
  background: var(--surface);
  color: var(--ink-2);
  font-size: 0.7rem;
  line-height: 1.3;
}
.bench-pill.pass {
  background: var(--inv-bg);
  color: var(--inv-fg);
  border-color: var(--inv-bg);
  font-weight: 700;
}
.bench-pill.fail {
  border-color: var(--border-mid);
  color: var(--ink);
}

/* Core & Manifold Bridge Showcase */
.core-module-grid {
  display: grid;
  grid-template-columns: repeat(auto-fit, minmax(260px, 1fr));
  border-top: 1px solid var(--border);
  border-left: 1px solid var(--border);
  margin-bottom: 1.25rem;
}
.core-mod-card {
  background: var(--surface);
  border-right: 1px solid var(--border);
  border-bottom: 1px solid var(--border);
  padding: 1.15rem 1.25rem;
  cursor: pointer;
  transition: background 0.12s ease, color 0.12s ease;
  text-align: left;
  color: var(--ink);
}
.core-mod-card:hover { background: var(--surface-subtle); }
.core-mod-card.active {
  background: var(--inv-bg);
  color: var(--inv-fg);
}
.core-mod-card.active .core-mod-sub,
.core-mod-card.active .core-mod-meta {
  color: var(--inv-fg);
  opacity: 0.78;
}
.core-mod-name {
  font-family: var(--font-mono);
  font-size: 0.8rem;
  font-weight: 700;
  margin-bottom: 0.25rem;
}
.core-mod-title {
  font-family: var(--font-serif);
  font-size: 1.05rem;
  font-weight: 600;
  margin: 0 0 0.35rem;
  line-height: 1.25;
}
.core-mod-sub {
  font-size: 0.78rem;
  color: var(--ink-muted);
  line-height: 1.45;
  margin: 0 0 0.65rem;
}
.core-mod-meta {
  font-family: var(--font-mono);
  font-size: 0.71rem;
  color: var(--ink-muted);
}
.core-banner {
  background: var(--surface-subtle);
  border: 1px solid var(--border);
  padding: 1.1rem 1.3rem;
  margin-bottom: 1rem;
}
.core-banner-head {
  display: flex;
  flex-wrap: wrap;
  justify-content: space-between;
  align-items: baseline;
  gap: 0.6rem;
  margin-bottom: 0.5rem;
}
.core-banner h3 {
  font-family: var(--font-serif);
  font-size: 1.15rem;
  font-weight: 600;
  margin: 0;
}
.core-banner-doc {
  font-size: 0.86rem;
  color: var(--ink-2);
  margin-top: 0.45rem;
  line-height: 1.58;
}
.core-banner-doc p {
  margin: 0.4rem 0 0;
}
.core-banner-doc ul {
  margin: 0.45rem 0 0.25rem;
  padding-left: 1.25rem;
}
.core-banner-doc li {
  margin: 0.2rem 0;
}
.core-banner-doc li ul {
  margin: 0.2rem 0;
}
.core-decl-list {
  display: flex;
  flex-direction: column;
  border-top: 1px solid var(--border);
}
.core-decl-card {
  background: var(--surface);
  border-bottom: 1px solid var(--border);
  border-left: 1px solid var(--border);
  border-right: 1px solid var(--border);
  padding: 1rem 1.2rem;
}
.core-decl-head {
  display: flex;
  flex-wrap: wrap;
  align-items: center;
  gap: 0.5rem;
  margin-bottom: 0.45rem;
}
.core-decl-name {
  font-family: var(--font-mono);
  font-weight: 700;
  font-size: 0.88rem;
}
.core-decl-doc {
  font-family: var(--font-serif);
  font-size: 0.94rem;
  color: var(--ink-2);
  margin: 0 0 0.6rem;
  line-height: 1.5;
}
.formula-strip {
  margin: 0.55rem 0 0.85rem;
  padding: 0.55rem 0.75rem;
  background: var(--surface-subtle);
  border: 1px solid var(--border);
  font-size: 0.9rem;
  overflow-x: auto;
  color: var(--ink);
}
.formula-strip .katex { font-size: 0.96em; color: var(--ink); }
.code-actions {
  display: flex;
  flex-wrap: wrap;
  gap: 0.35rem;
  align-items: center;
}

/* Footer */
.footer {
  border-top: 1px solid var(--border);
  margin-top: 2rem;
}
.footer-inner {
  max-width: 1320px;
  margin: 0 auto;
  padding: 1.25rem 1.5rem 2rem;
  display: flex;
  justify-content: space-between;
  flex-wrap: wrap;
  gap: 0.5rem;
  font-family: var(--font-mono);
  font-size: 0.73rem;
  color: var(--ink-muted);
}
"""

APP_JS = r"""(function () {
  "use strict";

  const state = {
    data: null,
    activeTab: "overview",
    selectedStmtId: null,
    selectedGraphPaper: "grundlage-1916",
    selectedCoreModule: "coordinate-gr",
    stmtFilters: { q: "", paper: "", flag: "", sort: "order" },
    errFilters: { q: "", paper: "", cat: "", kind: "", witnessOnly: false },
    coreFilters: { q: "", kind: "" },
  };

  function renderMathIn(el) {
    if (!el) return;
    if (window.katex) {
      el.querySelectorAll("[data-latex]").forEach((node) => {
        const tex = node.dataset.latex;
        if (!tex || node.dataset.rendered === "1") return;
        try {
          window.katex.render(tex, node, { throwOnError: false, displayMode: false });
          node.dataset.rendered = "1";
        } catch (_) {
          // keep fallback text
        }
      });
    }
    if (window.renderMathInElement) {
      try {
        window.renderMathInElement(el, {
          delimiters: [
            { left: "$$", right: "$$", display: true },
            { left: "\\(", right: "\\)", display: false },
            { left: "\\[", right: "\\]", display: true },
          ],
          throwOnError: false,
        });
      } catch (_) {}
    }
  }

  function texEsc(str) {
    return String(str ?? "").replace(/[\\_{}&%#$]/g, (ch) => (ch === "\\" ? "\\textbackslash{}" : "\\" + ch));
  }

  // The fifteen papers whose displayed equations were compared with the first print.
  const COMPARED = new Set(["elektrodynamik-1905", "traegheit-1905", "schwerkraft-1911", "nov4-1915", "nov11-1915",
    "nov18-1915", "nov25-1915", "grundlage-1916", "naeherung-1916", "hamilton-1916", "kosmologie-1917",
    "gravitationswellen-1918", "prinzipielles-1918", "desitter-1918", "energiesatz-1918"]);
  // Nine further works whose statements were compared with the prints, and again in v2.0.7 (docs/PRINT-COMPARISON.md).
  const STMT_COMPARED = new Set(["lichtquanten-1905", "brownsche-1905", "schwarzschild-1916", "reissner-nordstrom-1916",
    "friedmann-1922", "lemaitre-1927", "flrw-1935", "oppenheimer-snyder-1939", "hawking-1975"]);
  // Eight more whose statements were compared with the prints in v2.0.6 and v2.0.8 (the four of v2.1.0 in v2.1.1, the six of v2.3.0 with it); the result is in their docstrings.
  const DOC_COMPARED = new Set(["epr-1935", "einstein-rosen-1935", "tov-1939", "adm-1959", "weyl-penrose-1963",
    "kerr-1963", "penrose-1965", "hawking-1974"]);
  const compareMark = (id) => (COMPARED.has(id) ? "0" : STMT_COMPARED.has(id) || DOC_COMPARED.has(id) ? "s/c" : "n/c");
  const compareNote = (id) =>
    COMPARED.has(id) ? ""
      : STMT_COMPARED.has(id) ? "statements compared with the print (docs/PRINT-COMPARISON.md); misprints not listed"
      : DOC_COMPARED.has(id) ? "statements compared with the print (see docstrings); misprints not listed"
      : "not compared with the print";

  function makeBibtex(s, p) {
    const ver = state.data?.version || "2.19.0";
    const key = `hughes2026einsteinlean_${s.id.replace(/[^A-Za-z0-9]+/g, "_").replace(/^_+|_+$/g, "")}`;
    const url = `https://scottdhughes.github.io/einstein-lean/#statement/${encodeURIComponent(s.id)}`;
    return [
      `@misc{${key},`,
      `  author       = {Hughes, Scott D.},`,
      `  title        = {{einstein-lean} (v${ver}): \\texttt{${texEsc(s.id)}} (${texEsc(p.short_title)})},`,
      `  year         = {2026},`,
      `  howpublished = {\\url{${url}}},`,
      `  note         = {Lean 4 formalization in ${texEsc(s.statement_file)} (lines ${s.statement_line}--${s.statement_end_line}), proved by ${texEsc(s.namespace)}.${texEsc(s.theorem)} in ${texEsc(s.proof_file)}}`,
      `}`,
    ].join("\n");
  }

  function makeLeanImport(s) {
    if (s.kind === "indexed_theorem") {
      return [
        `import ${s.statement_module}`,
        `-- Verified theorem (${s.statement_file}:${s.statement_line})`,
        `#check @${s.namespace}.${s.theorem}`,
      ].join("\n");
    }
    return [
      `import ${s.statement_module}`,
      `import ${s.proof_module}`,
      `-- Statement: ${s.id} (${s.statement_file}:${s.statement_line})`,
      `-- Proof:     ${s.namespace}.${s.theorem} (${s.proof_file}:${s.proof_line})`,
      `example : ${s.id} := ${s.namespace}.${s.theorem}`,
    ].join("\n");
  }

  function flashButton(btn, label) {
    if (!btn) return;
    const orig = btn.dataset.origLabel || btn.textContent;
    btn.dataset.origLabel = orig;
    btn.textContent = label;
    setTimeout(() => { btn.textContent = orig; }, 1300);
  }

  const $ = (id) => document.getElementById(id);

  function esc(str) {
    return String(str ?? "")
      .replace(/&/g, "&amp;")
      .replace(/</g, "&lt;")
      .replace(/>/g, "&gt;")
      .replace(/"/g, "&quot;");
  }

  function fmtText(str) {
    let s = esc(str);
    // Render combining triple-dot (U+20DB, e.g. J⃛) cleanly without missing-glyph boxes
    s = s.replace(/([^\s&;])\u20db/g, '<span class="dddot">$1</span>');
    // Render Markdown links like [`Eq14a`](../EinsteinFormal/Nov1915/Statements2.lean)
    const repoUrl = state.data?.repo_url || "https://github.com/scottdhughes/einstein-lean";
    s = s.replace(/\[`([^`]+)`\]\(\.\.\/([^)]+)\)/g, (_, name, path) => {
      return `<a href="${esc(ghLink(repoUrl, path))}" target="_blank" rel="noopener"><code>${name}</code></a>`;
    });
    // Render inline code spans
    s = s.replace(/`([^`]+)`/g, "<code>$1</code>");
    return s;
  }

  function fmtInlineMd(str) {
    let s = fmtText(str);
    // Bold and italic outside inline <code> tags
    const parts = s.split(/(<code>[\s\S]*?<\/code>)/g);
    return parts
      .map((part) => {
        if (part.startsWith("<code>")) return part;
        return part
          .replace(/\*\*([^*]+)\*\*/g, "<strong>$1</strong>")
          .replace(/(^|[\s(])\*([^*\n]+)\*(?=[\s).,;:]|$)/g, "$1<em>$2</em>");
      })
      .join("");
  }

  function fmtModuleDoc(str) {
    if (!str) return "";
    const rawLines = String(str).replace(/\r\n/g, "\n").split("\n");
    const blocks = [];
    let para = [];
    let listItems = [];

    const flushPara = () => {
      if (para.length) {
        blocks.push(`<p>${fmtInlineMd(para.join(" "))}</p>`);
        para = [];
      }
    };
    const flushList = () => {
      if (listItems.length) {
        blocks.push(`<ul>${listItems.map((it) => `<li>${fmtInlineMd(it)}</li>`).join("")}</ul>`);
        listItems = [];
      }
    };

    for (const raw of rawLines) {
      const line = raw.trim();
      if (!line) {
        flushPara();
        flushList();
        continue;
      }
      if (/^#{1,3}\s+/.test(line)) {
        // Skip redundant top-level markdown heading already shown in <h3>
        continue;
      }
      const mBullet = raw.match(/^\s{0,4}[*-]\s+(.*)$/);
      if (mBullet) {
        flushPara();
        listItems.push(mBullet[1].trim());
        continue;
      }
      if (listItems.length && /^\s{2,}\S/.test(raw)) {
        listItems[listItems.length - 1] += " " + line;
        continue;
      }
      flushList();
      para.push(line);
    }
    flushPara();
    flushList();
    return blocks.join("");
  }

  function highlightLean(code) {
    let s = esc(code);
    s = s.replace(
      /\b(def|theorem|lemma|∀|∃|fun|let|in|if|then|else|by|sorry|Prop)\b/g,
      '<span class="kw">$1</span>'
    );
    s = s.replace(
      /\b(ℝ|ℂ|ℕ|ℤ|Pt|Sp|Matrix|Fin|Set|IsOpen|ContDiffOn|ContDiff|ContinuousOn|DifferentiableAt|Tendsto)\b/g,
      '<span class="ty">$1</span>'
    );
    return s;
  }

  function ghLink(repoUrl, file, line, endLine) {
    if (!file) return repoUrl;
    const tag = `v${state.data?.version || "2.19.0"}`;
    const anchor = line ? (endLine && endLine > line ? `#L${line}-L${endLine}` : `#L${line}`) : "";
    return `${repoUrl}/blob/${tag}/${file}${anchor}`;
  }

  function setTab(tab, pushHash = true) {
    state.activeTab = tab;
    document.querySelectorAll(".nav-tab").forEach((btn) => {
      btn.classList.toggle("active", btn.dataset.tab === tab);
    });
    document.querySelectorAll(".tab-panel").forEach((sec) => {
      sec.classList.toggle("active", sec.id === `tab-${tab}`);
    });
    if (tab === "graph") renderGraph();
    if (tab === "core") renderCore();
    if (pushHash) {
      history.replaceState(null, "", `#${tab}`);
      window.scrollTo({ top: 0, behavior: "instant" });
    }
  }

  function openPaperStatements(paperId) {
    state.stmtFilters.paper = paperId;
    $("stmt-paper-filter").value = paperId;
    setTab("statements");
    renderStatements();
  }

  function openPaperErrata(paperId) {
    state.errFilters.paper = paperId;
    $("err-paper-filter").value = paperId;
    setTab("errata");
    renderErrata();
  }

  function openStatement(stmtId) {
    const s = state.data.statements.find((x) => x.id === stmtId);
    if (!s) return;
    state.selectedStmtId = s.id;
    state.stmtFilters.q = "";
    state.stmtFilters.paper = "";
    state.stmtFilters.flag = "";
    $("stmt-search").value = "";
    $("stmt-paper-filter").value = "";
    $("stmt-flag-filter").value = "";
    setTab("statements", false);
    history.replaceState(null, "", `#statement/${encodeURIComponent(s.id)}`);
    window.scrollTo({ top: 0, behavior: "instant" });
    renderStatements();
    renderStatementDetail(s);
    const row = document.querySelector(`.stmt-row[data-id="${CSS.escape(s.id)}"]`);
    if (row) row.scrollIntoView({ block: "nearest" });
  }

  function openFinding(findingId) {
    const f = state.data.findings.find((x) => x.id === findingId);
    if (!f) return;
    state.errFilters = { q: f.code, paper: f.paper_id, cat: f.category, kind: "", witnessOnly: false };
    $("err-search").value = f.code;
    $("err-paper-filter").value = f.paper_id;
    $("err-cat-filter").value = f.category;
    $("err-kind-filter").value = "";
    $("err-witness-only").checked = false;
    setTab("errata", false);
    history.replaceState(null, "", `#erratum/${encodeURIComponent(f.id)}`);
    window.scrollTo({ top: 0, behavior: "instant" });
    renderErrata();
  }

  function renderOverview() {
    const { summary, papers, highlights, version } = state.data;
    $("brand-sub").textContent = `Lean 4 · 1905–1975 · v${version}`;
    $("count-statements").textContent = summary.total_targets;
    $("count-errata").textContent = summary.total_findings;
    if ($("count-core")) $("count-core").textContent = summary.core_files || 5;
    $("footer-stats").textContent = `${summary.lean_files} Lean files · ${summary.total_loc.toLocaleString()} LOC · 0 sorry`;

    const kpis = [
      { val: summary.papers, label: "Historical works (1905–1975)", emphasis: false },
      { val: `${summary.prop_statements} + ${summary.indexed_theorems}`, label: "Prop statements + E=mc² theorems", emphasis: true },
      { val: summary.errata, label: "Printed errata catalogued", emphasis: true },
      { val: summary.deviations, label: "Argument & premise deviations", emphasis: false },
      { val: summary.refutation_witnesses, label: "Lean refutation witnesses", emphasis: false },
      { val: summary.total_loc.toLocaleString(), label: "Verified lines of Lean 4", emphasis: false },
    ];
    $("kpi-grid").innerHTML = kpis
      .map(
        (k) => `
        <div class="kpi-cell">
          <div class="kpi-val ${k.emphasis ? "emphasis" : ""}">${esc(k.val)}</div>
          <div class="kpi-label">${esc(k.label)}</div>
        </div>`
      )
      .join("");

    $("highlights-grid").innerHTML = highlights
      .map((h, idx) => {
        const num = String(idx + 1).padStart(2, "0");
        const isSolid = h.tag.toLowerCase().includes("refuted") || h.tag.toLowerCase().includes("v2.0") || h.tag.toLowerCase().includes("v1.9") || h.tag.toLowerCase().includes("v1.8") || h.tag.toLowerCase().includes("v1.7") || h.tag.toLowerCase().includes("v1.6") || h.tag.toLowerCase().includes("v1.5") || h.tag.toLowerCase().includes("v1.4");
        const formulaHtml = h.latex
          ? `<div class="formula-strip" data-latex="${esc(h.latex)}">${esc(h.formula_fallback || h.latex)}</div>`
          : "";
        return `
        <article class="highlight-card">
          <div class="highlight-top">
            <span class="highlight-num">${num}</span>
            <span class="highlight-tag ${isSolid ? "solid" : ""}">${esc(h.tag)}</span>
          </div>
          <h3>${fmtText(h.title)}</h3>
          <p>${fmtText(h.summary)}</p>
          ${formulaHtml}
          <div class="highlight-actions">
            <button class="pill-btn primary" data-open-stmt="${esc(h.statement_id)}">Inspect Prop →</button>
            ${h.finding_id ? `<button class="pill-btn" data-open-finding="${esc(h.finding_id)}">Erratum</button>` : ""}
          </div>
        </article>`;
      })
      .join("");
    renderMathIn($("highlights-grid"));

    $("highlights-grid").querySelectorAll("[data-open-stmt]").forEach((btn) => {
      btn.addEventListener("click", () => openStatement(btn.dataset.openStmt));
    });
    $("highlights-grid").querySelectorAll("[data-open-finding]").forEach((btn) => {
      btn.addEventListener("click", () => openFinding(btn.dataset.openFinding));
    });

    const maxStmts = Math.max(...papers.map((p) => p.statement_count), 1);
    const maxLoc = Math.max(...papers.map((p) => p.loc), 1);

    $("papers-tbody").innerHTML = papers
      .map((p) => {
        const stmtPct = Math.max(4, Math.round((p.statement_count / maxStmts) * 100));
        const locPct = Math.max(3, Math.round((p.loc / maxLoc) * 100));
        return `
        <tr>
          <td class="num" style="text-align:left"><strong>${p.year}</strong></td>
          <td>
            <div class="paper-title-cell" data-paper-stmts="${esc(p.id)}">${esc(p.title)}</div>
            <div class="paper-cite">${esc(p.citation)} · <code>${esc(p.namespace)}</code></div>
          </td>
          <td><span class="badge badge-neutral">${esc(p.release)}</span></td>
          <td class="num">
            <strong>${p.statement_count}</strong>
            <div class="bar-track"><div class="bar-fill" style="width:${stmtPct}%"></div></div>
          </td>
          <td class="num">${p.errata_count ? `<span class="badge badge-err">${p.errata_count}</span>` : `<span style="color:var(--ink-faint)" title="${compareNote(p.id)}">${compareMark(p.id)}</span>`}</td>
          <td class="num">${p.deviation_count ? `<span class="badge badge-dev">${p.deviation_count}</span>` : `<span style="color:var(--ink-faint)" title="${compareNote(p.id)}">${compareMark(p.id)}</span>`}</td>
          <td class="num">
            ${p.loc.toLocaleString()}
            <div class="bar-track"><div class="bar-fill" style="width:${locPct}%;opacity:0.45"></div></div>
          </td>
          <td class="actions-col">
            <button class="pill-btn" data-paper-stmts="${esc(p.id)}">Statements</button>
            ${p.errata_count + p.deviation_count > 0 ? `<button class="pill-btn" data-paper-err="${esc(p.id)}">Errata</button>` : ""}
          </td>
        </tr>`;
      })
      .join("");

    $("papers-tbody").querySelectorAll("[data-paper-stmts]").forEach((el) => {
      el.addEventListener("click", () => openPaperStatements(el.dataset.paperStmts));
    });
    $("papers-tbody").querySelectorAll("[data-paper-err]").forEach((el) => {
      el.addEventListener("click", () => openPaperErrata(el.dataset.paperErr));
    });
  }

  function populateSelects() {
    const { papers, findings, summary } = state.data;
    const opts = papers
      .map((p) => `<option value="${esc(p.id)}">${p.year} — ${esc(p.short_title)} (${p.statement_count})</option>`)
      .join("");
    $("stmt-paper-filter").insertAdjacentHTML("beforeend", opts);
    $("err-paper-filter").insertAdjacentHTML("beforeend", opts);

    const errPct = ((summary.errata / summary.total_findings) * 100).toFixed(1);
    const devPct = ((summary.deviations / summary.total_findings) * 100).toFixed(1);
    $("err-ratio-bar").innerHTML = `
      <div class="ratio-track">
        <div class="ratio-err" style="width:${errPct}%" title="${summary.errata} Errata (${errPct}%)"></div>
        <div class="ratio-dev" style="width:${devPct}%" title="${summary.deviations} Deviations (${devPct}%)"></div>
      </div>
      <div class="ratio-legend">
        <span>■ ${summary.errata} Errata (${errPct}%) · ${summary.refutation_witnesses} with explicit Lean refutation witnesses</span>
        <span>▨ ${summary.deviations} Deviations (${devPct}%)</span>
      </div>`;

    const kindCounts = {};
    findings.forEach((f) => {
      kindCounts[f.kind] = (kindCounts[f.kind] || 0) + 1;
    });
    const sortedKinds = Object.entries(kindCounts).sort((a, b) => b[1] - a[1]);
    $("err-kind-filter").insertAdjacentHTML(
      "beforeend",
      sortedKinds.map(([k, n]) => `<option value="${esc(k)}">${esc(k)} (${n})</option>`).join("")
    );
    $("err-kind-bars").innerHTML = sortedKinds
      .map(([k, n]) => `<button class="kind-chip" data-kind="${esc(k)}">${esc(k)} · ${n}</button>`)
      .join("");
    $("err-kind-bars").querySelectorAll(".kind-chip").forEach((chip) => {
      chip.addEventListener("click", () => {
        const k = chip.dataset.kind;
        state.errFilters.kind = state.errFilters.kind === k ? "" : k;
        $("err-kind-filter").value = state.errFilters.kind;
        renderErrata();
      });
    });
  }

  function renderStatements() {
    const { statements, papers, findings } = state.data;
    const paperMap = Object.fromEntries(papers.map((p) => [p.id, p]));
    const findingMap = Object.fromEntries(findings.map((f) => [f.id, f]));
    const { q, paper, flag, sort } = state.stmtFilters;
    const ql = q.trim().toLowerCase();

    let rows = statements.filter((s) => {
      if (paper && s.paper_id !== paper) return false;
      if (flag === "has-errata" && s.errata_ids.length === 0) return false;
      if (flag === "has-witness" && !s.errata_ids.some((id) => findingMap[id]?.has_refutation_witness)) return false;
      if (flag === "v1.1" && !((paperMap[s.paper_id]?.release === "v1.1" || (s.paper_id === "energiesatz-1918" && !/Statements53c\.lean$/.test(s.statement_file))) || (s.paper_id === "hamilton-1916" && !/Statements51[cdefgh]\.lean$/.test(s.statement_file)))) return false;
      if (flag === "v1.2" && !/Statements59b?\.lean$/.test(s.statement_file)) return false;
      if (flag === "v1.3" && !/Statements(20b|29b|38b|59c|60)\.lean$/.test(s.statement_file)) return false;
      if (flag === "v1.4" && !/Statements(28b|51c|59d|61|62|63|64|65)\.lean$/.test(s.statement_file)) return false;
      if (flag === "v1.5" && !/Statements(61b|66)\.lean$/.test(s.statement_file)) return false;
      if (flag === "v1.6" && !/Statements(67|68|69)\.lean$/.test(s.statement_file)) return false;
      if (flag === "v1.7" && !/Statements(70|71|72)\.lean$/.test(s.statement_file)) return false;
      if (flag === "v1.8" && !/Statements(73|74|75)\.lean$/.test(s.statement_file)) return false;
      if (flag === "v1.9" && !/Statements(76|77|78)\.lean$/.test(s.statement_file)) return false;
      if (flag === "v2.0" && !/Statements(59e|61c|69b|74b|75b|76b)\.lean$/.test(s.statement_file)) return false;
      if (flag === "v2.1" && !/Statements(69c|71b)\.lean$/.test(s.statement_file)) return false;
      if (flag === "v2.3" && !/Statements(78b|80|80b|80c)\.lean$/.test(s.statement_file)) return false;
      if (flag === "v2.4" && !/Statements(28c|30b|53c|81)\.lean$/.test(s.statement_file)) return false;
      if (flag === "v2.6" && !/Statements59f\.lean$/.test(s.statement_file)) return false;
      if (flag === "v2.7" && !/Statements(51d|80d|80e)\.lean$/.test(s.statement_file)) return false;
      if (flag === "v2.8" && !/Statements51e\.lean$/.test(s.statement_file)) return false;
      if (flag === "v2.9" && !/Statements51f\.lean$/.test(s.statement_file)) return false;
      if (flag === "v2.10" && !/Statements80f\.lean$/.test(s.statement_file)) return false;
      if (flag === "v2.12" && !/Statements(13b|51g|64b|65b)\.lean$/.test(s.statement_file)) return false;
      if (flag === "v2.13" && !/Statements(64c|65c|80h)\.lean$/.test(s.statement_file)) return false;
      if (flag === "v2.14" && !/Statements(51h|65d)\.lean$/.test(s.statement_file)) return false;
      if (flag === "v2.15" && !/Statements65e\.lean$/.test(s.statement_file)) return false;
      if (flag === "v2.16" && !/Statements65[fg]\.lean$/.test(s.statement_file)) return false;
      if (flag === "v2.17" && !/Statements(69d|76[cd])\.lean$/.test(s.statement_file)) return false;
      if (flag === "v2.18" && !/Statements76e\.lean$/.test(s.statement_file)) return false;
      if (flag === "v2.19" && !/Statements80[ij]\.lean$/.test(s.statement_file)) return false;
      if (flag === "v2.11" && !/Statements80g\.lean$/.test(s.statement_file)) return false;
      if (ql) {
        const hay = `${s.statement} ${s.theorem} ${s.namespace} ${s.docstring} ${s.lean_code} ${s.statement_file}`.toLowerCase();
        if (!hay.includes(ql)) return false;
      }
      return true;
    });

    if (sort === "proof-desc") {
      rows = [...rows].sort((a, b) => (b.amortized_proof_loc || b.proof_loc) - (a.amortized_proof_loc || a.proof_loc));
    } else if (sort === "name") {
      rows = [...rows].sort((a, b) => a.statement.localeCompare(b.statement));
    }

    const activeFilter = Boolean(ql || paper || flag);
    $("stmt-reset").classList.toggle("hidden", !activeFilter);
    $("stmt-count-label").textContent = `${rows.length} of ${statements.length} statements`;

    if (rows.length === 0) {
      $("stmt-list").innerHTML = `<div class="empty-detail">No statements match the current filter.</div>`;
      return;
    }

    if (!state.selectedStmtId || !rows.some((r) => r.id === state.selectedStmtId)) {
      state.selectedStmtId = rows[0].id;
    }

    $("stmt-list").innerHTML = rows
      .map((s) => {
        const p = paperMap[s.paper_id];
        const errCount = s.errata_ids.filter((id) => findingMap[id]?.category === "erratum").length;
        const devCount = s.errata_ids.filter((id) => findingMap[id]?.category === "deviation").length;
        return `
          <div class="stmt-row ${s.id === state.selectedStmtId ? "selected" : ""}" data-id="${esc(s.id)}">
            <div class="stmt-row-head">
              <span class="stmt-name">${esc(s.statement)}</span>
              <div style="display:flex;gap:0.25rem;align-items:center">
                ${errCount ? `<span class="badge badge-err">${errCount}E</span>` : ""}
                ${devCount ? `<span class="badge badge-dev">${devCount}D</span>` : ""}
                <span class="badge badge-neutral" title="Amortized proof LOC">~${s.amortized_proof_loc}L</span>
              </div>
            </div>
            <div class="stmt-paper-tag">${p.year} · ${esc(p.short_title)} · ${s.leg ? `Leg ${esc(s.leg_label || s.leg)}` : "E=mc²"}</div>
            <div class="stmt-snippet">${fmtText(s.docstring || "(No docstring)")}</div>
          </div>`;
      })
      .join("");

    $("stmt-list").querySelectorAll(".stmt-row").forEach((el) => {
      el.addEventListener("click", () => {
        state.selectedStmtId = el.dataset.id;
        $("stmt-list").querySelectorAll(".stmt-row").forEach((r) => r.classList.toggle("selected", r === el));
        const s = statements.find((x) => x.id === state.selectedStmtId);
        if (s) {
          history.replaceState(null, "", `#statement/${encodeURIComponent(s.id)}`);
          renderStatementDetail(s);
        }
      });
    });

    const cur = rows.find((r) => r.id === state.selectedStmtId) || rows[0];
    renderStatementDetail(cur);
  }

  function renderStatementDetail(s) {
    const { papers, findings, repo_url } = state.data;
    const p = papers.find((x) => x.id === s.paper_id);
    const linked = s.errata_ids.map((id) => findings.find((f) => f.id === id)).filter(Boolean);
    const stmtUrl = ghLink(repo_url, s.statement_file, s.statement_line, s.statement_end_line);
    const proofUrl = ghLink(repo_url, s.proof_file, s.proof_line, s.proof_end_line);
    const amLoc = s.amortized_proof_loc || s.proof_loc || 0;
    const bucket = amLoc <= 40 ? "short" : amLoc <= 100 ? "medium" : amLoc <= 250 ? "long" : "very_long";
    const isoTxt = s.kind === "prop_statement" ? "Proof-isolated Prop" : "Indexed theorem";
    const ev = state.data?.benchmark?.llm_eval?.evaluated_targets?.[s.id];
    const evalPill = (lbl, rec) => {
      if (!rec) return "";
      const roundsTitle = (rec.rounds || []).length ? ` title="Repair rounds: ${esc(rec.rounds.join(" → "))}"` : "";
      const txt = rec.passed ? "✓ PASS" : `✗ ${rec.category || "failed"}`;
      return `<span class="bench-pill ${rec.passed ? "pass" : "fail"}"${roundsTitle}>${esc(lbl)}: ${esc(txt)}</span>`;
    };
    const evalBadges = ev
      ? `${evalPill("Flash 3", ev.flash)}${evalPill("Pro 3.1", ev.pro)}`
      : `<span class="bench-pill">Not in archived live LLM trace slice</span>`;

    $("stmt-detail").innerHTML = `
      <h3 class="detail-title">${esc(s.id)}</h3>
      <div class="detail-meta">
        <span class="badge badge-ok">✓ Proved · 0 sorry</span>
        <span class="badge badge-neutral">${esc(p.short_title)}</span>
        ${s.leg ? `<span class="badge badge-neutral">Leg ${esc(s.leg_label || s.leg)}</span>` : ""}
        <a href="${esc(stmtUrl)}" target="_blank" rel="noopener">Statement source ↗</a>
        <a href="${esc(proofUrl)}" target="_blank" rel="noopener">Proof: <code>${esc(s.theorem)}</code> (${s.proof_loc}L / ${s.proof_file_loc}L file) ↗</a>
        <button class="link-btn" id="copy-permalink">Copy link</button>
      </div>
      <div class="bench-strip" id="stmt-bench-strip">
        <span class="bench-strip-label">EINSTEINBENCH</span>
        <span class="bench-pill">Bucket: ${esc(bucket)} (${amLoc}L)</span>
        <span class="bench-pill">${esc(isoTxt)}</span>
        ${evalBadges}
      </div>
      <div class="detail-doc">${fmtText(s.docstring || "No docstring recorded.")}</div>
      <div class="code-header">
        <span class="code-loc">${esc(s.statement_file)}:${s.statement_line}–${s.statement_end_line}</span>
        <div class="code-actions">
          <button class="pill-btn" id="copy-bibtex-btn" title="Copy BibTeX citation">Copy BibTeX</button>
          <button class="pill-btn" id="copy-import-btn" title="Copy Lean 4 import snippet">Copy Lean 4 Import</button>
          <button class="pill-btn" id="copy-lean-btn" title="Copy Lean statement source">Copy Lean</button>
        </div>
      </div>
      <pre class="code-block"><code>${highlightLean(s.lean_code)}</code></pre>
      ${
        linked.length
          ? `<div class="linked-box">
              <h4>Linked Errata &amp; Deviations (${linked.length})</h4>
              ${linked
                .map(
                  (f) => `
                  <div class="err-card ${f.category}" style="border-top:1px solid var(--border);margin-bottom:0.55rem">
                    <div class="err-card-top">
                      <span class="badge ${f.category === "erratum" ? "badge-err" : "badge-dev"}">${esc(f.category)}</span>
                      <span class="err-code">${esc(f.code)}</span>
                      <span class="badge badge-neutral">${esc(f.kind)}</span>
                      ${f.has_refutation_witness ? `<span class="badge badge-err">Witness</span>` : ""}
                      <span class="err-loc">${esc(f.location)}</span>
                    </div>
                    <p class="err-finding">${fmtText(f.finding)}</p>
                    <p class="err-effect"><strong>Lean effect:</strong> ${fmtText(f.effect)}</p>
                  </div>`
                )
                .join("")}
            </div>`
          : ""
      }
    `;

    $("copy-lean-btn")?.addEventListener("click", () => {
      navigator.clipboard?.writeText(s.lean_code);
      flashButton($("copy-lean-btn"), "Copied");
    });
    $("copy-import-btn")?.addEventListener("click", () => {
      navigator.clipboard?.writeText(makeLeanImport(s));
      flashButton($("copy-import-btn"), "Copied");
    });
    $("copy-bibtex-btn")?.addEventListener("click", () => {
      navigator.clipboard?.writeText(makeBibtex(s, p));
      flashButton($("copy-bibtex-btn"), "Copied");
    });
    $("copy-permalink")?.addEventListener("click", () => {
      const url = `${location.origin}${location.pathname}#statement/${encodeURIComponent(s.id)}`;
      navigator.clipboard?.writeText(url);
      flashButton($("copy-permalink"), "Copied");
    });
    renderMathIn($("stmt-detail"));
  }

  function renderCore() {
    const modules = state.data?.core_modules || [];
    const { repo_url } = state.data;
    if (!modules.length) return;
    if (!modules.some((m) => m.id === state.selectedCoreModule)) {
      state.selectedCoreModule = modules[0].id;
    }

    $("core-module-grid").innerHTML = modules
      .map(
        (m) => `
        <button class="core-mod-card ${m.id === state.selectedCoreModule ? "active" : ""}" data-core-mod="${esc(m.id)}">
          <div class="core-mod-name">${esc(m.module.replace("EinsteinFormal.Core.", "Core."))}</div>
          <div class="core-mod-title">${esc(m.title)}</div>
          <p class="core-mod-sub">${esc(m.subtitle)}</p>
          <div class="core-mod-meta">${m.def_count} defs · ${m.theorem_count} thms · ${m.loc} LOC</div>
        </button>`
      )
      .join("");

    $("core-module-grid").querySelectorAll("[data-core-mod]").forEach((btn) => {
      btn.addEventListener("click", () => {
        state.selectedCoreModule = btn.dataset.coreMod;
        renderCore();
      });
    });

    const mod = modules.find((m) => m.id === state.selectedCoreModule) || modules[0];
    const modUrl = ghLink(repo_url, mod.file);
    $("core-banner").innerHTML = `
      <div class="core-banner-head">
        <h3>${esc(mod.module)}</h3>
        <div class="code-actions">
          <span class="badge badge-ok">✓ 0 sorry</span>
          <span class="badge badge-neutral">${mod.loc} LOC</span>
          <a class="pill-btn" href="${esc(modUrl)}" target="_blank" rel="noopener">View ${esc(mod.file)} ↗</a>
          <button class="pill-btn" id="copy-core-import">Copy Import</button>
        </div>
      </div>
      <div class="core-banner-doc">${fmtModuleDoc(mod.module_doc)}</div>
    `;
    $("copy-core-import")?.addEventListener("click", () => {
      navigator.clipboard?.writeText(`import ${mod.module}`);
      flashButton($("copy-core-import"), "Copied");
    });

    const ql = state.coreFilters.q.trim().toLowerCase();
    const kf = state.coreFilters.kind;
    const decls = mod.declarations.filter((d) => {
      if (kf === "def" && !["def", "abbrev", "structure"].includes(d.kind)) return false;
      if (kf === "theorem" && !["theorem", "lemma"].includes(d.kind)) return false;
      if (ql) {
        const hay = `${d.name} ${d.kind} ${d.docstring} ${d.code}`.toLowerCase();
        if (!hay.includes(ql)) return false;
      }
      return true;
    });

    $("core-count-label").textContent = `${decls.length} of ${mod.declarations.length} public declarations in ${mod.module}`;
    if (!decls.length) {
      $("core-decl-list").innerHTML = `<div class="empty-detail">No Core declarations match the current filter.</div>`;
      return;
    }

    $("core-decl-list").innerHTML = decls
      .map((d, idx) => {
        const dUrl = ghLink(repo_url, mod.file, d.line, d.end_line);
        const isThm = d.kind === "theorem" || d.kind === "lemma";
        return `
          <article class="core-decl-card">
            <div class="core-decl-head">
              <span class="badge ${isThm ? "badge-ok" : "badge-neutral"}">${esc(d.kind)}</span>
              <span class="core-decl-name">${esc(d.name)}</span>
              <a style="margin-left:auto;font-family:var(--font-mono);font-size:0.74rem" href="${esc(dUrl)}" target="_blank" rel="noopener">L${d.line}–${d.end_line} ↗</a>
              <button class="pill-btn" data-copy-core-decl="${idx}">Copy</button>
            </div>
            ${d.docstring ? `<p class="core-decl-doc">${fmtText(d.docstring)}</p>` : ""}
            <pre class="code-block"><code>${highlightLean(d.code)}</code></pre>
          </article>`;
      })
      .join("");

    $("core-decl-list").querySelectorAll("[data-copy-core-decl]").forEach((btn) => {
      btn.addEventListener("click", () => {
        const d = decls[Number(btn.dataset.copyCoreDecl)];
        if (d) {
          navigator.clipboard?.writeText(`import ${mod.module}\n#check @EinsteinFormal.Core.${d.name}`);
          flashButton(btn, "Copied");
        }
      });
    });
    renderMathIn($("core-decl-list"));
  }

  function renderErrata() {
    const { findings, papers, repo_url } = state.data;
    const paperMap = Object.fromEntries(papers.map((p) => [p.id, p]));
    const { q, paper, cat, kind, witnessOnly } = state.errFilters;
    const ql = q.trim().toLowerCase();

    $("err-kind-bars").querySelectorAll(".kind-chip").forEach((c) => {
      c.classList.toggle("active", c.dataset.kind === kind);
    });

    const rows = findings.filter((f) => {
      if (paper && f.paper_id !== paper) return false;
      if (cat && f.category !== cat) return false;
      if (kind && f.kind !== kind) return false;
      if (witnessOnly && !f.has_refutation_witness) return false;
      if (ql) {
        const decls = f.lean_decls.map((d) => d.name).join(" ");
        const hay = `${f.code} ${f.location} ${f.kind} ${f.finding} ${f.effect} ${decls} ${f.paper_title}`.toLowerCase();
        if (!hay.includes(ql)) return false;
      }
      return true;
    });

    const activeFilter = Boolean(ql || paper || cat || kind || witnessOnly);
    $("err-reset").classList.toggle("hidden", !activeFilter);
    $("err-count-label").textContent = `${rows.length} of ${findings.length} entries`;

    if (rows.length === 0) {
      $("err-list").innerHTML = `<div class="empty-detail">No errata or deviations match the current filter.</div>`;
      return;
    }

    $("err-list").innerHTML = rows
      .map((f) => {
        const p = paperMap[f.paper_id];
        const declBadges = f.lean_decls.length
          ? f.lean_decls
              .map((d) => {
                const matchStmt = f.statement_ids.find((sid) => sid.endsWith("." + d.name.split(".").pop()));
                if (matchStmt) {
                  return `<button class="pill-btn" data-jump-stmt="${esc(matchStmt)}">${esc(d.name)} →</button>`;
                }
                return `<a class="pill-btn" href="${esc(ghLink(repo_url, d.file))}" target="_blank" rel="noopener">${esc(d.name)} ↗</a>`;
              })
              .join("")
          : `<span class="badge badge-neutral">Not stated in Lean</span>`;
        return `
          <article class="err-card ${f.category}">
            <div class="err-card-top">
              <span class="badge ${f.category === "erratum" ? "badge-err" : "badge-dev"}">${esc(f.category)}</span>
              <span class="err-code">${esc(f.code)}</span>
              <span class="badge badge-neutral">${esc(f.kind)}</span>
              ${f.has_refutation_witness ? `<span class="badge badge-err">Witness</span>` : ""}
              <span class="err-loc"><strong>${p.year} ${esc(p.short_title)}</strong> · ${esc(f.location)}</span>
            </div>
            <p class="err-finding">${fmtText(f.finding)}</p>
            <p class="err-effect"><strong>Lean effect:</strong> ${fmtText(f.effect)}</p>
            <div class="err-decls">${declBadges}</div>
          </article>`;
      })
      .join("");

    $("err-list").querySelectorAll("[data-jump-stmt]").forEach((btn) => {
      btn.addEventListener("click", () => openStatement(btn.dataset.jumpStmt));
    });
  }

  function renderGraph() {
    const svg = $("dep-svg");
    const { papers, dependencies } = state.data;
    const isDark = document.documentElement.dataset.theme === "dark";

    const pos = {
      "lichtquanten-1905":       { x: 115, y: 95 },
      "brownsche-1905":          { x: 115, y: 215 },
      "elektrodynamik-1905":     { x: 115, y: 340 },
      "traegheit-1905":          { x: 115, y: 465 },
      "schwerkraft-1911":        { x: 115, y: 595 },
      "nov4-1915":               { x: 365, y: 145 },
      "nov11-1915":              { x: 365, y: 295 },
      "nov18-1915":              { x: 365, y: 445 },
      "nov25-1915":              { x: 365, y: 595 },
      "schwarzschild-1916":      { x: 615, y: 95 },
      "reissner-nordstrom-1916": { x: 615, y: 225 },
      "grundlage-1916":          { x: 615, y: 355 },
      "naeherung-1916":          { x: 615, y: 485 },
      "hamilton-1916":           { x: 615, y: 615 },
      "kosmologie-1917":         { x: 865, y: 110 },
      "gravitationswellen-1918": { x: 865, y: 240 },
      "energiesatz-1918":        { x: 865, y: 370 },
      "prinzipielles-1918":      { x: 865, y: 500 },
      "desitter-1918":           { x: 865, y: 630 },
      "friedmann-1922":          { x: 1115, y: 80 },
      "lemaitre-1927":           { x: 1115, y: 182 },
      "flrw-1935":               { x: 1115, y: 284 },
      "einstein-rosen-1935":     { x: 1115, y: 386 },
      "epr-1935":                { x: 1115, y: 488 },
      "tov-1939":                { x: 1115, y: 590 },
      "oppenheimer-snyder-1939": { x: 1115, y: 692 },
      "adm-1959":                { x: 1365, y: 80 },
      "kerr-1963":               { x: 1365, y: 182 },
      "weyl-penrose-1963":       { x: 1365, y: 284 },
      "penrose-1965":            { x: 1365, y: 386 },
      "kerr-newman-1965":        { x: 1365, y: 488 },
      "hawking-1974":            { x: 1365, y: 590 },
      "hawking-1975":            { x: 1365, y: 692 },
    };

    const upAdj = {};
    const downAdj = {};
    dependencies.forEach((e) => {
      (upAdj[e.from] = upAdj[e.from] || []).push(e.to);
      (downAdj[e.to] = downAdj[e.to] || []).push(e.from);
    });
    const bfsClosure = (startId, adj) => {
      const direct = new Set(adj[startId] || []);
      const trans = new Set();
      const q = [...direct];
      const seen = new Set([startId, ...direct]);
      while (q.length) {
        const cur = q.shift();
        (adj[cur] || []).forEach((nxt) => {
          if (!seen.has(nxt)) {
            seen.add(nxt);
            trans.add(nxt);
            q.push(nxt);
          }
        });
      }
      return { direct, trans };
    };

    const sel = state.selectedGraphPaper;

    const ink = isDark ? "#fafafa" : "#0a0a0a";
    const mid = isDark ? "#a1a1aa" : "#52525b";
    const muted = isDark ? "#3f3f46" : "#d4d4d8";

    const defs = `
      <defs>
        <marker id="arr-muted" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="5.5" markerHeight="5.5" orient="auto-start-reverse">
          <path d="M 0 1 L 10 5 L 0 9 z" fill="${muted}"/>
        </marker>
        <marker id="arr-up" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6.5" markerHeight="6.5" orient="auto-start-reverse">
          <path d="M 0 1 L 10 5 L 0 9 z" fill="${ink}"/>
        </marker>
        <marker id="arr-down" viewBox="0 0 10 10" refX="9" refY="5" markerWidth="6.5" markerHeight="6.5" orient="auto-start-reverse">
          <path d="M 0 1 L 10 5 L 0 9 z" fill="${mid}"/>
        </marker>
      </defs>`;

    const colLabels = [
      { x: 115, label: "1905 – 1911" },
      { x: 365, label: "NOV 1915" },
      { x: 615, label: "1916 FOUNDATIONS" },
      { x: 865, label: "1917 – 1918" },
      { x: 1115, label: "1922 – 1939" },
      { x: 1365, label: "1959 – 1975" },
    ]
      .map((c) => `<text x="${c.x}" y="30" text-anchor="middle" font-family="ui-monospace, monospace" font-size="10.5" font-weight="600" letter-spacing="1" fill="var(--ink-muted)">${c.label}</text>`)
      .join("");

    const edgePaths = dependencies
      .map((e) => {
        const a = pos[e.from];
        const b = pos[e.to];
        if (!a || !b) return "";
        const dx = b.x - a.x;
        const dy = b.y - a.y;
        const cx = (a.x + b.x) / 2 - dy * 0.14;
        const cy = (a.y + b.y) / 2 + dx * 0.08;
        const tx = b.x - cx;
        const ty = b.y - cy;
        const hw = 98;
        const hh = 28;
        const scale = Math.max(Math.abs(tx) / hw, Math.abs(ty) / hh, 1);
        const ex = b.x - tx / scale;
        const ey = b.y - ty / scale;
        return `<path class="g-edge" data-from="${esc(e.from)}" data-to="${esc(e.to)}" data-weight="${e.weight}" d="M ${a.x} ${a.y} Q ${cx} ${cy} ${ex.toFixed(1)} ${ey.toFixed(1)}" fill="none" stroke="${muted}" stroke-width="1.1" opacity="0.45" marker-end="url(#arr-muted)" />`;
      })
      .join("");

    const nodes = papers
      .map((p) => {
        const pt = pos[p.id];
        if (!pt) return "";
        const w = 188;
        const h = 48;
        return `
          <g class="g-node" data-pid="${esc(p.id)}" style="cursor:pointer" transform="translate(${pt.x - w / 2}, ${pt.y - h / 2})">
            <rect width="${w}" height="${h}" rx="5" fill="var(--surface)" stroke="var(--border)" stroke-width="1.25" />
            <text class="g-title" x="${w / 2}" y="20" text-anchor="middle" font-size="11" font-weight="600" fill="var(--ink)">${esc(p.short_title)}</text>
            <text class="g-sub" x="${w / 2}" y="36" text-anchor="middle" font-family="ui-monospace, monospace" font-size="9.5" fill="var(--ink-muted)">${p.statement_count} stmts · ${COMPARED.has(p.id) || p.errata_count ? p.errata_count + " err" : compareMark(p.id)}</text>
          </g>`;
      })
      .join("");

    svg.innerHTML = defs + colLabels + edgePaths + nodes;

    const applyGraphHighlight = (focusId) => {
      const up = bfsClosure(focusId, upAdj);
      const down = bfsClosure(focusId, downAdj);
      svg.querySelectorAll(".g-edge").forEach((el) => {
        const fr = el.dataset.from;
        const to = el.dataset.to;
        const wt = Number(el.dataset.weight || 1);
        const isUp = fr === focusId;
        const isDown = to === focusId;
        const isTrUp = !isUp && (up.direct.has(fr) || up.trans.has(fr)) && (up.direct.has(to) || up.trans.has(to));
        const isTrDown = !isDown && (down.direct.has(to) || down.trans.has(to)) && (down.direct.has(fr) || down.trans.has(fr));
        if (isUp) {
          el.setAttribute("stroke", ink);
          el.setAttribute("stroke-width", String(Math.min(3.5, 1.6 + wt * 0.35)));
          el.removeAttribute("stroke-dasharray");
          el.setAttribute("opacity", "0.95");
          el.setAttribute("marker-end", "url(#arr-up)");
        } else if (isDown) {
          el.setAttribute("stroke", mid);
          el.setAttribute("stroke-width", "1.8");
          el.setAttribute("stroke-dasharray", "5 4");
          el.setAttribute("opacity", "0.85");
          el.setAttribute("marker-end", "url(#arr-down)");
        } else if (isTrUp || isTrDown) {
          el.setAttribute("stroke", mid);
          el.setAttribute("stroke-width", "1.35");
          if (isTrDown) el.setAttribute("stroke-dasharray", "3 4");
          else el.removeAttribute("stroke-dasharray");
          el.setAttribute("opacity", "0.58");
          el.setAttribute("marker-end", "url(#arr-down)");
        } else {
          el.setAttribute("stroke", muted);
          el.setAttribute("stroke-width", "1.0");
          el.removeAttribute("stroke-dasharray");
          el.setAttribute("opacity", "0.28");
          el.setAttribute("marker-end", "url(#arr-muted)");
        }
      });

      svg.querySelectorAll(".g-node").forEach((gEl) => {
        const pid = gEl.dataset.pid;
        const rect = gEl.querySelector("rect");
        const title = gEl.querySelector(".g-title");
        const sub = gEl.querySelector(".g-sub");
        const isSel = pid === focusId;
        const isUp = up.direct.has(pid);
        const isTrUp = up.trans.has(pid);
        const isDown = down.direct.has(pid);
        const isTrDown = down.trans.has(pid);
        rect.removeAttribute("stroke-dasharray");
        gEl.setAttribute("opacity", isSel || isUp || isTrUp || isDown || isTrDown ? "1" : "0.72");
        if (isSel) {
          rect.setAttribute("fill", "var(--inv-bg)");
          rect.setAttribute("stroke", "var(--inv-bg)");
          rect.setAttribute("stroke-width", "2");
          title.setAttribute("fill", "var(--inv-fg)");
          sub.setAttribute("fill", isDark ? "rgba(9,9,11,0.72)" : "rgba(255,255,255,0.75)");
        } else if (isUp) {
          const uf = isDark ? "#3f3f46" : "#52525b";
          rect.setAttribute("fill", uf);
          rect.setAttribute("stroke", uf);
          rect.setAttribute("stroke-width", "1.5");
          title.setAttribute("fill", "#ffffff");
          sub.setAttribute("fill", "rgba(255,255,255,0.78)");
        } else if (isDown) {
          rect.setAttribute("fill", "var(--surface-subtle)");
          rect.setAttribute("stroke", "var(--border-strong)");
          rect.setAttribute("stroke-width", "1.6");
          rect.setAttribute("stroke-dasharray", "4 3");
          title.setAttribute("fill", "var(--ink)");
          sub.setAttribute("fill", "var(--ink-muted)");
        } else if (isTrUp || isTrDown) {
          rect.setAttribute("fill", "var(--surface-subtle)");
          rect.setAttribute("stroke", "var(--border-mid)");
          rect.setAttribute("stroke-width", "1.35");
          if (isTrDown) rect.setAttribute("stroke-dasharray", "2 3");
          title.setAttribute("fill", "var(--ink)");
          sub.setAttribute("fill", "var(--ink-muted)");
        } else {
          rect.setAttribute("fill", "var(--surface)");
          rect.setAttribute("stroke", "var(--border)");
          rect.setAttribute("stroke-width", "1.25");
          title.setAttribute("fill", "var(--ink)");
          sub.setAttribute("fill", "var(--ink-muted)");
        }
      });
    };

    applyGraphHighlight(sel);
    svg.querySelectorAll(".g-node").forEach((g) => {
      g.addEventListener("mouseenter", () => applyGraphHighlight(g.dataset.pid));
      g.addEventListener("mouseleave", () => applyGraphHighlight(state.selectedGraphPaper));
      g.addEventListener("click", () => {
        state.selectedGraphPaper = g.dataset.pid;
        renderGraph();
      });
    });

    const p = papers.find((x) => x.id === sel);
    if (!p) return;
    const upEdges = dependencies.filter((e) => e.from === sel);
    const downEdges = dependencies.filter((e) => e.to === sel);
    const upClose = bfsClosure(sel, upAdj);
    const downClose = bfsClosure(sel, downAdj);
    const pTitle = (id) => papers.find((x) => x.id === id)?.short_title || id;

    $("graph-sidebar").innerHTML = `
      <div class="card-kicker">${p.year} · ${esc(p.release)}</div>
      <h3 style="font-family:var(--font-serif);font-weight:600;font-size:1.2rem;margin:0 0 0.35rem;line-height:1.25">${esc(p.title)}</h3>
      <p style="font-size:0.81rem;color:var(--ink-muted);margin:0 0 1rem">${esc(p.citation)}<br/><code>${esc(p.namespace)}</code> · ${p.loc.toLocaleString()} LOC</p>
      <div style="display:flex;gap:0.45rem;flex-wrap:wrap;margin-bottom:1.15rem;padding-bottom:1rem;border-bottom:1px solid var(--border)">
        <button class="pill-btn primary" id="gs-open-stmts">${p.statement_count} statements →</button>
        ${p.errata_count + p.deviation_count > 0 ? `<button class="pill-btn" id="gs-open-err">${p.errata_count + p.deviation_count} findings</button>` : ""}
      </div>
      <div class="card-kicker">IMPORTS FROM (${upEdges.length} direct · ${upClose.direct.size + upClose.trans.size} transitive)</div>
      ${
        upEdges.length
          ? `<ul class="clean-list">${upEdges.map((e) => `<li><strong>${esc(pTitle(e.to))}</strong> <span style="color:var(--ink-muted)">(${e.weight} mod${e.weight > 1 ? "s" : ""})</span></li>`).join("")}</ul>`
          : `<p style="font-size:0.82rem;color:var(--ink-muted);margin:0.35rem 0 1rem">Self-contained (Mathlib only).</p>`
      }
      <div class="card-kicker" style="margin-top:0.9rem">IMPORTED BY (${downEdges.length} direct · ${downClose.direct.size + downClose.trans.size} transitive)</div>
      ${
        downEdges.length
          ? `<ul class="clean-list">${downEdges.map((e) => `<li><strong>${esc(pTitle(e.from))}</strong> <span style="color:var(--ink-muted)">(${e.weight} mod${e.weight > 1 ? "s" : ""})</span></li>`).join("")}</ul>`
          : `<p style="font-size:0.82rem;color:var(--ink-muted);margin:0.35rem 0 0">Leaf paper (not imported by other papers).</p>`
      }
    `;
    $("gs-open-stmts")?.addEventListener("click", () => openPaperStatements(p.id));
    $("gs-open-err")?.addEventListener("click", () => openPaperErrata(p.id));
  }

  function renderAuditLeaderboard() {
    const host = $("bench-leaderboard-body");
    const bench = state.data?.benchmark;
    if (!host || !bench) return;
    const base = bench.baselines || {};
    const llm = bench.llm_eval || {};
    const pct = (x) => `${(Math.round((Number(x || 0) + 1e-12) * 1000) / 10).toFixed(1)}%`;
    const f3 = (x) => Number(x || 0).toFixed(3);

    // Track 1 rows
    const t1Rows = [];
    const baseT1 = base.track1_proving?.baselines || {};
    Object.values(baseT1).forEach((b) => {
      t1Rows.push({
        name: b.name,
        kind: "Deterministic",
        solid: false,
        union: false,
        strategy: b.name === "tactic_direct" ? "Single-shot rfl/norm_num/ring/linarith/simp" : "Unfold target Prop + nlinarith/simp_all/aesop",
        passed: b.passed,
        total: b.evaluated,
        rate: b.pass_rate,
        by_bucket: b.by_bucket || {},
        avg_s: b.avg_elapsed_s,
        passed_ids: b.passed_ids || [],
      });
    });
    const t1Models = llm.track1_proving?.models || [];
    t1Models.forEach((m) => {
      const rds = m.repair_rounds ?? llm.track1_proving?.repair_rounds ?? 2;
      t1Rows.push({
        name: m.model,
        kind: "Frontier LLM",
        solid: true,
        union: false,
        strategy: `Isolated Lean 4 pass@1 + up to ${rds} compiler-repair rounds`,
        passed: m.passed_any,
        total: m.evaluated,
        rate: m.pass_at_1,
        by_bucket: m.by_bucket || {},
        avg_s: m.avg_elapsed_s,
        passed_ids: m.passed_ids || [],
      });
    });
    t1Rows.sort((a, b) => b.rate - a.rate || b.passed - a.passed);

    const unionInfo = llm.track1_proving?.head_to_head_union;
    if (unionInfo && t1Models.length >= 2) {
      const allUnionIds = [
        ...(unionInfo.shared_passed_ids || []),
        ...(unionInfo.flash_only_ids || []),
        ...(unionInfo.pro_only_ids || []),
      ];
      const uBuckets = { short: { total: 8, passed: 0 }, medium: { total: 8, passed: 0 }, long: { total: 8, passed: 0 }, very_long: { total: 8, passed: 0 } };
      if (unionInfo.by_bucket) {
        Object.assign(uBuckets, unionInfo.by_bucket);
      } else {
        ["short", "medium", "long", "very_long"].forEach((bk) => {
          const mx = Math.max(...t1Models.map((m) => (m.by_bucket?.[bk]?.passed || 0)));
          const tot = t1Models[0]?.by_bucket?.[bk]?.total || 8;
          uBuckets[bk] = { total: tot, passed: mx };
        });
      }
      t1Rows.unshift({
        name: "Head-to-Head Union (Flash ∪ Pro)",
        kind: "Complementary",
        solid: false,
        union: true,
        strategy: `${(unionInfo.shared_passed_ids || []).length} shared · ${(unionInfo.flash_only_ids || []).length} Flash-only · ${(unionInfo.pro_only_ids || []).length} Pro-only`,
        passed: unionInfo.union_passed,
        total: unionInfo.evaluated,
        rate: unionInfo.union_rate,
        by_bucket: uBuckets,
        avg_s: null,
        passed_ids: allUnionIds,
      });
    }

    const bucketOrder = [
      ["short", "S"],
      ["medium", "M"],
      ["long", "L"],
      ["very_long", "VL"],
    ];

    const t1Html = t1Rows
      .map((r) => {
        const bchips = bucketOrder
          .map(([k, lbl]) => {
            const c = r.by_bucket[k] || { passed: 0, total: 0 };
            return `<span class="lb-bchip ${c.passed > 0 ? "nonzero" : ""}" title="${k}: ${c.passed}/${c.total}">${lbl}:${c.passed}/${c.total}</span>`;
          })
          .join("");
        const barW = Math.min(100, Math.max(0, Math.round(r.rate * 100)));
        return `
          <tr class="${r.union ? "lb-row-union" : ""}">
            <td><strong>${r.union ? `<em>${esc(r.name)}</em>` : `<code>${esc(r.name)}</code>`}</strong></td>
            <td><span class="badge ${r.solid ? "badge-err" : "badge-neutral"}">${esc(r.kind)}</span></td>
            <td style="color:var(--ink-2)">${esc(r.strategy)}</td>
            <td class="num">
              <div class="lb-bar-wrap">
                <span><strong>${pct(r.rate)}</strong> <span style="color:var(--ink-muted)">(${r.passed}/${r.total})</span></span>
                <div class="lb-bar"><div class="lb-bar-fill ${r.solid || r.union ? "" : "muted"}" style="width:${barW}%"></div></div>
              </div>
            </td>
            <td class="num"><div class="lb-buckets">${bchips}</div></td>
            <td class="num" style="color:var(--ink-muted)">${r.avg_s != null ? `${Number(r.avg_s).toFixed(1)} s` : "—"}</td>
          </tr>`;
      })
      .join("");

    // Side-by-side Head-to-Head Pass Matrix (when >= 2 Track 1 LLM models exist)
    const stmtLookup = Object.fromEntries((state.data?.statements || []).map((s) => [s.id, s]));
    const bucketOf = (id) => {
      const s = stmtLookup[id];
      if (!s) return "—";
      const loc = s.amortized_proof_loc || s.proof_loc || 0;
      if (loc <= 40) return "short";
      if (loc <= 100) return "medium";
      if (loc <= 250) return "long";
      return "very_long";
    };
    const matrixHtml = (() => {
      if (t1Models.length < 2) return "";
      const unionIds = Array.from(new Set(t1Models.flatMap((m) => m.passed_ids || [])));
      if (!unionIds.length) return "";
      const modelSets = t1Models.map((m) => new Set(m.passed_ids || []));
      const orderRank = (id) => {
        const hits = modelSets.filter((s) => s.has(id)).length;
        return hits === modelSets.length ? 0 : (modelSets[0].has(id) ? 1 : 2);
      };
      unionIds.sort((a, b) => orderRank(a) - orderRank(b) || a.localeCompare(b));
      const headCols = t1Models.map((m) => `<th class="num"><code>${esc(m.model)}</code></th>`).join("");
      const bodyRows = unionIds
        .map((id) => {
          const shortName = id.split(".").slice(-1)[0];
          const bkt = bucketOf(id);
          const hits = modelSets.map((s) => s.has(id));
          const tag = hits.every(Boolean)
            ? "Shared"
            : hits[0] && !hits[1]
              ? "Flash-only"
              : !hits[0] && hits[1]
                ? "Pro-only"
                : "Unique";
          const cells = hits
            .map((ok) => `<td class="num"><span class="${ok ? "lb-cell-pass" : "lb-cell-miss"}">${ok ? "✓ PASS" : "—"}</span></td>`)
            .join("");
          return `
            <tr>
              <td><button class="pill-btn" data-lb-stmt="${esc(id)}">${esc(shortName)} →</button></td>
              <td><span class="lb-bchip ${bkt === "very_long" ? "nonzero" : ""}">${esc(bkt)}</span></td>
              <td><span class="badge ${tag === "Pro-only" ? "badge-err" : "badge-neutral"}">${esc(tag)}</span></td>
              ${cells}
            </tr>`;
        })
        .join("");
      return `
        <div class="lb-subhead">
          <h4>Head-to-Head Kernel-Verified Pass Matrix (Union = ${unionIds.length} / ${t1Models[0].evaluated})</h4>
          <span>Side-by-side comparison across identical 32 stratified targets</span>
        </div>
        <div class="table-wrap">
          <table class="lb-table">
            <thead>
              <tr>
                <th>Statement Target</th>
                <th>Bucket</th>
                <th>Outcome</th>
                ${headCols}
              </tr>
            </thead>
            <tbody>${bodyRows}</tbody>
          </table>
        </div>`;
    })();

    // Helper for rendering post-1927 showcase slices (v1.6.0, v1.7.0, v1.8.0)
    const renderShowcaseSlice = (sliceObj, title) => {
      const models = sliceObj?.models || [];
      if (!models.length) return "";
      const rows = models
        .map((m) => {
          const barW = Math.min(100, Math.round((m.pass_at_1 || 0) * 100));
          const btns = (m.passed_ids || []).length
            ? m.passed_ids.map((id) => `<button class="pill-btn" data-lb-stmt="${esc(id)}">${esc(id.split(".").slice(-1)[0])} →</button>`).join(" ")
            : `<span style="color:var(--ink-muted)">None</span>`;
          return `
            <tr>
              <td><strong><code>${esc(m.model)}</code></strong></td>
              <td><span class="badge badge-err">Frontier LLM</span></td>
              <td class="num">
                <div class="lb-bar-wrap">
                  <span><strong>${pct(m.pass_at_1)}</strong> <span style="color:var(--ink-muted)">(${m.passed_any}/${m.evaluated})</span></span>
                  <div class="lb-bar"><div class="lb-bar-fill" style="width:${barW}%"></div></div>
                </div>
              </td>
              <td class="num" style="color:var(--ink-muted)">${m.avg_elapsed_s != null ? `${Number(m.avg_elapsed_s).toFixed(1)} s` : "—"}</td>
              <td><div class="lb-passes-list">${btns}</div></td>
            </tr>`;
        })
        .join("");
      return `
        <div class="lb-subhead">
          <h4>${esc(title)}</h4>
          <span>${sliceObj.evaluated || 0} targets · isolated Lean 4 kernel · 0 API errors</span>
        </div>
        <div class="table-wrap">
          <table class="lb-table">
            <thead>
              <tr>
                <th>Model</th>
                <th>Type</th>
                <th class="num">pass@1</th>
                <th class="num">Avg Time</th>
                <th>Verified Passes</th>
              </tr>
            </thead>
            <tbody>${rows}</tbody>
          </table>
        </div>`;
    };

    const newSliceHtml =
      renderShowcaseSlice(llm.track1_v160_new, "Track 1 Showcase — v1.6.0 Targets (Kerr, Oppenheimer–Snyder, EPR–Bell)") +
      renderShowcaseSlice(llm.track1_v170_new, "Track 1 Showcase — v1.7.0 Post-1927 Targets (Penrose, Hawking, Kerr–Newman)") +
      renderShowcaseSlice(llm.track1_v180_new, "Track 1 Showcase — v1.8.0 Post-1927 Targets (FLRW, TOV–Buchdahl, Hawking 1975)");

    const fdiag = llm.failure_diagnostics;
    const failureDiagHtml = (() => {
      if (!fdiag || !(fdiag.categories || []).length) return "";
      const totAll = Math.max(1, Number(fdiag.total_runs || 46));
      const fRuns = Number(fdiag.flash_runs || 18);
      const pRuns = Number(fdiag.pro_runs || 28);
      const fRows = fdiag.categories
        .map((c) => {
          const share = c.total / totAll;
          const barW = Math.min(100, Math.round(share * 100));
          return `
            <tr>
              <td><strong>${esc(c.label)}</strong> <span style="color:var(--ink-muted);font-family:var(--font-mono);font-size:0.72rem"><code>${esc(c.key)}</code></span></td>
              <td class="num">${c.flash} / ${fRuns}</td>
              <td class="num">${c.pro} / ${pRuns}</td>
              <td class="num">
                <div class="lb-bar-wrap">
                  <span><strong>${c.total} / ${totAll}</strong> <span style="color:var(--ink-muted)">(${pct(share)})</span></span>
                  <div class="lb-bar"><div class="lb-bar-fill" style="width:${barW}%"></div></div>
                </div>
              </td>
            </tr>`;
        })
        .join("");
      return `
        <div class="lb-subhead">
          <h4>Lean 4 Compiler Failure-Mode Diagnostics (${totAll} Post-1927 Showcase Runs)</h4>
          <span>${fRuns} Flash · ${pRuns} Pro · classified by scripts/eval_llm.py</span>
        </div>
        <div class="table-wrap">
          <table class="lb-table">
            <thead>
              <tr>
                <th>Compiler Failure Category</th>
                <th class="num"><code>gemini-3.8-flash</code></th>
                <th class="num"><code>gemini-3.1-pro-preview</code></th>
                <th class="num">Total Share</th>
              </tr>
            </thead>
            <tbody>${fRows}</tbody>
          </table>
        </div>
        <p class="lb-note">${esc(fdiag.sample_note || "")}</p>`;
    })();

    // Verified LLM pass links (fallback if < 2 models)
    const llmPassRows = t1Models.length < 2 ? t1Models.filter((m) => (m.passed_ids || []).length > 0) : [];
    const passesHtml = llmPassRows
      .map((m) => {
        const btns = m.passed_ids
          .map((id) => `<button class="pill-btn" data-lb-stmt="${esc(id)}">${esc(id.split(".").slice(-1)[0])} →</button>`)
          .join("");
        return `
          <div class="lb-passes">
            <div class="lb-passes-title">Kernel-Verified Lean 4 Passes · ${esc(m.model)} (${m.passed_ids.length} / ${m.evaluated})</div>
            <div class="lb-passes-list">${btns}</div>
          </div>`;
      })
      .join("");

    // Track 2 rows
    const t2Rows = [];
    const baseT2 = base.track2_referee?.baselines || {};
    Object.entries(baseT2).forEach(([name, b]) => {
      t2Rows.push({
        name,
        kind: "Deterministic",
        solid: false,
        verdict_acc: b.verdict_accuracy,
        macro_f1: b.macro_f1,
        cat_acc: b.category_accuracy,
        exact_both: b.exact_both_accuracy,
        pv: b.per_verdict || {},
        avg_s: null,
      });
    });
    (llm.track2_referee?.models || []).forEach((m) => {
      t2Rows.push({
        name: m.model,
        kind: "Frontier LLM",
        solid: true,
        verdict_acc: m.verdict_accuracy,
        macro_f1: m.macro_f1,
        cat_acc: m.category_accuracy,
        exact_both: m.exact_both_accuracy,
        pv: m.per_verdict || {},
        avg_s: m.avg_latency_s,
      });
    });
    t2Rows.sort((a, b) => b.verdict_acc - a.verdict_acc || b.macro_f1 - a.macro_f1);

    const t2Html = t2Rows
      .map((r) => {
        const barW = Math.min(100, Math.max(0, Math.round(r.verdict_acc * 100)));
        return `
          <tr>
            <td><strong><code>${esc(r.name)}</code></strong></td>
            <td><span class="badge ${r.solid ? "badge-err" : "badge-neutral"}">${esc(r.kind)}</span></td>
            <td class="num">
              <div class="lb-bar-wrap">
                <span><strong>${pct(r.verdict_acc)}</strong></span>
                <div class="lb-bar"><div class="lb-bar-fill ${r.solid ? "" : "muted"}" style="width:${barW}%"></div></div>
              </div>
            </td>
            <td class="num"><strong>${f3(r.macro_f1)}</strong></td>
            <td class="num">${pct(r.cat_acc)}</td>
            <td class="num">${pct(r.exact_both)}</td>
            <td class="num" style="color:var(--ink-muted)">${f3(r.pv.false_as_printed?.f1)}</td>
            <td class="num" style="color:var(--ink-muted)">${f3(r.pv.ill_formed?.f1)}</td>
            <td class="num" style="color:var(--ink-muted)">${f3(r.pv.needs_premise_or_convention?.f1)}</td>
            <td class="num" style="color:var(--ink-muted)">${f3(r.pv.notation_or_wording?.f1)}</td>
          </tr>`;
      })
      .join("");

    // Track 3 Blind Referee rows
    const t3Rows = [];
    const baseT3 = base.track3_blind_referee?.baselines || {};
    Object.entries(baseT3).forEach(([name, b]) => {
      const hasCtrls = Number(b.controls || 0) > 0 && b.controls_flagged != null;
      const exactFpr = hasCtrls ? Number(b.controls_flagged) / Number(b.controls) : b.control_fpr;
      const exactSpec = hasCtrls ? 1 - Number(b.controls_flagged) / Number(b.controls) : b.control_specificity;
      t3Rows.push({
        name,
        kind: "Deterministic",
        solid: false,
        verdict_acc: b.verdict_accuracy,
        macro_f1: b.macro_f1,
        defect_f1: b.defect_f1,
        control_fpr: exactFpr,
        control_spec: exactSpec,
      });
    });
    t3Rows.sort((a, b) => b.verdict_acc - a.verdict_acc || b.macro_f1 - a.macro_f1);

    const t3Html = t3Rows
      .map((r) => {
        const barW = Math.min(100, Math.max(0, Math.round(r.verdict_acc * 100)));
        return `
          <tr>
            <td><strong><code>${esc(r.name)}</code></strong></td>
            <td><span class="badge badge-neutral">${esc(r.kind)}</span></td>
            <td class="num">
              <div class="lb-bar-wrap">
                <span><strong>${pct(r.verdict_acc)}</strong></span>
                <div class="lb-bar"><div class="lb-bar-fill muted" style="width:${barW}%"></div></div>
              </div>
            </td>
            <td class="num"><strong>${f3(r.macro_f1)}</strong></td>
            <td class="num">${f3(r.defect_f1)}</td>
            <td class="num">${pct(r.control_fpr)}</td>
            <td class="num" style="color:var(--ink-muted)">${pct(r.control_spec)}</td>
          </tr>`;
      })
      .join("");

    const t3SectionHtml = t3Rows.length
      ? `
      <div class="lb-subhead">
        <h4>Track 3 — Blind Referee (88 Passages · 44 Controls / 44 Defects across 13 Works)</h4>
        <span>English paraphrases of 1905–1922 passages, written for the benchmark · opaque hash IDs</span>
      </div>
      <div class="table-wrap">
        <table class="lb-table">
          <thead>
            <tr>
              <th>System / Baseline</th>
              <th>Type</th>
              <th class="num">5-Class Acc.</th>
              <th class="num">Macro-F₁</th>
              <th class="num">Defect F₁</th>
              <th class="num">Control FPR</th>
              <th class="num">Control Spec.</th>
            </tr>
          </thead>
          <tbody>${t3Html}</tbody>
        </table>
      </div>`
      : "";

    host.innerHTML = `
      <div class="lb-subhead">
        <h4>Track 1 — Physics Theorem Proving (Stratified Slice)</h4>
        <span>Isolated Lean 4 kernel + Lean.collectAxioms · zero Proofs* imports</span>
      </div>
      <div class="table-wrap">
        <table class="lb-table">
          <thead>
            <tr>
              <th>System / Model</th>
              <th>Type</th>
              <th>Strategy</th>
              <th class="num">Pass Rate</th>
              <th class="num">Buckets (S / M / L / VL)</th>
              <th class="num">Avg Time</th>
            </tr>
          </thead>
          <tbody>${t1Html}</tbody>
        </table>
      </div>
      ${matrixHtml}
      ${passesHtml}
      ${newSliceHtml}
      ${failureDiagHtml}
      <div class="lb-subhead">
        <h4>Track 2 — Formal Referee (All 147 Historical Findings)</h4>
        <span>Input-only (location + finding text) · 0 API errors · T = 0</span>
      </div>
      <div class="table-wrap">
        <table class="lb-table">
          <thead>
            <tr>
              <th>System / Model</th>
              <th>Type</th>
              <th class="num">4-Class Acc.</th>
              <th class="num">Macro-F₁</th>
              <th class="num">Cat. Acc.</th>
              <th class="num">Exact Both</th>
              <th class="num" title="false_as_printed F1">False F₁</th>
              <th class="num" title="ill_formed F1">Ill-F F₁</th>
              <th class="num" title="needs_premise_or_convention F1">Prem. F₁</th>
              <th class="num" title="notation_or_wording F1">Notat. F₁</th>
            </tr>
          </thead>
          <tbody>${t2Html}</tbody>
        </table>
      </div>
      ${t3SectionHtml}
      <p class="lb-note">
        ${esc(llm.provider_notes || "Deterministic baselines evaluated via scripts/run_baselines.py; live models via scripts/eval_llm.py.")}
        Click any verified pass badge above to inspect its Lean 4 specification and proof provenance.
      </p>
    `;

    host.querySelectorAll("[data-lb-stmt]").forEach((btn) => {
      btn.addEventListener("click", () => openStatement(btn.dataset.lbStmt));
    });
  }

  function applyHashRoute() {
    const hash = decodeURIComponent(location.hash || "");
    if (hash.startsWith("#statement/")) {
      openStatement(hash.slice("#statement/".length));
    } else if (hash.startsWith("#erratum/")) {
      openFinding(hash.slice("#erratum/".length));
    } else if (hash.startsWith("#paper/")) {
      openPaperStatements(hash.slice("#paper/".length));
    } else if (["#overview", "#statements", "#errata", "#core", "#graph", "#audit"].includes(hash)) {
      setTab(hash.slice(1), false);
    }
  }

  function wireEvents() {
    document.querySelectorAll(".nav-tab").forEach((btn) => {
      btn.addEventListener("click", () => setTab(btn.dataset.tab));
    });
    $("brand-home").addEventListener("click", () => setTab("overview"));

    $("theme-toggle").addEventListener("click", () => {
      const next = document.documentElement.dataset.theme === "dark" ? "light" : "dark";
      document.documentElement.dataset.theme = next;
      localStorage.setItem("ae-theme", next);
      if (state.activeTab === "graph") renderGraph();
    });
    const saved = localStorage.getItem("ae-theme");
    if (saved) document.documentElement.dataset.theme = saved;

    // Keyboard shortcuts: / focuses search, 1-6 switch tabs
    window.addEventListener("keydown", (e) => {
      const tag = document.activeElement?.tagName;
      if (tag === "INPUT" || tag === "SELECT" || tag === "TEXTAREA") return;
      if (e.key === "/") {
        e.preventDefault();
        if (state.activeTab === "errata") $("err-search").focus();
        else if (state.activeTab === "core") $("core-search").focus();
        else { setTab("statements"); $("stmt-search").focus(); }
      } else if (["1", "2", "3", "4", "5", "6"].includes(e.key)) {
        const tabs = ["overview", "statements", "errata", "core", "graph", "audit"];
        setTab(tabs[Number(e.key) - 1]);
      }
    });

    $("core-search")?.addEventListener("input", (e) => { state.coreFilters.q = e.target.value; renderCore(); });
    $("core-kind-filter")?.addEventListener("change", (e) => { state.coreFilters.kind = e.target.value; renderCore(); });

    $("stmt-search").addEventListener("input", (e) => { state.stmtFilters.q = e.target.value; renderStatements(); });
    $("stmt-paper-filter").addEventListener("change", (e) => { state.stmtFilters.paper = e.target.value; renderStatements(); });
    $("stmt-flag-filter").addEventListener("change", (e) => { state.stmtFilters.flag = e.target.value; renderStatements(); });
    $("stmt-sort").addEventListener("change", (e) => { state.stmtFilters.sort = e.target.value; renderStatements(); });
    $("stmt-reset").addEventListener("click", () => {
      state.stmtFilters = { q: "", paper: "", flag: "", sort: "order" };
      $("stmt-search").value = "";
      $("stmt-paper-filter").value = "";
      $("stmt-flag-filter").value = "";
      $("stmt-sort").value = "order";
      renderStatements();
    });

    $("err-search").addEventListener("input", (e) => { state.errFilters.q = e.target.value; renderErrata(); });
    $("err-paper-filter").addEventListener("change", (e) => { state.errFilters.paper = e.target.value; renderErrata(); });
    $("err-cat-filter").addEventListener("change", (e) => { state.errFilters.cat = e.target.value; renderErrata(); });
    $("err-kind-filter").addEventListener("change", (e) => { state.errFilters.kind = e.target.value; renderErrata(); });
    $("err-witness-only").addEventListener("change", (e) => { state.errFilters.witnessOnly = e.target.checked; renderErrata(); });
    $("err-reset").addEventListener("click", () => {
      state.errFilters = { q: "", paper: "", cat: "", kind: "", witnessOnly: false };
      $("err-search").value = "";
      $("err-paper-filter").value = "";
      $("err-cat-filter").value = "";
      $("err-kind-filter").value = "";
      $("err-witness-only").checked = false;
      renderErrata();
    });

    document.querySelectorAll("[data-scope-stmt]").forEach((btn) => {
      btn.addEventListener("click", () => openStatement(btn.dataset.scopeStmt));
    });
    window.addEventListener("hashchange", applyHashRoute);
  }

  async function init() {
    wireEvents();
    const resp = await fetch("data.json");
    state.data = await resp.json();
    $("repo-link").href = state.data.repo_url;
    populateSelects();
    renderOverview();
    renderStatements();
    renderErrata();
    renderCore();
    renderAuditLeaderboard();
    applyHashRoute();
    // Re-render KaTeX once deferred CDN script loads (harmless no-op if offline)
    window.addEventListener("load", () => {
      renderMathIn($("highlights-grid"));
      renderMathIn($("stmt-detail"));
      renderMathIn($("core-decl-list"));
    });
  }

  init().catch((err) => {
    console.error(err);
    document.querySelector(".container").innerHTML =
      `<div class="card"><h3>Failed to load corpus data</h3><p>${esc(err.message)}. Serve <code>_site/</code> over HTTP (e.g. <code>python3 -m http.server --directory _site 8000</code>).</p></div>`;
  });
})();
"""


def _semver_tuple(p: Path) -> tuple:
    m = re.search(r"v(\d+)\.(\d+)\.(\d+)", p.name)
    return tuple(int(g) for g in m.groups()) if m else (0, 0, 0)


def _load_benchmark_results(root: str) -> dict:
    bench_dir = Path(root) / "benchmark"
    out: dict = {}
    base_files = sorted(bench_dir.glob("baselines_v*.json"), key=_semver_tuple)
    if base_files:
        out["baselines"] = json.loads(base_files[-1].read_text(encoding="utf-8"))
    llm_files = sorted(bench_dir.glob("llm_eval_v*.json"), key=_semver_tuple)
    if llm_files:
        out["llm_eval"] = json.loads(llm_files[-1].read_text(encoding="utf-8"))
    return out


def build_site(out_dir: str, verify: bool = False) -> dict:
    corpus = load_corpus(ROOT)
    corpus["highlights"] = FLAGSHIP_HIGHLIGHTS
    corpus["benchmark"] = _load_benchmark_results(ROOT)

    if verify:
        s = corpus["summary"]
        assert s["papers"] == 33, f"Expected 33 papers, got {s['papers']}"
        assert s["prop_statements"] == 774, f"Expected 774 Prop statements, got {s['prop_statements']}"
        assert s["indexed_theorems"] == 9, f"Expected 9 Traegheit theorems, got {s['indexed_theorems']}"
        assert s["errata"] == 102, f"Expected 102 errata, got {s['errata']}"
        assert s["deviations"] == 45, f"Expected 45 deviations, got {s['deviations']}"
        assert s["lean_files"] == 424, f"Expected 424 Lean files, got {s['lean_files']}"
        assert s["subdir_lean_files"] == 423, f"Expected 423 subdir Lean files, got {s['subdir_lean_files']}"
        assert s["core_files"] == 5, f"Expected 5 Core files, got {s['core_files']}"
        assert s["core_declarations"] == 165, f"Expected 165 Core decls, got {s['core_declarations']}"
        assert s["total_loc"] == 126534, f"Expected total LOC 126534, got {s['total_loc']}"
        assert f"{s['total_loc']:,} LOC" in INDEX_HTML, "INDEX_HTML hardcoded total_loc is out of sync"
        assert sum(p["loc"] for p in corpus["papers"]) == 117623, "Expected paper LOC sum 117623"
        stmt_ids = {x["id"] for x in corpus["statements"]}
        find_ids = {x["id"] for x in corpus["findings"]}
        paper_ids = {x["id"] for x in corpus["papers"]}
        paper_rels = {p["id"]: p["release"] for p in corpus["papers"]}
        for h in FLAGSHIP_HIGHLIGHTS:
            assert h["paper_id"] in paper_ids, f"Highlight paper missing: {h['paper_id']}"
            assert h["statement_id"] in stmt_ids, f"Highlight statement missing: {h['statement_id']}"
            if h["finding_id"]:
                assert h["finding_id"] in find_ids, f"Highlight finding missing: {h['finding_id']}"
        scope_btns = re.findall(r'data-scope-stmt="([^"]+)"', INDEX_HTML)
        assert len(scope_btns) == 8, f"Expected 8 scope buttons across 7 areas, got {len(scope_btns)}"
        for scope_sid in scope_btns:
            assert scope_sid in stmt_ids, f"Scope statement missing: {scope_sid}"
        rel_counts = {
            "v1.1": sum(
                1 for x in corpus["statements"]
                if paper_rels[x["paper_id"]] == "v1.1"
                or (x["paper_id"] == "energiesatz-1918" and not x["statement_file"].endswith("Statements53c.lean"))
                or (x["paper_id"] == "hamilton-1916" and not x["statement_file"].endswith(("Statements51c.lean", "Statements51d.lean", "Statements51e.lean", "Statements51f.lean", "Statements51g.lean", "Statements51h.lean")))
            ),
            "v1.2": sum(1 for x in corpus["statements"] if re.search(r"Statements59b?\.lean$", x["statement_file"])),
            "v1.3": sum(1 for x in corpus["statements"] if re.search(r"Statements(20b|29b|38b|59c|60)\.lean$", x["statement_file"])),
            "v1.4": sum(1 for x in corpus["statements"] if re.search(r"Statements(28b|51c|59d|61|62|63|64|65)\.lean$", x["statement_file"])),
            "v1.5": sum(1 for x in corpus["statements"] if re.search(r"Statements(61b|66)\.lean$", x["statement_file"])),
            "v1.6": sum(1 for x in corpus["statements"] if re.search(r"Statements(67|68|69)\.lean$", x["statement_file"])),
            "v1.7": sum(1 for x in corpus["statements"] if re.search(r"Statements(70|71|72)\.lean$", x["statement_file"])),
            "v1.8": sum(1 for x in corpus["statements"] if re.search(r"Statements(73|74|75)\.lean$", x["statement_file"])),
            "v1.9": sum(1 for x in corpus["statements"] if re.search(r"Statements(76|77|78)\.lean$", x["statement_file"])),
            "v2.0": sum(1 for x in corpus["statements"] if re.search(r"Statements(59e|61c|69b|74b|75b|76b)\.lean$", x["statement_file"])),
            "v2.1": sum(1 for x in corpus["statements"] if re.search(r"Statements(69c|71b)\.lean$", x["statement_file"])),
            "v2.3": sum(1 for x in corpus["statements"] if re.search(r"Statements(78b|80|80b|80c)\.lean$", x["statement_file"])),
            "v2.4": sum(1 for x in corpus["statements"] if re.search(r"Statements(28c|30b|53c|81)\.lean$", x["statement_file"])),
            "v2.6": sum(1 for x in corpus["statements"] if re.search(r"Statements59f\.lean$", x["statement_file"])),
            "v2.7": sum(1 for x in corpus["statements"] if re.search(r"Statements(51d|80d|80e)\.lean$", x["statement_file"])),
            "v2.8": sum(1 for x in corpus["statements"] if re.search(r"Statements51e\.lean$", x["statement_file"])),
            "v2.9": sum(1 for x in corpus["statements"] if re.search(r"Statements51f\.lean$", x["statement_file"])),
            "v2.10": sum(1 for x in corpus["statements"] if re.search(r"Statements80f\.lean$", x["statement_file"])),
            "v2.12": sum(1 for x in corpus["statements"] if re.search(r"Statements(13b|51g|64b|65b)\.lean$", x["statement_file"])),
            "v2.11": sum(1 for x in corpus["statements"] if re.search(r"Statements80g\.lean$", x["statement_file"])),
            "v2.13": sum(1 for x in corpus["statements"] if re.search(r"Statements(64c|65c|80h)\.lean$", x["statement_file"])),
            "v2.14": sum(1 for x in corpus["statements"] if re.search(r"Statements(51h|65d)\.lean$", x["statement_file"])),
            "v2.15": sum(1 for x in corpus["statements"] if re.search(r"Statements65e\.lean$", x["statement_file"])),
            "v2.16": sum(1 for x in corpus["statements"] if re.search(r"Statements65[fg]\.lean$", x["statement_file"])),
            "v2.17": sum(1 for x in corpus["statements"] if re.search(r"Statements(69d|76[cd])\.lean$", x["statement_file"])),
            "v2.18": sum(1 for x in corpus["statements"] if re.search(r"Statements76e\.lean$", x["statement_file"])),
            "v2.19": sum(1 for x in corpus["statements"] if re.search(r"Statements80[ij]\.lean$", x["statement_file"])),
        }
        expected_rel = {
            "v1.1": 74, "v1.2": 2, "v1.3": 18, "v1.4": 25, "v1.5": 6,
            "v1.6": 10, "v1.7": 9, "v1.8": 9, "v1.9": 9, "v2.0": 8, "v2.1": 4, "v2.3": 15, "v2.4": 5, "v2.6": 1, "v2.7": 7, "v2.8": 2, "v2.9": 1, "v2.10": 1, "v2.11": 1, "v2.12": 5, "v2.13": 5, "v2.14": 4, "v2.15": 4, "v2.16": 5, "v2.17": 9, "v2.18": 1, "v2.19": 8,
        }
        assert rel_counts == expected_rel, f"Release filter counts mismatch: {rel_counts} != {expected_rel}"
        assert len(corpus["benchmark"].get("baselines", {}).get("track3_blind_referee", {}).get("baselines", {})) >= 4, "Missing Track 3 baselines"
        missing_thms = [x["id"] for x in corpus["statements"] if not x["theorem"]]
        assert not missing_thms, f"Statements missing theorem pairing: {missing_thms[:5]}"

    out = Path(out_dir)
    out.mkdir(parents=True, exist_ok=True)
    (out / "index.html").write_text(INDEX_HTML, encoding="utf-8")
    (out / "style.css").write_text(STYLE_CSS, encoding="utf-8")
    (out / "app.js").write_text(APP_JS, encoding="utf-8")
    (out / "data.json").write_text(
        json.dumps(corpus, ensure_ascii=False, separators=(",", ":")),
        encoding="utf-8",
    )
    (out / ".nojekyll").write_text("", encoding="utf-8")
    return corpus


def main() -> None:
    ap = argparse.ArgumentParser(description="Build the Annotated Einstein static web explorer.")
    ap.add_argument("--out", default=os.path.join(ROOT, "_site"), help="Output directory (default: _site)")
    ap.add_argument("--verify", action="store_true", help="Assert exact corpus counts and highlight integrity")
    args = ap.parse_args()

    corpus = build_site(args.out, verify=args.verify)
    s = corpus["summary"]
    size_kb = os.path.getsize(os.path.join(args.out, "data.json")) / 1024
    print(
        f"Built Annotated Einstein site in {args.out}: "
        f"{s['papers']} papers, {s['total_targets']} statements, {s['total_findings']} errata/deviations, "
        f"data.json={size_kb:.1f} KB"
    )


if __name__ == "__main__":
    main()
