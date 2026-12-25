import EinsteinFormal.Hamilton1916.Defs51b

/-!
# Statements: *Hamiltonsches Prinzip und allgemeine Relativitätstheorie* (1916), leg 51 (field level)

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1916, 1111–1116, §§ 2–3, as printed:
footnote 2 of p. 1113 (`EqFn1113`), (16) (`Eq16`), (17) (`Eq17`), (18) with (19) and (20) (`Eq18`), (21) (`Eq21`), the
display before (22) (`Eq1116`), (22) (`Eq22`, false as printed); and the 1918 *Energiesatz*'s use of (19), (20)
(`Eq1918`).

𝔊* is `GsG κ lam` for every ϰ ≠ 0 and λ (the paper's: ϰ = 1, λ = 0). (7) is taken on an open set U with ∂𝔐/∂g^{μν}
given by its values m along the solution (Defs51b's header); nothing is assumed of the matter equations (8), as the
paper stresses: "daß die (allgemein kovarianten) Erhaltungssätze (21) und (22) aus den Feldgleichungen (7) der
Gravitation in Verbindung mit dem Postulat der allgemeinen Kovarianz (Relativität) allein gefolgert sind, ohne Benutzung
der Feldgleichungen (8) für die materiellen Vorgänge" (p. 1116).

Not formalized: Δ(F) = 0, "Δ{∫𝔊 dτ} = Δ{∫𝔊* dτ}" and "Die linke Seite der Gleichung muß aber verschwinden, da sowohl
𝔊/√−g wie √−g dτ Invarianten sind" (the route to (16) through the invariance of ∫𝔊 dτ under transformations equal to
the identity near the boundary; (16) is stated directly); "(allgemein kovarianten)" for (21), whose 𝔱^ν_σ is no tensor
(the statements hold in every chart, which is what they say); "Wir nennen 𝔗^ν_σ die Komponenten der Energie der
Materie, 𝔱^ν_σ die Komponenten der Energie des Gravitationsfeldes" (names); the matter equations (8), which are in `Statements51d`, and § 2's
"können die Energiekomponenten nicht in zwei Teile gespalten werden" (a judgement).

Slips of the print in these pages (each one among the CPAE translation's notes {1}–{8}): "(4), (4a)" for (4) and (5) (p.
1113; note {3}); "nach den q^{μν}" for g (p. 1113; note {4}); "mit Rücksicht auf (14), (15) und (16)" for (13), (14),
(15) (p. 1115; note {6}); and the minus sign of (22) (`Eq22`; note {8}). The 1918 paper prints the equation with + (its
unnumbered display of p. 449), as does the *Grundlage*'s (57) (p. 809). Not settled: "Aus den beiden Identitäten (16)
und (17)" (p. 1115), which note {7} changes to (15) and (17), the identities the sequel uses; (16) is itself an identity
that follows "aus der Invarianz von 𝔊/√−g", so the page does not decide it.
-/

namespace Einstein1916.Hamilton

open Matrix Finset MeasureTheory
open Einstein1915.Nov4 (Pt pd pd2)
open Einstein1916.Grundlage (gup sqrtg)
open Einstein1918.Energiesatz (GsG gupd Pbr S23 t19 Ucx)

/-- Footnote 2 of p. 1113, to "Damit ist auch 𝔊* und damit die linke Seite der Feldgleichung (7) vollkommen
festgelegt": "Man erhält durch Ausführung der partiellen Integration 𝔊* = √−g g^{μν}[{μα, β}{νβ, α} − {μν, α}{αβ, β}]".
For every C² field, at every point of U: √−g G (G = g^{μν}B_μν, B_μν of the *Grundlage*'s (44)) is −𝔊* (with 𝔊* of the
footnote, √−g times leg 52's bracket `Pbr`) plus the divergence of V^α = √−g (g^{αμ}{μβ, β} − g^{μν}{μν, α}): 𝔊 = √−g G
and 𝔊* differ, up to the constant factor −1 that the paper leaves free, by a divergence. -/
def EqFn1113 : Prop :=
  ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt), Fld 2 g U → y ∈ U →
    sqrtg g y * Gsc g y = -(sqrtg g y * Pbr g y) + ∑ α, pd (Vfn g α) α y

/-- (16), p. 1115, "∫ ∂𝔊*/∂g^{μσ}_α g^{μν} ∂²Δx_σ/∂x_ν∂x_α dτ = 0", for "die Δx_ν so, daß sie nur im Innern eines
betrachteten Gebietes von null verschieden sind, in infinitesimaler Nähe der Begrenzung aber verschwinden" (pp.
1114–1115): for every C³ field on U and every C² field Δx of compact support inside U, the integrand is integrable over
the whole space and its integral is 0 (summed over σ, ν, α and μ). -/
def Eq16 : Prop :=
  ∀ (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (ξ : Fin 4 → Pt → ℝ), κ ≠ 0 → Fld 3 g U →
    (∀ s, ContDiff ℝ 2 (ξ s)) → (∀ s, HasCompactSupport (ξ s)) → (∀ s, tsupport (ξ s) ⊆ U) →
    Integrable (fun x => ∑ σ, ∑ ν, ∑ α, Bfd κ lam g α ν σ x * pd2 (ξ σ) ν α x) ∧
    ∫ x, ∑ σ, ∑ ν, ∑ α, Bfd κ lam g α ν σ x * pd2 (ξ σ) ν α x = 0

/-- (17), p. 1115, "∂²/∂x_ν∂x_α (∂𝔊*/∂g^{μσ}_α g^{μν}) ≡ 0": for every C³ field, at every point of U, for every σ
(summed over ν, α and μ). -/
def Eq17 : Prop :=
  ∀ (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt), κ ≠ 0 → Fld 3 g U → y ∈ U →
    ∀ σ, ∑ ν, ∑ α, pd2 (Bfd κ lam g α ν σ) α ν y = 0

/-- (18) with (19) and (20), p. 1115: "Die Feldgleichungen (7) der Gravitation formen wir zunächst durch gemischte
Multiplikation mit g^{μσ} um. Man erhält dann (unter Vertauschung der Indizes σ und ν) die den Feldgleichungen (7)
äquivalenten Gleichungen ∂/∂x_α (∂𝔊*/∂g^{μσ}_α g^{μν}) = −(𝔗^ν_σ + 𝔱^ν_σ), (18) wobei gesetzt ist" (19), (20), "Der
letzte Ausdruck für 𝔱^ν_σ rechtfertigt sich aus (14) und (15)." For every C² field and every m (∂𝔐/∂g^{μν}), at every
point y of U: (7) at y for all μ, ν ⟺ (18) at y for all ν, σ, with 𝔱 the first expression of (20); and the two
expressions of (20) agree. -/
def Eq18 : Prop :=
  ∀ (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (m : Fin 4 → Fin 4 → Pt → ℝ) (y : Pt),
    κ ≠ 0 → Fld 2 g U → y ∈ U →
    ((∀ μ ν, E7 κ lam g μ ν y = m μ ν y) ↔
      ∀ ν σ, ∑ α, pd (Bfd κ lam g α ν σ) α y = -(T19 g m ν σ y + t20a κ lam g ν σ y)) ∧
    ∀ ν σ, t20a κ lam g ν σ y = t20b κ lam g ν σ y

/-- (21), p. 1115, "Durch Differenzieren von (18) nach x_ν und Summation über ν folgt mit Rücksicht auf (17)
∂/∂x_ν (𝔗^ν_σ + 𝔱^ν_σ) = 0" (21): for every C³ field with (7) on U, at every point of U, the 𝔗^ν_σ + 𝔱^ν_σ are
differentiable and their divergence is 0. -/
def Eq21 : Prop :=
  ∀ (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (m : Fin 4 → Fin 4 → Pt → ℝ), κ ≠ 0 → Fld 3 g U →
    (∀ z ∈ U, ∀ μ ν, E7 κ lam g μ ν z = m μ ν z) → ∀ y ∈ U, ∀ σ,
      (∀ ν, DifferentiableAt ℝ (fun z => T19 g m ν σ z + t20a κ lam g ν σ z) y) ∧
      ∑ ν, pd (fun z => T19 g m ν σ z + t20a κ lam g ν σ z) ν y = 0

/-- The display before (22), p. 1116: "Aus den Feldgleichungen (7) der Gravitation folgt durch Multiplizieren mit
g^{μν}_σ und Summieren über μ und ν mit Rücksicht auf (20) ∂𝔱^ν_σ/∂x_ν + ½ g^{μν}_σ ∂𝔐/∂g^{μν} = 0": for every C²
field with (7) on U, at every point of U, the 𝔱^ν_σ are differentiable and the display holds. -/
def Eq1116 : Prop :=
  ∀ (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (m : Fin 4 → Fin 4 → Pt → ℝ), κ ≠ 0 → Fld 2 g U →
    (∀ z ∈ U, ∀ μ ν, E7 κ lam g μ ν z = m μ ν z) → ∀ y ∈ U, ∀ σ,
      (∀ ν, DifferentiableAt ℝ (t20a κ lam g ν σ) y) ∧
      ∑ ν, pd (t20a κ lam g ν σ) ν y + 1 / 2 * ∑ μ, ∑ ν, gupd g y σ μ ν * m μ ν y = 0

/-- (22), p. 1116, "oder mit Rücksicht auf (19) und (21) ∂𝔗^ν_σ/∂x_ν − ½ g^{μν}_σ 𝔗_μν = 0, (22) wobei 𝔗_μν die Größen
g_νσ 𝔗^σ_μ bedeuten. Es sind dies 4 Gleichungen, welchen die Energie-Komponenten der Materie zu genügen haben", false as
printed. For every C³ field with (7) on U, at every point of U: the 𝔗^ν_σ are differentiable, the equation holds with
+ in place of the printed − (the *Grundlage*'s (57)), and the printed equation holds at y iff g^{μν}_σ 𝔗_μν = 0 there.
And there are a C³ field, a point and a σ where (7) holds (ϰ = 1, λ = 0, with ∂𝔐/∂g^{μν} the field's own left side of
(7): 𝔐 = g^{μν} q_μν with q_μν matter functions equal to it) and the printed equation fails. -/
def Eq22 : Prop :=
  (∀ (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (m : Fin 4 → Fin 4 → Pt → ℝ), κ ≠ 0 → Fld 3 g U →
    (∀ z ∈ U, ∀ μ ν, E7 κ lam g μ ν z = m μ ν z) → ∀ y ∈ U, ∀ σ,
      (∀ ν, DifferentiableAt ℝ (T19 g m ν σ) y) ∧
      ∑ ν, pd (T19 g m ν σ) ν y + 1 / 2 * ∑ μ, ∑ ν, gupd g y σ μ ν * Tlow g (T19 g m) μ ν y = 0 ∧
      (∑ ν, pd (T19 g m ν σ) ν y - 1 / 2 * ∑ μ, ∑ ν, gupd g y σ μ ν * Tlow g (T19 g m) μ ν y = 0 ↔
        ∑ μ, ∑ ν, gupd g y σ μ ν * Tlow g (T19 g m) μ ν y = 0)) ∧
  ∃ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (y : Pt) (σ : Fin 4), Fld 3 g U ∧ y ∈ U ∧
    ∑ ν, pd (T19 g (E7 1 0 g) ν σ) ν y
      - 1 / 2 * ∑ μ, ∑ ν, gupd g y σ μ ν * Tlow g (T19 g (E7 1 0 g)) μ ν y ≠ 0

/-- The 1918 *Energiesatz*'s use of this paper. Its (2), p. 449, "𝔘^ν_σ = 𝔗^ν_σ + 𝔱^ν_σ = −(∂𝔥*/∂g^{μσ}_α g^{μν}_α +
∂𝔥*/∂g^{μσ} g^{μν})" ("gemäß der Formel (19 und 20 l. c.)"), its (19) with (19a), p. 456 ("Sie stützt sich am besten auf Gleichung (20 l. c.)",
in the variables 𝔤^{μν} = g^{μν}√−g, 𝔤^{μν}_α), its (23), p. 458, and its (1), p. 449, "die von mir bewiesene Gleichung
(21 l. c.)". For every C¹ field, at every point y of U: (A) ∂𝔊*/∂g^{μσ}_α g^{μν} is leg 53's closed form `S23`; (B) the
1918 𝔱 (leg 52's `t19`, in the 𝔤-variables) is the last expression of (20) of 1916; (C) with 𝔥* = 𝔊* + 𝔐, 𝔐 free of
the g^{μν}_α and ∂𝔐/∂g^{μσ} = m μ σ, the 1918 𝔘 of 𝔗 = (19) (leg 53's `Ucx`) is (2)'s right side. (D) For every C³
field with (7) on U, at every point of U: (23) in all sixteen components, Σ_α ∂/∂x_α (∂𝔊*/∂g^{μσ}_α g^{μν}) = −𝔘^ν_σ,
and (1), the 𝔘^ν_σ differentiable with divergence 0. -/
def Eq1918 : Prop :=
  (∀ (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (m : Fin 4 → Fin 4 → Pt → ℝ) (y : Pt),
    κ ≠ 0 → Fld 1 g U → y ∈ U →
    (∀ α ν σ, Bfd κ lam g α ν σ y = S23 κ g α ν σ y) ∧
    (∀ ν σ, t19 κ lam g ν σ y = t20b κ lam g ν σ y) ∧
    ∀ ν σ, Ucx κ lam g (T19 g m) ν σ y
      = -(∑ μ, ∑ α, dFd (GsG κ lam) (gup (g y)) (gupd g y) μ σ α * gupd g y α μ ν
        + ∑ μ, (dFg (GsG κ lam) (gup (g y)) (gupd g y) μ σ + m μ σ y) * gup (g y) μ ν)) ∧
  ∀ (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt) (m : Fin 4 → Fin 4 → Pt → ℝ), κ ≠ 0 → Fld 3 g U →
    (∀ z ∈ U, ∀ μ ν, E7 κ lam g μ ν z = m μ ν z) → ∀ y ∈ U, ∀ ν σ,
      ∑ α, pd (S23 κ g α ν σ) α y = -Ucx κ lam g (T19 g m) ν σ y ∧
      (∀ ν', DifferentiableAt ℝ (Ucx κ lam g (T19 g m) ν' σ) y) ∧
      ∑ ν', pd (Ucx κ lam g (T19 g m) ν' σ) ν' y = 0

end Einstein1916.Hamilton
