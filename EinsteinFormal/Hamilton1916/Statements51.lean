import EinsteinFormal.Hamilton1916.Defs51

/-!
# Statements: *Hamiltonsches Prinzip und allgemeine Relativitätstheorie* (1916), leg 51 (jet level)

A. Einstein, Sitzungsberichte der Königlich Preußischen Akademie der Wissenschaften 1916, 1111–1116, §§ 1 and 3, as
printed: (2) and (3) (`Eq2`), (11) and (12) (`Eq11_12`), (13) with (14) (`Eq13`), (15) and the two claims on 𝔊*/√−g
before it (`Eq15`). The field-level statements ((16)–(22), footnote 2 of p. 1113, and the 1918 paper's use of (19),
(20)) are in `Statements51b.lean`.

𝔊* is leg 53's `GsG κ lam` for every ϰ ≠ 0 and λ: the paper's is ϰ = 1, λ = 0 (G is fixed "bis auf einen konstanten
Faktor"); the λ-term is the 1918 *Energiesatz*'s. ∂𝔊*/∂g^{μν} and ∂𝔊*/∂g^{μν}_α are the derivatives along the symmetric
directions (`dFg`, `dFd`, Defs51), the paper's convention.

Not formalized here: that (5) or (8) "durch andere zu ersetzen wären" if ℌ or 𝔐 depended on higher derivatives of the
q_(ϱ) (p. 1113); (1) as a principle for the integral of ℌ, second derivatives included, which is leg 51e for an ℌ linear in them (`Eq2` has the divergence
identity behind (2) and the invariance of the integrated difference behind (3); the step from (1a) to equations of the form (4), (5), and to (7) for a given matter term, is leg 51c; the common
variation of the g^{μν} and the q_(ϱ), with (4), (5), (7) and (8), is leg 51d); "so viele
Differentialgleichungen, wie zu bestimmende Funktionen g_μν und q_(σ) vorhanden sind"; "Aus diesen Voraussetzungen folgt
die allgemeine Kovarianz der aus (1) gefolgerten Gleichungen (7) und (8)"; "Ferner folgt, daß G (bis auf einen
konstanten Faktor) gleich dem Skalar des Riemannschen Tensors der Krümmung sein muß; denn es gibt keine andere
Invariante von den für G geforderten Eigenschaften" (a uniqueness claim, which is leg 51f); the footnote "Hierin liegt es begründet, daß
die allgemeine Relativitätsforderung zu einer ganz bestimmten Gravitationstheorie führt" (a judgement); "Wie für
die Koordinaten gilt für jede andere Größe ψ ein Transformationsgesetz vom Typus ψ′ = ψ + Δψ" (a notation).

Slips of the print in these pages: "q^{μν}_στ (= ∂²q^{μν}/∂x_σ∂x_τ)" for g (p. 1111; the CPAE translation's note {1})
and "der q^{μν}_στ" (p. 1112; note {2}); "abhängig voneinander zu variieren" where the sense is "unabhängig" (p. 1112;
p. 1113 names the other case as a departure: "daß die q_(ϱ) nicht als voneinander unabhängig, sondern als durch
Bedingungsgleichungen miteinander verknüpft aufzufassen wären"); "q_(σ)" for q_(ϱ) (p. 1112); "mit Hilfe von (13) und
(14)" for (11) and (12) (p. 1114; note {5}). Not a slip: "∂δg_μν/∂x_σ" with lower indices among the boundary conditions
of p. 1112 beside δg^{μν} (where δg^{μν} vanishes on the boundary the two conditions agree).
-/

namespace Einstein1916.Hamilton

open Matrix Finset MeasureTheory Filter Topology
open Einstein1915.Nov4 (Pt pd pd2)
open Einstein1918.Energiesatz (sG PG GsG)

/-- (2) and (3), p. 1112: "Wir wollen nun annehmen, daß 𝔥 in den g^{μν}_στ linear sei, und zwar derart, daß die
Koeffizienten der q^{μν}_στ [q for g, as printed] nur von den g^{μν} abhängen. Dann kann man das Variationsprinzip (1)
durch ein für uns bequemeres ersetzen. Durch geeignete partielle Integration erhält man nämlich ∫𝔥 dτ = ∫𝔥* dτ + F,
(2) wobei F ein Integral über die Begrenzung des betrachteten Gebietes bedeutet, die Größe 𝔥* aber nur mehr von den
g^{μν}, g^{μν}_σ, q_(ϱ), q_(ϱ)α, aber nicht mehr von den g^{μν}_στ abhängt. Aus (2) ergibt sich für solche
Variationen, wie sie uns interessieren, δ{∫𝔥 dτ} = δ{∫𝔥* dτ}" (3). For the part of 𝔥 linear in the g^{μν}_στ, Σ
a^{στ}_{μν}(g^{..}) g^{μν}_στ with a C¹ (the rest of 𝔥 is the same in 𝔥*): (A) at every point of a C² field of the
g^{μν} it is `h1st` of the field's g^{μν}, g^{μν}_σ (a function of these only) plus the divergence of W^σ = Σ
a^{στ}_{μν} g^{μν}_τ; (B) for every C² variation h of compact support inside a bounded measurable region Ω, ∫_Ω (𝔥 −
𝔥*) is integrable and the same for the field g^{μν} + εh as for g^{μν}, for every ε: so the ε-derivatives of ∫_Ω 𝔥 and
∫_Ω 𝔥* agree wherever one exists. -/
def Eq2 : Prop :=
  (∀ (a : (Fin 4 → Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (Gu : Pt → Fin 4 → Fin 4 → ℝ) (x : Pt),
    ContDiff ℝ 1 a → ContDiff ℝ 2 Gu →
    h2nd a Gu x = h1st a (Gu x) (jet1 Gu x) + ∑ σ, pd (Wdiv a Gu σ) σ x) ∧
  (∀ (a : (Fin 4 → Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) (Gu h : Pt → Fin 4 → Fin 4 → ℝ) (Ω : Set Pt),
    ContDiff ℝ 1 a → ContDiff ℝ 2 Gu → ContDiff ℝ 2 h → HasCompactSupport h → MeasurableSet Ω →
    Bornology.IsBounded Ω → tsupport h ⊆ Ω → ∀ ε : ℝ,
      IntegrableOn (fun x => h2nd a (Gu + ε • h) x - h1st a ((Gu + ε • h) x) (jet1 (Gu + ε • h) x)) Ω ∧
      ∫ x in Ω, (h2nd a (Gu + ε • h) x - h1st a ((Gu + ε • h) x) (jet1 (Gu + ε • h) x))
        = ∫ x in Ω, (h2nd a Gu x - h1st a (Gu x) (jet1 Gu x)))

/-- (11) and (12), p. 1114: "x′_ν = x_ν + Δx_ν; (10) die Δx_ν sind beliebig wählbare, unendlich kleine Funktionen der
Koordinaten. … Aus der Kovarianteneigenschaft der g^{μν} leitet man leicht für die g^{μν} und g^{μν}_σ die
Transformationsgesetze ab: Δg^{μν} = g^{μα} ∂Δx_ν/∂x_α + g^{να} ∂Δx_μ/∂x_α (11) Δg^{μν}_σ = ∂(Δg^{μν})/∂x_σ −
g^{μν}_α ∂Δx_α/∂x_σ" (12), with Δψ = ψ′ − ψ at one world point, to first order in the Δx_ν = εξ_ν. For a C² field ξ, a
symmetric C¹ field of the g^{μν}, and any family of fields of the new systems obeying the contravariant law
g′^{μν}(x′) = (∂x′_μ/∂x_a)(∂x′_ν/∂x_b) g^{ab}(x) near x for every small ε, each differentiable at x′: the ε-derivatives
at 0 of g′^{μν}(x′) and of ∂g′^{μν}/∂x′_σ at x′ are the right sides of (11) and (12). And the hypotheses are met (for
every ε, at every point) for ξ = (x₂², 0, 0, 0), whose second derivatives do not vanish, and the constant
g^{μν} = diag(−1, −1, −1, 1). -/
def Eq11_12 : Prop :=
  (∀ (ξ : Fin 4 → Pt → ℝ) (Gu : Pt → Matrix (Fin 4) (Fin 4) ℝ) (Gp : ℝ → Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt),
    (∀ s, ContDiff ℝ 2 (ξ s)) → (∀ μ ν, ContDiff ℝ 1 (fun z => Gu z μ ν)) → (∀ z μ ν, Gu z μ ν = Gu z ν μ) →
    (∀ᶠ ε in 𝓝 (0 : ℝ), ∀ᶠ z in 𝓝 x, Gp ε (phiE ξ ε z) = jacE ξ ε z * Gu z * (jacE ξ ε z)ᵀ) →
    (∀ᶠ ε in 𝓝 (0 : ℝ), ∀ μ ν, DifferentiableAt ℝ (fun x' => Gp ε x' μ ν) (phiE ξ ε x)) →
    ∀ μ ν σ,
      HasDerivAt (fun ε => Gp ε (phiE ξ ε x) μ ν) (dG11 (Gu x) (dxF ξ x) μ ν) 0 ∧
      HasDerivAt (fun ε => pd (fun x' => Gp ε x' μ ν) σ (phiE ξ ε x))
        (dD12 (Gu x) (jetU Gu x) (dxF ξ x) (ddxF ξ x) σ μ ν) 0) ∧
  ∃ Gp : ℝ → Pt → Matrix (Fin 4) (Fin 4) ℝ,
    (∀ ε z, Gp ε (phiE xi0 ε z) = jacE xi0 ε z * gFlatUp z * (jacE xi0 ε z)ᵀ) ∧
    ∀ ε x' μ ν, DifferentiableAt ℝ (fun y => Gp ε y μ ν) x'

/-- (13) with (14), p. 1114: "Da 𝔊* nur von den g^{μν} und g^{μν}_σ abhängt, ist es mit Hilfe von (13) und (14)
[(11) und (12)] möglich, Δ𝔊* zu berechnen. Man erhält so die Gleichung √−g Δ(𝔊*/√−g) = S^ν_σ ∂Δx_σ/∂x_ν +
2 ∂𝔊*/∂g^{μσ}_α g^{μν} ∂²Δx_σ/∂x_ν∂x_α, (13) wobei zur Abkürzung gesetzt ist" (14). At every jet (g^{μν} symmetric
with |g^{μν}| < 0, the g^{μν}_α symmetric in μ, ν) and for every ∂Δx_s/∂x_n (`dx`) and ∂²Δx_s/∂x_n∂x_a (`ddx`,
symmetric in n, a): the derivative at ε = 0 of √−g·(𝔊*/√−g) along the variation ε·((11), (12)), with √−g of the
unvaried jet outside, is the right side of (13). -/
def Eq13 : Prop :=
  ∀ (κ lam : ℝ) (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (dx : Matrix (Fin 4) (Fin 4) ℝ)
    (ddx : Fin 4 → Fin 4 → Fin 4 → ℝ),
    κ ≠ 0 → G.det < 0 → (∀ μ ν, G μ ν = G ν μ) → (∀ c μ ν, D c μ ν = D c ν μ) →
    (∀ s n a, ddx s n a = ddx s a n) →
    HasDerivAt
      (fun ε : ℝ => sG G * (GsG κ lam (G + ε • dG11 G dx) (D + ε • dD12 G D dx ddx) / sG (G + ε • dG11 G dx)))
      (∑ σ, ∑ ν, S14 (GsG κ lam) G D ν σ * dx σ ν
        + 2 * ∑ μ, ∑ σ, ∑ α, ∑ ν, dFd (GsG κ lam) G D μ σ α * G μ ν * ddx σ ν α) 0

/-- (15), p. 1114, and the two claims before it: "Wir wissen, daß 𝔊/√−g eine Invariante ist bezüglich beliebiger
Substitutionen, nicht aber 𝔊*/√−g. Wohl aber ist es leicht, von letzerer Größe zu beweisen, daß sie bezüglich linearer
Substitutionen der Koordinaten eine Invariante ist. Hieraus folgt, daß die rechte Seite von (13) stets verschwinden muß,
wenn sämtliche ∂²Δx_σ/∂x_ν∂x_α verschwinden. Es folgt daraus, daß 𝔊* der Identität S^ν_σ ≡ 0 (15) genügen muß."
(A) At every jet as in `Eq13`, ∂𝔊*/∂g^{μν} and ∂𝔊*/∂g^{μν}_α exist and S^ν_σ = 0. (B) For every invertible A, the
bracket of 𝔊* takes the same value at the jet of the system x′ = Ax, and √−g is divided by |det A|: 𝔊*/√−g is invariant
under linear substitutions. (C) "nicht aber 𝔊*/√−g" for arbitrary substitutions: a jet and second derivatives of Δx
(the first ones 0) along which 𝔊*/√−g (ϰ = 1, λ = 0) has a nonzero derivative. -/
def Eq15 : Prop :=
  (∀ (κ lam : ℝ) (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ),
    κ ≠ 0 → G.det < 0 → (∀ μ ν, G μ ν = G ν μ) → (∀ c μ ν, D c μ ν = D c ν μ) →
    (∀ μ ν, HasDerivAt (fun ε : ℝ => GsG κ lam (G + ε • symE μ ν) D) (dFg (GsG κ lam) G D μ ν) 0) ∧
    (∀ μ ν α, HasDerivAt (fun ε : ℝ => GsG κ lam G (D + ε • symE3 α μ ν)) (dFd (GsG κ lam) G D μ ν α) 0) ∧
    ∀ ν σ, S14 (GsG κ lam) G D ν σ = 0) ∧
  (∀ (G : Matrix (Fin 4) (Fin 4) ℝ) (D : Fin 4 → Fin 4 → Fin 4 → ℝ) (A : Matrix (Fin 4) (Fin 4) ℝ),
    G.det < 0 → (∀ μ ν, G μ ν = G ν μ) → A.det ≠ 0 →
    PG (A * G * Aᵀ) (Dlin A D) = PG G D ∧ sG (A * G * Aᵀ) = sG G / |A.det|) ∧
  ∃ (G : Matrix (Fin 4) (Fin 4) ℝ) (D ddx : Fin 4 → Fin 4 → Fin 4 → ℝ) (c : ℝ),
    G.det < 0 ∧ (∀ μ ν, G μ ν = G ν μ) ∧ (∀ c μ ν, D c μ ν = D c ν μ) ∧ (∀ s n a, ddx s n a = ddx s a n) ∧
    HasDerivAt (fun ε : ℝ => GsG 1 0 G (D + ε • dD12 G D 0 ddx) / sG G) c 0 ∧ c ≠ 0

end Einstein1916.Hamilton
