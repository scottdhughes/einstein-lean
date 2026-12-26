import EinsteinFormal.Hamilton1916.Defs51e

/-!
# Statements: the variational principle with second derivatives (1916 *Hamilton*), leg 51e

A. Einstein, *Hamiltonsches Prinzip und allgemeine Relativitätstheorie*, Sitzungsberichte 1916,
pp. 1111–1113: the principle (1) for a function `ℌ` linear in the `g^{μν}_στ`, the step from it through (2) and (3) to (1a),
and the field equations (4), (5) and (7), (8).

Each statement is a `Prop`, proved in `Proofs51e`. The region is any bounded open set `Ω` of `ℝ⁴`, with nothing supposed of its
boundary. The fields are given on an open set `U` that contains `Ω` and its boundary: `Fld 2 g U` (the `g_μν` C², symmetric, with
g < 0) and `q` C² on `U`. The variations are those of the page (`VarBd`): C² on `ℝ⁴`, `δg^{μν}` symmetric, with `δg^{μν}`,
`∂δg^{μν}/∂x_σ` and `δq_(ϱ)` zero on the boundary of `Ω`, and the `δg^{μν}` independent of the `δq_(ϱ)`. For small `ε` the integrals
over `Ω` are finite, and the variation is the derivative at `ε = 0` of the integral itself.

* `EqHamiltonSecond`: `ℌ = Σ a^{στ}_{μν} g^{μν}_στ + R` with `ℌ* = h1st a + R`, `a` C³ on an open set of values of the
  `g^{μν}`, `R` C² on an open set of its arguments, both containing what the fields give on `U`.
  (2): for small `ε` the two integrals exist and differ by `F = ∫_Ω Σ ∂W^σ/∂x_σ`, `W` = `Wdiv a`, at the unvaried field.
  (3): both have at `ε = 0` the derivative `−∫_Ω (Σ E4 h^{μν} + Σ E5 η_ϱ)`, `E4` and `E5` formed with `ℌ*`.
  (1), the vanishing of the derivative for all these variations, holds if and only if (1a) holds, and if and only if (4) and (5) hold in `Ω`.
* `EqHamiltonCurvature`: `ℌ = 𝔊 + 𝔐` with `𝔊 = −(1/κ) √−g (G − 2 lam)`, `G` the scalar of the Riemann tensor of the varied field:
  for small `ε` the integral exists; its derivative at `ε = 0`; and (1) if and only if (7) and (8) hold in `Ω`, with `𝔊* = GsG κ lam`, for every `κ ≠ 0` and every `lam`.
  The paper's `𝔊*` is `κ = 1`, `lam = 0`; the factor `−1/κ` is the "konstanten Faktor" that p. 1113 leaves open, with the sign that
  goes with the `𝔊*` of footnote 2. The term with `lam` is not in this paper; it is that of the 1918 *Energiesatz*.

For the derivatives of a field only the part of `a^{στ}_{μν}` symmetric in `σ, τ` and in `μ, ν` enters `ℌ`, while the part
antisymmetric in `σ, τ` can still change `ℌ*`, by a divergence. So `ℌ*` is not unique, and the statement holds for every `a` that
meets the hypotheses.

Not stated here: that `F` is a surface integral (this needs more of the boundary; `F` is here the integral of the divergence);
`ℌ` whose coefficients of the `g^{μν}_στ` depend on more than the `g^{μν}`, or that is not linear in them; higher derivatives of
the `q_(ϱ)` in `ℌ` (p. 1113); (6) with an unspecified `𝔊` as a separate statement (`EqHamiltonSecond` covers it, with `R` the sum of
a function of the `g^{μν}`, `g^{μν}_σ` and one of the `g^{μν}`, `q_(ϱ)`, `q_(ϱ)α`; the split of (4), (5) into (7), (8) is not written out); the covariance
of (7) and (8).
-/

namespace Einstein1916.Hamilton

open Matrix Finset MeasureTheory Filter Topology
open Einstein1915.Nov4 (Pt pd)
open Einstein1916.Grundlage (gup)
open Einstein1918.Energiesatz (gupd)

/-- (1), (2), (3), (1a), (4), (5), pp. 1111–1112: "Dann liefert uns das Variationsprinzip δ{∫ℌ dτ} = 0 (1) so viele
Differentialgleichungen, wie zu bestimmende Funktionen g_μν und q_(σ) vorhanden sind, wenn wir festsetzen, daß die g^{μν} und q_(ϱ)
abhängig voneinander zu variieren sind, und zwar derart, daß an den Integrationsgrenzen die δq_(ϱ), δg^{μν} und ∂δg_μν/∂x_σ alle
verschwinden. Wir wollen nun annehmen, daß ℌ in den g^{μν}_στ linear sei, und zwar derart, daß die Koeffizienten der q^{μν}_στ nur
von den g^{μν} abhängen. … ∫ℌ dτ = ∫ℌ* dτ + F, (2) … Aus (2) ergibt sich für solche Variationen, wie sie uns interessieren
δ{∫ℌ dτ} = δ{∫ℌ* dτ}, (3) so daß wir unser Variationsprinzip (1) ersetzen dürfen durch das bequemere δ{∫ℌ* dτ} = 0. (1a)" ["q_(σ)",
"abhängig" and "q^{μν}_στ" as printed; read as q_(ϱ), "unabhängig" and g^{μν}_στ]. For `ℌ = Hlin a R`, `ℌ* = Hstar a R`, a bounded open `Ω` whose closure lies in `U`, and
the hypotheses of the header: for every variation of the page (2) for small `ε`, with `F` the integral of a divergence, and (3), and (1) ⟺ (1a), (1) ⟺ (4) and (5) in `Ω`. -/
def EqHamiltonSecond : Prop :=
  ∀ (m : ℕ) (a : (Fin 4 → Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (R : Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → ℝ) → (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ)
    (A : Set (Fin 4 → Fin 4 → ℝ)) (O : Set (JetH m))
    (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (q : Pt → Fin m → ℝ) (U Ω : Set Pt),
    IsOpen A → ContDiffOn ℝ 3 a A → IsOpen O → ContDiffOn ℝ 2 (ofJetH R) O →
    Fld 2 g U → ContDiffOn ℝ 2 q U → (∀ x ∈ U, (fun μ ν => gup (g x) μ ν) ∈ A) → (∀ x ∈ U, jetH g q x ∈ O) →
    IsOpen Ω → Bornology.IsBounded Ω → closure Ω ⊆ U →
    (∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ), VarBd h η Ω →
      ∀ᶠ ε in 𝓝 (0 : ℝ),
        IntegrableOn (fun x => Hlin a R (gup (g x) + ε • h x) (gupd g x + ε • jetU h x)
          (jetUU (fun z => gup (g z)) x + ε • jetUU h x) (q x + ε • η x) (jetQ q x + ε • jetQ η x)) Ω ∧
        IntegrableOn (fun x => Hstar a R (gup (g x) + ε • h x) (gupd g x + ε • jetU h x) (q x + ε • η x)
          (jetQ q x + ε • jetQ η x)) Ω ∧
        action2 (Hlin a R) g q h η Ω ε = action1 (Hstar a R) g q h η Ω ε
          + ∫ x in Ω, ∑ σ, pd (Wdiv a (fun z μ ν => gup (g z) μ ν) σ) σ x) ∧
    (∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ), VarBd h η Ω →
      HasDerivAt (action2 (Hlin a R) g q h η Ω)
        (-∫ x in Ω, (∑ μ, ∑ ν, E4 (Hstar a R) g q μ ν x * h x μ ν + ∑ i, E5 (Hstar a R) g q i x * η x i)) 0 ∧
      HasDerivAt (action1 (Hstar a R) g q h η Ω)
        (-∫ x in Ω, (∑ μ, ∑ ν, E4 (Hstar a R) g q μ ν x * h x μ ν + ∑ i, E5 (Hstar a R) g q i x * η x i)) 0) ∧
    ((∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ), VarBd h η Ω →
        deriv (action2 (Hlin a R) g q h η Ω) 0 = 0) ↔
      ∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ), VarBd h η Ω →
        deriv (action1 (Hstar a R) g q h η Ω) 0 = 0) ∧
    ((∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ), VarBd h η Ω →
        deriv (action2 (Hlin a R) g q h η Ω) 0 = 0) ↔
      (∀ x ∈ Ω, ∀ μ ν, E4 (Hstar a R) g q μ ν x = 0) ∧ (∀ x ∈ Ω, ∀ i, E5 (Hstar a R) g q i x = 0))

/-- (1), (6), (7), (8), pp. 1111–1113, with the `𝔊` of p. 1113 and a term with `lam` added, "Ferner folgt, daß G (bis auf einen konstanten Faktor) gleich dem
Skalar des Riemannschen Tensors der Krümmung sein muß": for `𝔊 = −(1/κ) √−g (G − 2 lam)`, `κ ≠ 0`, formed from the varied field
itself, and `𝔐` C² on an open set of its arguments that contains those given on `U`: for every variation of p. 1112 the integral
`∫_Ω (𝔊 + 𝔐) dτ` exists for small `ε` and has at `ε = 0` the derivative `−∫_Ω (Σ (E7 − ∂𝔐/∂g^{μν}) h^{μν} + Σ E8 η_ϱ)`, and this derivative vanishes
for all of them if and only if (7) and (8) hold in `Ω`. -/
def EqHamiltonCurvature : Prop :=
  ∀ (m : ℕ) (κ lam : ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ → (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ)
    (O : Set (JetM m)) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (q : Pt → Fin m → ℝ) (U Ω : Set Pt),
    κ ≠ 0 → IsOpen O → ContDiffOn ℝ 2 (ofJetM M) O → Fld 2 g U → ContDiffOn ℝ 2 q U → (∀ x ∈ U, jetM g q x ∈ O) →
    IsOpen Ω → Bornology.IsBounded Ω → closure Ω ⊆ U →
    (∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ), VarBd h η Ω →
      (∀ᶠ ε in 𝓝 (0 : ℝ), IntegrableOn (fun x => Gdens κ lam (gvar g h ε) x
        + M (gup (g x) + ε • h x) (q x + ε • η x) (jetQ q x + ε • jetQ η x)) Ω) ∧
      HasDerivAt (actionG κ lam M g q h η Ω)
        (-∫ x in Ω, (∑ μ, ∑ ν, (E7 κ lam g μ ν x - dMg M g q μ ν x) * h x μ ν + ∑ i, E8 M g q i x * η x i)) 0) ∧
    ((∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ), VarBd h η Ω →
        deriv (actionG κ lam M g q h η Ω) 0 = 0) ↔
      (∀ x ∈ Ω, ∀ μ ν, E7 κ lam g μ ν x = dMg M g q μ ν x) ∧ (∀ x ∈ Ω, ∀ i, E8 M g q i x = 0))

end Einstein1916.Hamilton
