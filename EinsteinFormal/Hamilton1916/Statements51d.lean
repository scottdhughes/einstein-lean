import EinsteinFormal.Hamilton1916.Defs51d

/-!
# Statements: the common variation of gravitation and matter (1916 *Hamilton*), leg 51d

A. Einstein, *Hamiltonsches Prinzip und allgemeine Relativitätstheorie*, Sitzungsberichte 1916,
pp. 1111–1113: from (1a) to (4) and (5), and, with the separation (6), to (7) and (8), when the `g^{μν}` and the `q_(ϱ)` are
varied together.

"First variation" means here, as in `Statements51c`, the derivative at `ε = 0` of the integral of the *change* of `ℌ*`
(`actionDiffH`), an integrand of compact support. That the integral of `ℌ*` itself over `ℝ⁴` or `U` is finite is not supposed.

Same layout as `Statements51c`: each statement is a `Prop`, proved in `Proofs51d`. Integrals are Lebesgue integrals over
`ℝ⁴`, and the variations have compact support inside an open set `U`. The fields need to be given on `U` only: `Fld 2 g U`
(the `g_μν` C², symmetric, with g < 0) and `q` C² on `U`.

`ℌ*` and `𝔐` are supposed C² on an open set `O` of their arguments that contains the arguments the fields give on `U`, and
nothing is supposed of them elsewhere. So functions with the factor `√−g`, which are smooth only where g ≠ 0, are included;
`Proofs51d` has the electromagnetic field as an example (`maxM_contDiffOn`).

* `EqHamiltonJoint`: a function `ℌ*` of the `g^{μν}`, `g^{μν}_σ`, `q_(ϱ)`, `q_(ϱ)α`.
  (A) the first variation is `−∫ (Σ E4 h^{μν} + Σ E5 η_ϱ) dτ`;
  (B) it vanishes for all pairs of variations if and only if (4) and (5) hold on `U`.
* `EqHamiltonSeparated`: `ℌ* = 𝔊* + 𝔐`, `𝔊* = GsG κ lam` for every `κ ≠ 0` and every `lam` (the paper's is `κ = 1`, `lam = 0`), `𝔐` a
  function of the `g^{μν}`, `q_(ϱ)`, `q_(ϱ)α`: the first variation vanishes for all pairs if and only if (7) and (8) hold
  on `U`.

Not stated here: (1) for a function `ℌ` that contains the `g^{μν}_στ`, the step from it to (1a), and variations under the
boundary conditions of p. 1112 (δq_(ϱ), δg^{μν} and ∂δg_μν/∂x_σ vanish on the boundary) on a bounded region, all of which are in
`Statements51e` for an `ℌ` linear in the `g^{μν}_στ`; the integral of `ℌ*` itself over `U`, which need not exist (the derivative
here is that of the integral of the change); (6) with an unspecified 𝔊, as p. 1113 has it before § 3
fixes 𝔊 (here 𝔊* is the function of footnote 2 of p. 1113, with the constants `κ`, `lam`); the covariance of (7) and (8).
-/

namespace Einstein1916.Hamilton

open Matrix Finset MeasureTheory
open Einstein1915.Nov4 (Pt)

/-- (1a), (4), (5), p. 1112: "so daß wir unser Variationsprinzip (1) ersetzen dürfen durch das bequemere δ{∫ℌ* dτ} = 0. (1a)
Durch Ausführung der Variation nach den g^{μν} und nach den q_(ϱ) erhält man als die Feldgleichungen der Gravitation und
der Materie die Gleichungen ∂/∂x_α (∂ℌ*/∂g^{μν}_α) − ∂ℌ*/∂g^{μν} = 0 (4) ∂/∂x_α (∂ℌ*/∂q_(ϱ)α) − ∂ℌ*/∂q_(ϱ) = 0" (5). For
`Fld 2 g U`, `q` C² on `U`, and `ℌ*` C² on an open set `O` that contains the arguments given by the fields on `U`:
(A) for a symmetric C² variation `h` of the `g^{μν}` and a C² variation `η` of the `q_(ϱ)`, both with compact support inside
`U`, the derivative at `ε = 0` of the integral of the change of `ℌ*` is `−∫ (Σ E4 h^{μν} + Σ E5 η_ϱ)`, `E4` and `E5` the left
sides of (4) and (5);
(B) this derivative vanishes for all such pairs of `C^∞` variations if and only if (4) and (5) hold on `U`. -/
def EqHamiltonJoint : Prop :=
  ∀ (m : ℕ)
    (H : Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → ℝ) → (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ)
    (O : Set (JetH m)) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (q : Pt → Fin m → ℝ) (U : Set Pt),
    IsOpen O → ContDiffOn ℝ 2 (ofJetH H) O → Fld 2 g U → ContDiffOn ℝ 2 q U → (∀ x ∈ U, jetH g q x ∈ O) →
    (∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ),
      (∀ μ ν, ContDiff ℝ 2 (fun z => h z μ ν)) → (∀ z μ ν, h z μ ν = h z ν μ) →
      HasCompactSupport h → tsupport h ⊆ U →
      ContDiff ℝ 2 η → HasCompactSupport η → tsupport η ⊆ U →
      HasDerivAt (actionDiffH H g q h η)
        (-∫ x, (∑ μ, ∑ ν, E4 H g q μ ν x * h x μ ν + ∑ i, E5 H g q i x * η x i)) 0) ∧
    ((∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ),
        (∀ μ ν, ContDiff ℝ (⊤ : ℕ∞) (fun z => h z μ ν)) → (∀ z μ ν, h z μ ν = h z ν μ) →
        HasCompactSupport h → tsupport h ⊆ U →
        ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ U →
        deriv (actionDiffH H g q h η) 0 = 0) ↔
      (∀ x ∈ U, ∀ μ ν, E4 H g q μ ν x = 0) ∧ (∀ x ∈ U, ∀ i, E5 H g q i x = 0))

/-- (6), (7), (8), pp. 1112–1113: "machen wir folgende Annahme ℌ = 𝔊 + 𝔐, (6) wobei 𝔊 nur von den g^{μν}, g^{μν}_σ,
g^{μν}_στ, 𝔐 nur von g^{μν}, q_(ϱ), q_(ϱ)α abhänge. Die Gleichungen (4), (4a) [(4), (5)] nehmen dann die Form an
∂/∂x_α (∂𝔊*/∂g^{μν}_α) − ∂𝔊*/∂g^{μν} = ∂𝔐/∂g^{μν} (7) ∂/∂x_α (∂𝔐/∂q_(ϱ)α) − ∂𝔐/∂q_(ϱ) = 0. (8) Dabei steht 𝔊* zu 𝔊 in
derselben Beziehung wie ℌ* zu ℌ." With `𝔊* = GsG κ lam` for `κ ≠ 0` and every `lam`, `Fld 2 g U`, `q` C² on `U`, and `𝔐` C² on an
open set `O` that contains the arguments given by the fields on `U`: the derivative at `ε = 0` of the integral of the change of
`𝔊* + 𝔐` vanishes for all pairs of `C^∞`
variations with compact support inside `U`, symmetric for the `g^{μν}`, if and only if (7) and (8) hold on `U`. -/
def EqHamiltonSeparated : Prop :=
  ∀ (m : ℕ) (κ lam : ℝ) (M : Matrix (Fin 4) (Fin 4) ℝ → (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ)
    (O : Set (JetM m)) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (q : Pt → Fin m → ℝ) (U : Set Pt),
    κ ≠ 0 → IsOpen O → ContDiffOn ℝ 2 (ofJetM M) O → Fld 2 g U → ContDiffOn ℝ 2 q U → (∀ x ∈ U, jetM g q x ∈ O) →
    ((∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ),
        (∀ μ ν, ContDiff ℝ (⊤ : ℕ∞) (fun z => h z μ ν)) → (∀ z μ ν, h z μ ν = h z ν μ) →
        HasCompactSupport h → tsupport h ⊆ U →
        ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ U →
        deriv (actionDiffH (addGM κ lam M) g q h η) 0 = 0) ↔
      (∀ x ∈ U, ∀ μ ν, E7 κ lam g μ ν x = dMg M g q μ ν x) ∧ (∀ x ∈ U, ∀ i, E8 M g q i x = 0))

end Einstein1916.Hamilton
