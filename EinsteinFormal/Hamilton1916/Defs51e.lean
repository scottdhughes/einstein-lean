import EinsteinFormal.Hamilton1916.Defs51d

/-!
# Definitions: the variational principle with second derivatives (1916 *Hamilton*), leg 51e

A. Einstein, *Hamiltonsches Prinzip und allgemeine Relativitätstheorie*, Sitzungsberichte 1916,
pp. 1111–1113, equations (1), (2), (3), (1a) and (6).

`ℌ` is a function `H G D S q dq` of the `g^{μν}` (`G`), the `g^{μν}_σ` (`D σ μ ν`), the `g^{μν}_στ` (`S σ τ μ ν`), the
`q_(ϱ)` (`q ϱ`) and the `q_(ϱ)α` (`dq α ϱ`).

* `Hlin a R` — an `ℌ` linear in the `g^{μν}_στ` with coefficients `a^{στ}_{μν}` that depend on the `g^{μν}` only:
  `Σ a^{στ}_{μν} g^{μν}_στ + R`, `R` a function of the other arguments.
* `Hstar a R` — the `ℌ*` that the partial integration in `x_σ` gives for the chosen `a`: `h1st a + R` (`h1st` of `Defs51`),
  without the `g^{μν}_στ`.
* `VarBd h η Ω` — the variations of p. 1112: `h^{μν}` (symmetric) and `η_ϱ` are C², and `h^{μν}`, `∂h^{μν}/∂x_σ` and `η_ϱ`
  vanish on the boundary of `Ω`; `h` and `η` are independent of each other. The page has `∂δg_μν/∂x_σ`; for a differentiable
  metric with g ≠ 0 the two conditions agree where the `δg^{μν}` vanish.
* `action1 H g q h η Ω ε`, `action2 H g q h η Ω ε` — `∫_Ω ℌ* dτ` and `∫_Ω ℌ dτ` for the fields `g^{μν} + ε h^{μν}`,
  `q_(ϱ) + ε η_ϱ`; the derivatives enter as `∂g^{μν} + ε ∂h^{μν}` and so on, which are those of the varied fields where the
  fields are differentiable.
* `gvar g h ε` — the inverse matrix of `g^{μν} + ε h^{μν}`: the `g_μν` that belong to it, for small `ε` and a metric with g < 0.
* `Gdens κ lam g` — `−(1/κ) √−g (G − 2 lam)`, `G = Σ g^{μν} B_μν` (`Gsc`) the scalar of the Riemann tensor: for `lam = 0` the
  `𝔊` of p. 1113 with the constant factor it leaves open; the term with `lam` is an addition (the 1918 *Energiesatz* has it).
* `actionG κ lam M g q h η Ω ε` — `∫_Ω (𝔊 + 𝔐) dτ` for the varied fields, `𝔊` formed from `gvar g h ε`.

No definition assumes regularity, symmetry or a sign of the determinant, except `VarBd`.
-/

namespace Einstein1916.Hamilton

open Matrix Finset MeasureTheory
open Einstein1915.Nov4 (Pt pd pd2)
open Einstein1916.Grundlage (gup sqrtg)
open Einstein1918.Energiesatz (gupd)

/-- The `∂²g^{μν}/∂x_σ∂x_τ` of a field of the `g^{μν}` at `x`, `jetUU Gu x σ τ μ ν`. -/
noncomputable def jetUU (Gu : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt) : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ :=
  fun σ τ μ ν => pd2 (fun z => Gu z μ ν) σ τ x

/-- An `ℌ` as on p. 1112, "daß ℌ in den g^{μν}_στ linear sei, und zwar derart, daß die Koeffizienten der q^{μν}_στ [q for g, as
printed] nur von den g^{μν} abhängen": `Σ a^{στ}_{μν}(g^{..}) g^{μν}_στ + R(g^{..}, g^{..}_σ, q, q_α)`. -/
def Hlin {m : ℕ} (a : (Fin 4 → Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (R : Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → ℝ) → (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → ℝ) → (Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) → (Fin m → ℝ) →
      (Fin 4 → Fin m → ℝ) → ℝ :=
  fun G D S q dq => ∑ σ, ∑ τ, ∑ μ, ∑ ν, a G σ τ μ ν * S σ τ μ ν + R G D q dq

/-- The `ℌ*` of (2), p. 1112, "die Größe ℌ* aber nur mehr von den g^{μν}, g^{μν}_σ, q_(ϱ), q_(ϱ)α, aber nicht mehr von den
g^{μν}_στ abhängt": `h1st a + R`. -/
noncomputable def Hstar {m : ℕ} (a : (Fin 4 → Fin 4 → ℝ) → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (R : Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → ℝ) → (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → ℝ) → (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ :=
  fun G D q dq => h1st a G D + R G D q dq

/-- The variations of p. 1112, "und zwar derart, daß an den Integrationsgrenzen die δq_(ϱ), δg^{μν} und ∂δg_μν/∂x_σ alle
verschwinden", for the region `Ω`. -/
def VarBd {m : ℕ} (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ) (Ω : Set Pt) : Prop :=
  (∀ μ ν, ContDiff ℝ 2 (fun z => h z μ ν)) ∧ (∀ z μ ν, h z μ ν = h z ν μ) ∧ ContDiff ℝ 2 η ∧
    ∀ z ∈ frontier Ω, h z = 0 ∧ jetU h z = 0 ∧ η z = 0

/-- `∫_Ω ℌ* dτ` for the fields `g^{μν} + ε h^{μν}`, `q_(ϱ) + ε η_ϱ`. -/
noncomputable def action1 {m : ℕ}
    (H : Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → ℝ) → (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ)
    (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (q : Pt → Fin m → ℝ)
    (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ) (Ω : Set Pt) (ε : ℝ) : ℝ :=
  ∫ x in Ω, H (gup (g x) + ε • h x) (gupd g x + ε • jetU h x) (q x + ε • η x) (jetQ q x + ε • jetQ η x)

/-- `∫_Ω ℌ dτ` for the fields `g^{μν} + ε h^{μν}`, `q_(ϱ) + ε η_ϱ`. -/
noncomputable def action2 {m : ℕ}
    (H : Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → ℝ) → (Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ) → (Fin m → ℝ) →
      (Fin 4 → Fin m → ℝ) → ℝ)
    (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (q : Pt → Fin m → ℝ)
    (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ) (Ω : Set Pt) (ε : ℝ) : ℝ :=
  ∫ x in Ω, H (gup (g x) + ε • h x) (gupd g x + ε • jetU h x) (jetUU (fun z => gup (g z)) x + ε • jetUU h x)
    (q x + ε • η x) (jetQ q x + ε • jetQ η x)

/-- The `g_μν` of the varied field `g^{μν} + ε h^{μν}`: the inverse matrix. -/
noncomputable def gvar (g h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ) (x : Pt) : Matrix (Fin 4) (Fin 4) ℝ :=
  (gup (g x) + ε • h x)⁻¹

/-- `𝔊 = −(1/κ) √−g (G − 2 lam)` at `x`, `G` the scalar of the Riemann tensor (`Gsc`). -/
noncomputable def Gdens (κ lam : ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (x : Pt) : ℝ :=
  -(1 / κ) * (sqrtg g x * Gsc g x) + 2 * lam / κ * sqrtg g x

/-- `∫_Ω (𝔊 + 𝔐) dτ` for the fields `g^{μν} + ε h^{μν}`, `q_(ϱ) + ε η_ϱ`. -/
noncomputable def actionG {m : ℕ} (κ lam : ℝ)
    (M : Matrix (Fin 4) (Fin 4) ℝ → (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ)
    (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (q : Pt → Fin m → ℝ)
    (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ) (Ω : Set Pt) (ε : ℝ) : ℝ :=
  ∫ x in Ω, (Gdens κ lam (gvar g h ε) x + M (gup (g x) + ε • h x) (q x + ε • η x) (jetQ q x + ε • jetQ η x))

end Einstein1916.Hamilton
