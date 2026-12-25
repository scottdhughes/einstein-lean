import EinsteinFormal.Hamilton1916.Defs51c

/-!
# Definitions: the common variation of gravitation and matter (1916 *Hamilton*), leg 51d

A. Einstein, *Hamiltonsches Prinzip und allgemeine Relativitätstheorie*, Sitzungsberichte 1916,
pp. 1111–1113, equations (1a), (4), (5), (6), (7) and (8).

`ℌ*` is a function `H G D q dq` of the `g^{μν}` (`G`), the `g^{μν}_σ` (`D σ μ ν`), the `q_(ϱ)` (`q ϱ`) and the `q_(ϱ)α`
(`dq α ϱ`), with `m` matter functions `q_(ϱ)`; `𝔐` is a function `M G q dq`, without the `g^{μν}_σ`.

* `JetH m`, `JetM m` — the spaces of the arguments of `ℌ*` and of `𝔐`, as products of function spaces;
  `ofJetH H`, `ofJetM M` — the same functions on these spaces.
* `jetH g q x`, `jetM g q x` — the arguments that the fields `g` (the `g_μν`) and `q` give at `x`.
* `E4 H g q μ ν x`, `E5 H g q i x` — the left sides of (4) and (5) at `x`, with the signs of the print. The derivatives by
  the `g^{μν}` and `g^{μν}_α` are those along the symmetric directions (`dFg`, `dFd` of `Defs51`).
* `dMg M g q μ ν x` — `∂𝔐/∂g^{μν}` at `x`, the right side of (7), in the same convention.
* `E8 M g q i x` — the left side of (8) at `x`.
* `addGM κ lam M` — (6) after the partial integration, `ℌ* = 𝔊* + 𝔐`, with `𝔊* = GsG κ lam`.
* `actionDiffH H g q h η ε` — the integral over `ℝ⁴` of the change of `ℌ*` when the `g^{μν}` are replaced by
  `g^{μν} + ε h^{μν}` and, with the same `ε`, the `q_(ϱ)` by `q_(ϱ) + ε η_ϱ`.

No definition assumes regularity, compact support or symmetry; `Statements51d` does.
-/

namespace Einstein1916.Hamilton

open Matrix Finset MeasureTheory
open Einstein1915.Nov4 (Pt pd)
open Einstein1916.Grundlage (gup)
open Einstein1918.Energiesatz (GsG gupd)

/-- The arguments of `ℌ*`: `g^{μν}`, `g^{μν}_σ`, `q_(ϱ)`, `q_(ϱ)α`. -/
abbrev JetH (m : ℕ) :=
  (Fin 4 → Fin 4 → ℝ) × (Fin 4 → Fin 4 → Fin 4 → ℝ) × (Fin m → ℝ) × (Fin 4 → Fin m → ℝ)

/-- The arguments of `𝔐`: `g^{μν}`, `q_(ϱ)`, `q_(ϱ)α`. -/
abbrev JetM (m : ℕ) := (Fin 4 → Fin 4 → ℝ) × (Fin m → ℝ) × (Fin 4 → Fin m → ℝ)

/-- `ℌ*` as a function on `JetH m`. -/
def ofJetH {m : ℕ}
    (H : Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → ℝ) → (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ)
    (p : JetH m) : ℝ :=
  H (Matrix.of p.1) p.2.1 p.2.2.1 p.2.2.2

/-- `𝔐` as a function on `JetM m`. -/
def ofJetM {m : ℕ} (M : Matrix (Fin 4) (Fin 4) ℝ → (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ) (p : JetM m) : ℝ :=
  M (Matrix.of p.1) p.2.1 p.2.2

/-- The arguments of `ℌ*` at `x` for the fields `g`, `q`. -/
noncomputable def jetH {m : ℕ} (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (q : Pt → Fin m → ℝ) (x : Pt) : JetH m :=
  (fun μ ν => gup (g x) μ ν, gupd g x, q x, jetQ q x)

/-- The arguments of `𝔐` at `x` for the fields `g`, `q`. -/
noncomputable def jetM {m : ℕ} (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (q : Pt → Fin m → ℝ) (x : Pt) : JetM m :=
  (fun μ ν => gup (g x) μ ν, q x, jetQ q x)

/-- The left side of (4), p. 1112, "∂/∂x_α (∂ℌ*/∂g^{μν}_α) − ∂ℌ*/∂g^{μν}", at `x`, summed over α. -/
noncomputable def E4 {m : ℕ}
    (H : Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → ℝ) → (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ)
    (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (q : Pt → Fin m → ℝ) (μ ν : Fin 4) (x : Pt) : ℝ :=
  ∑ α, pd (fun z => dFd (fun G D => H G D (q z) (jetQ q z)) (gup (g z)) (gupd g z) μ ν α) α x
    - dFg (fun G D => H G D (q x) (jetQ q x)) (gup (g x)) (gupd g x) μ ν

/-- The left side of (5), p. 1112, "∂/∂x_α (∂ℌ*/∂q_(ϱ)α) − ∂ℌ*/∂q_(ϱ)", at `x`, summed over α. -/
noncomputable def E5 {m : ℕ}
    (H : Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → ℝ) → (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ)
    (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (q : Pt → Fin m → ℝ) (i : Fin m) (x : Pt) : ℝ :=
  ∑ α, pd (fun z => dLdq (H (gup (g z)) (gupd g z)) (q z) (jetQ q z) i α) α x
    - dLq (H (gup (g x)) (gupd g x)) (q x) (jetQ q x) i

/-- The right side of (7), p. 1113, "∂𝔐/∂g^{μν}", at `x` (`𝔐` has no argument `g^{μν}_σ`; the 0 is a placeholder). -/
noncomputable def dMg {m : ℕ} (M : Matrix (Fin 4) (Fin 4) ℝ → (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ)
    (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (q : Pt → Fin m → ℝ) (μ ν : Fin 4) (x : Pt) : ℝ :=
  dFg (fun G _ => M G (q x) (jetQ q x)) (gup (g x)) 0 μ ν

/-- The left side of (8), p. 1113, "∂/∂x_α (∂𝔐/∂q_(ϱ)α) − ∂𝔐/∂q_(ϱ)", at `x`, summed over α. -/
noncomputable def E8 {m : ℕ} (M : Matrix (Fin 4) (Fin 4) ℝ → (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ)
    (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (q : Pt → Fin m → ℝ) (i : Fin m) (x : Pt) : ℝ :=
  ∑ α, pd (fun z => dLdq (M (gup (g z))) (q z) (jetQ q z) i α) α x - dLq (M (gup (g x))) (q x) (jetQ q x) i

/-- `ℌ* = 𝔊* + 𝔐`, from (6), p. 1112, "ℌ = 𝔊 + 𝔐", and p. 1113, "Dabei steht 𝔊* zu 𝔊 in derselben Beziehung wie ℌ* zu
ℌ". -/
noncomputable def addGM {m : ℕ} (κ lam : ℝ)
    (M : Matrix (Fin 4) (Fin 4) ℝ → (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → ℝ) → (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ :=
  fun G D q dq => GsG κ lam G D + M G q dq

/-- `∫ (ℌ*(g^{..} + ε h, ∂g^{..} + ε ∂h, q + ε η, ∂q + ε ∂η) − ℌ*(g^{..}, ∂g^{..}, q, ∂q)) dτ`; compact support of `h` and
`η` is a hypothesis of the statements. -/
noncomputable def actionDiffH {m : ℕ}
    (H : Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → ℝ) → (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ)
    (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (q : Pt → Fin m → ℝ)
    (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ) (ε : ℝ) : ℝ :=
  ∫ x, (H (gup (g x) + ε • h x) (gupd g x + ε • jetU h x) (q x + ε • η x) (jetQ q x + ε • jetQ η x)
    - H (gup (g x)) (gupd g x) (q x) (jetQ q x))

end Einstein1916.Hamilton
