import EinsteinFormal.Hamilton1916.Defs51b

/-!
# Definitions: the variational principle as an integral (1916 *Hamilton*), leg 51c

A. Einstein, *Hamiltonsches Prinzip und allgemeine Relativitätstheorie*, Sitzungsberichte 1916,
pp. 1111–1113, equations (1a), (4), (5) and (7), with Lebesgue integrals over `ℝ⁴` and variations of compact support:

* `jetQ q x α i` — the derivative `∂q_i / ∂x_α` of a field `q : Pt → Fin m → ℝ`.
* `dLq L q dq i` and `dLdq L q dq i α` — partial derivatives `∂L / ∂q_i` and `∂L / ∂q_{i,α}`.
* `eulerLagrange L q i x` — the Euler–Lagrange expression `∂L/∂q_i − ∑_α ∂_α (∂L/∂q_{i,α})`
  that is minus the left side of equations (4) and (5) of p. 1112.
* `actionDiffQ L q η ε` — the integral over `Pt = ℝ⁴` of the change of `L` when `(q, ∂q)` is replaced by
  `(q + ε η, ∂q + ε ∂η)`.
* `actionDiffGstar κ lam g h ε` — the integral of the change of `𝔊*` when `(g^{μν}, ∂g^{μν})` is replaced by
  `(g^{μν} + ε h, ∂g^{μν} + ε ∂h)`.

Neither definition assumes regularity, compact support or symmetry; `Statements51c` does.
-/

namespace Einstein1916.Hamilton

open Matrix Finset MeasureTheory
open Einstein1915.Nov4 (Pt pd)
open Einstein1916.Grundlage (gup)
open Einstein1918.Energiesatz (GsG gupd)

/-- The derivative `∂q_i / ∂x_α` of a field `q : Pt → Fin m → ℝ`. -/
noncomputable def jetQ {m : ℕ} (q : Pt → Fin m → ℝ) (x : Pt) : Fin 4 → Fin m → ℝ :=
  fun α i => pd (fun z => q z i) α x

/-- Basis direction in `(Fin 4 → Fin m → ℝ)` for slot `(α, i)`. -/
def dirQ {m : ℕ} (α : Fin 4) (i : Fin m) : Fin 4 → Fin m → ℝ :=
  fun c j => if c = α ∧ j = i then 1 else 0

/-- Partial derivative `∂L / ∂q_i` at `(q, dq)`. -/
noncomputable def dLq {m : ℕ} (L : (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ)
    (q : Fin m → ℝ) (dq : Fin 4 → Fin m → ℝ) (i : Fin m) : ℝ :=
  deriv (fun ε : ℝ => L (q + ε • Pi.single i (1 : ℝ)) dq) 0

/-- Partial derivative `∂L / ∂q_{i,α}` at `(q, dq)`. -/
noncomputable def dLdq {m : ℕ} (L : (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ)
    (q : Fin m → ℝ) (dq : Fin 4 → Fin m → ℝ) (i : Fin m) (α : Fin 4) : ℝ :=
  deriv (fun ε : ℝ => L q (dq + ε • dirQ α i)) 0

/-- The Euler–Lagrange expression `∂L/∂q_i − ∑_α ∂/∂x_α (∂L/∂q_{i,α})` at `x`: minus the left side of (4), (5). -/
noncomputable def eulerLagrange {m : ℕ} (L : (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ)
    (q : Pt → Fin m → ℝ) (i : Fin m) (x : Pt) : ℝ :=
  dLq L (q x) (jetQ q x) i - ∑ α, pd (fun z => dLdq L (q z) (jetQ q z) i α) α x

/-- `∫ (L(q + ε η, ∂q + ε ∂η) − L(q, ∂q)) dτ`; compact support of `η` is a hypothesis of the statements. -/
noncomputable def actionDiffQ {m : ℕ} (L : (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ)
    (q η : Pt → Fin m → ℝ) (ε : ℝ) : ℝ :=
  ∫ x, (L (q x + ε • η x) (jetQ q x + ε • jetQ η x) - L (q x) (jetQ q x))

/-- `∫ (𝔊*(g^{..} + ε h, ∂g^{..} + ε ∂h) − 𝔊*(g^{..}, ∂g^{..})) dτ`; compact support of `h` is a hypothesis of the statements. -/
noncomputable def actionDiffGstar (κ lam : ℝ) (g h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (ε : ℝ) : ℝ :=
  ∫ x, (GsG κ lam (gup (g x) + ε • h x) (gupd g x + ε • jetU h x) - GsG κ lam (gup (g x)) (gupd g x))

end Einstein1916.Hamilton
