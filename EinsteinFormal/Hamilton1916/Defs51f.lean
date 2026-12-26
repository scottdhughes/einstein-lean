import EinsteinFormal.Hamilton1916.Defs51e
import EinsteinFormal.Nov1915.Defs6

/-!
# Definitions: the invariants linear in the second derivatives (1916 *Hamilton*), leg 51f

A. Einstein, *Hamiltonsches Prinzip und allgemeine Relativitätstheorie*, Sitzungsberichte 1916, p. 1113.

* `Lor G`: `G = Aᵀ diag(−1, −1, −1, 1) A` for an invertible `A`.
* `Glin a r g y`: the value at `y`, for the field `g`, of `G = Σ a^{στ}_{μν} g^{μν}_στ + r`, where the coefficients `a`
  depend on the `g^{μν}` only and `r` on the `g^{μν}` and the `g^{μν}_σ`. Nothing is supposed of the functions `a` and `r`.
* `InvOn K a r`: `G` is an invariant for arbitrary substitutions, tested on the fields `Fld 2 g U` whose matrices on `U` all lie
  in `K`.
-/

namespace Einstein1916.Hamilton

open Matrix Finset
open Einstein1915.Nov4 (Pt)
open Einstein1915.Nov11 (jac gpull)
open Einstein1916.Grundlage (gup flatMetric)
open Einstein1918.Energiesatz (gupd)

/-- `G = Aᵀ diag(−1, −1, −1, 1) A` with `|A| ≠ 0`. -/
def Lor (G : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  ∃ A : Matrix (Fin 4) (Fin 4) ℝ, A.det ≠ 0 ∧ G = A.transpose * flatMetric 0 * A

/-- `Σ a^{στ}_{μν}(g^{..}) g^{μν}_στ + r(g^{..}, g^{..}_σ)` for the field `g` at `y`. -/
noncomputable def Glin (a : Matrix (Fin 4) (Fin 4) ℝ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (r : Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → ℝ) → ℝ) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (y : Pt) : ℝ :=
  ∑ σ, ∑ τ, ∑ μ, ∑ ν, a (gup (g y)) σ τ μ ν * jetUU (fun z => gup (g z)) y σ τ μ ν + r (gup (g y)) (gupd g y)

/-- `Glin a r` has the same value in the coordinates `x = φ(x')` and `x'`, for every field `g` (`Fld 2 g U`) with matrices in `K` on
`U` and every substitution `φ` that maps an open `V` into `U` and is C³ on `V` with a determinant that is nowhere 0 on `V`. -/
def InvOn (K : Matrix (Fin 4) (Fin 4) ℝ → Prop) (a : Matrix (Fin 4) (Fin 4) ℝ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (r : Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → ℝ) → ℝ) : Prop :=
  ∀ (U V : Set Pt) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (φ : Pt → Pt), Fld 2 g U → (∀ z ∈ U, K (g z)) → IsOpen V →
    (∀ y ∈ V, φ y ∈ U) → (∀ i, ContDiffOn ℝ 3 (fun z => φ z i) V) → (∀ y ∈ V, (jac φ y).det ≠ 0) →
    ∀ y ∈ V, Glin a r (gpull g φ) y = Glin a r g (φ y)

end Einstein1916.Hamilton
