import EinsteinFormal.Hamilton1916.Defs51f

/-!
# Definitions for leg 51g: the action of an invariant linear in the second derivatives (1916 *Hamilton*, pp. 1111–1113)
-/

namespace Einstein1916.Hamilton

open MeasureTheory
open Einstein1915.Nov4 (Pt)
open Einstein1916.Grundlage (gup sqrtg)

/-- `∫_Ω (√−g G + 𝔐) dτ` for the fields `g^{μν} + ε h^{μν}`, `q_(ϱ) + ε η_ϱ`, with `G = Glin a r` formed from the varied field. -/
noncomputable def actionI {m : ℕ} (a : Matrix (Fin 4) (Fin 4) ℝ → Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ)
    (r : Matrix (Fin 4) (Fin 4) ℝ → (Fin 4 → Fin 4 → Fin 4 → ℝ) → ℝ)
    (M : Matrix (Fin 4) (Fin 4) ℝ → (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ)
    (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (q : Pt → Fin m → ℝ)
    (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ) (Ω : Set Pt) (ε : ℝ) : ℝ :=
  ∫ x in Ω, (sqrtg (gvar g h ε) x * Glin a r (gvar g h ε) x + M (gup (g x) + ε • h x) (q x + ε • η x) (jetQ q x + ε • jetQ η x))

end Einstein1916.Hamilton
