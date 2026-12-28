import EinsteinFormal.Hamilton1916.Defs51g

/-!
# Statements: the variational principle for every invariant of p. 1113, the factor 0 included (1916 *Hamilton*), leg 51h

A. Einstein, *Hamiltonsches Prinzip und allgemeine Relativitätstheorie*, Sitzungsberichte 1916, pp. 1111–1113.

The invariants `G` of leg 51f are `c · Gsc + d`. Leg 51g has the field equations of `∫(√−g G + 𝔐) dτ` for `c ≠ 0`, written with
`κ = −1/c`, `lam = −d/(2c)`. `EqInvariantActionAll` has them for every `c`, without a division by `c`: the variational principle (1)
holds if and only if
`−c (∂/∂x_α (∂𝔊*/∂g^{μν}_α) − ∂𝔊*/∂g^{μν}) + ½ d √−g g_μν = ∂𝔐/∂g^{μν}` and (8) hold in `Ω`, with the paper's `𝔊*` (`κ = 1`,
`lam = 0`: `E7 1 0`). For `c = −1`, `d = 0` the first is (7). For `c = 0` it is `½ d √−g g_μν = ∂𝔐/∂g^{μν}`, which contains no
derivative of the `g_μν`.

The paper has neither the case `c = 0` nor a constant `d`: unprinted. The region, the fields, `𝔐`, the variations and the signature
(`Lor`) are those of leg 51g. The statement is a `Prop`, proved in `EinsteinFormal.Hamilton1916.Proofs51h`.

Not stated here: the other signature; other numbers of dimensions.
-/

namespace Einstein1916.Hamilton

open Matrix Finset MeasureTheory Filter Topology
open Einstein1915.Nov4 (Pt)
open Einstein1916.Grundlage (gup sqrtg flatMetric)

/-- For every invariant `G = Glin a r` of p. 1113 there are constants `c`, `d`, with `d = 0` if `G` is 0 for the constant field
diag(−1, −1, −1, 1), such that (i) `G = c · Gsc + d` for all fields of that signature, and (ii), whatever `c` is, for every variation of
p. 1112 the integral `∫_Ω (√−g G + 𝔐) dτ` exists for small `ε`, has at `ε = 0` the derivative
`−∫_Ω (Σ (−c E7 + ½ d √−g g_μν − ∂𝔐/∂g^{μν}) h^{μν} + Σ E8 η_ϱ)` with `E7` formed for `κ = 1`, `lam = 0`, and this derivative vanishes for
all of them if and only if `−c E7 + ½ d √−g g_μν = ∂𝔐/∂g^{μν}` and (8) hold in `Ω`. -/
def EqInvariantActionAll : Prop :=
  ∀ a r, InvOn Lor a r → ∃ c d : ℝ, (Glin a r flatMetric 0 = 0 → d = 0) ∧
    (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt), Fld 2 g U → (∀ z ∈ U, Lor (g z)) →
      ∀ x ∈ U, Glin a r g x = c * Gsc g x + d) ∧
    ∀ (m : ℕ) (M : Matrix (Fin 4) (Fin 4) ℝ → (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ)
      (O : Set (JetM m)) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (q : Pt → Fin m → ℝ) (U Ω : Set Pt),
      IsOpen O → ContDiffOn ℝ 2 (ofJetM M) O → Fld 2 g U → (∀ z ∈ U, Lor (g z)) → ContDiffOn ℝ 2 q U →
      (∀ x ∈ U, jetM g q x ∈ O) → IsOpen Ω → Bornology.IsBounded Ω → closure Ω ⊆ U →
      (∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ), VarBd h η Ω →
        (∀ᶠ ε in 𝓝 (0 : ℝ), IntegrableOn (fun x => sqrtg (gvar g h ε) x * Glin a r (gvar g h ε) x
          + M (gup (g x) + ε • h x) (q x + ε • η x) (jetQ q x + ε • jetQ η x)) Ω) ∧
        HasDerivAt (actionI a r M g q h η Ω)
          (-∫ x in Ω, (∑ μ, ∑ ν, (-c * E7 1 0 g μ ν x + d / 2 * (sqrtg g x * g x μ ν) - dMg M g q μ ν x) * h x μ ν
            + ∑ i, E8 M g q i x * η x i)) 0) ∧
      ((∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ), VarBd h η Ω →
          deriv (actionI a r M g q h η Ω) 0 = 0) ↔
        (∀ x ∈ Ω, ∀ μ ν, -c * E7 1 0 g μ ν x + d / 2 * (sqrtg g x * g x μ ν) = dMg M g q μ ν x) ∧
          (∀ x ∈ Ω, ∀ i, E8 M g q i x = 0))

end Einstein1916.Hamilton
