import EinsteinFormal.Hamilton1916.Defs51g

/-!
# Statements: the field equations (7), (8) for the invariants of p. 1113 (1916 *Hamilton*, pp. 1111–1113), leg 51g

A. Einstein, *Hamiltonsches Prinzip und allgemeine Relativitätstheorie*, Sitzungsberichte 1916, pp. 1111–1113.

`EqInvariantAction` joins legs 51e and 51f. Leg 51f: a `G` that is linear in the `g^{μν}_στ`, with coefficients that depend on the
`g^{μν}` only, up to a term in the `g^{μν}` and `g^{μν}_σ`, and that is invariant for arbitrary substitutions, is `c · Gsc + d` for the
fields of the signature of diag(−1, −1, −1, 1). Leg 51e: the variational principle (1) for
`𝔊 = Gdens κ lam`, the density of the curvature scalar. Here (1) is taken for `ℌ = √−g G + 𝔐` with any such `G`, formed from the varied
field itself. If `c ≠ 0`, it holds if and only if (7) and (8) do, with the `𝔊*` of the curvature scalar, `κ = −1/c` and
`lam = −d/(2c)`.

Equality of `G` and `c · Gsc + d` for the given field alone would not give this, since the variation compares neighbouring fields. For small
`ε` the varied field has the signature of diag(−1, −1, −1, 1) at every point of `Ω`, with one bound on `ε` for all of them, so that leg 51f
applies to it too.

The region, the fields, `𝔐` and the variations are those of leg 51e, and the `g_μν` have at every point of `U` the signature of
diag(−1, −1, −1, 1) (`Lor`), as in leg 51f. The statement is a `Prop`, proved in `EinsteinFormal.Hamilton1916.Proofs51g`.

Not stated here: what the variational principle gives for `c = 0`, where `√−g G = d √−g` (leg 51h; the constants `c`, `d` are stated
for that case too); `𝔊*` for the coefficients `a`, `r` themselves (it can differ from that of the curvature scalar by a divergence,
leg 51e); the other signature; other numbers of dimensions.
-/

namespace Einstein1916.Hamilton

open Matrix Finset MeasureTheory Filter Topology
open Einstein1915.Nov4 (Pt)
open Einstein1916.Grundlage (gup sqrtg flatMetric)

/-- (1), (6), (7), (8), pp. 1111–1113, with p. 1113, "Ferner folgt, daß G (bis auf einen konstanten Faktor) gleich dem Skalar des
Riemannschen Tensors der Krümmung sein muß": for every invariant `G = Glin a r` there are constants `c`, `d`, with `d = 0` if `G` is 0
for the constant field diag(−1, −1, −1, 1), such that (i) `G = c · Gsc + d` for all fields of that signature, and (ii) if `c ≠ 0`, for every
variation of p. 1112 the integral `∫_Ω (√−g G + 𝔐) dτ` exists for small `ε`, has at `ε = 0` the derivative
`−∫_Ω (Σ (E7 − ∂𝔐/∂g^{μν}) h^{μν} + Σ E8 η_ϱ)` with `E7` formed for `κ = −1/c`, `lam = −d/(2c)`, and this derivative vanishes for all
of them if and only if (7) and (8) hold in `Ω`. -/
def EqInvariantAction : Prop :=
  ∀ a r, InvOn Lor a r → ∃ c d : ℝ, (Glin a r flatMetric 0 = 0 → d = 0) ∧
    (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt), Fld 2 g U → (∀ z ∈ U, Lor (g z)) →
      ∀ x ∈ U, Glin a r g x = c * Gsc g x + d) ∧
    (c ≠ 0 → ∀ (m : ℕ) (M : Matrix (Fin 4) (Fin 4) ℝ → (Fin m → ℝ) → (Fin 4 → Fin m → ℝ) → ℝ)
      (O : Set (JetM m)) (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (q : Pt → Fin m → ℝ) (U Ω : Set Pt),
      IsOpen O → ContDiffOn ℝ 2 (ofJetM M) O → Fld 2 g U → (∀ z ∈ U, Lor (g z)) → ContDiffOn ℝ 2 q U →
      (∀ x ∈ U, jetM g q x ∈ O) → IsOpen Ω → Bornology.IsBounded Ω → closure Ω ⊆ U →
      (∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ), VarBd h η Ω →
        (∀ᶠ ε in 𝓝 (0 : ℝ), IntegrableOn (fun x => sqrtg (gvar g h ε) x * Glin a r (gvar g h ε) x
          + M (gup (g x) + ε • h x) (q x + ε • η x) (jetQ q x + ε • jetQ η x)) Ω) ∧
        HasDerivAt (actionI a r M g q h η Ω)
          (-∫ x in Ω, (∑ μ, ∑ ν, (E7 (-1 / c) (-d / (2 * c)) g μ ν x - dMg M g q μ ν x) * h x μ ν
            + ∑ i, E8 M g q i x * η x i)) 0) ∧
      ((∀ (h : Pt → Matrix (Fin 4) (Fin 4) ℝ) (η : Pt → Fin m → ℝ), VarBd h η Ω →
          deriv (actionI a r M g q h η Ω) 0 = 0) ↔
        (∀ x ∈ Ω, ∀ μ ν, E7 (-1 / c) (-d / (2 * c)) g μ ν x = dMg M g q μ ν x) ∧ (∀ x ∈ Ω, ∀ i, E8 M g q i x = 0)))

end Einstein1916.Hamilton
