import EinsteinFormal.Hamilton1916.Defs51f

/-!
# Statements: the scalar of the Riemann tensor as the only invariant (1916 *Hamilton*), leg 51f

A. Einstein, *Hamiltonsches Prinzip und allgemeine Relativitätstheorie*, Sitzungsberichte 1916, p. 1113.

`EqScalarUnique`: for fields with the signature of diag(−1, −1, −1, 1), a `G` that is linear in the `g^{μν}_στ`, with coefficients
that depend on the `g^{μν}` only, and invariant for arbitrary substitutions, is `c · Gsc + d` with two constants, `Gsc` the
scalar of the Riemann tensor; and every `c · Gsc + d` is such a `G`. If `G` is 0 for constant `g_μν`, then `d = 0`, and `G` is the
scalar up to a constant factor.

How the page is read:

* The linearity is supposed of `ℌ` on p. 1112; here it is supposed of `G`. "Linear" allows a part without the `g^{μν}_στ`, which
  the scalar itself has. With this reading an additive constant `d` has all the
  properties asked for. In `𝔊` it gives the term `d √−g`.
* In (i) and (iii) the `g_μν` have at every point of `U` the signature of diag(−1, −1, −1, 1) (`Lor`). With g < 0 alone (`Fld`) the signature of
  diag(1, 1, 1, −1) is admitted too, and no single pair of constants need serve both: (iv).
* The substitutions are C³ on an open set, with a determinant that is nowhere 0 there; it can be negative.

Nothing is supposed of the coefficients or of the rest as functions, not even continuity. The classical
theorem is known: W. Pauli, *Theory of Relativity*, § 17, states that the scalar is, apart from a constant factor, the only invariant
that contains only the `g_μν` and their first and second derivatives and is linear in the latter, and refers to Vermeil and Weyl.
H. Weyl, *Space–Time–Matter* (1922), Appendix II, pp. 315–317, proves it for a definite metric, with the additive constant, in his (*);
his coefficients can depend on the first derivatives too, and he says that another index of inertia needs a slight modification.

The consequence for the variational principle and for (7), (8) is leg 51g (for `c = −1/κ`, `d = 2 lam/κ`, `κ ≠ 0`, the
`𝔊 = √−g G` is the `Gdens κ lam` of `EqHamiltonCurvature`). Not stated here: other numbers of dimensions.
-/

namespace Einstein1916.Hamilton

open Einstein1915.Nov4 (Pt)
open Einstein1916.Grundlage (flatMetric)

/-- p. 1113: "Ferner folgt, daß G (bis auf einen konstanten Faktor) gleich dem Skalar des Riemannschen Tensors der Krümmung sein
muß; denn es gibt keine andere Invariante von den für G geforderten Eigenschaften".
(i) An invariant `Glin a r` is `c · Gsc + d`, with the same `c` and `d` for all fields that satisfy `Fld 2` and `Lor` on `U` and
all points of `U`; and `d = 0` if it is 0 for the constant field diag(−1, −1, −1, 1).
(ii) Every `c · Gsc + d` is an invariant of this form, with one choice of `a` and `r` for all fields `Fld 2`.
(iii) `c` and `d` are determined; so a constant `d ≠ 0` is no multiple of `Gsc`.
(iv) For the fields with g < 0, both signatures admitted, there is an invariant of this form that is not `c · Gsc + d` with one
pair of constants for both. -/
def EqScalarUnique : Prop :=
  (∀ a r, InvOn Lor a r → ∃ c d : ℝ, (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt), Fld 2 g U → (∀ z ∈ U, Lor (g z)) →
    ∀ x ∈ U, Glin a r g x = c * Gsc g x + d) ∧ (Glin a r flatMetric 0 = 0 → d = 0)) ∧
  (∀ c d : ℝ, ∃ a r, InvOn (fun _ => True) a r ∧ ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt), Fld 2 g U →
    ∀ x ∈ U, Glin a r g x = c * Gsc g x + d) ∧
  (∀ c d c' d' : ℝ, (∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt), Fld 2 g U → (∀ z ∈ U, Lor (g z)) →
    ∀ x ∈ U, c * Gsc g x + d = c' * Gsc g x + d') → c = c' ∧ d = d') ∧
  ∃ a r, InvOn (fun _ => True) a r ∧ ¬ ∃ c d : ℝ, ∀ (g : Pt → Matrix (Fin 4) (Fin 4) ℝ) (U : Set Pt), Fld 2 g U →
    ∀ x ∈ U, Glin a r g x = c * Gsc g x + d

end Einstein1916.Hamilton
