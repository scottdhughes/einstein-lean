import EinsteinFormal.EPR1935.Defs69

/-!
# Statements for Einstein–Podolsky–Rosen (1935), Bell (1964), CHSH (1969), and Tsirelson (1980), leg 69

Strictly proof-isolated statement file (imports only `Defs69`). Each statement is a `Prop`, proved in `Proofs69`:

* `EqEPRSingletCorrelations`: exact two-qubit spin-singlet structure underlying the EPR–Bohm argument:
  (1) unit normalization `∑ i, psiSinglet i ^ 2 = 1`;
  (2) each directional spin observable `pauliDir θ` is symmetric (`(pauliDir θ)ᵀ = pauliDir θ`) and involutive
      (`pauliDir θ * pauliDir θ = 1`, eigenvalues `±1`);
  (3) the quantum correlation `singletCorr a b = −Real.cos (a − b)`, Bell's (3), p. 196 (hence rotationally invariant:
      `singletCorr (a + φ) (b + φ) = singletCorr a b`);
  (4) perfect anti-correlation (`singletCorr θ θ = −1`, `singletCorr θ (θ + π) = 1`; Bell's (8), p. 197) and
      vanishing single-qubit
      marginals (`singletExpect (kron2 (pauliDir a) id2) = 0`, `singletExpect (kron2 id2 (pauliDir b)) = 0`).
* `EqBellCHSHBound`: measure-theoretic Bell (1964) and CHSH (1969) local hidden-variable inequalities:
  (1) pointwise CHSH bound: `|x y − x y' + x' y + x' y'| ≤ 2` for all `|x|, |x'|, |y|, |y'| ≤ 1`;
  (2) for ANY probability space `(Ω, μ)` (`IsProbabilityMeasure μ`) and ANY measurable local response functions
      `A, B : ℝ → Ω → ℝ` bounded by `|A θ ω| ≤ 1`, `|B θ ω| ≤ 1`,
      `|chshVal (lhvCorr μ A B) a a' b b'| ≤ 2`;
  (3) original Bell (1964) 3-angle inequality: if `B θ ω = −A θ ω` (perfect anti-correlation), then
      `|lhvCorr μ A B a b − lhvCorr μ A B a c| ≤ 1 + lhvCorr μ A B b c`.
* `EqBellViolationAndTsirelson`: Bell's theorem (impossibility of local hidden variables) and the singlet's
  `2 √2` bound:
  (1) explicit CHSH violation by the singlet (Bohm's 1951 spin version of the EPR state) at `(0, π/2, π/4, 3π/4)`:
      `|chshVal singletCorr 0 (π/2) (π/4) (3*π/4)| = 2 * √2` and `2 < 2 * √2`;
  (2) violation of Bell's (1964) three-setting inequality at `(0, π/3, 2π/3)` (Bell's own example, p. 199,
      takes `a·c = 0`, `a·b = b·c = 1/√2`):
      `1 + singletCorr (π/3) (2*π/3) < |singletCorr 0 (π/3) − singletCorr 0 (2*π/3)|`;
  (3) Bell's no-go theorem: NO probability space `(Ω, μ)` and measurable bounded local response functions
      `A, B : ℝ → Ω → ℝ` (`|A θ ω| ≤ 1`, `|B θ ω| ≤ 1`) can reproduce `singletCorr`;
  (4) the `2 √2` bound on the singlet's CHSH value (singlet case of Tsirelson 1980): for ALL angles `a, a', b, b' : ℝ`,
      `|chshVal singletCorr a a' b b'| ≤ 2 * √2`.
-/

namespace Einstein1935.EPR

open Matrix Finset MeasureTheory

/-- Spin-½ singlet correlations (Bohm's 1951 spin version of the EPR state). In print: `singletCorr a b = −cos (a − b)`
is Bell's (1964) (3), p. 196, the negative scalar product of the two directions, here in one plane; it contains the
rotational invariance. The values `−1` at equal and `+1` at opposite directions are his (8), p. 197. That `pauliDir θ`
is symmetric with square 1 is how Cirel'son (1980), p. 94, has the spin components: the Hermitian operators of square
`𝟙` of his Theorem 1 (2), (3), which for two settings "can be interpreted as spin components along two different
directions". The vanishing single-particle means are, for results `±1`, what Bohm (1951), p. 617, says of `σ_z`, that
the two results are equally probable; he carries it over to `σ_x`, p. 618, and has the same form of the state for an
arbitrary component, p. 621. Unprinted: the normalization. -/
def EqEPRSingletCorrelations : Prop :=
  (∑ i : Fin 4, psiSinglet i ^ 2 = 1) ∧
  (∀ θ : ℝ, (pauliDir θ)ᵀ = pauliDir θ ∧ pauliDir θ * pauliDir θ = 1) ∧
  (∀ a b : ℝ, singletCorr a b = -Real.cos (a - b)) ∧
  (∀ a b φ : ℝ, singletCorr (a + φ) (b + φ) = singletCorr a b) ∧
  (∀ θ : ℝ, singletCorr θ θ = -1 ∧ singletCorr θ (θ + Real.pi) = 1) ∧
  (∀ a : ℝ, singletExpect (kron2 (pauliDir a) id2) = 0 ∧ singletExpect (kron2 id2 (pauliDir a)) = 0)

/-- Measure-theoretic Bell (1964) and CHSH (1969) local hidden-variable inequalities over an arbitrary
probability space `(Ω, μ)`, for responses in `[−1, 1]` (in both papers the results are `±1`; Bell's averaged ones, (20),
p. 198, are bounded by 1). In print: the three-angle inequality is Bell's (15), p. 198, under his (13), p. 197; the
pointwise bound (1) is the case of numbers of Cirel'son's (1980) display for commuting operators, p. 94; and
`|chshVal| ≤ 2` for the averages is Clauser–Horne–Shimony–Holt's (1a), p. 881,
`|P(a, b) − P(a, c)| ≤ 2 − P(b′, b) − P(b′, c)`, there for a pair with `P(b′, b) = 1 − δ`, `0 ≤ δ ≤ 1` (their `b′`, `c`
are `a'`, `b'` here), here without that condition and with the modulus of the whole sum. -/
def EqBellCHSHBound : Prop :=
  (∀ x x' y y' : ℝ, |x| ≤ 1 → |x'| ≤ 1 → |y| ≤ 1 → |y'| ≤ 1 →
    |x * y - x * y' + x' * y + x' * y'| ≤ 2) ∧
  (∀ (Ω : Type) [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
      (A B : ℝ → Ω → ℝ),
    (∀ θ, Measurable (A θ)) → (∀ θ, Measurable (B θ)) →
    (∀ θ ω, |A θ ω| ≤ 1) → (∀ θ ω, |B θ ω| ≤ 1) →
    (∀ a a' b b' : ℝ, |chshVal (lhvCorr μ A B) a a' b b'| ≤ 2) ∧
    ((∀ θ ω, B θ ω = -A θ ω) →
      ∀ a b c : ℝ, |lhvCorr μ A B a b - lhvCorr μ A B a c| ≤ 1 + lhvCorr μ A B b c))

/-- Bell's theorem (quantum violation of CHSH and Bell's 3-angle inequality, non-existence of any local
hidden-variable model reproducing `singletCorr`) and the exact `2 √2` bound on the singlet's CHSH value (singlet case
of Tsirelson 1980). In print:
(1) that `2√2` is obtained for a suitable choice of directions and state, against 2 in the classical case, Cirel'son
    (1980), p. 94; the singlet and the angles are added here;
(2) that under his (15) the correlation cannot equal the quantum mechanical value (3), Bell (1964), p. 198; the angles
    are added here (his example, p. 199, is for his (22), at other angles);
(3) Bell's result, pp. 196 and 199, there for responses `±1` and all directions in space, here for responses in
    `[−1, 1]` and the directions of one plane;
(4) Cirel'son's `c₁₁ + c₁₂ + c₂₁ − c₂₂ ≤ 2√2`, p. 94, for arbitrary observables, here for the singlet and directions of
    one plane; with `−A₁, −A₂` for `A₁, A₂` it gives the lower side. -/
def EqBellViolationAndTsirelson : Prop :=
  |chshVal singletCorr 0 (Real.pi / 2) (Real.pi / 4) (3 * Real.pi / 4)| = 2 * Real.sqrt 2 ∧
  2 < 2 * Real.sqrt 2 ∧
  1 + singletCorr (Real.pi / 3) (2 * Real.pi / 3) <
    |singletCorr 0 (Real.pi / 3) - singletCorr 0 (2 * Real.pi / 3)| ∧
  (¬ ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (A B : ℝ → Ω → ℝ),
    (∀ θ, Measurable (A θ)) ∧ (∀ θ, Measurable (B θ)) ∧
    (∀ θ ω, |A θ ω| ≤ 1) ∧ (∀ θ ω, |B θ ω| ≤ 1) ∧
    (∀ a b : ℝ, lhvCorr μ A B a b = singletCorr a b)) ∧
  (∀ a a' b b' : ℝ, |chshVal singletCorr a a' b b'| ≤ 2 * Real.sqrt 2)

end Einstein1935.EPR
