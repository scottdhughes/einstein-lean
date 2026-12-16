import EinsteinFormal.ReissnerNordstrom1916.Defs66

/-!
# Statements toward Birkhoff's theorem (1923) and for Reissner–Nordström (1916/1918), leg 66

Strictly proof-isolated statement file (imports only `Defs66`). Each statement is a `Prop`, proved in `Proofs66`:

* `EqBirkhoffTheorem`: vacuum reduction in the setting of the Jebsen (1921) / Birkhoff (1923) theorem: for a
  `C²` time-dependent metric of the diagonal areal-radius form `gSphDyn A B` (`A > 0, B > 0`) on a
  connected product domain `(r₁, r₂) × (t₁, t₂)` (`0 < r₁ < r₂`) satisfying the vacuum Einstein field equations
  `einsteinTensor (gSphDyn A B) x μ ν = 0`, there exist a constant `α : ℝ` and a function `f : ℝ → ℝ`, positive
  on `(t₁, t₂)`, such that on `(r₁, r₂) × (t₁, t₂)`:
  `B r t = 1 − α / r` (independent of `t`) and `A r t = f t * (1 − α / r)`.
  Moreover, `gSphDyn A B = Jᵀ (gSchw α) J` pointwise with `J = diag(1, 1, 1, √(f t))` (the Jacobian of a time
  reparameterization `dt̃/dt = √(f t)`, which is not constructed).
  Printed in Jebsen (1921): the metric form ((1), p. 3), the vacuum equations ((II), p. 6), that `B` does not depend
  on `t` (p. 7), `A = f(t) B` ((3), p. 8), and the new time coordinate `dl′ = √α(l) dl` that makes the field static
  (p. 8), whose pointwise form is the congruence. The value `1 − α / r` is Birkhoff's (1923): the Schwarzschild
  solution (155), p. 251, into which pp. 253–256 bring every spherically symmetric vacuum field. Unprinted: the
  domain, the signs and the `C²` hypothesis, and `f > 0`.
* `EqReissnerNordstrom`: Reissner (1916) & Nordström (1918) exact coupled Einstein–Maxwell solution (unprinted: the
  value of the determinant and the inverse of item (1), in the areal-radius chart `(r, θ, φ, t)`, `R = 0` in item (3),
  and item (4)):
  (1) `gRN α Q` is symmetric, has determinant `−r⁴ sin² θ ≠ 0` and inverse `gRNInv α Q` on `rnChart α Q`;
  (2) the radial electrostatic field `emFieldRN Q` satisfies the divergence half of the source-free Maxwell
      equations, `∑_μ ∂_μ (r² sin θ · F^{μν}) = 0` (with `√−g = r² sin θ` written by hand; `dF = 0` is not
      stated), and has trace-free stress-energy tensor `g^{μν} T^{EM}_{μν} = 0`;
  (3) `gRN α Q` satisfies all 16 coupled Einstein–Maxwell field equations
      `einsteinTensor (gRN α Q) x μ ν = -(8 * Real.pi) * emStressTensor (gRN α Q) (emFieldRN Q) x μ ν`
      with vanishing Ricci scalar `ricciScalar (gRN α Q) x = 0`;
  (4) exact Kretschmann curvature scalar `K = 12 α² / r⁶ − 48 α Q² / r⁷ + 56 Q⁴ / r⁸`.
* `EqReissnerNordstromHorizons`: case analysis of the zeros and sign of `rnFactor (2 * M) Q r = 1 − 2M/r + Q²/r²`
  for `M > 0`, `Q ≠ 0`:
  (1) sub-extremal `0 < |Q| < M`: two distinct positive roots `r_± = M ± √(M² − Q²)` (`0 < r_- < M < r_+ < 2M`)
      with `f(r) > 0` outside `r_+` and inside `r_-`, and `f(r) < 0` on `(r_-, r_+)`;
  (2) extremal `|Q| = M`: a double root `r = M` with `f(r) = (1 − M/r)² ≥ 0` and `f'(M) = 0`;
  (3) super-extremal `|Q| > M`: strictly `f(r) > 0` for every `r > 0` (no zeros of `f`).
-/

namespace Einstein1916.ReissnerNordstrom

open Matrix Finset Set
open EinsteinFormal.Core
open Einstein1916.Schwarzschild (gSchw kretschmann)

/-- Toward the Jebsen (1921) / Birkhoff (1923) theorem: for a `C²` dynamical vacuum solution of the diagonal
areal-radius form `gSphDyn A B` (`A > 0`, `B > 0`) on `(r₁, r₂) × (t₁, t₂)` (`0 < r₁ < r₂`, `t₁ < t₂`) there are a
constant `α` and a function `f`, positive on `(t₁, t₂)`, with `B = 1 − α / r` and `A = f(t) (1 − α / r)` there, so
that the metric is pointwise congruent to the Schwarzschild metric `gSchw α` by `diag(1, 1, 1, √(f t))`.
Printed in J. T. Jebsen, Ark. Mat. Astron. Fys. **15** (1921), no. 18: the metric is his (1), p. 3, whose line
element is the negative of this one (his `M` is `1 / B`), and the vacuum equations are (II), p. 6, the second of the
four hypotheses of Einstein that he lists; he shows that `M` "kann nur eine Funktion von r sein" (p. 7) and that
`W = α(l).β(r)` ((3), p. 8), which here is `A = f(t) B`. The value `1 − α / r` of `B` and of the factor of `A`, which
names the target of the congruence, is Birkhoff's (1923): the Schwarzschild form, (155), p. 251, for the static field,
into which pp. 253–256 bring every spherically symmetric vacuum field. Unprinted: the domain, the signs `A, B > 0` and
the `C²` hypothesis, and `f > 0`. Jebsen introduces a new time coordinate with `dl′ = √α(l) dl`, whereby
`W dl² = β(r) dl′²` (p. 8): the congruence's pointwise relation, with `β` unspecified. Birkhoff says that the general
solution comes from the Schwarzschild solution "by a proper choice of coördinates" (p. 255, once uniqueness is shown;
concluded on p. 256). Here only the Jacobian of such a change is given, and no change of coordinates is constructed. -/
def EqBirkhoffTheorem : Prop :=
  ∀ (A B : ℝ → ℝ → ℝ) (r₁ r₂ t₁ t₂ : ℝ),
    0 < r₁ → r₁ < r₂ → t₁ < t₂ →
    (∀ r ∈ Ioo r₁ r₂, ∀ t ∈ Ioo t₁ t₂, 0 < A r t ∧ 0 < B r t) →
    (∀ r ∈ Ioo r₁ r₂, ∀ t ∈ Ioo t₁ t₂,
      ContDiffAt ℝ 2 (Function.uncurry A) (r, t) ∧ ContDiffAt ℝ 2 (Function.uncurry B) (r, t)) →
    (∀ x : Point 4, x 0 ∈ Ioo r₁ r₂ → x 3 ∈ Ioo t₁ t₂ → Real.sin (x 1) ≠ 0 →
      ∀ μ ν : Fin 4, einsteinTensor (gSphDyn A B) x μ ν = 0) →
    ∃ (α : ℝ) (f : ℝ → ℝ),
      (∀ t ∈ Ioo t₁ t₂, 0 < f t) ∧
      (∀ r ∈ Ioo r₁ r₂, ∀ t ∈ Ioo t₁ t₂,
        B r t = 1 - α / r ∧ A r t = f t * (1 - α / r)) ∧
      (∀ x : Point 4, x 0 ∈ Ioo r₁ r₂ → x 3 ∈ Ioo t₁ t₂ →
        let J : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, 1, 1, Real.sqrt (f (x 3))]
        Jᵀ * gSchw α x * J = gSphDyn A B x)

/-- Reissner (1916) & Nordström (1918): the charged mass point as an exact solution of the coupled Einstein–Maxwell
equations (here all 16 components, for all `α`, `Q`), with the divergence equation `∂_μ (r² sin θ F^{μν}) = 0` and a
trace-free stress-energy tensor. Nordström's field equations are his (8), p. 1240, solved outside the charged body
by (11) and (12), pp. 1241–1242, with `f` his `1/u²` and `w²/c²` (`ε² = Q²`, `c = 1`); Reissner gives the same field
in the chart `g₁ = −1` (pp. 111–114), and in this areal form only for `λ = 0` (p. 120). The divergence equation is
Reissner's (1), p. 108, with `𝔍⁴ = 0`, p. 109, and Nordström's equation for `φ`, p. 1239; the zero trace is
Nordström's footnote, pp. 1240–1241. The symmetry is a part of Reissner's `g_{μν} = 0` for `μ ≠ ν`, p. 107, and that the
determinant does not vanish is a part of Nordström's `√−g = c` in his own chart, (14), p. 1242. Unprinted: the vanishing
Ricci scalar, the Kretschmann invariant `K = 12 α² / r⁶ − 48 α Q² / r⁷ + 56 Q⁴ / r⁸`, and the value `−r⁴ sin² θ` of the
determinant and the inverse of `gRN` in its areal-radius chart `(r, θ, φ, t)`. The nearest to the inverse are Jebsen's
`g¹¹` and `g⁴⁴`, p. 7, and Birkhoff's inverse of (153), p. 247, for their own line elements, and Nordström's spatial
components at a point of his `X₁` axis, (17), p. 1243. -/
def EqReissnerNordstrom : Prop :=
  ∀ (α Q : ℝ) (x : Point 4),
    (∀ μ ν : Fin 4, gRN α Q x μ ν = gRN α Q x ν μ) ∧
    (rnChart α Q x →
      (gRN α Q x).det = -(x 0 ^ 4 * Real.sin (x 1) ^ 2) ∧
      (gRN α Q x).det ≠ 0 ∧
      invMetric (gRN α Q) x = gRNInv α Q x ∧
      (∀ ν : Fin 4,
        ∑ μ : Fin 4, pderiv (fun z => z 0 ^ 2 * Real.sin (z 1) * emFieldUp (gRN α Q) (emFieldRN Q) z μ ν) μ x = 0) ∧
      (∑ μ : Fin 4, ∑ ν : Fin 4, invMetric (gRN α Q) x μ ν * emStressTensor (gRN α Q) (emFieldRN Q) x μ ν = 0) ∧
      ricciScalar (gRN α Q) x = 0 ∧
      (∀ μ ν : Fin 4,
        einsteinTensor (gRN α Q) x μ ν = -(8 * Real.pi) * emStressTensor (gRN α Q) (emFieldRN Q) x μ ν) ∧
      kretschmann (gRN α Q) x = 12 * α ^ 2 / x 0 ^ 6 - 48 * α * Q ^ 2 / x 0 ^ 7 + 56 * Q ^ 4 / x 0 ^ 8)

/-- Zeros and sign of the Reissner–Nordström function `f(r) = 1 − 2M/r + Q²/r²` (`M > 0`):
sub-extremal charged (`0 < |Q| < M`, two distinct positive roots `0 < r_- < M < r_+ < 2M`),
extremal (`|Q| = M`, a double root `r = M` with `f'(M) = 0`),
and super-extremal (`|Q| > M`, `f > 0` for every `r > 0`).
Nordström (1918), p. 1242, with (12) `w² = c²(1 − α/r + ε²/r²)` (`α = 2M`, `ε² = Q²`): for `α²/4 > ε²` the two
zeros `r = α/2 ± √(α²/4 − ε²)` outside the body, and for `ε² > α²/4` that `w²` is everywhere positive. The extremal
case, which he does not discuss, is his formulas at `ε² = α²/4` (for `f'`, the numerator of the last display of
p. 1241). Unprinted: the bounds on the roots, that they are the only zeros, and the sign as an equivalence. -/
def EqReissnerNordstromHorizons : Prop :=
  ∀ M Q : ℝ, 0 < M →
    (0 < |Q| → |Q| < M →
      let rMinus := M - Real.sqrt (M ^ 2 - Q ^ 2)
      let rPlus := M + Real.sqrt (M ^ 2 - Q ^ 2)
      0 < rMinus ∧ rMinus < M ∧ M < rPlus ∧ rPlus < 2 * M ∧
      rnFactor (2 * M) Q rMinus = 0 ∧ rnFactor (2 * M) Q rPlus = 0 ∧
      (∀ r : ℝ, 0 < r → (rnFactor (2 * M) Q r = 0 ↔ r = rMinus ∨ r = rPlus)) ∧
      (∀ r : ℝ, 0 < r → (rnFactor (2 * M) Q r < 0 ↔ rMinus < r ∧ r < rPlus))) ∧
    (|Q| = M →
      (∀ r : ℝ, 0 < r → rnFactor (2 * M) Q r = (1 - M / r) ^ 2) ∧
      (∀ r : ℝ, 0 < r → (rnFactor (2 * M) Q r = 0 ↔ r = M)) ∧
      deriv (rnFactor (2 * M) Q) M = 0) ∧
    (M < |Q| → ∀ r : ℝ, 0 < r → 0 < rnFactor (2 * M) Q r)

end Einstein1916.ReissnerNordstrom
