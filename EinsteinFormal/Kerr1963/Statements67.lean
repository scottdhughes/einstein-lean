import EinsteinFormal.Kerr1963.Defs67

/-!
# Statements for Kerr (1963), Boyer–Lindquist (1967), and Penrose (1969), leg 67

Strictly proof-isolated statement file (imports only `Defs67`). Each statement is a `Prop`, proved in `Proofs67`:

* `EqKerrMetricAndLimits`: algebraic and geometric structure of the Boyer–Lindquist Kerr metric `gKerr M a`:
  (1) symmetry `g_{μν} = g_{νμ}`;
  (2) on `kerrChart M a x`: exact determinant `det g = −Σ² sin² θ ≠ 0` and exact inverse `invMetric (gKerr M a) x = gKerrInv M a x`;
  (3) non-rotating limit (`a = 0`): `gKerr M 0 x = gSchw (2 * M) x` whenever `r > 0` and `r ≠ 2 M`;
  (4) zero-mass flat limit (`M = 0`): `oblateMap a` has Jacobian `oblateJac a` and pulls back `minkowskiEinstein`
      identically to `gKerr 0 a` on `r > 0`.
* `EqKerrVacuum`: Kerr (1963) rotating vacuum metric in Boyer–Lindquist (1967) coordinates — all 16 components of the
  Ricci tensor and Einstein tensor of `gKerr M a` vanish identically on `kerrChart M a x`:
  `ricci (gKerr M a) x μ ν = 0`, `ricciScalar (gKerr M a) x = 0`, and `einsteinTensor (gKerr M a) x μ ν = 0`.
* `EqKerrHorizonsAndErgosphere`: classification of the roots of `Δ` and of the ergosurface for
  `M > 0` and `a ≠ 0` (the case `a = 0` is not covered):
  (1) sub-extremal (`0 < |a| < M`): two distinct roots `0 < r_- < M < r_+ < 2 M` (`Δ(r) < 0 ↔ r_- < r < r_+`),
      outer ergosurface `r_E(θ) = M + √(M² − a² cos² θ)` satisfying `r_+ ≤ r_E(θ) ≤ 2 M`, strict ergosphere gap
      `r_+ < r_E(θ)` for every `sin θ ≠ 0`, touching at the poles (`sin θ = 0 → r_E(θ) = r_+`), equatorial radius
      `r_E(π/2) = 2 M`, `g_{tt} < 0` (`∂_t` spacelike!) everywhere inside `r_+ < r < r_E(θ)`, and `g_{tt} > 0`
      outside `r > r_E(θ)`;
  (2) extremal (`|a| = M`): a double root `r = M` with `Δ(r) = (r − M)²` and `Δ'(M) = 0`;
  (3) super-extremal (`|a| > M`): `Δ(r) > 0` for all `r : ℝ` (no roots).
* `EqKerrFrameDraggingAndPenrose`: frame dragging, ZAMO observers, nullity of `∂_t + Ω_H ∂_φ` at `r₊`, and
  negative-Killing-energy timelike vectors in the ergoregion (the setting of Penrose's (1969) energy extraction)
  for `M > 0`, `0 < a < M`:
  (1) at `r = r_+`: `Ω_H = a / (r_+² + a²)` and `ξ_H = ∂_t + Ω_H ∂_φ`
      is null (`g_{33} + 2 Ω_H g_{23} + Ω_H² g_{22} = 0` at `r = r_+`);
  (2) outside `r_+` (`sin θ ≠ 0`): `A > 0`, `ω = −g_{tφ}/g_{φφ} > 0`, ZAMO `u_ZAMO = ![0, 0, ω, 1]` has zero angular
      momentum `g(u_ZAMO, ∂_φ) = 0` and strictly timelike norm `g(u_ZAMO, u_ZAMO) = Σ Δ / A > 0`;
  (3) inside the ergosphere (`r_+ < r < r_E(θ)`, `sin θ ≠ 0`): every causal circular observer `u = ![0, 0, Ω, 1]`
      (`g(u, u) ≥ 0`) must co-rotate (`0 < Ω`), AND there exists `Ω > 0` giving a strictly timelike,
      future-directed (`g(u, u_ZAMO) > 0`) vector `u` (no geodesic property stated) with strictly negative Killing
      energy `E = g(∂_t, u) < 0` and negative angular momentum `L = −g(∂_φ, u) < 0`;
  (4) energy bookkeeping as real arithmetic & irreducible mass bound: for reals `E₀ = E₁ + E₂` with `E₁ < 0`,
      `E₀ < E₂`; for reals `(δM, δJ)` with `δM < 0` and the supplied `δM − Ω_H δJ ≥ 0`, `δJ ≤ δM / Ω_H` and
      `δJ < 0` (spin-down given `δM ≥ Ω_H δJ`); and `M² / 2 < kerrIrreducibleMassSq M a < M²`.
-/

namespace Einstein1963.Kerr

open Matrix Finset
open EinsteinFormal.Core
open Einstein1916.Schwarzschild (gSchw)

/-- Algebraic invariants, inverse, Schwarzschild (`a = 0`) limit, and flat oblate-spheroidal Minkowski
(`M = 0`) pullback of the Boyer–Lindquist Kerr metric `gKerr M a`. In print: the limit `a = 0`, Boyer–Lindquist (1967),
p. 270, there for `m > 0`, here for every real `M`; Kerr (1963), p. 238, names the Schwarzschild metric as a case.
Unprinted: the rest; the nearest are Boyer–Lindquist's inverse (2.15), p. 270, in their other coordinates, and, for the
flat case, their transformation (2.6) with the metric (2.7), p. 269, and their remark that the metric becomes flat
without mass, p. 281. -/
def EqKerrMetricAndLimits : Prop :=
  (∀ (M a : ℝ) (x : Point 4),
    (∀ μ ν : Fin 4, gKerr M a x μ ν = gKerr M a x ν μ) ∧
    (kerrChart M a x →
      (gKerr M a x).det = -(kerrSigma a (x 0) (x 1) ^ 2 * Real.sin (x 1) ^ 2) ∧
      (gKerr M a x).det ≠ 0 ∧
      invMetric (gKerr M a) x = gKerrInv M a x)) ∧
  (∀ (M : ℝ) (x : Point 4), 0 < x 0 → x 0 ≠ 2 * M → gKerr M 0 x = gSchw (2 * M) x) ∧
  (∀ (a : ℝ) (x : Point 4), 0 < x 0 →
    (∀ b μ : Fin 4, pderiv (fun z => oblateMap a z b) μ x = oblateJac a x b μ) ∧
    (oblateJac a x)ᵀ * minkowskiEinstein x * oblateJac a x = gKerr 0 a x)

/-- Kerr (1963) rotating vacuum metric in Boyer–Lindquist (1967) coordinates: all 16 components of the Ricci tensor
and Einstein tensor of `gKerr M a` vanish identically across the entire Boyer–Lindquist chart `kerrChart M a x`.
In print: `ricci = 0`, Kerr (1963), pp. 237–238, in his coordinates; the Boyer–Lindquist form is their (2.13), p. 270
(see `gKerr`). Unprinted: the scalar and the Einstein tensor. -/
def EqKerrVacuum : Prop :=
  ∀ (M a : ℝ) (x : Point 4), kerrChart M a x →
    (∀ μ ν : Fin 4, ricci (gKerr M a) x μ ν = 0) ∧
    ricciScalar (gKerr M a) x = 0 ∧
    (∀ μ ν : Fin 4, einsteinTensor (gKerr M a) x μ ν = 0)

/-- Classification of the roots of `Δ` and of the ergosurface of the Kerr metric
`gKerr M a` (`M > 0`, `a ≠ 0`): two roots `r_±` when `|a| < M`,
outer ergosurface `r_E(θ)` with `g_{tt} < 0` on `(r_+, r_E(θ))`, a double root when `|a| = M`, and no root when
`|a| > M`. In print: the two roots, (1.6) of Boyer–Lindquist (1967), p. 270, which "exist only when" `a² ≤ m²`, and
their coincidence for `a = m`, same page; `r_- < r_+`, in their intervals, p. 272; and, in words and without the
exception on the axis, that the surface `g_{tt} = 0` lies outside the horizon for `a ≠ 0`: Penrose (1969), p. 270, with
Fig. 5, p. 271, also Boyer–Lindquist, p. 281, note added in proof, and Christodoulou (1970), p. 1596, that the two do
not coincide. Unprinted: the bounds `0 < r_- < M < r_+ < 2 M`, the sign of `Δ`, its square form and derivative at
`|a| = M`, the formula for `r_E(θ)` and the other clauses on it. -/
def EqKerrHorizonsAndErgosphere : Prop :=
  ∀ M a : ℝ, 0 < M →
    (0 < |a| → |a| < M →
      let rMinus := M - Real.sqrt (M ^ 2 - a ^ 2)
      let rPlus := M + Real.sqrt (M ^ 2 - a ^ 2)
      0 < rMinus ∧ rMinus < M ∧ M < rPlus ∧ rPlus < 2 * M ∧
      kerrDelta M a rMinus = 0 ∧ kerrDelta M a rPlus = 0 ∧
      (∀ r : ℝ, kerrDelta M a r = 0 ↔ r = rMinus ∨ r = rPlus) ∧
      (∀ r : ℝ, kerrDelta M a r < 0 ↔ rMinus < r ∧ r < rPlus) ∧
      (∀ θ : ℝ, rPlus ≤ kerrErgosurface M a θ ∧ kerrErgosurface M a θ ≤ 2 * M) ∧
      (∀ θ : ℝ, Real.sin θ ≠ 0 → rPlus < kerrErgosurface M a θ) ∧
      (∀ θ : ℝ, Real.sin θ = 0 → kerrErgosurface M a θ = rPlus) ∧
      kerrErgosurface M a (Real.pi / 2) = 2 * M ∧
      (∀ x : Point 4, rPlus < x 0 → x 0 < kerrErgosurface M a (x 1) → gKerr M a x 3 3 < 0) ∧
      (∀ x : Point 4, kerrErgosurface M a (x 1) < x 0 → 0 < gKerr M a x 3 3)) ∧
    (|a| = M →
      (∀ r : ℝ, kerrDelta M a r = (r - M) ^ 2) ∧
      (∀ r : ℝ, kerrDelta M a r = 0 ↔ r = M) ∧
      deriv (kerrDelta M a) M = 0) ∧
    (M < |a| → ∀ r : ℝ, 0 < kerrDelta M a r)

/-- Frame dragging, zero-angular-momentum observers (ZAMOs), nullity of `ξ_H = ∂_t + Ω_H ∂_φ` at `r₊`,
forced corotation, negative-Killing-energy timelike vectors in the ergoregion (the setting of Penrose (1969)),
energy bookkeeping as real arithmetic, and the irreducible-mass bound `M²/2 < M_irr² < M²` (`M > 0`, `0 < a < M`;
Christodoulou (1970), p. 1596, conclusion (3), gives the range of reversible transformations by its endpoints, `L = 0`
and `L = m²`, and Fig. 1 plots `m` against `L`; the strict inequality is not printed). In print: the value of `Ω_H`,
Bardeen–Carter–Hawking (1973), (14), p. 164, and as the coefficient in Christodoulou's (4), p. 1597; the null vector,
as `K^a + Ω_H K̃^a` in Bardeen–Carter–Hawking, (8), p. 163, and, up to a factor, as the generator `l₊` of the horizon
`r = r₊` in Boyer–Lindquist (1967), (2.18), p. 271, with `−a` for `a`; `ω = −g_{tφ}/g_{φφ}` and the vanishing angular
momentum of `u_ZAMO`, Bekenstein (1973), p. 2345, for a particle at rest in the locally nonrotating frame; the energy
balance of clause (4), Christodoulou, p. 1596 (also Penrose (1969), p. 272, footnote); and, in words, that the angular
momentum of the hole falls, Penrose, p. 272, with the bound `δM / Ω_H` as the case of greatest efficiency in
Christodoulou, p. 1597, with (4). Unprinted: the rest; the nearest are, for the forced rotation, Bekenstein, p. 2345,
without its sign, and, for a timelike vector of negative energy, Christodoulou, p. 1596, with Fig. 2, p. 1597 (an
extreme hole; the angular momentum is negative there too), and Penrose, p. 272. -/
def EqKerrFrameDraggingAndPenrose : Prop :=
  ∀ M a : ℝ, 0 < M → 0 < a → a < M →
    let rPlus := M + Real.sqrt (M ^ 2 - a ^ 2)
    let ΩH := kerrOmegaH M a
    -- (1) Ω_H and the vector ξ_H = ∂_t + Ω_H ∂_φ, null at r = r_+
    (ΩH = a / (rPlus ^ 2 + a ^ 2) ∧ 0 < ΩH ∧
      ∀ θ : ℝ,
        let sigH := kerrSigma a rPlus θ
        let s := Real.sin θ
        (1 - 2 * M * rPlus / sigH) + 2 * ΩH * (2 * M * rPlus * a * s ^ 2 / sigH) +
          ΩH ^ 2 * (-(kerrA M a rPlus θ * s ^ 2 / sigH)) = 0) ∧
    -- (2) Outside r_+ (sin θ ≠ 0): ZAMO frame dragging & timelike norm
    (∀ x : Point 4, rPlus < x 0 → Real.sin (x 1) ≠ 0 →
      let ω := kerrOmega M a (x 0) (x 1)
      let uZAMO : Point 4 := ![0, 0, ω, 1]
      0 < kerrA M a (x 0) (x 1) ∧ 0 < ω ∧
      ω = -(gKerr M a x 2 3 / gKerr M a x 2 2) ∧
      kerrInner M a x uZAMO ![0, 0, 1, 0] = 0 ∧
      kerrLineElem M a x uZAMO = kerrSigma a (x 0) (x 1) * kerrDelta M a (x 0) / kerrA M a (x 0) (x 1) ∧
      0 < kerrLineElem M a x uZAMO) ∧
    -- (3) Inside ergosphere (r_+ < r < r_E(θ), sin θ ≠ 0): forced corotation & a timelike vector of negative energy
    (∀ x : Point 4, rPlus < x 0 → x 0 < kerrErgosurface M a (x 1) → Real.sin (x 1) ≠ 0 →
      (∀ Ω : ℝ, 0 ≤ kerrLineElem M a x ![0, 0, Ω, 1] → 0 < Ω) ∧
      (∃ Ω : ℝ, 0 < Ω ∧
        let u : Point 4 := ![0, 0, Ω, 1]
        let uZAMO : Point 4 := ![0, 0, kerrOmega M a (x 0) (x 1), 1]
        0 < kerrLineElem M a x u ∧
        0 < kerrInner M a x u uZAMO ∧
        kerrInner M a x ![0, 0, 0, 1] u < 0 ∧
        -(kerrInner M a x ![0, 0, 1, 0] u) < 0)) ∧
    -- (4) energy bookkeeping as real arithmetic, spin-down from the supplied 0 ≤ δM − Ω_H δJ, irreducible mass bound
    ((∀ E₀ E₁ E₂ : ℝ, E₀ = E₁ + E₂ → E₁ < 0 → E₀ < E₂) ∧
      (∀ δM δJ : ℝ, 0 ≤ δM - ΩH * δJ → δM < 0 → δJ ≤ δM / ΩH ∧ δJ < 0) ∧
      M ^ 2 / 2 < kerrIrreducibleMassSq M a ∧ kerrIrreducibleMassSq M a < M ^ 2)

end Einstein1963.Kerr
