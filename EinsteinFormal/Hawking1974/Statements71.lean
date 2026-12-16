import EinsteinFormal.Hawking1974.Defs71

/-!
# Statements for Kerr–Newman horizon identities (setting of black-hole mechanics, 1971–1973, and Hawking 1974), leg 71

Strictly proof-isolated statement file (imports only `Defs71`). Each statement is a `Prop`, proved in `Proofs71`:

* `EqSmarrAndChristodoulouRuffini`: identities for the closed-form Kerr–Newman horizon quantities,
  Christodoulou–Ruffini (1971) mass formula, and Smarr (1973) relation (`M > 0`, `a² + Q² ≤ M²`):
  (1) `r_+² + a² = 2 M r_+ − Q² > 0` and `bhArea M a Q > 0`;
  (2) exact Christodoulou–Ruffini identity `crMass (bhArea M a Q) (M * a) Q = M`;
  (3) exact Smarr (1973) mass formula
      `bhSurfaceGravity M a Q * bhArea M a Q / (4 π) + 2 * bhOmegaH M a Q * (M * a) + bhPhiH M a Q * Q = M`;
  (4) universal Schwarzschild area ceiling `bhArea M a Q ≤ 16 π M²`, with equality iff `a = 0 ∧ Q = 0`;
  (5) exact Kerr (`Q = 0`) and Reissner–Nordström (`a = 0`) specializations linking to `Defs67` and `Defs66`.
* `EqFirstLawBlackHoleMechanics`: differential of the Christodoulou–Ruffini mass formula, in the first-law form of
  Hawking (1975), (3.1), p. 213: for every `M > 0` and `a² + Q² ≤ M²`, the Christodoulou–Ruffini mass functional
  `crMassVec` is Fréchet differentiable at `![bhArea M a Q, M * a, Q]` with exact differential
  `firstLawLinearMap M a Q`, i.e., `dM = (κ / 8π) dA + Ω_H dJ + Φ_H dQ`, with exact partial derivatives
  `κ / 8π`, `Ω_H`, `Φ_H`;
  in Planck-unit normalization (`ℓ_P² = ℏ`), `T_H · (k_B / (4 ℓ_P²)) = κ / (8 π)` (`dM = T_H dS_BH + Ω_H dJ + Φ_H dQ`);
  and for sub-extremal black holes (`κ > 0`), with `δM := (κ / 8π) δA + Ω_H δJ + Φ_H δQ` (by definition),
  `δM − Ω_H δJ − Φ_H δQ ≥ 0 ↔ δA ≥ 0` (equality iff `δA = 0`).
* `EqHawkingAreaTempAndLaws`: Hawking (1971) merger bound assuming `A_f ≥ A₁ + A₂`, Bekenstein–Hawking entropy,
  Hawking temperature, `dT_H/dM < 0` for Schwarzschild, and extremal `κ = 0`, `T_H = 0`:
  (1) binary black-hole coalescence bound: if two Schwarzschild black holes of masses `M₁, M₂ > 0` merge into a
      Kerr–Newman black hole `(M_f, a_f, Q_f)` (`M_f > 0, a_f² + Q_f² ≤ M_f²`) obeying Hawking's Area Law
      `bhArea M_f a_f Q_f ≥ bhArea M₁ 0 0 + bhArea M₂ 0 0`, then `M_f ≥ √(M₁² + M₂²)`, the gravitational-wave
      efficiency satisfies `(M₁ + M₂ − M_f) / (M₁ + M₂) ≤ 1 − √(M₁² + M₂²) / (M₁ + M₂) ≤ 1 − 1 / √2 < 293 / 1000`;
  (2) Hawking temperature of the Schwarzschild hole and its derivative: for `ℏ > 0, k_B > 0, M > 0`,
      `bhHawkingTemp hbar kB M 0 0 = hbar / (8 π k_B M) > 0` and
      `HasDerivAt (fun m => bhHawkingTemp hbar kB m 0 0) (-(hbar / (8 π k_B M²))) M` (strictly negative);
  (3) sub-extremal positivity (`a² + Q² < M² → 0 < κ ∧ 0 < T_H`) and extremal vanishing
      (`a² + Q² = M² → κ = 0 ∧ T_H = 0 ∧ bhArea M a Q = 4 π (M² + a²) > 0`).
-/

namespace Einstein1974.Hawking

open Einstein1963.Kerr (kerrOmegaH kerrIrreducibleMassSq)
open Einstein1916.ReissnerNordstrom (rnFactor)

/-- Christodoulou–Ruffini (1971) mass identity, Smarr (1973) mass formula, universal area ceiling
`A ≤ 16 π M²`, and Kerr (`Q = 0`) / Reissner–Nordström (`a = 0`) limits for the closed-form Kerr–Newman horizon
quantities. In print: `r_+² + a² = 2 M r_+ − Q²`, Bekenstein (1973), (5), p. 2335; the mass as a function of area, spin
and charge, and `M = 2TA + 2ΩL + ΦQ`, Smarr (1973), p. 71, whose `T`, an effective surface tension, is `κ / 8π` here and
whose `L` is `M a`; the Kerr area, Hawking (1971), (1), p. 1344, whose case `a = 0` is `16 π M²`, and, as
`16 π M_irr²`, Christodoulou–Ruffini (1971), (4), p. 3553; the Kerr `Ω_H`, Bardeen–Carter–Hawking (1973), (14), p. 164;
and, as cases of Bekenstein's (9b), (9c), p. 2335, the values of `Ω_H` and `Φ_H` at `a = 0` and of `Φ_H` at `Q = 0`. The
zero of `rnFactor` at `r_+` is Nordström's (1918, p. 1242; see `ReissnerNordstrom1916`). Unprinted: the positivity
clauses, the ceiling and its equality only for `a = Q = 0`. -/
def EqSmarrAndChristodoulouRuffini : Prop :=
  (∀ M a Q : ℝ, 0 < M → a ^ 2 + Q ^ 2 ≤ M ^ 2 →
    let rPlus := bhRPlus M a Q
    let A := bhArea M a Q
    let κ := bhSurfaceGravity M a Q
    let ΩH := bhOmegaH M a Q
    let ΦH := bhPhiH M a Q
    rPlus ^ 2 + a ^ 2 = 2 * M * rPlus - Q ^ 2 ∧
    0 < rPlus ^ 2 + a ^ 2 ∧
    0 < A ∧
    crMass A (M * a) Q = M ∧
    κ * A / (4 * Real.pi) + 2 * ΩH * (M * a) + ΦH * Q = M ∧
    A ≤ 16 * Real.pi * M ^ 2 ∧
    (A = 16 * Real.pi * M ^ 2 ↔ a = 0 ∧ Q = 0)) ∧
  (∀ M a : ℝ, 0 < M → a ^ 2 ≤ M ^ 2 →
    bhArea M a 0 = 16 * Real.pi * kerrIrreducibleMassSq M a ∧
    bhOmegaH M a 0 = kerrOmegaH M a ∧
    bhPhiH M a 0 = 0) ∧
  (∀ M Q : ℝ, 0 < M → Q ^ 2 ≤ M ^ 2 →
    rnFactor (2 * M) Q (bhRPlus M 0 Q) = 0 ∧
    bhOmegaH M 0 Q = 0 ∧
    bhPhiH M 0 Q = Q / bhRPlus M 0 Q)

/-- Differential of the Christodoulou–Ruffini mass formula, in the first-law form: multivariate Fréchet differential
`HasFDerivAt crMassVec (firstLawLinearMap M a Q) ![A, M a, Q]`,
thermodynamic identification `T_H dS_BH = (κ / 8π) dA` (for `ℓ_P² = ℏ`), and, for `κ > 0` and
`δM := firstLawLinearMap M a Q ![δA, δJ, δQ]`, `δM − Ω_H δJ − Φ_H δQ ≥ 0 ↔ δA ≥ 0`. In print: the differential, with its
charge term, Bekenstein (1973), (8)–(9c), p. 2335, Smarr (1973), p. 71, and Hawking (1975), (3.1), p. 213 (the first law
of Bardeen–Carter–Hawking (1973), (34), p. 167, has fluid terms and no charge term). Bekenstein, p. 2335, says that his
`Θ`, here `κ / 2`, is non-negative; here `κ > 0` below extremality. Unprinted: the rest. -/
def EqFirstLawBlackHoleMechanics : Prop :=
  ∀ M a Q : ℝ, 0 < M → a ^ 2 + Q ^ 2 ≤ M ^ 2 →
    let A := bhArea M a Q
    let J := M * a
    let κ := bhSurfaceGravity M a Q
    let ΩH := bhOmegaH M a Q
    let ΦH := bhPhiH M a Q
    HasFDerivAt crMassVec (firstLawLinearMap M a Q) ![A, J, Q] ∧
    (∀ δA δJ δQ : ℝ,
      firstLawLinearMap M a Q ![δA, δJ, δQ] = (κ / (8 * Real.pi)) * δA + ΩH * δJ + ΦH * δQ) ∧
    (∀ hbar kB lP : ℝ, 0 < hbar → 0 < kB → lP ^ 2 = hbar →
      bhHawkingTemp hbar kB M a Q * (kB / (4 * lP ^ 2)) = κ / (8 * Real.pi)) ∧
    (a ^ 2 + Q ^ 2 < M ^ 2 →
      0 < κ ∧
      ∀ δA δJ δQ : ℝ,
        let δM := firstLawLinearMap M a Q ![δA, δJ, δQ]
        (0 ≤ δM - ΩH * δJ - ΦH * δQ ↔ 0 ≤ δA) ∧
        (δM - ΩH * δJ - ΦH * δQ = 0 ↔ δA = 0))

/-- Hawking (1971) merger efficiency bound for two Schwarzschild black holes, assuming `A_f ≥ A₁ + A₂`
(`≤ 1 − 1/√2 < 29.3%`), Bekenstein–Hawking entropy, Hawking temperature with `dT_H/dM < 0` for Schwarzschild, and
extremal vanishing (`κ = 0`, `T_H = 0` at `a² + Q² = M²`). In print: the bound `1 − 1/√2`, Hawking (1971), p. 1345,
there strict and for uncharged holes; the Schwarzschild area, the case `a = 0` of his (1), p. 1344; `κ = 1/(4M)`,
Hawking (1975), p. 209; `κ ≥ 0`, Bekenstein (1973), p. 2335, of his `Θ = κ / 2`, here `κ > 0` below extremality;
`κ = 0` at extremality, Bardeen–Carter–Hawking (1973), p. 164, for `Q = 0`; and, in words, that the hole gets hotter as
its mass falls, Hawking (1975), p. 202. Unprinted: the rest, with the closed forms of `T_H` and its derivative. -/
def EqHawkingAreaTempAndLaws : Prop :=
  (∀ M₁ M₂ Mf af Qf : ℝ, 0 < M₁ → 0 < M₂ → 0 < Mf → af ^ 2 + Qf ^ 2 ≤ Mf ^ 2 →
    bhArea M₁ 0 0 + bhArea M₂ 0 0 ≤ bhArea Mf af Qf →
    Real.sqrt (M₁ ^ 2 + M₂ ^ 2) ≤ Mf ∧
    (M₁ + M₂ - Mf) / (M₁ + M₂) ≤ 1 - Real.sqrt (M₁ ^ 2 + M₂ ^ 2) / (M₁ + M₂) ∧
    (M₁ + M₂ - Mf) / (M₁ + M₂) ≤ 1 - 1 / Real.sqrt 2 ∧
    1 - 1 / Real.sqrt 2 < 293 / 1000) ∧
  (∀ hbar kB lP M : ℝ, 0 < hbar → 0 < kB → 0 < lP → 0 < M →
    bhArea M 0 0 = 16 * Real.pi * M ^ 2 ∧
    bhSurfaceGravity M 0 0 = 1 / (4 * M) ∧
    bhEntropy kB lP M 0 0 = 4 * Real.pi * kB * M ^ 2 / lP ^ 2 ∧
    bhHawkingTemp hbar kB M 0 0 = hbar / (8 * Real.pi * kB * M) ∧
    0 < bhHawkingTemp hbar kB M 0 0 ∧
    HasDerivAt (fun m => bhHawkingTemp hbar kB m 0 0) (-(hbar / (8 * Real.pi * kB * M ^ 2))) M ∧
    -(hbar / (8 * Real.pi * kB * M ^ 2)) < 0) ∧
  (∀ hbar kB M a Q : ℝ, 0 < hbar → 0 < kB → 0 < M →
    (a ^ 2 + Q ^ 2 < M ^ 2 →
      0 < bhSurfaceGravity M a Q ∧ 0 < bhHawkingTemp hbar kB M a Q) ∧
    (a ^ 2 + Q ^ 2 = M ^ 2 →
      bhSurfaceGravity M a Q = 0 ∧
      bhHawkingTemp hbar kB M a Q = 0 ∧
      bhArea M a Q = 4 * Real.pi * (M ^ 2 + a ^ 2) ∧
      0 < bhArea M a Q))

end Einstein1974.Hawking
