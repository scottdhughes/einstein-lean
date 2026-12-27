import EinsteinFormal.Lichtquanten1905.Defs64

/-!
# Statements for Einstein (1905), *Über einen die Erzeugung und Verwandlung des Lichtes betreffenden heuristischen Gesichtspunkt*, leg 64

A. Einstein, Annalen der Physik **17** (1905), 132–148.

Strictly proof-isolated statement file (imports only `Defs64`). Each statement is a `Prop`, proved in `Proofs64`:

* `EqRayleighJeansDiverge`: § 1 (p. 136) integrated energy `∫₀^M ρ_RJ(ν) dν = (8 π R T / (3 N c³)) M³` and
  divergence `→ +∞` as `M → +∞`. The print has `∫₀^∞ ϱ_ν dν = (R/N)(8π/L³) T ∫₀^∞ ν² dν = ∞` (its `L` is `c`)
  and says in words that the energy grows with the range of frequencies; the closed form for a finite `M` is
  unprinted.
* `EqWienEntropyVolume`: `∂φ/∂ρ = 1/T` (§ 3, p. 138) along Wien's law (§ 4, p. 139), the volume law
  `S(E, v) − S(E, v₀) = (E / (β ν)) ln(v / v₀)` (§ 4, p. 139), and equality with the supplied Boltzmann form
  `(R / N) n ln(v / v₀)` (§ 5, p. 142; leg 64c has it from the probability, for whole `n` and `v ≤ v₀`) iff `n = E / ((R / N) β ν)`, for `v ≠ v₀`
  (§ 6, pp. 142–143: quanta of energy `R β ν / N`).
* `EqStokesRule1905`: § 7 (p. 144) Stokes's rule: single-quantum energy conservation
  `(R / N) β ν₁ = (R / N) β ν₂ + Q` with `Q ≥ 0` implies `ν₂ ≤ ν₁` and, the same rule in wavelengths, `λ₂ ≥ λ₁`
  (§ 7 states it in frequencies only).
* `EqPhotoelectric1905`: § 8 (p. 146) `Π ε = (R / N) β ν − P` (true by the definition of `Π`), the threshold
  `Π > 0 ↔ ν > P / ((R / N) β)` (unprinted: pp. 145–147 give no threshold frequency), and the slope
  `dΠ/dν = (R / N) β / ε` (the print says only that `Π` as a function of `ν` is a straight line whose slope does
  not depend on the substance).

Leg 64b has the step from `φ(W₁·W₂) = φ₁(W₁) + φ₂(W₂)` to the logarithm (§ 5), for a `φ` that does not
decrease, and the mean energy quantum `3 (R/N) T` (§ 6). Leg 64c has Planck's formula for large `T/ν` and `N` from its constants (§ 2), and
`W = (v/v₀)ⁿ` for independent points, each uniformly distributed over the whole volume `v₀`, with the entropy from it; and the gas law from an
entropy of this form at every volume (§ 5).

Not stated in these three legs: § 1, the derivation of the density from the resonators and the footnote on the most disordered
radiation (pp. 133–136); § 3, the extremum argument by which `∂φ/∂ρ` does not depend on `ν` (p. 138);
§ 6, `W = (v/v₀)^(NE/(Rβν))` as a
probability (p. 143; the comparison of the entropies is `EqWienEntropyVolume`); § 7, the proportionality to the exciting intensity and the
two cases in which Stokes's rule may fail (pp. 144–145); § 8, the number of volts, the number and the velocities of the electrons
against the intensity, the inequalities for a partial transfer of the energy and for cathode luminescence (pp. 146–147); § 9, the
ionization of gases (pp. 147–148).

The name Rayleigh–Jeans is later: pp. 133–137 derive the density from Maxwell's theory, electron theory and Planck's
relation and name neither Rayleigh nor Jeans.
-/

namespace Einstein1905.Lichtquanten

open Filter Topology

/-- § 1 (p. 136): classical equipartition spectral energy density integrates on `[0, M]` to
`(8 π R T / (3 N c³)) M³`, which diverges to `+∞` as `M → +∞` for all `R, N, c, T > 0`. The print states the
divergence as `∫₀^∞ ϱ_ν dν = ∞`; the closed form for a finite `M` is unprinted. -/
def EqRayleighJeansDiverge : Prop :=
  ∀ R N c T : ℝ, 0 < R → 0 < N → 0 < c → 0 < T →
    (∀ M : ℝ, ∫ ν in (0 : ℝ)..M, rayleighJeansDensity R N c T ν =
      (8 * Real.pi * R * T / (3 * N * c ^ 3)) * M ^ 3) ∧
    Tendsto (fun M : ℝ => ∫ ν in (0 : ℝ)..M, rayleighJeansDensity R N c T ν) atTop atTop

/-- §§ 3–6 (pp. 138–143): Wien radiation entropy satisfies `∂φ/∂ρ = 1/T` on `ρ = wienDensity α β T ν` (the
relation is printed in § 3, p. 138; p. 139, at the end of § 3, obtains `φ` from it by integration with `φ = 0`
at `ρ = 0`, a normalization this statement does not state), obeys the volume-dependence law
`S(E, v) − S(E, v₀) = (E / (β ν)) ln(v / v₀)` (p. 139, restated p. 142), and agrees with the supplied Boltzmann form
`boltzmannGasEntropyDiff R N n v v₀` if and only if `n = E / ((R / N) β ν)` (Einstein's reading, p. 143:
independent light quanta of energy `R β ν / N`). The hypothesis `v ≠ v₀` is not in the print; at `v = v₀` both
sides vanish for every `n`. -/
def EqWienEntropyVolume : Prop :=
  (∀ α β T ν : ℝ, 0 < α → 0 < β → 0 < T → 0 < ν →
    deriv (wienEntropyDensity α β ν) (wienDensity α β T ν) = 1 / T) ∧
  (∀ α β ν E v v₀ : ℝ, 0 < α → 0 < β → 0 < ν → 0 < E → 0 < v → 0 < v₀ →
    wienTotalEntropy α β ν E v - wienTotalEntropy α β ν E v₀ =
      (E / (β * ν)) * Real.log (v / v₀)) ∧
  (∀ R N α β ν E n v v₀ : ℝ,
    0 < R → 0 < N → 0 < α → 0 < β → 0 < ν → 0 < E → 0 < v → 0 < v₀ → v ≠ v₀ →
    (wienTotalEntropy α β ν E v - wienTotalEntropy α β ν E v₀ =
        boltzmannGasEntropyDiff R N n v v₀ ↔
      n = E / ((R / N) * β * ν)))

/-- § 7 (p. 144): Stokes's rule of photoluminescence: if a single absorbed quantum of frequency `ν₁`
produces an emitted quantum of frequency `ν₂` with non-negative energy loss `Q ≥ 0`, then `ν₂ ≤ ν₁`,
and for `c, ν₁, ν₂ > 0`, the emitted wavelength `c / ν₂` is at least the incident wavelength `c / ν₁`. § 7 states the
rule in frequencies only; the wavelength form is that inequality multiplied by `c / (ν₁ ν₂)`. -/
def EqStokesRule1905 : Prop :=
  ∀ R N β c ν₁ ν₂ Q : ℝ, 0 < R → 0 < N → 0 < β → 0 ≤ Q →
    (R / N) * β * ν₁ = (R / N) * β * ν₂ + Q →
    ν₂ ≤ ν₁ ∧ (0 < c → 0 < ν₁ → 0 < ν₂ → c / ν₁ ≤ c / ν₂)

/-- § 8 (p. 146): Einstein's relation `Π ε = (R / N) β ν − P` (true by the definition of `Π`), the
threshold equivalence `Π > 0 ↔ ν > P / ((R / N) β)` (unprinted: pp. 145–147 give no threshold frequency), and the
derivative `dΠ/dν = (R / N) β / ε`, independent of `P`. The print does not write the slope's value; it says that
`Π` as a function of `ν` is a straight line whose slope does not depend on the substance. -/
def EqPhotoelectric1905 : Prop :=
  ∀ R N β ε P ν : ℝ, 0 < R → 0 < N → 0 < β → 0 < ε →
    stoppingPotential R N β ε P ν * ε = (R / N) * β * ν - P ∧
    (0 < stoppingPotential R N β ε P ν ↔ P / ((R / N) * β) < ν) ∧
    deriv (stoppingPotential R N β ε P) ν = (R / N) * β / ε

end Einstein1905.Lichtquanten
