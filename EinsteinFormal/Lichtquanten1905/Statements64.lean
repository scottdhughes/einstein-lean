import EinsteinFormal.Lichtquanten1905.Defs64

/-!
# Statements for Einstein (1905), *Über einen die Erzeugung und Verwandlung des Lichtes betreffenden heuristischen Gesichtspunkt*, leg 64

A. Einstein, Annalen der Physik **17** (1905), 132–148.

Strictly proof-isolated statement file (imports only `Defs64`). Each statement is a `Prop`, proved in `Proofs64`:

* `EqRayleighJeansDiverge`: § 1 exact integrated energy `∫₀^M ρ_RJ(ν) dν = (8 π R T / (3 N c³)) M³` and ultraviolet
  divergence `→ +∞` as `M → +∞`.
* `EqWienEntropyVolume`: §§ 4–6 thermodynamic consistency `∂φ/∂ρ = 1/T` along Wien's law, exact volume law
  `S(E, v) − S(E, v₀) = (E / (β ν)) ln(v / v₀)`, and equality with the supplied Boltzmann form
  `(R / N) n ln(v / v₀)` (the § 5 counting argument is not formalized) iff `n = E / ((R / N) β ν)`
  (quantum energy `ε = (R / N) β ν`).
* `EqStokesRule1905`: § 7 Stokes's rule of photoluminescence: single-quantum energy conservation
  `(R / N) β ν₁ = (R / N) β ν₂ + Q` with `Q ≥ 0` implies `ν₂ ≤ ν₁` and `λ₂ ≥ λ₁`.
* `EqPhotoelectric1905`: § 8 `Π ε = (R / N) β ν − P` (true by the definition of `Π`), threshold frequency
  `ν₀ = P / ((R / N) β)` (`Π > 0 ↔ ν > ν₀`), and universal linear frequency slope `dΠ/dν = (R / N) β / ε`.
-/

namespace Einstein1905.Lichtquanten

open Filter Topology

/-- § 1 (pp. 135–136): classical equipartition spectral energy density integrates on `[0, M]` to
`(8 π R T / (3 N c³)) M³`, which diverges to `+∞` as `M → +∞` for all `R, N, c, T > 0`. -/
def EqRayleighJeansDiverge : Prop :=
  ∀ R N c T : ℝ, 0 < R → 0 < N → 0 < c → 0 < T →
    (∀ M : ℝ, ∫ ν in (0 : ℝ)..M, rayleighJeansDensity R N c T ν =
      (8 * Real.pi * R * T / (3 * N * c ^ 3)) * M ^ 3) ∧
    Tendsto (fun M : ℝ => ∫ ν in (0 : ℝ)..M, rayleighJeansDensity R N c T ν) atTop atTop

/-- §§ 4–6 (pp. 139–144): Wien radiation entropy satisfies `∂φ/∂ρ = 1/T` on `ρ = wienDensity α β T ν`,
obeys the volume-dependence law `S(E, v) − S(E, v₀) = (E / (β ν)) ln(v / v₀)`, and agrees with the supplied
Boltzmann form `boltzmannGasEntropyDiff R N n v v₀` (for `v ≠ v₀`) if and only if
`n = E / ((R / N) β ν)` (Einstein's reading: independent light quanta of energy `(R / N) β ν`). -/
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
and for `c, ν₁, ν₂ > 0`, the emitted wavelength `c / ν₂` is at least the incident wavelength `c / ν₁`. -/
def EqStokesRule1905 : Prop :=
  ∀ R N β c ν₁ ν₂ Q : ℝ, 0 < R → 0 < N → 0 < β → 0 ≤ Q →
    (R / N) * β * ν₁ = (R / N) * β * ν₂ + Q →
    ν₂ ≤ ν₁ ∧ (0 < c → 0 < ν₁ → 0 < ν₂ → c / ν₁ ≤ c / ν₂)

/-- § 8 (pp. 145–147): Einstein's relation `Π ε = (R / N) β ν − P` (true by the definition of `Π`),
exact threshold equivalence `Π > 0 ↔ ν > P / ((R / N) β)`, and universal work-function-independent
derivative `dΠ/dν = (R / N) β / ε`. -/
def EqPhotoelectric1905 : Prop :=
  ∀ R N β ε P ν : ℝ, 0 < R → 0 < N → 0 < β → 0 < ε →
    stoppingPotential R N β ε P ν * ε = (R / N) * β * ν - P ∧
    (0 < stoppingPotential R N β ε P ν ↔ P / ((R / N) * β) < ν) ∧
    deriv (stoppingPotential R N β ε P) ν = (R / N) * β / ε

end Einstein1905.Lichtquanten
