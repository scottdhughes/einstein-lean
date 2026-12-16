import EinsteinFormal.Hawking1975.Defs73

/-!
# Statements for Hawking (1975): Particle Creation by Black Holes (Bogoliubov occupation algebra), leg 73

Primary historical source:
* S. W. Hawking, *Particle Creation by Black Holes*,
  Commun. Math. Phys. **43** (1975), 199–220.

Strictly proof-isolated statement file (imports only `Defs73`). Each statement is a standalone `Prop` proved in
`Proofs73`.

Of the 36 clauses of the three statements, 15 are in the paper wholly or in part, about half of them in words only.
Stated: `κ = 1/(4M)` for a Schwarzschild black hole (p. 209, first line); that the rays which escape leave before `v₀`,
and that the wave has an infinite number of cycles just before `v₀` (p. 208); the step from (2.27) and (2.28), p. 210,
to (2.29), p. 211, in general and in its two cases with fraction 1, for bosons and, with the sign of p. 211, for
fermions; the temperature and the thermal factor (pp. 199, 211); and that the mass decreases and is radiated away
(pp. 199, 202). In part: the exponential frequency factor, as an order of magnitude (p. 210); that the emitted number is
a fraction of the thermal one (p. 218); and, as order of magnitude or in words (pp. 201, 202), a finite lifetime, a mass
loss that grows as the mass falls, and the rising temperature. The other 21 clauses are unprinted. The paper has no
Kruskal coordinates; it gives the relation between `v` and `u` only through phases valid "for `v₀ − v` small and
positive" ((2.17), (2.18), p. 209; again (2.30), (2.31), p. 212, and (3.8), p. 215); the analytic continuation it makes
(p. 209) is of a Bogoliubov coefficient in the frequency `ω′`, not of a function of `v`; it derives the relation
`|α| = exp(πω/κ) |β|` of the moduli at each large `ω′` ((2.21), p. 209; (2.28), p. 210), while the statements below take
the ratio of the integrals of (2.27) as a hypothesis; and it has neither the Wien and Rayleigh–Jeans limits nor the
luminosity `σ A T⁴` nor the mass-loss law of `EqHawkingPlanckSpectrumAndEvaporation`.

* `EqHorizonPeelingAndRedshift`:
  (1) Schwarzschild surface gravity identity `bhSurfaceGravity M 0 0 = 1 / (4 M) = 1 / (2 α)` (`α = 2 M`)
      (p. 209, where `κ` is the surface gravity defined on p. 208; `bhSurfaceGravity` is the closed form of
      `Hawking1974`);
  (2) unprinted: exact Kruskal–Szekeres null-coordinate identification on Region I (`r > α`):
      `T − X = kruskalNullU = −exp(−(t − r_*)/(2α))`, `T + X = kruskalNullV = exp((t + r_*)/(2α))`, and
      `U · V = −kruskalImplicit α r` (with `α = 2M`, `t ∓ r_*` are the `u` and `v` of (2.14), (2.13), p. 207);
  (3) exponential horizon peeling bijection between `v < v₀` and `u ∈ ℝ` and its exact derivative (both unprinted)
      `du/dv = 1 / (κ (v₀ − v))`, exponential frequency factor `ω · (du/dv)(v(u)) = (ω / (κ C)) exp(κ (u − v₀))`
      (a redshift read forward in time; the paper's word, p. 208, for the wave traced back to the collapsing
      body, is "blue-shift"; p. 210 has the order `exp(κu)` of the frequencies), and late-time piling onto the last
      escaping ray `v₀ − v(u) → 0` as `u → +∞` (in words, p. 208 and Fig. 4).
* `EqBogoliubovThermalRatio`:
  (1) unprinted: for the defined continued mode of `(-v)^{i ω / κ}` (lower-half-plane rule built into its
      definition): `hawkingModeAnalyticCont ω κ v = exp(π ω / κ) · hawkingModeUpper ω κ v` and squared-modulus
      Boltzmann factor `exp(2 π ω / κ)`;
  (2) for complex `α, β`, the supplied bosonic normalization (`‖α‖² − ‖β‖² = 1`) + supplied Boltzmann ratio
      (`‖β‖² = e^{-2π ω/κ} ‖α‖²`) force the Bose–Einstein occupation number `‖β‖² = (e^{2π ω/κ} − 1)⁻¹`
      ((2.29), p. 211, with `Γ_jn = 1`; the value of `‖α‖²` and the positivity are unprinted);
  (3) the supplied fermionic normalization (`‖α‖² + ‖β‖² = 1`) + supplied Boltzmann ratio force the Fermi–Dirac
      occupation number `‖β‖² = (e^{2π ω/κ} + 1)⁻¹ ∈ (0, 1/2)` (p. 211, with the fraction 1; the bounds are
      unprinted);
  (4) the supplied normalization `‖α‖² − ‖β‖² = Γ`, `Γ ∈ [0, 1]` (the print's `Γ_jn`, "a fraction", p. 210), +
      supplied ratio yields `‖β‖² = Γ · bosonOccupation ω κ` ((2.29), p. 211) `≤ bosonOccupation ω κ` (a part of
      p. 218, where a fraction `Γ_jn` of the thermal number escapes).
* `EqHawkingPlanckSpectrumAndEvaporation`:
  (1) the identity `2π ω / κ = ℏ ω / (k_B T_H)`, hence `bosonOccupation ω κ = planckOccupation (ℏ ω) k_B T_H`,
      for the closed-form Kerr–Newman `κ` and `T_H = ℏ κ / (2π k_B)` with `a² + Q² < M²` (printed: the paper gives the
      temperature `ħκ/2πk` in its abstract, p. 199, and the relation to a body at that temperature on p. 211; for a
      rotating or charged black hole its thermal factor is in `ω − mΩ`, (3.4), p. 214, and `ω − eΦ`, p. 215, so (1) is
      that factor only for `mΩ = 0` and `eΦ = 0`);
  (2) unprinted: Wien high-frequency tail (`exp(ℏ ω / (k_B T)) · N_ω → 1` as `ω → +∞`) and Rayleigh–Jeans low-frequency
      limit (`(ℏ ω / (k_B T)) · N_ω → 1` as `ω → 0⁺`);
  (3) Schwarzschild Stefan–Boltzmann luminosity scaling `P(M) = (σ ℏ⁴ / (256 π³ k_B⁴)) / M²` (unprinted), closed-form
      solution of a supplied `dM/dt = −γ / M²` (`γ` not tied to `P(M)`) with finite lifetime
      `t_evap = M₀³ / (3 γ)`, and final runaway blow-up `M(t) → 0`, `T_H(M(t)) → +∞` as `t → t_evap⁻` (in words the
      paper has that the mass decreases, the faster the smaller it is, and is all radiated away, with a lifetime of
      the order of `10⁻²⁸ M³` s, p. 202; it says that the quasi-stationary approximation breaks
      down when the mass is reduced to `10⁻⁵` g, p. 219; its energy flux (4.10), p. 218, carries the absorption
      fraction).
-/

namespace Einstein1975.HawkingRadiation

open Filter Topology
open Einstein1974.Hawking (bhSurfaceGravity bhArea bhHawkingTemp)
open Einstein1916.Schwarzschild (kruskalMapI kruskalImplicit)

/-- Horizon surface gravity, Kruskal–Szekeres null-coordinate peeling (`U = −e^{−κ u}`), exact derivative
`du/dv = 1/(κ (v₀ − v))`, exponential frequency factor, and late-time approach `v(u) → v₀⁻`. Printed: `κ = 1/(4M)`
for a Schwarzschild black hole (Hawking 1975, p. 209, first line); in words, that the rays which escape leave before
`v₀` and that the wave has an infinite number of cycles just before it (p. 208 and Fig. 4); and the frequency factor as
an order of magnitude, `exp(κu)` (p. 210). Unprinted: the rest. The paper has no Kruskal coordinates, and it gives the
relation between `v` and `u` only through phases valid for `v₀ − v` small and positive ((2.17), (2.18), p. 209; (2.30),
(2.31), p. 212; (3.8), p. 215), where the peeling map here is exact for every `v < v₀`. The frequency factor is a
redshift read forward in time; the paper's word, for the wave traced back to the collapsing body, is "blue-shift"
(p. 208). -/
def EqHorizonPeelingAndRedshift : Prop :=
  (∀ M : ℝ, 0 < M → bhSurfaceGravity M 0 0 = 1 / (4 * M)) ∧
  (∀ (α : ℝ) (x : EinsteinFormal.Core.Point 4), 0 < α → α < x 0 →
    let r := x 0
    let t := x 3
    kruskalMapI α x 3 - kruskalMapI α x 0 = kruskalNullU α r t ∧
    kruskalMapI α x 3 + kruskalMapI α x 0 = kruskalNullV α r t ∧
    kruskalNullU α r t * kruskalNullV α r t = -kruskalImplicit α r ∧
    kruskalNullU α r t = -Real.exp (-(t - tortoiseRadius α r) / (2 * α)) ∧
    kruskalNullV α r t = Real.exp ((t + tortoiseRadius α r) / (2 * α))) ∧
  (∀ κ v₀ C : ℝ, 0 < κ → 0 < C →
    (∀ v : ℝ, v < v₀ → peelingIngoing κ v₀ C (peelingRetarded κ v₀ C v) = v) ∧
    (∀ u : ℝ, peelingIngoing κ v₀ C u < v₀ ∧ peelingRetarded κ v₀ C (peelingIngoing κ v₀ C u) = u) ∧
    (∀ v : ℝ, v < v₀ → HasDerivAt (peelingRetarded κ v₀ C) (1 / (κ * (v₀ - v))) v) ∧
    (∀ ω u : ℝ, ω * deriv (peelingRetarded κ v₀ C) (peelingIngoing κ v₀ C u) =
      (ω / (κ * C)) * Real.exp (κ * (u - v₀))) ∧
    Tendsto (fun u => v₀ - peelingIngoing κ v₀ C u) atTop (𝓝 0))

/-- The defined continued mode (lower-half-plane rule built into `hawkingModeAnalyticCont`) with squared modulus
`e^{2π ω / κ}`, and, from a supplied normalization and a supplied Boltzmann ratio, unique determination of the
bosonic (Planck), fermionic (Fermi–Dirac), and greybody-attenuated Bogoliubov occupation numbers. Printed (Hawking
1975): `‖β‖² = Γ · bosonOccupation ω κ` is the step from (2.27), (2.28), p. 210, to (2.29), p. 211, with `‖α‖²`,
`‖β‖²` for the integrals over `ω′` of (2.27); its case `Γ = 1` is the bosonic clause, and the fermionic one is the
factor of p. 211 for the fraction 1. The bound `≤ bosonOccupation ω κ` is a part of p. 218, where a fraction `Γ_jn` of
the thermal number escapes. The paper derives the relation of the moduli at each large `ω′` ((2.21), p. 209; (2.28));
here the ratio of the integrals is a hypothesis.
Unprinted: the continued mode and its moduli (the paper continues a coefficient in the frequency `ω′`, p. 209), the
value of `‖α‖²`, the positivity of the two occupation numbers and the bound `1/2`. -/
def EqBogoliubovThermalRatio : Prop :=
  (∀ ω κ v : ℝ, κ ≠ 0 → 0 < v →
    hawkingModeAnalyticCont ω κ v =
      ((Real.exp (Real.pi * ω / κ) : ℝ) : ℂ) * hawkingModeUpper ω κ v ∧
    ‖hawkingModeUpper ω κ v‖ = 1 ∧
    ‖hawkingModeAnalyticCont ω κ v‖ = Real.exp (Real.pi * ω / κ) ∧
    ‖hawkingModeAnalyticCont ω κ v‖ ^ 2 = Real.exp (2 * Real.pi * ω / κ)) ∧
  (∀ (ω κ : ℝ) (α β : ℂ), 0 < ω → 0 < κ →
    ‖α‖ ^ 2 - ‖β‖ ^ 2 = 1 →
    ‖β‖ ^ 2 = Real.exp (-(2 * Real.pi * ω / κ)) * ‖α‖ ^ 2 →
    ‖β‖ ^ 2 = bosonOccupation ω κ ∧
    ‖α‖ ^ 2 = Real.exp (2 * Real.pi * ω / κ) * bosonOccupation ω κ ∧
    0 < bosonOccupation ω κ) ∧
  (∀ (ω κ : ℝ) (α β : ℂ), 0 < ω → 0 < κ →
    ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1 →
    ‖β‖ ^ 2 = Real.exp (-(2 * Real.pi * ω / κ)) * ‖α‖ ^ 2 →
    ‖β‖ ^ 2 = fermionOccupation ω κ ∧
    0 < fermionOccupation ω κ ∧
    fermionOccupation ω κ < 1 / 2) ∧
  (∀ (ω κ Γ : ℝ) (α β : ℂ), 0 < ω → 0 < κ → 0 ≤ Γ → Γ ≤ 1 →
    ‖α‖ ^ 2 - ‖β‖ ^ 2 = Γ →
    ‖β‖ ^ 2 = Real.exp (-(2 * Real.pi * ω / κ)) * ‖α‖ ^ 2 →
    ‖β‖ ^ 2 = Γ * bosonOccupation ω κ ∧ ‖β‖ ^ 2 ≤ bosonOccupation ω κ)

/-- Exact equivalence between Bogoliubov occupation and the Planck spectrum at `T_H = ℏ κ / (2 π k_B)`,
Wien and Rayleigh–Jeans asymptotics, inverse-square Stefan–Boltzmann luminosity `P(M) ∝ M⁻²`,
and the closed-form finite-lifetime solution of a supplied `dM/dt = −γ / M²`, with Schwarzschild `T_H → +∞`.
Printed (Hawking 1975): the temperature `ħκ/2πk` (abstract, p. 199) and the relation to a body at that temperature
(p. 211); and, in words, that the mass decreases, the faster the smaller it is, and is radiated away in a finite time
while the temperature rises (pp. 199, 202). Unprinted: the Wien and Rayleigh–Jeans limits, the luminosity `σ A T⁴`, the
law `dM/dt = −γ / M²` with its solution, and the limit of `T_H`. For a rotating or charged black hole the paper's
thermal factor is in `ω − mΩ` ((3.4), p. 214) and `ω − eΦ` (p. 215), so the first two clauses (the exponent and the
occupation number) are that factor only for `mΩ = 0` and `eΦ = 0`. Its lifetime is of the order of `10⁻²⁸ M³` s
(p. 202), and the limits as `t → t_evap⁻` go beyond the mass of `10⁻⁵` g at which, p. 219, the quasi-stationary
approximation breaks down. -/
def EqHawkingPlanckSpectrumAndEvaporation : Prop :=
  (∀ M a Q hbar kB ω : ℝ, 0 < M → a ^ 2 + Q ^ 2 < M ^ 2 → 0 < hbar → 0 < kB → 0 < ω →
    2 * Real.pi * ω / bhSurfaceGravity M a Q =
      (hbar * ω) / (kB * bhHawkingTemp hbar kB M a Q) ∧
    bosonOccupation ω (bhSurfaceGravity M a Q) =
      planckOccupation (hbar * ω) kB (bhHawkingTemp hbar kB M a Q)) ∧
  (∀ hbar kB T : ℝ, 0 < hbar → 0 < kB → 0 < T →
    Tendsto (fun ω => Real.exp (hbar * ω / (kB * T)) * planckOccupation (hbar * ω) kB T)
      atTop (𝓝 1) ∧
    Tendsto (fun ω => (hbar * ω / (kB * T)) * planckOccupation (hbar * ω) kB T)
      (𝓝[>] 0) (𝓝 1)) ∧
  (∀ σ hbar kB M : ℝ, 0 < σ → 0 < hbar → 0 < kB → 0 < M →
    schwEvapPower σ hbar kB M =
      (σ * hbar ^ 4 / (256 * Real.pi ^ 3 * kB ^ 4)) / M ^ 2) ∧
  (∀ M₀ γ hbar kB : ℝ, 0 < M₀ → 0 < γ → 0 < hbar → 0 < kB →
    0 < evapLifetime M₀ γ ∧
    evapMass M₀ γ 0 = M₀ ∧
    (∀ t : ℝ, 0 ≤ t → t < evapLifetime M₀ γ →
      0 < evapMass M₀ γ t ∧
      HasDerivAt (evapMass M₀ γ) (-γ / (evapMass M₀ γ t) ^ 2) t) ∧
    (∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ < t₂ → t₂ < evapLifetime M₀ γ →
      evapMass M₀ γ t₂ < evapMass M₀ γ t₁) ∧
    Tendsto (evapMass M₀ γ) (𝓝[<] (evapLifetime M₀ γ)) (𝓝 0) ∧
    Tendsto (fun t => bhHawkingTemp hbar kB (evapMass M₀ γ t) 0 0)
      (𝓝[<] (evapLifetime M₀ γ)) atTop)

end Einstein1975.HawkingRadiation
