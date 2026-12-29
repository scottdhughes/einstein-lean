import EinsteinFormal.Brownsche1905.Defs65

/-!
# Statements for Einstein (1905), *Über die von der molekularkinetischen Theorie der Wärme geforderte Bewegung von in ruhenden Flüssigkeiten suspendierten Teilchen*, leg 65

A. Einstein, Annalen der Physik **17** (1905), 549–560.

Strictly proof-isolated statement file (imports only `Defs65`). Each statement is a `Prop`, proved in `Proofs65`:

* `EqStokesEinstein1905`: § 3 (pp. 554–555) dynamic equilibrium between the osmotic force balance (1) and the
  diffusion balance (2) determines `D = (R T / N) / (6 π k P)`, at one point `x` where `∂ν/∂x ≠ 0` (a hypothesis
  the print does not state: it divides tacitly). The converse direction is unprinted.
* `EqDiffusionKernel1905`: § 4 (p. 558) Einstein's Gaussian density `brownianDensity n D x t` is a classical
  solution of the 1D diffusion PDE `∂f/∂t = D ∂²f/∂x²` for all `D > 0`, `t > 0`, `x ∈ ℝ`. The print calls it the
  solution of (1) with its conditions at `t = 0`; neither that initial condition nor uniqueness is stated here.
* `EqMeanSqDisplacement1905`: §§ 4–5 (pp. 558–559) Lebesgue integrals: `∫ x, f(x, t) = n` (p. 558, imposed by the
  print as a condition on `f`), the second moment `∫ x, x² f(x, t) = 2 D t n` (the mean times `n`; the print
  displays the root of the mean and not this integral), the mean-squared displacement `⟨x²⟩ = 2 D t` for `n ≠ 0`
  (p. 559), and Einstein's RMS displacement formula `√(2 D t) = √t · √((R T / N) / (3 π k P))` (p. 559).

Leg 65b has the root of the mean square of the total displacement, `λ_x√3` (p. 559). Leg 65c has the numbers of p. 559 and `N` from
`λ_x` (p. 560). Leg 65d has the argument of § 2 for the osmotic pressure of suspended particles (pp. 551–553), with the entropy as supplied there.
Leg 65e has the variation of the free energy that gives (1) (p. 554), and `D` from it and (2).

Not stated in these five legs: § 4, the diffusion equation from the law `φ(Δ)` of the displacements in the time `τ`, and the displacements
counted for each particle from its own starting point (pp. 556–558).

The print does not use the names van 't Hoff, Stokes, Fick or Stokes–Einstein (for the drag of a
sphere its footnote on p. 555 cites G. Kirchhoff, *Vorlesungen über Mechanik*, 26. Vorlesung § 4).
-/

namespace Einstein1905.Brownsche

open MeasureTheory

/-- § 3 (pp. 554–555): given the osmotic force balance `K ν = ∂p/∂x` (the "oder" form of (1), p. 554) at a
point `x` with `∂ν/∂x ≠ 0`, the diffusion balance (2), `ν v = D ∂ν/∂x` with the drift `v = K / (6 π k P)` (p. 555),
holds at `x` if and only if `D = stokesEinsteinD R T N k P = (R T / N) / (6 π k P)`. The print has (1) and (2) on
the whole column and goes from them to `D` (p. 555); the hypothesis `∂ν/∂x ≠ 0` and the converse direction are not
in the print. -/
def EqStokesEinstein1905 : Prop :=
  ∀ (R T N k P D K x : ℝ) (ν : ℝ → ℝ),
    0 < R → 0 < T → 0 < N → 0 < k → 0 < P →
    DifferentiableAt ℝ ν x → deriv ν x ≠ 0 →
    K * ν x = deriv (fun y => osmoticPressure R T N (ν y)) x →
    (ν x * stokesVelocity K k P = D * deriv ν x ↔ D = stokesEinsteinD R T N k P)

/-- § 4 (pp. 557–558): Einstein's Gaussian kernel `f(x, t) = (n / √(4 π D t)) exp(−x² / (4 D t))`
is a classical solution of the 1D diffusion equation `∂f/∂t = D ∂²f/∂x²` for all `D > 0`, `t > 0`. The print
says more (p. 558): `f` is the solution of (1) under its conditions at `t = 0` (`f(x, 0) = 0` for `x ≷ 0`,
`∫ f dx = n`); neither the initial condition nor uniqueness is stated here. -/
def EqDiffusionKernel1905 : Prop :=
  ∀ (n D x t : ℝ), 0 < D → 0 < t →
    deriv (fun τ => brownianDensity n D x τ) t =
      D * deriv (fun y => deriv (fun z => brownianDensity n D z t) y) x

/-- §§ 4–5 (pp. 558–559): Gaussian normalization `∫ f(x, t) dx = n` (p. 558, where the print imposes it as a
condition on `f`), second moment `∫ x² f(x, t) dx = 2 D t n` (the mean times `n`; the integral is not displayed),
mean-squared displacement `⟨x²⟩ = 2 D t` (for `n ≠ 0`; p. 559, `λ_x = √(2 D t)`), and Einstein's RMS displacement
formula `λ_x = √(2 D t) = √t · √((R T / N) / (3 π k P))` (p. 559, § 5). -/
def EqMeanSqDisplacement1905 : Prop :=
  (∀ (n D t : ℝ), 0 < D → 0 < t →
    (∫ x : ℝ, brownianDensity n D x t) = n ∧
    (∫ x : ℝ, x ^ 2 * brownianDensity n D x t) = 2 * D * t * n ∧
    (n ≠ 0 → (∫ x : ℝ, x ^ 2 * brownianDensity n D x t) / (∫ x : ℝ, brownianDensity n D x t) =
      2 * D * t)) ∧
  (∀ (R T N k P t : ℝ), 0 < R → 0 < T → 0 < N → 0 < k → 0 < P → 0 < t →
    Real.sqrt (2 * stokesEinsteinD R T N k P * t) =
      Real.sqrt t * Real.sqrt ((R * T / N) / (3 * Real.pi * k * P)))

end Einstein1905.Brownsche
