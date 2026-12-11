import EinsteinFormal.Brownsche1905.Defs65

/-!
# Statements for Einstein (1905), *Über die von der molekularkinetischen Theorie der Wärme geforderte Bewegung von in ruhenden Flüssigkeiten suspendierten Teilchen*, leg 65

A. Einstein, Annalen der Physik **17** (1905), 549–560.

Strictly proof-isolated statement file (imports only `Defs65`). Each statement is a `Prop`, proved in `Proofs65`:

* `EqStokesEinstein1905`: § 3 dynamic equilibrium between van 't Hoff osmotic drift (with Stokes drag) and
  Fick diffusion determines `D = (R T / N) / (6 π k P)` where `∂ν/∂x ≠ 0`.
* `EqDiffusionKernel1905`: § 4 Einstein's Gaussian density `brownianDensity n D x t` is an exact classical
  solution of the 1D diffusion PDE `∂f/∂t = D ∂²f/∂x²` for all `D > 0`, `t > 0`, `x ∈ ℝ`.
* `EqMeanSqDisplacement1905`: §§ 4–5 exact Lebesgue integrals proving total particle conservation
  `∫ x, f(x, t) = n`, exact second moment `∫ x, x² f(x, t) = 2 D t n`, normalized mean-squared displacement
  `⟨x²⟩ = 2 D t` for `n ≠ 0`, and Einstein's RMS displacement formula `√(2 D t) = √t · √((R T / N) / (3 π k P))`.
-/

namespace Einstein1905.Brownsche

open MeasureTheory

/-- § 3 (pp. 554–555): dynamic equilibrium between osmotic force balance `K ν = ∂p/∂x`, Stokes drift
`v = K / (6 π k P)`, and Fick diffusive flux `D ∂ν/∂x` holds (`ν v = D ∂ν/∂x`, for `∂ν/∂x ≠ 0`) if and
only if `D = stokesEinsteinD R T N k P = (R T / N) / (6 π k P)`. -/
def EqStokesEinstein1905 : Prop :=
  ∀ (R T N k P D K x : ℝ) (ν : ℝ → ℝ),
    0 < R → 0 < T → 0 < N → 0 < k → 0 < P →
    DifferentiableAt ℝ ν x → deriv ν x ≠ 0 →
    K * ν x = deriv (fun y => osmoticPressure R T N (ν y)) x →
    (ν x * stokesVelocity K k P = D * deriv ν x ↔ D = stokesEinsteinD R T N k P)

/-- § 4 (pp. 557–558): Einstein's Gaussian kernel `f(x, t) = (n / √(4 π D t)) exp(−x² / (4 D t))`
is an exact classical solution of the 1D diffusion equation `∂f/∂t = D ∂²f/∂x²` for all `D > 0`, `t > 0`. -/
def EqDiffusionKernel1905 : Prop :=
  ∀ (n D x t : ℝ), 0 < D → 0 < t →
    deriv (fun τ => brownianDensity n D x τ) t =
      D * deriv (fun y => deriv (fun z => brownianDensity n D z t) y) x

/-- §§ 4–5 (pp. 558–559): exact Gaussian normalization `∫ f(x, t) dx = n`, second moment
`∫ x² f(x, t) dx = 2 D t n`, mean-squared displacement `⟨x²⟩ = 2 D t` (for `n ≠ 0`), and Einstein's RMS
displacement formula `λ_x = √(2 D t) = √t · √((R T / N) / (3 π k P))`. -/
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
