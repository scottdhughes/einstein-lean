import EinsteinFormal.Penrose1965.Defs70

/-!
# Statements for Raychaudhuri (1955) focusing and Penrose (1965) singularity theorem, leg 70

Strictly proof-isolated statement file (imports only `Defs70`). Each statement is a `Prop`, proved in `Proofs70`:

* `EqRaychaudhuriDecomposition`: exact algebraic Raychaudhuri–Sachs optical-scalar decomposition for every
  `d × d` transverse velocity/null-gradient matrix `B` (`d ≥ 1`, covering both `d = 3` timelike and `d = 2` null
  congruences):
  (1) `B = (θ / d) I + σ + ω`;
  (2) `σᵀ = σ`, `tr(σ) = 0`, `ωᵀ = −ω`, `tr(ω) = 0`;
  (3) exact Raychaudhuri quadratic identity `tr(B²) = θ² / d + ‖σ‖² − ‖ω‖²`, with `‖σ‖² ≥ 0` and `‖ω‖² ≥ 0`;
  (4) irrotational focusing inequality: whenever `B = Bᵀ` (hypersurface-orthogonal, `ω = 0`) and `Rkk ≥ 0`
      (null/strong energy condition), `−tr(B²) − Rkk ≤ −θ² / d`, with equality iff `σ = 0 ∧ Rkk = 0`.
* `EqConjugatePointFocusing`: Raychaudhuri (1955) / Penrose (1965) finite-affine-parameter conjugate-point focusing
  theorem for any transverse dimension `d > 0` and initial convergence `θ₀ < 0`:
  (1) any `θ : ℝ → ℝ` differentiable on `[0, L]` (`0 ≤ L`) obeying `θ(0) = θ₀` and `θ'(λ) ≤ −θ(λ)² / d` on `[0, L]`
      MUST terminate strictly before the finite affine parameter `λ_* = −d / θ₀` (`L < −d / θ₀`), remains strictly
      negative (`θ(λ) ≤ θ₀ < 0`), and obeys the sharp Riccati bounds `θ(λ)⁻¹ ≥ θ₀⁻¹ + λ / d` and
      `θ(λ) ≤ focusingModel d θ₀ λ`;
  (2) the exact shear-free vacuum model `focusingModel d θ₀` saturates the differential inequality on `[0, −d / θ₀)`
      and blows up to `−∞` as `λ → (−d / θ₀)⁻` (`Tendsto ... (𝓝[<] (−d / θ₀)) atBot`).
* `EqPenroseTrappedFocusing`: Penrose (1965) closed trapped surfaces in Eddington–Finkelstein black-hole spacetime
  (`gEF`) and dynamical Oppenheimer–Snyder gravitational collapse (`osSurfaceRadius`):
  (1) exact future-directed null frame `(efNullIn, efNullOut α r)` for `gEF α y` on `r > 0`: both null,
      `gEF(n, l) = 1`, orthogonal to `∂_θ` and `∂_φ`, and exact sphere-area derivatives yield
      `efNullExpansionIn r = −2 / r` and `efNullExpansionOut α r = (1 − α / r) / r`;
  (2) exact trapped-surface classification for `α > 0`: untrapped for `r > α`, marginally outer trapped
      (`θ_+ = 0`, apparent horizon) at `r = α`, and strictly a Penrose closed trapped surface (`IsTrappedSphere α r`)
      iff `0 < r < α`, with explicit finite null focusing bounds `−2 / θ_- = r` and `−2 / θ_+ = 2 r² / (α − r)`
      obstructing smooth affine continuation of any irrotational NEC-obeying null congruence to `λ = 2 r² / (α − r)`;
  (3) dynamical trapped-surface formation in Oppenheimer–Snyder collapse (`a₀ > 0`, `χ₀ ∈ (0, π/2)`): the collapsing
      stellar surface `r = osSurfaceRadius a₀ χ₀ η` is untrapped for `η ∈ (0, η_h)`, marginally trapped at
      `η = η_h = osHorizonAngle χ₀`, and strictly a closed trapped surface for every `η ∈ (η_h, π)`.
-/

namespace Einstein1965.Penrose

open Matrix Finset Set Filter Topology
open EinsteinFormal.Core
open Einstein1916.Schwarzschild (gEF efLineElem)
open Einstein1939.OppenheimerSnyder (osMass osSurfaceRadius osHorizonAngle)

/-- Exact Raychaudhuri (1955) / Sachs (1961) decomposition of any `d × d` (`d ≥ 1`) transverse geodesic-deviation
tensor into expansion `θ`, symmetric trace-free shear `σ`, and antisymmetric vorticity `ω`, yielding the exact
quadratic identity `tr(B²) = θ² / d + ‖σ‖² − ‖ω‖²` and the irrotational focusing inequality under `Rkk ≥ 0`. -/
def EqRaychaudhuriDecomposition : Prop :=
  ∀ (d : ℕ), 0 < d → ∀ (B : Matrix (Fin d) (Fin d) ℝ),
    let θ := expansionScalar B
    let σ := shearTensor B
    let ω := vorticityTensor B
    B = (θ / (d : ℝ)) • (1 : Matrix (Fin d) (Fin d) ℝ) + σ + ω ∧
    σᵀ = σ ∧ σ.trace = 0 ∧
    ωᵀ = -ω ∧ ω.trace = 0 ∧
    0 ≤ frobNormSq σ ∧ 0 ≤ frobNormSq ω ∧
    (B * B).trace = θ ^ 2 / (d : ℝ) + frobNormSq σ - frobNormSq ω ∧
    (Bᵀ = B → ω = 0 ∧ frobNormSq ω = 0 ∧
      ∀ Rkk : ℝ, 0 ≤ Rkk →
        -(B * B).trace - Rkk ≤ -(θ ^ 2 / (d : ℝ)) ∧
        (-(B * B).trace - Rkk = -(θ ^ 2 / (d : ℝ)) ↔ σ = 0 ∧ Rkk = 0))

/-- Raychaudhuri (1955) / Penrose (1965) finite-affine-parameter conjugate-point focusing theorem: any initially
converging (`θ₀ < 0`) geodesic congruence obeying `θ' ≤ −θ² / d` (`d > 0`) cannot extend smoothly to affine
parameter `λ_* = −d / θ₀`, is bounded above by `focusingModel d θ₀`, and the model blows up to `−∞` at `λ_*`. -/
def EqConjugatePointFocusing : Prop :=
  ∀ (d θ₀ : ℝ), 0 < d → θ₀ < 0 →
    (∀ (L : ℝ) (θ θ' : ℝ → ℝ), 0 ≤ L →
      θ 0 = θ₀ →
      (∀ s ∈ Icc 0 L, HasDerivAt θ (θ' s) s ∧ θ' s ≤ -(θ s ^ 2 / d)) →
      L < -(d / θ₀) ∧
      ∀ s ∈ Icc 0 L,
        θ s ≤ θ₀ ∧ θ s < 0 ∧
        θ₀⁻¹ + s / d ≤ (θ s)⁻¹ ∧
        θ s ≤ focusingModel d θ₀ s) ∧
    (focusingModel d θ₀ 0 = θ₀ ∧
      (∀ s ∈ Ico 0 (-(d / θ₀)),
        HasDerivAt (focusingModel d θ₀) (-(focusingModel d θ₀ s ^ 2 / d)) s) ∧
      Tendsto (focusingModel d θ₀) (𝓝[<] (-(d / θ₀))) atBot)

/-- Penrose (1965) closed trapped surfaces in Eddington–Finkelstein black-hole geometry (`gEF`) and dynamical
Oppenheimer–Snyder collapse (`osSurfaceRadius`), with finite null focusing bounds and dynamical horizon trapping. -/
def EqPenroseTrappedFocusing : Prop :=
  (∀ (α : ℝ) (y : Point 4), 0 < y 0 →
    let r := y 0
    efLineElem α y efNullIn = 0 ∧
    efLineElem α y (efNullOut α r) = 0 ∧
    efInner α y efNullIn (efNullOut α r) = 1 ∧
    efInner α y efNullIn ![0, 1, 0, 0] = 0 ∧
    efInner α y efNullIn ![0, 0, 1, 0] = 0 ∧
    efInner α y (efNullOut α r) ![0, 1, 0, 0] = 0 ∧
    efInner α y (efNullOut α r) ![0, 0, 1, 0] = 0 ∧
    HasDerivAt (fun s => sphereArea (r - s)) (sphereArea r * efNullExpansionIn r) 0 ∧
    HasDerivAt (fun s => sphereArea (r + s * ((1 - α / r) / 2))) (sphereArea r * efNullExpansionOut α r) 0) ∧
  (∀ α : ℝ, 0 < α →
    (∀ r : ℝ, α < r → efNullExpansionIn r < 0 ∧ 0 < efNullExpansionOut α r) ∧
    (efNullExpansionIn α = -(2 / α) ∧ efNullExpansionIn α < 0 ∧ efNullExpansionOut α α = 0) ∧
    (∀ r : ℝ, IsTrappedSphere α r ↔ 0 < r ∧ r < α) ∧
    (∀ r : ℝ, 0 < r → r < α →
      -(2 / efNullExpansionIn r) = r ∧
      -(2 / efNullExpansionOut α r) = 2 * r ^ 2 / (α - r) ∧
      0 < 2 * r ^ 2 / (α - r) ∧
      ∀ (L : ℝ) (θ θ' : ℝ → ℝ), 0 ≤ L →
        θ 0 = efNullExpansionOut α r →
        (∀ s ∈ Icc 0 L, HasDerivAt θ (θ' s) s ∧ θ' s ≤ -(θ s ^ 2 / 2)) →
        L < 2 * r ^ 2 / (α - r))) ∧
  (∀ a₀ χ₀ : ℝ, 0 < a₀ → χ₀ ∈ Ioo 0 (Real.pi / 2) →
    let α := 2 * osMass a₀ χ₀
    let ηh := osHorizonAngle χ₀
    (∀ η ∈ Ioo 0 ηh, 0 < efNullExpansionOut α (osSurfaceRadius a₀ χ₀ η)) ∧
    efNullExpansionOut α (osSurfaceRadius a₀ χ₀ ηh) = 0 ∧
    (∀ η ∈ Ioo ηh Real.pi, IsTrappedSphere α (osSurfaceRadius a₀ χ₀ η)))

end Einstein1965.Penrose
