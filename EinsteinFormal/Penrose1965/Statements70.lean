import EinsteinFormal.Penrose1965.Defs70

/-!
# Statements for Raychaudhuri (1955) focusing comparison and trapped round spheres (setting of Penrose 1965), leg 70
(no geodesic incompleteness or singularity theorem is stated)

Strictly proof-isolated statement file (imports only `Defs70`). Each statement is a `Prop`, proved in `Proofs70`.
"Unprinted" means here: not in Raychaudhuri (1955), Sachs (1961) or Penrose (1965), nor, for the third statement, in
Eddington (1924), Finkelstein (1958) or Oppenheimer–Snyder (1939). Hawking–Ellis (1973) was not compared.

* `EqRaychaudhuriDecomposition`: algebraic Raychaudhuri–Sachs decomposition of every real `d × d` matrix `B`
  (`d ≥ 1`; the setting of the deformation matrix of a congruence, `d = 3` timelike or `d = 2` null, but no
  congruence is defined):
  (1) `B = (θ / d) I + σ + ω`;
  (2) `σᵀ = σ`, `tr(σ) = 0`, `ωᵀ = −ω`, `tr(ω) = 0`;
  (3) the quadratic identity `tr(B²) = θ² / d + ‖σ‖² − ‖ω‖²`, with `‖σ‖² ≥ 0` and `‖ω‖² ≥ 0`;
  (4) focusing inequality: whenever `B = Bᵀ` (so `ω = 0`), for any real
      `Rkk ≥ 0`, `−tr(B²) − Rkk ≤ −θ² / d`, with equality iff `σ = 0 ∧ Rkk = 0`.
* `EqConjugatePointFocusing`: Riccati focusing comparison lemma (toward Raychaudhuri (1955) / Penrose (1965)
  focusing; no geodesics or conjugate points are stated) for any `d > 0` and initial value `θ₀ < 0`:
  (1) any `θ : ℝ → ℝ` differentiable on `[0, L]` (`0 ≤ L`) obeying `θ(0) = θ₀` and `θ'(λ) ≤ −θ(λ)² / d` on `[0, L]`
      MUST terminate strictly before the finite affine parameter `λ_* = −d / θ₀` (`L < −d / θ₀`), remains strictly
      negative (`θ(λ) ≤ θ₀ < 0`), and obeys the sharp Riccati bounds `θ(λ)⁻¹ ≥ θ₀⁻¹ + λ / d` and
      `θ(λ) ≤ focusingModel d θ₀ λ`;
  (2) the exact shear-free vacuum model `focusingModel d θ₀` saturates the differential inequality on `[0, −d / θ₀)`
      and blows up to `−∞` as `λ → (−d / θ₀)⁻` (`Tendsto ... (𝓝[<] (−d / θ₀)) atBot`).
* `EqPenroseTrappedFocusing`: signs of the null expansions of the round spheres `r = const` of the
  Eddington–Finkelstein form (`gEF`), also along the surface radius `osSurfaceRadius` of the closed dust ball of
  `OppenheimerSnyder1939/Defs68` substituted into them (not the paper's own model, whose interior is the case
  `f² = 1`, p. 457; no closed surface, horizon or collapse spacetime is constructed):
  (1) exact future-directed null frame `(efNullIn, efNullOut α r)` for `gEF α y` on `r > 0`: both null,
      `gEF(n, l) = 1`, orthogonal to `∂_θ` and `∂_φ`, and the rates of change of the sphere area along them give
      `efNullExpansionIn r = −2 / r` and `efNullExpansionOut α r = (1 − α / r) / r`;
  (2) for `α > 0`: `θ_- < 0 < θ_+` for `r > α`, `θ_+ = 0` at `r = α`, and both expansions negative
      (`IsTrappedSphere α r`) iff `0 < r < α`, with explicit bounds `−2 / θ_- = r` and
      `−2 / θ_+ = 2 r² / (α − r)`, and any real `θ` with `θ(0) = θ_+` and the supplied `θ' ≤ −θ² / 2` on
      `[0, L]` has `L < 2 r² / (α − r)`;
  (3) at the radius `r = osSurfaceRadius a₀ χ₀ η` of that dust ball (`a₀ > 0`, `χ₀ ∈ (0, π/2)`),
      with `α = 2 osMass a₀ χ₀`: `θ_+ > 0` for `η ∈ (0, η_h)`, `θ_+ = 0` at `η = η_h = osHorizonAngle χ₀`, and
      `IsTrappedSphere` for every `η ∈ (η_h, π)`.
-/

namespace Einstein1965.Penrose

open Matrix Finset Set Filter Topology
open EinsteinFormal.Core
open Einstein1916.Schwarzschild (gEF efLineElem)
open Einstein1939.OppenheimerSnyder (osMass osSurfaceRadius osHorizonAngle)

/-- Raychaudhuri–Sachs decomposition of any `d × d` (`d ≥ 1`) real matrix `B` (standing for the projected gradient
of the velocity or ray vector of a congruence) into expansion `θ`, symmetric trace-free shear `σ`, and
antisymmetric vorticity `ω`, yielding the exact quadratic identity `tr(B²) = θ² / d + ‖σ‖² − ‖ω‖²` and the
irrotational focusing inequality for any real `Rkk ≥ 0`. In print, for `d = 2` or `d = 3`, here for every `d ≥ 1`: the
decomposition into "irreducible parts", with `σ` symmetric and its trace taken off, for `d = 2`, Sachs (1961), (4·11),
p. 319; the antisymmetry of `ω` and, in words, the signs of `‖σ‖²` and `‖ω‖²`, for `d = 3`, Raychaudhuri (1955),
p. 1124; the identity, for `d = 3`, in his (6)–(10), p. 1124, and, for `d = 2`, in the display before Sachs's (4·16),
p. 320; `ω = 0` and `‖ω‖² = 0` for `B = Bᵀ`, Sachs's (2·4), p. 312, for the gradient of a function; the inequality, for
`d = 2`, as Penrose's (1965) `(A^{1/2})″ = −A^{1/2} (|σ|² + Φ) ≤ 0` along a null ray, p. 59, and, for `d = 3`, in
Raychaudhuri's (14), p. 1124, at `Λ = 0`; and, for `d = 3` and without the term `Rkk`, that equality holds exactly for
`σ = 0`, in words, Raychaudhuri, p. 1124, before (7) and after (8). Unprinted: `tr(ω) = 0`, and that equality with the
term `Rkk` needs `Rkk = 0`. -/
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

/-- Riccati focusing comparison lemma (toward Raychaudhuri (1955) / Penrose (1965) focusing): any real `θ` with
`θ(0) = θ₀ < 0` obeying the supplied `θ' ≤ −θ² / d` (`d > 0`) on `[0, L]` has `L < λ_* = −d / θ₀`, is bounded above by
`focusingModel d θ₀`, and the model blows up to `−∞` at `λ_*`. In print, in words, that the parameter is bounded:
Penrose, p. 59, the area "becomes zero at a finite affine distance", and Raychaudhuri, p. 1125, "a singularity at a
finite time in the past"; the bound `−d / θ₀` is added here. The equation that the model satisfies is, for `d = 2`,
Sachs's (1961) (4·16), p. 320, without its rotation, shear and curvature terms, solved in his (5·12), p. 323, by
`θ = 1/v`; his `θ` is half of the one here. Unprinted: `θ(λ) ≤ θ₀ < 0`, the bound on `θ(λ)⁻¹`, the comparison with the
model, its value at 0 and its limit `−∞` (the nearest is Penrose's "caustic", p. 59). -/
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

/-- The null expansions of the round spheres of the Eddington–Finkelstein form (`gEF`) and their signs, also at the
radius `osSurfaceRadius` of the closed dust ball of `Defs68` (not Oppenheimer–Snyder's model); `L < 2 r² / (α − r)` for
every `θ` with `θ 0` equal to `efNullExpansionOut α r` and the supplied `θ' ≤ −θ² / 2` (no closed surface, horizon or
collapse spacetime is built). In print: `gEF` (with `α = 2 m`), Penrose (1965), p. 58, from which the null and
orthogonality relations of (1) are read off (that `l` is null, by the two terms that cancel), here for every real `α`;
that the speed of the second null direction depends on `r`, Eddington (1924), p. 192, in words, and Finkelstein (1958),
p. 967, by the light cones of Fig. 1, both with the time reversed, its value added here; in words, Penrose, p. 58, that
the sphere `t = const`, `2 m > r = const` is a trapped surface, whose two systems of null normals converge: that is
(2)'s `0 < r < α → IsTrappedSphere α r`, the rates of (1) added here; that such a system reaches area zero at a finite
distance, p. 59, the number `2 r² / (α − r)` added here; and that there are trapped surfaces after the matter has
contracted within `r = 2 m`, p. 58, of which the last clause of (3) is the case of this dust ball's surface. Unprinted:
`gEF(n, l) = 1`; the signs for `r > α` and the values at `r = α`; that a trapped sphere has `r < α`; `−2 / θ_- = r`,
`−2 / θ_+ = 2 r² / (α − r)` and that they are positive; and the signs of (3) for `η ≤ η_h` (the nearest is
Oppenheimer–Snyder (1939), p. 459, for their own ball). -/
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
