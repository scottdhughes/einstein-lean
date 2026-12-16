import EinsteinFormal.EinsteinRosen1935.Defs76b

/-!
# Statements for Einstein–Rosen (1935) Throat Degeneracy & Injectivity on Fixed-Time Slices, leg 76b

Strictly proof-isolated statement file (imports only `Defs76b`). Clarifies the exact geometric status of
`erKruskalMap`: it is a 4D map satisfying the pullback identity onto `gKruskal`, NOT a 4D diffeomorphic
embedding at the bifurcation throat `u = 0`, while being injective with positive Jacobian on every fixed-`t` slice:

* `EqEinsteinRosenThroatDegeneracyAndSliceEmbedding`: for every `α > 0`:
  (1) closed-form 4D Jacobian determinant `(u (u² + α) / (2 α³)) exp((u² + α) / α)`;
  (2) `det(erKruskalJac α x) = 0 ↔ u = 0`, and at `u = 0` the `t`-column vanishes (`∂X/∂t = ∂T/∂t = 0`);
  (3) 4D throat non-injectivity: distinct points `(0, θ, φ, t₁) ≠ (0, θ, φ, t₂)` map to the same bifurcation point,
      so `¬ Function.Injective (erKruskalMap α)`;
  (4) fixed-time spatial slices: for EVERY `t₀ : ℝ`, `erKruskalMap α` is injective on `{x | x 3 = t₀}`,
      and `erSpatialMap α t₀` is globally injective with true Jacobian `erSpatialJac α t₀` and strictly positive
      determinant everywhere (including `u = 0`).
-/

namespace Einstein1935.EinsteinRosen

open Matrix Set
open EinsteinFormal.Core

/-- Exact Jacobian determinant, throat non-injectivity, and fixed-time 3D slice injectivity for `erKruskalMap`:
clarifies that the 4D bridge map collapses the time direction at `u = 0` (`det J₄ = 0`, non-injective) while mapping
every fixed-`t₀` spatial slice injectively, with positive Jacobian determinant, across the throat. In print: the
collapse, in the caption of Kruskal's (1960) Fig. 2, p. 1744: "the whole line `r = 2m*`" of the `(r, T)` plane
corresponds to the origin `u = v = 0` (his `T`, `u`, `v` are `t`, `X`, `T` here), so that points told apart by `t` go to
one point. Unprinted: the determinant and its zero set; the vanishing `t`-column at the throat (the nearest is
Fuller–Wheeler (1962), p. 922, where the origin is a "singular point of Killing vector field"); the injectivity on the
slices (the nearest is Fuller–Wheeler's Fig. 5, p. 924, where, at `t = 0`, Kruskal's `u` runs from `+∞` to `−∞` over the
two sheets), and the spatial Jacobian with its positive determinant. -/
def EqEinsteinRosenThroatDegeneracyAndSliceEmbedding : Prop :=
  ∀ α : ℝ, 0 < α →
    (∀ x : Point 4,
      (erKruskalJac α x).det = (x 0 * (x 0 ^ 2 + α) / (2 * α ^ 3)) * Real.exp ((x 0 ^ 2 + α) / α)) ∧
    (∀ x : Point 4, (erKruskalJac α x).det = 0 ↔ x 0 = 0) ∧
    (∀ θ φ t : ℝ, erKruskalJac α ![0, θ, φ, t] 0 3 = 0 ∧ erKruskalJac α ![0, θ, φ, t] 3 3 = 0) ∧
    (∀ θ φ t₁ t₂ : ℝ, t₁ ≠ t₂ →
      ![(0 : ℝ), θ, φ, t₁] ≠ ![0, θ, φ, t₂] ∧
      erKruskalMap α ![0, θ, φ, t₁] = erKruskalMap α ![0, θ, φ, t₂]) ∧
    ¬ Function.Injective (erKruskalMap α) ∧
    (∀ t₀ : ℝ,
      Set.InjOn (erKruskalMap α) (erFixedTimeSlice t₀) ∧
      Function.Injective (erSpatialMap α t₀) ∧
      (∀ y : Point 3,
        (∀ a i : Fin 3, pderiv (fun z => erSpatialMap α t₀ z a) i y = erSpatialJac α t₀ y a i) ∧
        0 < (erSpatialJac α t₀ y).det))

end Einstein1935.EinsteinRosen
