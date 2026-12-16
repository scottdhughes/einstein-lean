import EinsteinFormal.Schwarzschild1916.Defs61b

/-!
# Statements for Eddington–Finkelstein (1924, 1958) and Kruskal–Szekeres (1960) black-hole horizons, leg 61b

Strictly proof-isolated statement file (imports only `Defs61b`). Each statement is a `Prop`, proved in `Proofs61b`.
"Unprinted" means here: not in Schwarzschild (1916), Eddington (1924), Finkelstein (1958), Kruskal (1960),
Szekeres (1960) or Penrose (1965).

* `EqEddingtonFinkelsteinRegular`: regularity across `r = α` in ingoing Eddington–Finkelstein coordinates. Eddington
  (1924) and Finkelstein (1958) display the time-reversed form; the form here is in Penrose (1965), p. 58 (see
  `Defs61b`). Finkelstein, p. 965, says that the surface `r = 2 m` "is not a singularity":
  (1) `efCoordMapExt` pulls `gEF α` back identically to `gSchw α` on the exterior `r > α` (and `efJac` matches
      the true Jacobian `pderiv (efCoordMapExt α · a) μ x`);
  (2) `gEF α` is symmetric, has non-vanishing determinant `−r⁴ sin² θ` and explicit inverse `gEFInv α` across
      all `r > 0`, `sin θ ≠ 0` (specifically including `r = α`);
  (3) `gEF α` satisfies all 16 vacuum Einstein field equations `R_{μν} = 0`, `R = 0`, `G_{μν} = 0` directly at
      every point of `efChart` — including the points with `r = α`.
* `EqHorizonTrappedSurface`: tangent-vector statements and a supplied infall curve, toward the one-way-membrane
  reading of `r = α`:
  (1) exact radial null-ray conditions (`v = const` ingoing rays and `2 ṙ = (1 − α/r) v̇` outgoing rays, which
      freeze at `ṙ = 0` on the horizon `r = α`);
  (2) causal-cone tilt: every causal vector (`efLineElem ≥ 0`) with `v̇ > 0` satisfies `ṙ ≤ 0` on the
      horizon `r = α` (and `ṙ < 0` if strictly timelike) and strictly `ṙ < 0` throughout the interior `0 < r < α`;
  (3) the curve of radial free fall from rest at infinity with a supplied tangent (the geodesic equation is not
      stated): `infallRadius α τ₀` satisfies `r(τ₀ − 2α/3) = α`, `r(τ) → 0` as `τ → τ₀⁻`, `dr/dτ = −√(α/r)`, and
      the supplied tangent has unit timelike line element `efLineElem = 1` for every `τ < τ₀`.
* `EqKruskalSzekeres`: Kruskal (1960) / Szekeres (1960) coordinates on Regions I and II, toward the maximal analytic
  extension (maximality, analyticity, and the curvature of `gKruskal` are not stated):
  (1) for every `α > 0`, `kruskalImplicit α` is strictly increasing on `(0, ∞)` and vanishes at `r = α`, and every
      `(X, T)` with `T² − X² < 1` determines a unique `r > 0` solving `(r/α − 1) e^{r/α} = X² − T²` (that it takes no
      value `≤ −1` is not stated);
  (2) the matrix `gKruskal α r θ` is nondegenerate on `r > 0, sin θ ≠ 0` (`kruskalFactor α r > 0`,
      `det = −F(r)² r⁴ sin² θ ≠ 0`), including at `r = α`, the value at `X = T = 0` (`F(α) = 4 α² e⁻¹`);
  (3) `kruskalMapI` (Region I, `r > α`) and `kruskalMapII` (Region II, `0 < r < α`) both satisfy
      `X² − T² = kruskalImplicit α r`, have true Jacobians `kruskalJacI` / `kruskalJacII`, and pull `gKruskal`
      back identically to `gSchw α`.
-/

namespace Einstein1916.Schwarzschild

open Matrix Filter Topology
open EinsteinFormal.Core

/-- Ingoing Eddington–Finkelstein coordinates (Eddington 1924 and Finkelstein 1958 display the time-reversed form, see
`Defs61b`). `gEF α` matches `gSchw α` via pullback on `r > α` and has `det = −r⁴ sin² θ`; on `efChart` (`r > 0` and
`sin θ ≠ 0`, including `r = α`) it is invertible and satisfies all 16 vacuum Einstein field equations `R_{μν} = 0`,
`R = 0`, `G_{μν} = 0`. In print, for the time-reversed form: the pullback, as Eddington's step from (1) to (3), p. 192,
and Finkelstein's (2.3), (2.4), p. 966; that the determinant does not vanish, in Finkelstein's coordinates, (2.2),
p. 966; and `R_{μν} = 0` across `r = α`, Finkelstein, p. 966, "it follows that `R_{μν} = 0` everywhere on 𝔐", the same
system of equations as the Einstein-tensor clause. Unprinted: the Jacobian, the symmetry (Szekeres, p. 289, has it for
metric tensors in general), the value of the determinant in this chart, the inverse and the scalar. -/
def EqEddingtonFinkelsteinRegular : Prop :=
  (∀ α : ℝ, ∀ x : Point 4, 0 < α → α < x 0 →
    (∀ a μ : Fin 4, pderiv (fun z => efCoordMapExt α z a) μ x = efJac α x a μ) ∧
    (efJac α x)ᵀ * gEF α (efCoordMapExt α x) * efJac α x = gSchw α x) ∧
  (∀ α : ℝ, ∀ y : Point 4,
    (∀ μ ν : Fin 4, gEF α y μ ν = gEF α y ν μ) ∧
    (gEF α y).det = -(y 0 ^ 4 * Real.sin (y 1) ^ 2) ∧
    (efChart y →
      (gEF α y).det ≠ 0 ∧
      invMetric (gEF α) y = gEFInv α y ∧
      (∀ μ ν : Fin 4, ricci (gEF α) y μ ν = 0) ∧
      ricciScalar (gEF α) y = 0 ∧
      (∀ μ ν : Fin 4, einsteinTensor (gEF α) y μ ν = 0)))

/-- Tangent-vector statements and an infall curve, toward Finkelstein's (1958) "unidirectional membrane" at `r = α`,
pp. 965 and 967 (no trapped surface is stated). The curve, its slope `dr/dτ = −√(α/r)` and its end at `r = 0` are
Szekeres's, (21), (22) and the display before them, p. 296, there inside `r = 2 m`, with `s = τ₀ − τ`; (20), p. 294, has
the slope outside as well. The unit norm of the tangent is (30), p. 297, with (29). The null rays of clause (1) are
those of (19), (20), p. 294, and of the arcs b), p. 295, and h), p. 296. All this is in the chart of Szekeres's
line element (1), p. 285, which leaves out `r = 2 m`. Eddington, p. 192, for the reversed time, has one of the rays and
says of the other that its velocity "depends on r". In words only: that causal influences cross `r = α` in one direction
is Finkelstein's, pp. 965, 967, for the reversed time, and that a particle inside can never get out and must reach
`r = 0` is in the caption of Kruskal's Fig. 2, p. 1744. Unprinted: the strict sign for a timelike vector at `r = α` and
the crossing time `τ₀ − 2α/3`. The clauses:
(1) exact radial null-ray split (`v̇ = 0` or `2 ṙ = (1 − α/r) v̇`), freezing outgoing light at `r = α`;
(2) causal-cone tilt: for any causal vector (`efLineElem α y u ≥ 0`) with `u 3 > 0` (this leaves out the ingoing null
    direction `u 3 = 0`), `u 0 ≤ 0` at `r = α` (strictly `< 0` if timelike `efLineElem > 0`), and strictly `u 0 < 0`
    for all `0 < r < α`;
(3) the curve of radial free fall from rest at infinity, crossing `r = α` at `τ₀ − 2α/3` and tending to `r = 0` as
    `τ → τ₀⁻`, with a supplied tangent of unit norm `efLineElem = 1` (the geodesic equation is not stated). -/
def EqHorizonTrappedSurface : Prop :=
  (∀ α : ℝ, ∀ y : Point 4, ∀ u : Fin 4 → ℝ,
    u 1 = 0 → u 2 = 0 →
    (efLineElem α y u = 0 ↔ u 3 = 0 ∨ 2 * u 0 = (1 - α / y 0) * u 3)) ∧
  (∀ α : ℝ, ∀ y : Point 4, ∀ u : Fin 4 → ℝ,
    0 < α → 0 < y 0 → 0 < u 3 → 0 ≤ efLineElem α y u →
    (y 0 = α → u 0 ≤ 0 ∧ (0 < efLineElem α y u → u 0 < 0)) ∧
    (y 0 < α → u 0 < 0)) ∧
  (∀ α τ₀ : ℝ, 0 < α →
    infallRadius α τ₀ (τ₀ - (2 / 3) * α) = α ∧
    Tendsto (infallRadius α τ₀) (𝓝[<] τ₀) (𝓝 0) ∧
    (∀ τ : ℝ, τ < τ₀ →
      let r := infallRadius α τ₀ τ
      0 < r ∧
      HasDerivAt (infallRadius α τ₀) (-Real.sqrt (α / r)) τ ∧
      ∀ θ φ v : ℝ,
        efLineElem α ![r, θ, φ, v] ![-Real.sqrt (α / r), 0, 0, (1 + Real.sqrt (α / r))⁻¹] = 1))

/-- Kruskal (1960) & Szekeres (1960) coordinates on Regions I and II of the Schwarzschild spacetime, toward its maximal
analytic extension (maximality is not stated). The relation `X² − T² = kruskalImplicit α r` and the two pullbacks are in
print: Kruskal, p. 1743 and p. 1744, Table II and the caption of Fig. 2, with `u, v = X, T` and the opposite sign of
`ds²`, and Szekeres, (8)–(11), (8′), (9′), pp. 286–287, with `u, v = 2e^{−1/2} X, 2e^{−1/2} T`. In words: the metric is
regular for `T² − X² < 1` (the caption of Kruskal's Fig. 2; also Szekeres, p. 287), `r = α` lies at `X² = T²` (the same
caption; Szekeres, p. 296), and the `r` of (1) is "determined" by Szekeres's (11), p. 287. `kruskalFactor` is Kruskal's
`f²`, Table II, from which its sign and its value at `r = α` are read off. Unprinted: that `kruskalImplicit α` is
increasing, the value of the determinant, and the two Jacobians. The clauses:
(1) `kruskalImplicit α` is strictly increasing on `(0, ∞)` and takes every value in `(-1, ∞)` exactly once,
    uniquely assigning `r > 0` to every `(X, T)` with `T² − X² < 1` (that it takes no value `≤ −1` is not stated);
(2) the matrix `gKruskal α r θ` is nondegenerate for all `r > 0`, `sin θ ≠ 0` (including `r = α`, the value at
    `X = T = 0`, `kruskalFactor α α = 4 α² e⁻¹`);
(3) `kruskalMapI` (Region I, `r > α`) and `kruskalMapII` (Region II, `0 < r < α`) satisfy
    `X² − T² = kruskalImplicit α r`, have true Jacobians `kruskalJacI` / `kruskalJacII`, and pull
    `gKruskal` back identically to `gSchw α`. -/
def EqKruskalSzekeres : Prop :=
  (∀ α : ℝ, 0 < α →
    StrictMonoOn (kruskalImplicit α) (Set.Ioi 0) ∧
    kruskalImplicit α α = 0 ∧
    (∀ X T : ℝ, T ^ 2 - X ^ 2 < 1 → ∃! r : ℝ, 0 < r ∧ kruskalImplicit α r = X ^ 2 - T ^ 2)) ∧
  (∀ α r θ : ℝ, 0 < α → 0 < r →
    0 < kruskalFactor α r ∧
    kruskalFactor α α = 4 * α ^ 2 * (Real.exp 1)⁻¹ ∧
    (gKruskal α r θ).det = -(kruskalFactor α r ^ 2 * r ^ 4 * Real.sin θ ^ 2) ∧
    (Real.sin θ ≠ 0 → (gKruskal α r θ).det ≠ 0)) ∧
  (∀ α : ℝ, ∀ x : Point 4, 0 < α → α < x 0 →
    kruskalMapI α x 0 ^ 2 - kruskalMapI α x 3 ^ 2 = kruskalImplicit α (x 0) ∧
    (∀ a μ : Fin 4, pderiv (fun z => kruskalMapI α z a) μ x = kruskalJacI α x a μ) ∧
    (kruskalJacI α x)ᵀ * gKruskal α (x 0) (x 1) * kruskalJacI α x = gSchw α x) ∧
  (∀ α : ℝ, ∀ x : Point 4, 0 < α → 0 < x 0 → x 0 < α →
    kruskalMapII α x 0 ^ 2 - kruskalMapII α x 3 ^ 2 = kruskalImplicit α (x 0) ∧
    (∀ a μ : Fin 4, pderiv (fun z => kruskalMapII α z a) μ x = kruskalJacII α x a μ) ∧
    (kruskalJacII α x)ᵀ * gKruskal α (x 0) (x 1) * kruskalJacII α x = gSchw α x)

end Einstein1916.Schwarzschild
