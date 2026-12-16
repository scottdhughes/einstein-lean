import EinsteinFormal.EinsteinRosen1935.Defs76

/-!
# Statements for Einstein & Rosen (1935): Bridge Metric & Kruskal Light-Cone Lemma, leg 76

Strictly proof-isolated statement file (imports only `Defs76`). Each statement is a `Prop`, proved in `Proofs76`:

* `EqEinsteinRosenBridgeMetric`: proves symmetry, `ℤ₂` sheet-reflection invariance `gER α (erReflect x) = gER α x`,
  finite metric values at the throat `u = 0`, exact determinant `−4 (u² + α)⁴ u² sin² θ`, inverse `gERInv α`,
  and isometric pullback `(erToSchwJac x)ᵀ * gSchw α (erToSchwMap α x) * erToSchwJac x = gER α x` on BOTH sheets.
* `EqEinsteinRosenVacuumAndThroat`: proves all 16 vacuum Einstein field equations (`ricci = 0`, `ricciScalar = 0`,
  `einsteinTensor = 0`) directly for `gER α` on `erChart α x`, plus the minimal-area throat `A(u) ≥ 4 π α²`
  (achieved iff `u = 0`) and strict Morris–Thorne-style flaring-out condition `A'(0) = 0, A''(0) = 16 π α > 0`.
* `EqEinsteinRosenKruskalNonTraversable`: maps both bridge sheets into `gKruskal` (`X² − T² = kruskalImplicit`,
  sending `u > 0` into Region I `X > |T|`, `u = 0` collapsed in `t` to `(0, 0)`, and `u < 0` into Region III `X < −|T|`) and proves
  a light-cone lemma (setting of Fuller–Wheeler 1962 non-traversability): no curve `(X(s), T(s))` in the coordinate
  plane with `|X'(s)| ≤ T'(s)` starting in Region I can ever reach Region III.
-/

namespace Einstein1935.EinsteinRosen

open Matrix Set
open EinsteinFormal.Core
open Einstein1916.Schwarzschild

/-- Einstein–Rosen (1935) two-sheeted bridge geometry: symmetry, `ℤ₂` reflection invariance (`u ↦ −u`),
throat metric values at `u = 0`, determinant `−4 (u² + α)⁴ u² sin² θ`, explicit inverse `gERInv α`,
and exact isometric pullback from `gSchw α` on both exterior sheets (`u > 0` and `u < 0`). In print, all on p. 75: the
pullback, as the step from (5) to (5a) by `u² = r − 2m`; (5a), a diagonal line element, of which the symmetry is a part,
and which at `u = 0` has `g_uu = −4α`; `g₄₄ = 0`, and with it `g = 0`, at `u = 0`; and, in words, the symmetry about
`u = 0` ("two congruent parts", and note 2; here for every real `α`). Unprinted: that the reflection is an involution,
the value of the determinant and that it is not zero off the throat and the axis (the nearest is note 2, that the sign
of `g` does not change at `u = 0`), the inverse and the Jacobian. -/
def EqEinsteinRosenBridgeMetric : Prop :=
  (∀ (α : ℝ) (x : Point 4),
    (∀ μ ν : Fin 4, gER α x μ ν = gER α x ν μ) ∧
    erReflect (erReflect x) = x ∧
    gER α (erReflect x) = gER α x) ∧
  (∀ (α θ φ t : ℝ), 0 < α →
    gER α ![0, θ, φ, t] 0 0 = -(4 * α) ∧
    gER α ![0, θ, φ, t] 3 3 = 0) ∧
  (∀ (α : ℝ) (x : Point 4), 0 < α →
    (gER α x).det = -(4 * (x 0 ^ 2 + α) ^ 4 * x 0 ^ 2 * Real.sin (x 1) ^ 2)) ∧
  (∀ (α : ℝ) (x : Point 4), erChart α x →
    (gER α x).det ≠ 0 ∧ invMetric (gER α) x = gERInv α x) ∧
  (∀ (α : ℝ) (x : Point 4), 0 < α → x 0 ≠ 0 →
    (∀ a μ : Fin 4, pderiv (fun z => erToSchwMap α z a) μ x = erToSchwJac x a μ) ∧
    (erToSchwJac x)ᵀ * gSchw α (erToSchwMap α x) * erToSchwJac x = gER α x)

/-- Vacuum Einstein field equations and throat flare-out for the Einstein–Rosen bridge (`erChart α x`, `0 < α`):
(1) all 16 components `ricci (gER α) x μ ν = 0`, `ricciScalar (gER α) x = 0`, `einsteinTensor (gER α) x μ ν = 0`;
(2) minimal throat 2-sphere area `A(u) = 4 π (u² + α)² ≥ 4 π α²` (equality iff `u = 0`), critical throat
    condition `A'(0) = 0`, and strict flaring-out curvature `A''(0) = 16 π α > 0`.
In print: the field equations, as the claim of p. 75 that (5a) satisfies (3a), the Ricci equations multiplied by `g²`
(`einsteinTensor = 0` is the same system in its other form); that claim includes `u = 0`, which `erChart` leaves out
with the axis. `A(u) ≥ 4 π α²`, with equality only at `u = 0`, is, for the radius, in words on p. 75: as `u` goes from
`−∞` to `+∞`, `r` goes from `+∞` to `2m` and again to `+∞`; Fuller–Wheeler (1962), Fig. 5, p. 924, has the least
circumference `2π r_min = 4π m*`, in Kruskal's `u` on `v = 0`. Unprinted: the scalar, and the two derivatives of the
area at `u = 0` with the sign of the second. -/
def EqEinsteinRosenVacuumAndThroat : Prop :=
  (∀ (α : ℝ) (x : Point 4), erChart α x →
    (∀ μ ν : Fin 4, ricci (gER α) x μ ν = 0) ∧
    ricciScalar (gER α) x = 0 ∧
    (∀ μ ν : Fin 4, einsteinTensor (gER α) x μ ν = 0)) ∧
  (∀ (α u : ℝ), 0 < α →
    4 * Real.pi * α ^ 2 ≤ erSphereArea α u ∧
    (erSphereArea α u = 4 * Real.pi * α ^ 2 ↔ u = 0)) ∧
  (∀ α : ℝ, 0 < α →
    deriv (erSphereArea α) 0 = 0 ∧
    deriv (deriv (erSphereArea α)) 0 = 16 * Real.pi * α ∧
    0 < deriv (deriv (erSphereArea α)) 0)

/-- Global Kruskal–Szekeres pullback (collapsing the `t`-direction at the throat `u = 0`) and
a light-cone lemma in the setting of Fuller–Wheeler (1962) non-traversability:
(1) for all `(u, θ, φ, t)` (`α > 0`), `erKruskalMap` satisfies `X² − T² = kruskalImplicit α (u² + α)`,
    matches `erKruskalJac`, and pulls `gKruskal` back identically to `gER α` across `u > 0`, `u = 0`, and `u < 0`;
(2) `u > 0` lands in Region I (`|T| < X` and equals `kruskalMapI (erToSchwMap x)`), `u = 0` sits at `(0, 0)`,
    and `u < 0` lands in Region III (`X < −|T|`);
(3) a curve `(X(s), T(s))` with `|X'(s)| ≤ T'(s)` on `[s₀, s₁]` beginning in Region I (`|T(s₀)| < X(s₀)`)
    has `0 < X(s₁) + T(s₁)`, and so does not end in Region III (`¬ (X(s₁) < −|T(s₁)|)`).
In print: of (1), the equation for `X² − T²`, in Kruskal's (1960) Table II, p. 1744, and Fuller–Wheeler's (3), p. 924,
and the pullback, as Kruskal's transformation of Schwarzschild's form (1) into his (3), pp. 1743–1744, with the caption
of Fig. 2 for the other quadrants, after Einstein–Rosen's `u² = r − 2m`, p. 75 (neither paper has the two steps
together); `u = 0` is added here. (2): for `u > 0` the map is Kruskal's, Table II, p. 1744, at `r = u² + α`; the regions
are in the caption of his Fig. 2, p. 1744: the exterior corresponds to `|v| < u`, "the whole line `r = 2m*`" to the
origin, and the left-hand quadrant has `u` and `v` replaced by their negatives (his `u`, `v` are `X`, `T`); see also
Fuller–Wheeler's Table II, p. 926. (3)'s conclusion is Fuller–Wheeler's statement that no experimenter in one region can
send a signal through the throat to an observer in the other, p. 922 (see also Kruskal, p. 1745), argued from the 45°
light lines of Fig. 4, p. 923, for light rays and timelike geodesics; here for every differentiable curve with
`|X'| ≤ T'`, from Region I to III only. `0 < X(s₁) + T(s₁)` is, for the boundary `X + T = 0` and a curve that starts in
Region I, what the caption of that figure says of the light rays between III and I, "boundaries which no other light
rays can ever cross"; the formula and the other curves are added here. Unprinted: that `erKruskalJac` is the Jacobian.
-/
def EqEinsteinRosenKruskalNonTraversable : Prop :=
  (∀ (α : ℝ) (x : Point 4), 0 < α →
    erKruskalMap α x 0 ^ 2 - erKruskalMap α x 3 ^ 2 = kruskalImplicit α (x 0 ^ 2 + α) ∧
    (∀ a μ : Fin 4, pderiv (fun z => erKruskalMap α z a) μ x = erKruskalJac α x a μ) ∧
    (erKruskalJac α x)ᵀ * gKruskal α (x 0 ^ 2 + α) (x 1) * erKruskalJac α x = gER α x ∧
    (0 < x 0 → erKruskalMap α x = kruskalMapI α (erToSchwMap α x) ∧ |erKruskalMap α x 3| < erKruskalMap α x 0) ∧
    (x 0 = 0 → erKruskalMap α x 0 = 0 ∧ erKruskalMap α x 3 = 0) ∧
    (x 0 < 0 → erKruskalMap α x 0 < -|erKruskalMap α x 3|)) ∧
  (∀ (X T : ℝ → ℝ) (s₀ s₁ : ℝ), s₀ ≤ s₁ →
    (∀ s ∈ Icc s₀ s₁, DifferentiableAt ℝ X s ∧ DifferentiableAt ℝ T s) →
    (∀ s ∈ Icc s₀ s₁, |deriv X s| ≤ deriv T s) →
    |T s₀| < X s₀ →
    0 < X s₁ + T s₁ ∧ ¬ (X s₁ < -|T s₁|))

end Einstein1935.EinsteinRosen
