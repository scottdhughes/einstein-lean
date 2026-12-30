import EinsteinFormal.EinsteinRosen1935.Defs76e

/-!
# Statement for Einstein & Rosen (1935), § 3: note 4, leg 76e

A. Einstein and N. Rosen, *The Particle Problem in the General Theory of Relativity*, Physical Review **48** (1935), 73–77, note 4 (p. 77). The
statement is a `Prop`, proved in `Proofs76e`:

* `EqUsualSignBridge1935`: for which `m` and `ε` the solution of note 4 has a bridge at a zero of `g₄₄`, with "the usual sign for `T_ik`". Unprinted.
-/

namespace Einstein1935.EinsteinRosen

open Matrix Filter Topology
open EinsteinFormal.Core

/-- § 3, note 4 (p. 77), "the usual sign for `T_ik`": the solution `φ₄ = ε/r`, `ds² = −dr²/f − r²(dθ² + sin²θ dφ²) + f dt²` with
`f = 1 − 2m/r + ε²/2r²`, and bridges at a zero of `g₄₄ = f`. All clauses are unprinted.

1. `fieldStarSign (−1)` is `g² (R_ik + T_ik)`, `T_ik` from (7), where `g ≠ 0`, for metrics with continuous second derivatives.
   It is written with the cofactors, without denominators.
2. For `m > 0` and `ε² < 2m²` there is a bridge. `r₊ = m + (m² − ε²/2)^½` is a positive zero of `f`, and `r = r₊ + u²` gives regular functions
   `g_μν` and `φ₄`. They satisfy the equations without denominators, those for `φ_μ` in (9) and `g² (R_ik + T_ik) = 0`, at every point, also for
   `u = 0`, where `g₄₄` and `g` vanish. For `ε ≠ 0` the smaller zero of `f`, `2m − r₊`, is not treated.
3. For `m ≤ 0` (every `ε`) and for `2m² < ε²` (every `m`), `f` has no zero for `r > 0`.
4. For `m > 0` and `ε² = 2m²`, where `f = (1 − m/r)²`, there is no such bridge. Let `r = ρ(u)` be differentiable near `u = 0`, with `f = 0` at
   `u = 0`, and let `A` be continuous at `u = 0` with `A = ρ′²/f`, the new `−g₁₁`, at the points near `u = 0` with `f ≠ 0`. Then `ρ(u) = m` for all
   `u` near `0`.

Clauses 3 and 4 concern the places where `g₄₄ = 0`. Changes of `r` alone are treated, and only such places; other coordinate transformations are not. -/
def EqUsualSignBridge1935 : Prop :=
  (∀ (n : ℕ) (g : MetricField n) (φ : Point n → Fin n → ℝ) (x : Point n), MetricC2At g x → (g x).det ≠ 0 →
    ∀ i k : Fin n, fieldStarSign (-1) g φ x i k = (g x).det ^ 2 * (ricci g x i k + emTensor g φ x i k)) ∧
  (∀ m ε : ℝ, 0 < m → ε ^ 2 < 2 * m ^ 2 →
    0 < rOuter m ε ∧ chargeFactor m (-ε ^ 2) (rOuter m ε) = 0 ∧
    (∀ x : Point 4, x 0 ≠ 0 →
      let r : ℝ → ℝ := fun u => rOuter m ε + u ^ 2
      (radialJac (deriv r (x 0)))ᵀ * gCharge m (-ε ^ 2) (radialMap r x) * radialJac (deriv r (x 0)) = gChargeOuter m ε x ∧
      potCharge ε (radialMap r x) = potChargeOuter m ε x) ∧
    (∀ x : Point 4,
      (∀ μ ν : Fin 4, ContDiffAt ℝ ⊤ (fun z => gChargeOuter m ε z μ ν) x) ∧
      (∀ μ : Fin 4, ContDiffAt ℝ ⊤ (fun z => potChargeOuter m ε z μ) x) ∧
      (∀ μ : Fin 4, maxwellStar (gChargeOuter m ε) (potChargeOuter m ε) x μ = 0) ∧
      (∀ i k : Fin 4, fieldStarSign (-1) (gChargeOuter m ε) (potChargeOuter m ε) x i k = 0) ∧
      (x 0 = 0 → gChargeOuter m ε x 3 3 = 0 ∧ (gChargeOuter m ε x).det = 0))) ∧
  (∀ m ε : ℝ, m ≤ 0 ∨ 2 * m ^ 2 < ε ^ 2 → ∀ r : ℝ, 0 < r → 0 < chargeFactor m (-ε ^ 2) r) ∧
  (∀ m ε : ℝ, 0 < m → ε ^ 2 = 2 * m ^ 2 → ∀ ρ A : ℝ → ℝ, (∀ᶠ u in 𝓝 0, DifferentiableAt ℝ ρ u) → ContinuousAt A 0 →
    chargeFactor m (-ε ^ 2) (ρ 0) = 0 →
    (∀ᶠ u in 𝓝 0, chargeFactor m (-ε ^ 2) (ρ u) ≠ 0 → A u = deriv ρ u ^ 2 / chargeFactor m (-ε ^ 2) (ρ u)) →
    ∀ᶠ u in 𝓝 0, ρ u = m)

end Einstein1935.EinsteinRosen
