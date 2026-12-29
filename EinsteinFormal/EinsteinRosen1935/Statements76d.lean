import EinsteinFormal.EinsteinRosen1935.Defs76d

/-!
# Statements for Einstein & Rosen (1935), § 3: combined field, electricity, leg 76d

A. Einstein and N. Rosen, *The Particle Problem in the General Theory of Relativity*, Physical Review **48** (1935), 73–77, § 3 (pp. 76–77). Each
statement is a `Prop`, proved in `Proofs76d`:

* `EqElectricEnergyTensor1935`: the energy tensor (7) and the field equations without denominators (9).
* `EqChargedSolution1935`: the solution (8), and the solution of note 4.
* `EqChargedBridge1935`: the bridge without mass (8a), and a bridge for every mass.
-/

namespace Einstein1935.EinsteinRosen

open Matrix Filter Topology
open EinsteinFormal.Core

/-- The potentials are twice continuously differentiable at `x`. -/
def PotentialC2At {n : ℕ} (φ : Point n → Fin n → ℝ) (x : Point n) : Prop :=
  ∀ μ : Fin n, ContDiffAt ℝ 2 (fun z => φ z μ) x

/-- § 3 (pp. 76–77): the tensor (7), `T_ik = ¼ g_ik φ_αβ φ^αβ − φ_iα φ_k^α`, and the equations (9).

1. "`T₄⁴` is positive for the case of the special relativity theory": there it is half the sum of the squares of the six components `φ_ik`, `i < k` (the
   value is unprinted).
2. "`T_α^α` is zero", for every symmetric `g_ik` with `g ≠ 0`, in four dimensions.
3. The left sides of (9) are `g²` times those of (6) and of `R_ik + φ_iα φ_k^α − ¼ g_ik φ_αβ φ^αβ = 0` where `g ≠ 0`, for metrics with continuous second
   derivatives. They are written here with the cofactors of the `g_μν` and have no denominators, as in (3a). -/
def EqElectricEnergyTensor1935 : Prop :=
  (∀ (φ : Point 4 → Fin 4 → ℝ) (x : Point 4), ∑ k : Fin 4, emTensor minkowskiEinstein φ x 3 k * invMetric minkowskiEinstein x k 3
    = 1 / 2 * (fieldTensor φ x 0 1 ^ 2 + fieldTensor φ x 0 2 ^ 2 + fieldTensor φ x 1 2 ^ 2
      + fieldTensor φ x 0 3 ^ 2 + fieldTensor φ x 1 3 ^ 2 + fieldTensor φ x 2 3 ^ 2)) ∧
  (∀ (g : MetricField 4) (φ : Point 4 → Fin 4 → ℝ) (x : Point 4), (∀ i k : Fin 4, g x i k = g x k i) → (g x).det ≠ 0 →
    ∑ i : Fin 4, ∑ k : Fin 4, invMetric g x i k * emTensor g φ x i k = 0) ∧
  (∀ (n : ℕ) (g : MetricField n) (φ : Point n → Fin n → ℝ) (x : Point n), MetricC2At g x → (g x).det ≠ 0 →
    (∀ μ : Fin n, maxwellStar g φ x μ = (g x).det ^ 2 * maxwellDiv g φ x μ) ∧
    (∀ i k : Fin n, fieldStar g φ x i k = (g x).det ^ 2 * (ricci g x i k + fieldProd (invMetric g x) (fieldTensor φ x) i k
      - 1 / 4 * g x i k * fieldSq (invMetric g x) (fieldTensor φ x))))

/-- § 3 (p. 77): the solution (8), `φ₄ = ε/r`, `ds² = −dr²/(1 − 2m/r − ε²/2r²) − r²(dθ² + sin²θ dφ²) + (1 − 2m/r − ε²/2r²) dt²`.

1. It satisfies (6), and (4) with "the negative of" (7) in place of `T_ik`, `R_ik − ½ g_ik R = +T_ik`, where `r ≠ 0`, `1 − 2m/r − ε²/2r² ≠ 0` and
   `sin θ ≠ 0`. This holds for all real `m` and `ε`: they "are independent constants of integration".
2. Note 4: with "the usual sign for `T_ik`", that is with (7) itself in (4), "the solution would involve `+ε²` instead of `−ε²`".
3. Note 4 adds that then no "solution free from singularities" is obtained "by making a coordinate transformation". This is read here for `2m² < ε²`, which
   includes the case `m = 0` of (8a): `1 − 2m/r + ε²/2r²` has no zero for `r > 0`, so that there is no `r` at which `g₄₄` could vanish as in (8a), and it
   tends to infinity for `r → 0`. The statement about all coordinate transformations is not formalized. -/
def EqChargedSolution1935 : Prop :=
  (∀ (m ε : ℝ) (x : Point 4), x 0 ≠ 0 → chargeFactor m (ε ^ 2) (x 0) ≠ 0 → Real.sin (x 1) ≠ 0 →
    (∀ μ : Fin 4, maxwellDiv (gCharge m (ε ^ 2)) (potCharge ε) x μ = 0) ∧
    (∀ i k : Fin 4, einsteinTensor (gCharge m (ε ^ 2)) x i k = emTensor (gCharge m (ε ^ 2)) (potCharge ε) x i k)) ∧
  (∀ (m ε : ℝ) (x : Point 4), x 0 ≠ 0 → chargeFactor m (-ε ^ 2) (x 0) ≠ 0 → Real.sin (x 1) ≠ 0 →
    (∀ μ : Fin 4, maxwellDiv (gCharge m (-ε ^ 2)) (potCharge ε) x μ = 0) ∧
    (∀ i k : Fin 4, einsteinTensor (gCharge m (-ε ^ 2)) x i k = -emTensor (gCharge m (-ε ^ 2)) (potCharge ε) x i k)) ∧
  (∀ m ε : ℝ, 2 * m ^ 2 < ε ^ 2 → (∀ r : ℝ, 0 < r → 0 < chargeFactor m (-ε ^ 2) r) ∧
    Tendsto (chargeFactor m (-ε ^ 2)) (𝓝[>] 0) atTop)

/-- § 3 (p. 77): the charged bridges, for `ε ≠ 0`.

1. "If in Eq. (8) (with `m = 0`) one replaces `r` by the variable `u` according to the equation `u² = r² − ε²/2`", one obtains (8a): stated for
   `r = (u² + ε²/2)^½` and `u ≠ 0`, both for the metric and for `φ₄`.
2. The solution (8a), `φ₄ = ε/(u² + ε²/2)^½`, `ds² = −du² − (u² + ε²/2)(dθ² + sin²θ dφ²) + [2u²/(2u² + ε²)] dt²`, "is free from singularities for all
   finite points": the `g_μν` and `φ₄` are regular functions and (9) holds at every point, also for `u = 0`, where `g₄₄` and `g` vanish.
3. "for the removal of the singularity it is not necessary to take the ponderable mass `m` positive": for every real `m`, (8) has a bridge. The print gives
   the case `m = 0` only; the substitution used here, `r = r₀ + u²` with `r₀ = m + (m² + ε²/2)^½ > 0`, is unprinted. It gives regular functions and (9) at every
   point, also for `u = 0`, where `g₄₄` and `g` vanish. -/
def EqChargedBridge1935 : Prop :=
  ∀ ε : ℝ, ε ≠ 0 →
    (∀ x : Point 4, x 0 ≠ 0 →
      let r : ℝ → ℝ := fun u => Real.sqrt (u ^ 2 + ε ^ 2 / 2)
      x 0 ^ 2 = r (x 0) ^ 2 - ε ^ 2 / 2 ∧
      (radialJac (deriv r (x 0)))ᵀ * gCharge 0 (ε ^ 2) (radialMap r x) * radialJac (deriv r (x 0)) = gCharge0 ε x ∧
      potCharge ε (radialMap r x) = potCharge0 ε x) ∧
    (∀ x : Point 4,
      (∀ μ ν : Fin 4, ContDiffAt ℝ ⊤ (fun z => gCharge0 ε z μ ν) x) ∧ (∀ μ : Fin 4, ContDiffAt ℝ ⊤ (fun z => potCharge0 ε z μ) x) ∧
      (∀ μ : Fin 4, maxwellStar (gCharge0 ε) (potCharge0 ε) x μ = 0) ∧
      (∀ i k : Fin 4, fieldStar (gCharge0 ε) (potCharge0 ε) x i k = 0) ∧
      (x 0 = 0 → gCharge0 ε x 3 3 = 0 ∧ (gCharge0 ε x).det = 0)) ∧
    (∀ m : ℝ, 0 < rCharge m ε ∧
      (∀ x : Point 4, x 0 ≠ 0 →
        let r : ℝ → ℝ := fun u => rCharge m ε + u ^ 2
        (radialJac (deriv r (x 0)))ᵀ * gCharge m (ε ^ 2) (radialMap r x) * radialJac (deriv r (x 0)) = gChargeM m ε x ∧
        potCharge ε (radialMap r x) = potChargeM m ε x) ∧
      (∀ x : Point 4,
        (∀ μ ν : Fin 4, ContDiffAt ℝ ⊤ (fun z => gChargeM m ε z μ ν) x) ∧ (∀ μ : Fin 4, ContDiffAt ℝ ⊤ (fun z => potChargeM m ε z μ) x) ∧
        (∀ μ : Fin 4, maxwellStar (gChargeM m ε) (potChargeM m ε) x μ = 0) ∧
        (∀ i k : Fin 4, fieldStar (gChargeM m ε) (potChargeM m ε) x i k = 0) ∧
        (x 0 = 0 → gChargeM m ε x 3 3 = 0 ∧ (gChargeM m ε x).det = 0)))

end Einstein1935.EinsteinRosen
