import EinsteinFormal.EinsteinRosen1935.Defs76d

/-!
# Definitions for Einstein & Rosen (1935), § 3: note 4, leg 76e

A. Einstein and N. Rosen, *The Particle Problem in the General Theory of Relativity*, Physical Review **48** (1935), 73–77, note 4 (p. 77).
Coordinates, signature and potential as in `Defs76d`. All definitions of this file are unprinted.

* `fieldStarSign κ`: `g² (R_ik − κ T_ik)` with the tensor (7), written with the cofactors. For `κ = 1` it is `fieldStar`, the left side of (9); for
  `κ = −1` it belongs to "the usual sign for `T_ik`".
* `rOuter m ε`: for `m > 0` and `ε² < 2m²` the largest zero of `1 − 2m/r + ε²/2r²`; `gChargeOuter m ε`, `potChargeOuter m ε`: the solution of note 4 in
  the variable `u` with `r = rOuter m ε + u²`.
-/

namespace Einstein1935.EinsteinRosen

open Matrix Finset
open EinsteinFormal.Core

/-- `g² (R_ik − κ T_ik)`, `T_ik` from (7), written with the cofactors `[g_μν]`. -/
noncomputable def fieldStarSign {n : ℕ} (κ : ℝ) (g : MetricField n) (φ : Point n → Fin n → ℝ) (x : Point n) (i k : Fin n) : ℝ :=
  ricciStar g x i k + κ * ((g x).det * fieldProd (g x).adjugate (fieldTensor φ x) i k
    - 1 / 4 * g x i k * fieldSq (g x).adjugate (fieldTensor φ x))

/-- `r₊ = m + (m² − ε²/2)^½`: for `m > 0` and `ε² < 2m²` the largest zero of `1 − 2m/r + ε²/2r²`. For `ε ≠ 0` there is one more, `2m − r₊`. -/
noncomputable def rOuter (m ε : ℝ) : ℝ := m + Real.sqrt (m ^ 2 - ε ^ 2 / 2)

/-- For `m > 0` and `ε² < 2m²`, the metric of note 4 in the variable `u` with `r = r₊ + u²`, `r₊ = rOuter m ε`, continued to `u = 0`. -/
noncomputable def gChargeOuter (m ε : ℝ) : MetricField 4 :=
  gStatic (fun u => 4 * (rOuter m ε + u ^ 2) ^ 2 / (2 * rOuter m ε - 2 * m + u ^ 2)) (fun u => (rOuter m ε + u ^ 2) ^ 2)
    (fun u => u ^ 2 * (2 * rOuter m ε - 2 * m + u ^ 2) / (rOuter m ε + u ^ 2) ^ 2)

/-- The potential `φ₄ = ε/r` in the variable `u` of `gChargeOuter`. -/
noncomputable def potChargeOuter (m ε : ℝ) : Point 4 → Fin 4 → ℝ := potStatic fun u => ε / (rOuter m ε + u ^ 2)

end Einstein1935.EinsteinRosen
