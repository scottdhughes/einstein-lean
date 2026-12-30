import Mathlib

/-!
# A zero of a quadratic map near an approximate zero, with an onto derivative

`Q` is a symmetric bilinear map from a real vector space `U` (no norm on `U` is used) to a complete normed space `Y`, `v₀` a point of `U`
at which `Q v₀ v₀` is small, and `B : Y → U` a linear map that is nearly a right inverse of `W ↦ 2 Q(v₀, W)`. From four numbers `r`, `ε`,
`K`, `R` with `r + ε R + K R² ≤ R` and `ε + 2 K R < 1` it follows that some `v = v₀ + B y`, `‖y‖ ≤ R`, has `Q v v = 0` exactly, and that
`W ↦ Q(v, W)` maps the range of `B`, so all the more `U`, onto `Y` (`exists_zero_of_approx_right_inverse`).

The numbers can come from any computation that bounds them; the theorem does not depend on how `v₀` and `B` were found.
-/

namespace EinsteinCore

variable {U Y : Type*} [AddCommGroup U] [Module ℝ U] [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- A linear map of a complete normed space that differs from the identity by less than 1 in norm is onto. -/
theorem surjective_of_near_id (T : Y →ₗ[ℝ] Y) {c : ℝ} (hc : c < 1) (hT : ∀ y, ‖y - T y‖ ≤ c * ‖y‖) : Function.Surjective T := by
  intro z
  have hL : LipschitzWith c.toNNReal fun w => z + (w - T w) := by
    refine LipschitzWith.of_dist_le_mul fun a b => ?_
    have e : z + (a - T a) - (z + (b - T b)) = (a - b) - T (a - b) := by rw [map_sub]; abel
    rw [dist_eq_norm, dist_eq_norm, e]
    exact (hT _).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal c) (norm_nonneg _))
  have hC : ContractingWith c.toNNReal fun w => z + (w - T w) := ⟨by rw [← Real.toNNReal_one]; exact (Real.toNNReal_lt_toNNReal_iff one_pos).2 hc, hL⟩
  refine ⟨hC.fixedPoint, ?_⟩
  have h : z + (hC.fixedPoint - T hC.fixedPoint) = hC.fixedPoint := hC.fixedPoint_isFixedPt
  have h' : z - T hC.fixedPoint = 0 := by
    have : z + (hC.fixedPoint - T hC.fixedPoint) - hC.fixedPoint = 0 := by rw [h, sub_self]
    rw [← this]; abel
  exact (sub_eq_zero.1 h').symm

/-- Let `‖Q(v₀, v₀)‖ ≤ r`, `‖y − 2 Q(v₀, B y)‖ ≤ ε ‖y‖` and `‖Q(B y, B z)‖ ≤ K ‖y‖ ‖z‖` for all `y`, `z`.
If `r + ε R + K R² ≤ R` and
`ε + 2 K R < 1` with `ε`, `K`, `R` nonnegative, there is `y` with `‖y‖ ≤ R` such that `Q(v₀ + B y, v₀ + B y) = 0` and every `z` in `Y` is
`Q(v₀ + B y, B w)` for some `w`. -/
theorem exists_zero_of_approx_right_inverse (Q : U →ₗ[ℝ] U →ₗ[ℝ] Y) (hQ : ∀ v w, Q v w = Q w v) (B : Y →ₗ[ℝ] U) (v₀ : U)
    {r ε K R : ℝ} (hr : ‖Q v₀ v₀‖ ≤ r) (hε : ∀ y, ‖y - (2 : ℝ) • Q v₀ (B y)‖ ≤ ε * ‖y‖)
    (hK : ∀ y z, ‖Q (B y) (B z)‖ ≤ K * ‖y‖ * ‖z‖) (ε0 : 0 ≤ ε) (K0 : 0 ≤ K) (R0 : 0 ≤ R)
    (h1 : r + ε * R + K * R ^ 2 ≤ R) (h2 : ε + 2 * K * R < 1) :
    ∃ y, ‖y‖ ≤ R ∧ Q (v₀ + B y) (v₀ + B y) = 0 ∧ ∀ z, ∃ w, Q (v₀ + B y) (B w) = z := by
  let Φ : Y → Y := fun y => -Q v₀ v₀ + (y - (2 : ℝ) • Q v₀ (B y)) - Q (B y) (B y)
  have hmaps : Set.MapsTo Φ (Metric.closedBall 0 R) (Metric.closedBall 0 R) := by
    intro y hy
    rw [mem_closedBall_zero_iff] at hy ⊢
    calc ‖Φ y‖ ≤ ‖-Q v₀ v₀ + (y - (2 : ℝ) • Q v₀ (B y))‖ + ‖Q (B y) (B y)‖ := norm_sub_le _ _
      _ ≤ ‖Q v₀ v₀‖ + ‖y - (2 : ℝ) • Q v₀ (B y)‖ + ‖Q (B y) (B y)‖ := by
          gcongr; exact (norm_add_le _ _).trans (by rw [norm_neg])
      _ ≤ r + ε * ‖y‖ + K * ‖y‖ * ‖y‖ := by gcongr; exacts [hε y, hK y y]
      _ ≤ r + ε * R + K * R * R := by gcongr
      _ ≤ R := by nlinarith
  have hlip : ∀ y ∈ Metric.closedBall (0 : Y) R, ∀ z ∈ Metric.closedBall (0 : Y) R, dist (Φ y) (Φ z) ≤ (ε + 2 * K * R) * dist y z := by
    intro y hy z hz
    rw [mem_closedBall_zero_iff] at hy hz
    have e : Φ y - Φ z = ((y - z) - (2 : ℝ) • Q v₀ (B (y - z))) - Q (B (y + z)) (B (y - z)) := by
      simp only [Φ, map_add, map_sub, LinearMap.add_apply, smul_sub, hQ (B z) (B y)]; abel
    rw [dist_eq_norm, dist_eq_norm, e]
    calc _ ≤ ‖(y - z) - (2 : ℝ) • Q v₀ (B (y - z))‖ + ‖Q (B (y + z)) (B (y - z))‖ := norm_sub_le _ _
      _ ≤ ε * ‖y - z‖ + K * ‖y + z‖ * ‖y - z‖ := add_le_add (hε _) (hK _ _)
      _ ≤ ε * ‖y - z‖ + K * (R + R) * ‖y - z‖ := by gcongr; exact (norm_add_le _ _).trans (add_le_add hy hz)
      _ = _ := by ring
  have hC : ContractingWith (ε + 2 * K * R).toNNReal (hmaps.restrict Φ _ _) := by
    refine ⟨by rw [← Real.toNNReal_one]; exact (Real.toNNReal_lt_toNNReal_iff one_pos).2 h2, LipschitzWith.of_dist_le_mul fun a b => ?_⟩
    rw [Real.coe_toNNReal _ (by positivity)]
    exact hlip a a.2 b b.2
  obtain ⟨y, hy, hfix, -⟩ := hC.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hmaps
    (Metric.mem_closedBall_self R0) (edist_ne_top _ _)
  rw [mem_closedBall_zero_iff] at hy
  refine ⟨y, hy, ?_, ?_⟩
  · have h : -Q v₀ v₀ + (y - (2 : ℝ) • Q v₀ (B y)) - Q (B y) (B y) = y := hfix
    have e : Q (v₀ + B y) (v₀ + B y) = y - (-Q v₀ v₀ + (y - (2 : ℝ) • Q v₀ (B y)) - Q (B y) (B y)) := by
      simp only [map_add, LinearMap.add_apply, hQ (B y) v₀, two_smul]; abel
    rw [e, h, sub_self]
  · have hs : Function.Surjective ((2 : ℝ) • (Q (v₀ + B y)) ∘ₗ B) := by
      refine surjective_of_near_id _ h2 fun w => ?_
      have e : w - ((2 : ℝ) • (Q (v₀ + B y)) ∘ₗ B) w = (w - (2 : ℝ) • Q v₀ (B w)) - (2 : ℝ) • Q (B y) (B w) := by
        simp only [LinearMap.smul_apply, LinearMap.comp_apply, map_add, LinearMap.add_apply, smul_add]; abel
      rw [e]
      calc _ ≤ ‖w - (2 : ℝ) • Q v₀ (B w)‖ + ‖(2 : ℝ) • Q (B y) (B w)‖ := norm_sub_le _ _
        _ ≤ ε * ‖w‖ + 2 * (K * ‖y‖ * ‖w‖) := by
            rw [norm_smul, Real.norm_ofNat]; exact add_le_add (hε w) (mul_le_mul_of_nonneg_left (hK y w) two_pos.le)
        _ ≤ ε * ‖w‖ + 2 * (K * R * ‖w‖) := by gcongr
        _ = _ := by ring
    intro z
    obtain ⟨w, hw⟩ := hs z
    refine ⟨(2 : ℝ) • w, ?_⟩
    rw [← hw]; simp

end EinsteinCore
