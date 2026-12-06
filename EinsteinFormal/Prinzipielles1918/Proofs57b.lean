import EinsteinFormal.Prinzipielles1918.Proofs57

/-!
# Corollaries: *Prinzipielles zur allgemeinen Relativitätstheorie* (1918), leg 57

Two corollaries. `field1_gE_false` strengthens `EqMuss244` (i), which holds only vacuously: without the λ-term the
static field fails (1) at every point of the ball, with or without matter. `rhoDust_lt` states that the density falls in
time for the dust world of `EqMuss244` (ii).
-/

namespace Einstein1918.Prinzipielles

open Matrix Finset Filter Topology
open Einstein1915.Nov4 (Pt pd pd2 br ricci riem)

/-- For the static ansatz of 1917 without the λ-term, (1) holds at no point of the ball, for any ϰ and ρ: the static
spherical world needs the λ-term, with or without matter. -/
theorem field1_gE_false (R κ ρ : ℝ) (x : Pt) (hx : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 < R ^ 2) :
    ¬ Field1 κ (Einstein1917.Kosmologie.gE R)
      (lowT (Einstein1917.Kosmologie.gE R) (fun _ => Einstein1917.Kosmologie.T6 ρ)) x := by
  intro hF
  have h13 := ((field_gE_iff57 R κ 0
    (fun _ => Einstein1917.Kosmologie.T6 ρ) hx).2).mp hF
  have hcomp := Einstein1917.Kosmologie.eqEnd152.1 R κ ρ x hx
  have hzero := hcomp.2.mp (h13 3 3)
  have hinv : 1 / R ^ 2 = 0 := by
    simpa only [hzero, zero_div] using hcomp.1.mp (h13 0 0)
  exact (one_div_ne_zero (pow_ne_zero 2 (Einstein1917.Kosmologie.ball_ne hx))) hinv

/-- The density of the dust world falls along the matter: for ϰ > 0 and 0 < z₄ < w₄, ρ(w) < ρ(z). -/
theorem rhoDust_lt (κ : ℝ) (z w : Pt) (hκ : 0 < κ) (hz : 0 < z 3) (hzw : z 3 < w 3) :
    Einstein1917.Kosmologie.rhoDust κ w < Einstein1917.Kosmologie.rhoDust κ z := by
  unfold Einstein1917.Kosmologie.rhoDust
  exact div_lt_div_of_pos_left (by norm_num) (mul_pos hκ (pow_pos hz 6))
    (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hzw hz.le (by norm_num : 6 ≠ 0)) hκ)

end Einstein1918.Prinzipielles
