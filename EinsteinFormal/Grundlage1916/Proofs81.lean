import EinsteinFormal.Grundlage1916.Statements81

/-!
# Proof of the statement of leg 81
-/

set_option autoImplicit false

namespace Einstein1916.Grundlage

open Matrix Finset EinsteinFormal.Core

private lemma rot_jac (ω : ℝ) (y : Point 4) :
    coordJac (rotMap ω) y = !![1, 0, 0, 0; 0, 1, 0, ω; 0, 0, 1, 0; 0, 0, 0, 1] := by
  have hp : ∀ i : Fin 4, HasFDerivAt (fun z : Point 4 => z i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) y := fun i => hasFDerivAt_apply i y
  have h1 := (hp 1).add ((hp 3).const_mul ω)
  ext a m
  simp only [coordJac, Matrix.of_apply, pderiv]
  fin_cases a
  · show fderiv ℝ (fun z : Point 4 => z 0) y (Pi.single m 1) = _
    rw [(hp 0).fderiv]; fin_cases m <;> simp
  · show fderiv ℝ (fun z : Point 4 => z 1 + ω * z 3) y (Pi.single m 1) = _
    rw [show (fun z : Point 4 => z 1 + ω * z 3) = (fun z : Point 4 => z 1) + fun z => ω * z 3 from rfl, h1.fderiv]
    fin_cases m <;> simp
  · show fderiv ℝ (fun z : Point 4 => z 2) y (Pi.single m 1) = _
    rw [(hp 2).fderiv]; fin_cases m <;> simp
  · show fderiv ℝ (fun z : Point 4 => z 3) y (Pi.single m 1) = _
    rw [(hp 3).fderiv]; fin_cases m <;> simp

private lemma rot_metric (ω : ℝ) (y : Point 4) : pullbackMetric (rotMap ω) cylG y =
    !![-1, 0, 0, 0; 0, -(y 0 ^ 2), 0, -(y 0 ^ 2) * ω; 0, 0, -1, 0; 0, -(y 0 ^ 2) * ω, 0, 1 - (ω * y 0) ^ 2] := by
  unfold pullbackMetric
  rw [rot_jac]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [cylG, rotMap, Matrix.mul_apply, Fin.sum_univ_four, Matrix.diagonal_apply] <;> ring

theorem eqDisc775 : EqDisc775 := by
  intro ω R hR hω
  have hpos : 0 < 1 - (ω * R) ^ 2 := by linarith
  have hs : 0 < √(1 - (ω * R) ^ 2) := Real.sqrt_pos.mpr hpos
  have hlt : ω ≠ 0 → √(1 - (ω * R) ^ 2) < 1 := by
    intro h
    rw [Real.sqrt_lt' one_pos]
    have : 0 < (ω * R) ^ 2 := by positivity
    linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨fun y hy => by rw [rot_metric]; simp [hy], fun y hy => by rw [rot_metric]; simp [hy], hlt⟩
  · have : ∀ s : ℝ, rodSq (pullbackMetric (rotMap ω) cylG) ![s, 0, 0, 0] ![1, 0, 0] = 1 := by
      intro s; rw [rodSq, rot_metric]; simp [Fin.sum_univ_three]
    simp [this]
  · have : ∀ f : ℝ, √(rodSq (pullbackMetric (rotMap ω) cylG) ![R, f, 0, 0] ![0, 1, 0]) = R / √(1 - (ω * R) ^ 2) := by
      intro f
      have h : rodSq (pullbackMetric (rotMap ω) cylG) ![R, f, 0, 0] ![0, 1, 0] = R ^ 2 / (1 - (ω * R) ^ 2) := by
        rw [rodSq, rot_metric]
        have hne : 1 - (ω * R) ^ 2 ≠ 0 := hpos.ne'
        simp only [Fin.sum_univ_three]
        simp
        rw [eq_div_iff hne, add_mul, div_mul_cancel₀ _ hne]
        ring
      rw [h, Real.sqrt_div (by positivity), Real.sqrt_sq hR.le]
    simp only [this, intervalIntegral.integral_const, smul_eq_mul]
    ring
  · intro h; subst h; simp; field_simp
  · intro h
    have hlt := hlt h
    have e : 2 * Real.pi * R / √(1 - (ω * R) ^ 2) / (2 * R) = Real.pi / √(1 - (ω * R) ^ 2) := by field_simp
    rw [e, lt_div_iff₀ hs]
    nlinarith [Real.pi_pos]

end Einstein1916.Grundlage
