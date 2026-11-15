import EinsteinFormal.Elektrodynamik1905.Statements17
import EinsteinFormal.Elektrodynamik1905.Proofs16
import EinsteinFormal.Elektrodynamik1905.Proofs15
import EinsteinFormal.Elektrodynamik1905.Proofs12
import EinsteinFormal.Nov1915.Proofs

/-!
# Proofs of the statements for § 8 of *Zur Elektrodynamik bewegter Körper* (1905)

Proves `EinsteinFormal.Elektrodynamik1905.Statements17`:
* p. 913: the energy density (E² + H²)/8π of the wave of p. 910 is 2A² sin² Φ/8π for transverse amplitudes (|H₀| =
  |E₀|, leg 16's `transverse_cross`), and the integral of sin²(ωt + d) over a period is π/ω (Mathlib's
  `integral_sin_sq` after the substitution `integral_comp_mul_add`), so the mean density is A²/8π; the flux
  (V/4π) E × H is V·u·(a, b, c) by the transverse equations (E₀ × (n × E₀) = n |E₀|²); the moving sphere by
  unfolding, its centre at distance V|t|; the K-image of the k-event (ξ, η, ζ, 0) under `lorentz V (−v)` lies on
  the sphere exactly when the printed ellipsoid equation holds (`beta_neg` and V ≠ 0); the solid ellipsoid is the
  preimage of the solid sphere under the linear map with matrix [[β(1 − a v/V), 0, 0], [−bβv/V, 1, 0], [−cβv/V, 0, 1]],
  whose determinant β(1 − a v/V) is positive, so its volume is √(1 − (v/V)²)/(1 − (v/V) cos φ) times that of the
  sphere (`MeasureTheory.Measure.addHaar_preimage_linearMap`, `LinearMap.det_toLin'`, `Matrix.det_fin_three`); the
  solid sphere contains a cube and lies in a cube, so 0 < S < ∞; E′/E then from leg 16's `eq912Amplitude`, with
  the φ = 0 form from `eq912DopplerZero` and E′/E = ν′/ν by unfolding ω′;
* p. 914: A′ as the nonnegative root of p. 912's A′² (1 − (v/V) cos φ > 0 from |cos φ| ≤ 1), cos φ′ = a′ and
  ν′ = ω′/2π by unfolding; the reflection premise by unfolding, and (−a′, b′, c′) a unit vector from
  `eq912Aberration`;
* p. 915: "Rücktransformieren" is `eq911Phase` at −v; the middle members by `beta_neg` and the sign rules of −v;
  the right members by `field_simp` and `ring` after replacing β by 1/√(1 − (v/V)²), with 1 − 2(v/V) cos φ + (v/V)²
  = (cos φ − v/V)² + (1 − cos² φ) > 0; (a‴, b‴, c‴) a unit vector from `eq912Aberration` at −v; the energy balance
  fluxIn − fluxOut = P·v as a rational identity on the chain, P = (fluxIn − fluxOut)/v for v ≠ 0, P at v = 0 by
  `simp`, and the limit v → 0 by continuity (the denominator is 1 at v = 0).

Unprinted remarks: `nu3_printed_false` (the printed last denominator (1 − v/V)² of ν‴ fails at V = 2, v = 1,
φ = π/2, ω = 2π: the chain gives 5/3, the print 5), `pressure_first_order` (the exact expansion of P in v/V: the
first-order term −4(A²/8π)(v/V) cos φ is not zero, so "in erster Annäherung" is the zeroth order), `density_in_k`
(the mean density of the wave of k over its period 2π/ω′ is A′²/8π, from `eq913Density` applied to the k-wave:
"nach dem Relativitätsprinzip"), `cos_den_pos` (1 − cos φ · v/V > 0 for |v| < V).
-/


namespace Einstein1905.Elektrodynamik

open Einstein1915.Nov4 (Pt pd)
open MeasureTheory

/-! ## p. 913, the sphere and the ellipsoid; p. 914, the incident and the reflected light (proved here) -/

/-- |cos φ · v/V| < 1 for |v| < V, so 1 − cos φ · v/V > 0 (the denominator of A′ and a′ with no direction cosines
b, c at hand). -/
theorem cos_den_pos {V v : ℝ} (φ : ℝ) (hv : |v| < V) : 0 < 1 - Real.cos φ * (v / V) := by
  have hV : 0 < V := V_pos_of_abs_lt hv
  have hs : |v / V| < 1 := by rw [abs_div, abs_of_pos hV, div_lt_one hV]; exact hv
  have h : |Real.cos φ * (v / V)| < 1 := by
    rw [abs_mul]
    calc |Real.cos φ| * |v / V| ≤ 1 * |v / V| :=
          mul_le_mul_of_nonneg_right (Real.abs_cos_le_one φ) (abs_nonneg _)
      _ < 1 := by rw [one_mul]; exact hs
  linarith [(abs_lt.mp h).2]

theorem eq913Sphere : Eq913Sphere := by
  intro V v a b c R
  refine ⟨fun p => Iff.rfl, ?_, ?_⟩
  · intro hd t
    change a ^ 2 + b ^ 2 + c ^ 2 = 1 at hd
    linear_combination (V * t) ^ 2 * hd
  · intro hv ξ η ζ
    have hV : V ≠ 0 := (V_pos_of_abs_lt hv).ne'
    have h0 : lorentz V (-v) (ev ξ η ζ 0) 0 = 1 * beta V (-v) * (ξ - -v * 0) := rfl
    have h1 : lorentz V (-v) (ev ξ η ζ 0) 1 = 1 * η := rfl
    have h2 : lorentz V (-v) (ev ξ η ζ 0) 2 = 1 * ζ := rfl
    have h3 : lorentz V (-v) (ev ξ η ζ 0) 3 = 1 * beta V (-v) * (0 - -v / V ^ 2 * ξ) := rfl
    have e : (lorentz V (-v) (ev ξ η ζ 0) 0 - V * a * lorentz V (-v) (ev ξ η ζ 0) 3) ^ 2
        + (lorentz V (-v) (ev ξ η ζ 0) 1 - V * b * lorentz V (-v) (ev ξ η ζ 0) 3) ^ 2
        + (lorentz V (-v) (ev ξ η ζ 0) 2 - V * c * lorentz V (-v) (ev ξ η ζ 0) 3) ^ 2
        = ellLHS V v a b c ξ η ζ := by
      rw [h0, h1, h2, h3, beta_neg]
      unfold ellLHS
      field_simp
      ring
    refine ⟨?_, rfl⟩
    unfold OnSphere
    rw [e]

theorem eq914Incident : Eq914Incident := by
  intro V v ω φ A b c A6 hv
  have h1 : 0 < 1 - (v / V) ^ 2 := one_sub_sq_pos hv
  have hs : 0 < Real.sqrt (1 - (v / V) ^ 2) := Real.sqrt_pos.mpr h1
  have hsq : Real.sqrt (1 - (v / V) ^ 2) ^ 2 = 1 - (v / V) ^ 2 := Real.sq_sqrt h1.le
  have hden : 0 < 1 - Real.cos φ * (v / V) := cos_den_pos φ hv
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold ampl'; ring
  · unfold ampl'; rw [div_pow, hsq]; ring
  · intro hA
    unfold ampl'
    exact div_nonneg (mul_nonneg hA hden.le) hs.le
  · intro hd hT
    rw [(eq912Amplitude V v (Real.cos φ) b c A6 hv hd hT).1]
    have hA2 : 0 ≤ amp2E A6 := by unfold amp2E; positivity
    unfold ampl'
    rw [div_pow (Real.sqrt (amp2E A6) * (1 - Real.cos φ * (v / V))) (Real.sqrt (1 - (v / V) ^ 2)) 2,
      mul_pow (Real.sqrt (amp2E A6)) (1 - Real.cos φ * (v / V)) 2, hsq, Real.sq_sqrt hA2]
    ring
  · unfold a'; ring
  · unfold omega' beta
    field_simp

theorem eq914Reflected : Eq914Reflected := by
  intro V v ω φ A b c hv hd
  refine ⟨rfl, rfl, rfl, ?_⟩
  have h := (eq912Aberration V v (Real.cos φ) b c φ hv hd).2.1
  unfold cosRefl
  rw [neg_sq]
  exact h

/-! ## p. 913: the energy density and flux, the volume of the ellipsoid, the energy ratio -/

theorem eq913Density : Eq913Density := by
  intro V ω a b c A hd hT
  have hH := (transverse_cross A hd hT).2.2.2.2
  have hu (p : Pt) : energyDensity (planeWave A ω a b c V p) =
      (2 * amp2E A / (8 * Real.pi)) * Real.sin (phase ω a b c V p) ^ 2 := by
    calc
      _ = ((amp2E A + amp2H A) / (8 * Real.pi)) *
          Real.sin (phase ω a b c V p) ^ 2 := by
        unfold energyDensity planeWave amp2E amp2H
        ring
      _ = _ := by rw [hH]; ring
  constructor
  · intro hω x y z t₀
    let d : ℝ := -ω * (a * x + b * y + c * z) / V
    have hp (t : ℝ) : phase ω a b c V (ev x y z t) = ω * t + d := by
      simp only [phase, ev, Matrix.cons_val]
      dsimp [d]
      ring
    have hi : (∫ t in t₀..t₀ + 2 * Real.pi / ω, Real.sin (ω * t + d) ^ 2) =
        Real.pi / ω := by
      have h : (∫ t in t₀..t₀ + 2 * Real.pi / ω, Real.sin (ω * t + d) ^ 2) =
          ω⁻¹ • ∫ x in ω * t₀ + d..ω * (t₀ + 2 * Real.pi / ω) + d, Real.sin x ^ 2 :=
        intervalIntegral.integral_comp_mul_add (fun x => Real.sin x ^ 2) hω d
      rw [h, integral_sin_sq]
      have he : ω * (t₀ + 2 * Real.pi / ω) + d = (ω * t₀ + d) + 2 * Real.pi := by
        field_simp [hω]
        ring
      rw [he, Real.sin_add_two_pi, Real.cos_add_two_pi]
      simp only [smul_eq_mul]
      field_simp [hω]
      ring
    simp_rw [hu, hp]
    rw [intervalIntegral.integral_const_mul, hi]
    ring
  · have h0 : A 1 * A 5 - A 2 * A 4 = a * amp2E A := by
      rw [hT.2.2.1, hT.2.2.2]
      unfold amp2E
      linear_combination -(A 0) * hT.1
    have h1 : A 2 * A 3 - A 0 * A 5 = b * amp2E A := by
      rw [hT.2.1, hT.2.2.2]
      unfold amp2E
      linear_combination -(A 1) * hT.1
    have h2 : A 0 * A 4 - A 1 * A 3 = c * amp2E A := by
      rw [hT.2.1, hT.2.2.1]
      unfold amp2E
      linear_combination -(A 2) * hT.1
    intro p i
    rw [hu]
    fin_cases i <;> simp [poynting, planeWave]
    · linear_combination (V / (4 * Real.pi) * Real.sin (phase ω a b c V p) ^ 2) * h0
    · linear_combination (V / (4 * Real.pi) * Real.sin (phase ω a b c V p) ^ 2) * h1
    · linear_combination (V / (4 * Real.pi) * Real.sin (phase ω a b c V p) ^ 2) * h2

theorem eq913Volume : Eq913Volume := by
  intro V v a b c φ R hv hd ha
  have hden := direction_den_pos hv hd
  have hdetpos : 0 < beta V v * (1 - a * (v / V)) := mul_pos (beta_pos hv) hden
  let M : Matrix (Fin 3) (Fin 3) ℝ :=
    !![beta V v * (1 - a * (v / V)), 0, 0;
       -(b * beta V v * (v / V)), 1, 0;
       -(c * beta V v * (v / V)), 0, 1]
  have hM (u : Fin 3 → ℝ) : Matrix.toLin' M u =
      ![beta V v * (1 - a * (v / V)) * u 0,
        -(b * beta V v * (v / V)) * u 0 + u 1,
        -(c * beta V v * (v / V)) * u 0 + u 2] := by
    ext i
    fin_cases i <;> simp [M, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three]
  have he : ellipsoid3 V v a b c R = (Matrix.toLin' M) ⁻¹' (ball3 R) := by
    ext u
    change ellLHS V v a b c (u 0) (u 1) (u 2) ≤ R ^ 2 ↔
      (Matrix.toLin' M u) 0 ^ 2 + (Matrix.toLin' M u) 1 ^ 2 +
        (Matrix.toLin' M u) 2 ^ 2 ≤ R ^ 2
    rw [hM]
    simp only [Matrix.cons_val]
    have hq : ellLHS V v a b c (u 0) (u 1) (u 2) =
        (beta V v * (1 - a * (v / V)) * u 0) ^ 2 +
          (-(b * beta V v * (v / V)) * u 0 + u 1) ^ 2 +
          (-(c * beta V v * (v / V)) * u 0 + u 2) ^ 2 := by
      unfold ellLHS
      ring
    rw [hq]
  have hdet : LinearMap.det (Matrix.toLin' M) = beta V v * (1 - a * (v / V)) := by
    rw [LinearMap.det_toLin']
    dsimp [M]
    rw [Matrix.det_fin_three]
    simp
  constructor
  · rw [he, Measure.addHaar_preimage_linearMap (μ := volume)
      (by rw [hdet]; exact hdetpos.ne'), hdet]
    have hc : |(beta V v * (1 - a * (v / V)))⁻¹| =
        Real.sqrt (1 - (v / V) ^ 2) / (1 - v / V * Real.cos φ) := by
      rw [abs_of_pos (inv_pos.mpr hdetpos), ← ha]
      unfold beta
      have hs := (Real.sqrt_pos.mpr (one_sub_sq_pos hv)).ne'
      field_simp [hs, hden.ne']
    rw [hc]
  · intro hR
    have hinner : Metric.closedBall (0 : Fin 3 → ℝ) (R / 2) ⊆ ball3 R := by
      intro u hu
      have hn : ‖u‖ ≤ R / 2 := by
        simpa only [Metric.mem_closedBall, dist_zero_right] using hu
      have hc : ∀ i, |u i| ≤ R / 2 := by
        simpa only [Real.norm_eq_abs] using
          (pi_norm_le_iff_of_nonneg (by linarith : 0 ≤ R / 2)).mp hn
      have hs (i : Fin 3) : u i ^ 2 ≤ (R / 2) ^ 2 :=
        sq_le_sq' (abs_le.mp (hc i)).1 (abs_le.mp (hc i)).2
      change u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 ≤ R ^ 2
      nlinarith only [hs 0, hs 1, hs 2, sq_nonneg R]
    have houter : ball3 R ⊆ Metric.closedBall (0 : Fin 3 → ℝ) R := by
      intro u hu
      change u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 ≤ R ^ 2 at hu
      simp only [Metric.mem_closedBall, dist_zero_right]
      apply (pi_norm_le_iff_of_nonneg hR.le).mpr
      intro i
      rw [Real.norm_eq_abs]
      apply (sq_le_sq₀ (abs_nonneg _) hR.le).mp
      rw [sq_abs]
      fin_cases i
      · change u 0 ^ 2 ≤ R ^ 2
        nlinarith only [hu, sq_nonneg (u 1), sq_nonneg (u 2)]
      · change u 1 ^ 2 ≤ R ^ 2
        nlinarith only [hu, sq_nonneg (u 0), sq_nonneg (u 2)]
      · change u 2 ^ 2 ≤ R ^ 2
        nlinarith only [hu, sq_nonneg (u 0), sq_nonneg (u 1)]
    exact ⟨lt_of_lt_of_le (Metric.measure_closedBall_pos volume 0 (by linarith : 0 < R / 2))
        (measure_mono hinner),
      lt_of_le_of_lt (measure_mono houter) measure_closedBall_lt_top⟩

theorem eq913EnergyRatio : Eq913EnergyRatio := by
  intro V v ω a b c φ R A hv hd ha hT hR hA
  have hvol := eq913Volume V v a b c φ R hv hd ha
  have hden : 0 < 1 - v / V * Real.cos φ := by
    simpa only [ha, mul_comm] using direction_den_pos hv hd
  have hr : 0 ≤ Real.sqrt (1 - (v / V) ^ 2) / (1 - v / V * Real.cos φ) :=
    div_nonneg (Real.sqrt_nonneg _) hden.le
  have hs := (Real.sqrt_pos.mpr (one_sub_sq_pos hv)).ne'
  have hsq := Real.sq_sqrt (one_sub_sq_pos hv).le
  have hS : (volume (ball3 R)).toReal ≠ 0 :=
    (ENNReal.toReal_pos (hvol.2 hR).1.ne' (hvol.2 hR).2.ne).ne'
  have hvolR : (volume (ellipsoid3 V v a b c R)).toReal =
      (Real.sqrt (1 - (v / V) ^ 2) / (1 - v / V * Real.cos φ)) *
        (volume (ball3 R)).toReal := by
    rw [hvol.1, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr]
  have hAmp := (eq912Amplitude V v a b c A hv hd hT).1
  have hratio : energyE' V v a b c A R / energyE A R =
      (1 - v / V * Real.cos φ) / Real.sqrt (1 - (v / V) ^ 2) := by
    unfold energyE' energyE lightEnergy
    rw [hvolR, hAmp, ha]
    generalize hsr : v / V = s at hden hs hsq ⊢
    generalize hq : Real.sqrt (1 - s ^ 2) = q at hs hsq ⊢
    rw [← hsq]
    field_simp [hA, hS, Real.pi_pos.ne', hs, hden.ne']
  refine ⟨rfl, hratio, ?_, ?_⟩
  · intro hφ
    rw [hratio, hφ, Real.cos_zero, mul_one]
    simpa only [one_mul] using (eq912DopplerZero V v 1 hv).1
  · intro hω
    rw [hratio]
    unfold omega' beta
    rw [ha]
    field_simp [hω, hs, Real.pi_pos.ne', (V_pos_of_abs_lt hv).ne']

/-! ## p. 915: the reflected light in K, the radiation pressure, two unprinted remarks -/

theorem omega'_eq_ampl' (V v ω a : ℝ) :
    omega' V v ω a = ampl' V v ω a := by
  unfold omega' ampl' beta
  ring

theorem eq915Back : Eq915Back := by
  intro V v ω φ A b c hv hd
  have hv' : |-v| < V := by simpa only [abs_neg] using hv
  have hD := one_sub_sq_pos hv
  have hs0 : Real.sqrt (1 - (v / V) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr hD).ne'
  have hs2 := Real.sq_sqrt hD.le
  have hden := direction_den_pos hv hd
  have ha : Real.cos φ ^ 2 ≤ 1 := by
    change Real.cos φ ^ 2 + b ^ 2 + c ^ 2 = 1 at hd
    nlinarith only [hd, sq_nonneg b, sq_nonneg c]
  have hR : 0 < 1 - 2 * (v / V) * Real.cos φ + (v / V) ^ 2 := by
    have hp := mul_nonneg (sq_nonneg (v / V)) (sub_nonneg.mpr ha)
    have hq := sq_pos_of_pos hden
    nlinarith only [hp, hq]
  have hd'' : IsDirection (cosRefl (a' V v (Real.cos φ)))
      (b' V v (Real.cos φ) b) (c' V v (Real.cos φ) c) := by
    simpa only [IsDirection, cosRefl, neg_sq] using
      (eq912Aberration V v (Real.cos φ) b c φ hv hd).2.1
  have hamp (X : ℝ) :
      ampl' V (-v) (ampRefl (ampl' V v X (Real.cos φ))) (cosRefl (a' V v (Real.cos φ)))
        = X * (1 - 2 * (v / V) * Real.cos φ + (v / V) ^ 2) / (1 - (v / V) ^ 2) := by
    simp only [ampl', ampRefl, cosRefl, a', neg_div, neg_sq]
    generalize he : v / V = s at hD hs0 hs2 hden ⊢
    field_simp [hden.ne', hs0, hD.ne']
    ring_nf
    simp only [hs2]
    ring
  refine ⟨?_, ?_, ?_, ?_, hamp A, ?_, ?_, ?_⟩
  · intro ω'' a'' b'' c'' h p
    simpa only [neg_neg] using
      (eq911Phase V (-v) ω'' a'' b'' c'' hv' h).2.2.2.2.2 p
  · intro A'' a''
    simp only [ampl', neg_div, neg_sq]
    ring
  · intro a''
    simp only [a', neg_div]
    congr 1 <;> ring
  · intro ω'' a''
    simp only [omega', beta, neg_div, neg_sq]
    ring
  · simp only [a', cosRefl, neg_div]
    generalize he : v / V = s at hden hR ⊢
    field_simp [hden.ne', hR.ne']
    ring
  · calc
      _ = ampl' V (-v) (ampRefl (ampl' V v ω (Real.cos φ)))
          (cosRefl (a' V v (Real.cos φ))) / (2 * Real.pi) := by
        simp only [omegaRefl, omega'_eq_ampl', ampRefl]
      _ = _ := by rw [hamp ω]; ring
  · exact (eq912Aberration V (-v) (cosRefl (a' V v (Real.cos φ)))
      (b' V v (Real.cos φ) b) (c' V v (Real.cos φ) c) 0 hv' hd'').2.1

theorem eq915Pressure : Eq915Pressure := by
  intro V v φ A hv
  have hd : IsDirection (Real.cos φ) (Real.sin φ) 0 := by
    simp [IsDirection]
  have hback := eq915Back V v 0 φ A (Real.sin φ) 0 hv hd
  have hamp := hback.2.2.2.2.1
  have hcos := hback.2.2.2.2.2.1
  have hD := one_sub_sq_pos hv
  have hden := direction_den_pos hv hd
  have hR : 0 < 1 - 2 * (v / V) * Real.cos φ + (v / V) ^ 2 := by
    have hp := mul_nonneg (sq_nonneg (v / V)) (sub_nonneg.mpr (Real.cos_sq_le_one φ))
    have hq := sq_pos_of_pos hden
    nlinarith only [hp, hq]
  have hbalance : fluxIn V v A (Real.cos φ)
      - fluxOut V v (ampl' V (-v) (ampRefl (ampl' V v A (Real.cos φ)))
          (cosRefl (a' V v (Real.cos φ))))
          (a' V (-v) (cosRefl (a' V v (Real.cos φ))))
        = pressure V v A (Real.cos φ) * v := by
    rw [hamp, hcos]
    unfold fluxIn fluxOut pressure
    have hV : V ≠ 0 := (V_pos_of_abs_lt hv).ne'
    generalize hs : v / V = s at hD hR ⊢
    have hv_eq : v = s * V := (div_eq_iff hV).mp hs
    rw [hv_eq]
    generalize hRdef : 1 - 2 * s * Real.cos φ + s ^ 2 = R at hR ⊢
    field_simp [hD.ne', hR.ne', Real.pi_ne_zero]
    rw [← hRdef]
    ring
  refine ⟨rfl, fun _ _ => rfl, hbalance, ?_, rfl, ?_, ?_⟩
  · intro hv0
    exact (eq_div_iff hv0).2 hbalance.symm
  · simp [pressure]
  · have hc : ContinuousAt (fun w : ℝ => pressure V w A (Real.cos φ)) 0 := by
      unfold pressure
      fun_prop (disch := norm_num)
    simpa [pressure] using hc.tendsto

/-- p. 915, the printed ν‴ = ν(1 − 2(v/V) cos φ + (v/V)²)/(1 − v/V)² (last denominator as printed) is false: with
ν‴ = ω‴/2π on the chain of `Eq915Back`, the witness V = 2, v = 1, φ = π/2, ω = 2π has ν‴ = 5/3 while the printed
right side is 5. -/
theorem nu3_printed_false :
    ¬ ∀ (V v ω φ : ℝ), |v| < V →
      omega' V (-v) (omegaRefl (omega' V v ω (Real.cos φ))) (cosRefl (a' V v (Real.cos φ))) / (2 * Real.pi)
        = ω / (2 * Real.pi) * (1 - 2 * (v / V) * Real.cos φ + (v / V) ^ 2) / (1 - v / V) ^ 2 := by
  intro h
  have hv : |(1 : ℝ)| < 2 := by norm_num
  have hd : IsDirection (Real.cos (Real.pi / 2)) 1 0 := by
    norm_num [IsDirection]
  have hactual := (eq915Back 2 1 (2 * Real.pi) (Real.pi / 2) 0 1 0 hv hd).2.2.2.2.2.2.1
  have hprinted := h 2 1 (2 * Real.pi) (Real.pi / 2) hv
  norm_num [Real.cos_pi_div_two, Real.pi_ne_zero] at hactual hprinted
  linarith

/-- p. 915, "in erster Annäherung": the exact expansion of the printed P in v/V,
P = 2(A²/8π)(cos² φ − 2(v/V) cos φ) + 2(A²/8π)(v/V)²(1 + cos² φ − 2(v/V) cos φ)/(1 − (v/V)²) for |v| < V; the
first-order term −4(A²/8π)(v/V) cos φ is not zero, so the printed first approximation 2(A²/8π) cos² φ is the zeroth
order (the mirror at rest). -/
theorem pressure_first_order {V v φ A : ℝ} (hv : |v| < V) :
    pressure V v A (Real.cos φ)
      = 2 * (A ^ 2 / (8 * Real.pi)) * (Real.cos φ ^ 2 - 2 * (v / V) * Real.cos φ)
        + 2 * (A ^ 2 / (8 * Real.pi)) * (v / V) ^ 2 * (1 + Real.cos φ ^ 2 - 2 * (v / V) * Real.cos φ)
          / (1 - (v / V) ^ 2) := by
  unfold pressure
  have hD := (one_sub_sq_pos hv).ne'
  generalize he : v / V = s at hD ⊢
  field_simp [hD, Real.pi_ne_zero]
  ring

/-! ## Unprinted -/

/-- p. 911 as one function: the wave seen from k, `prime6 1 V v (planeWave A ω a b c V)`, is the plane wave of k
with amplitudes `fieldT 1 V v A`, frequency ω′ and normal (a′, b′, c′) (the six lines of leg 16's `eq911Fields`
and the phase identity `eq911Phase`, assembled). -/
theorem prime6_planeWave {V v ω a b c : ℝ} (A : Fin 6 → ℝ) (hv : |v| < V) (hd : IsDirection a b c) :
    prime6 1 V v (planeWave A ω a b c V)
      = planeWave (fieldT 1 V v A) (omega' V v ω a) (a' V v a) (b' V v a b) (c' V v a c) V := by
  funext q i
  have hp := (eq911Phase V v ω a b c hv hd).2.2.2.2.2 q
  simp only [prime6, planeWave, fieldT, hp, phase']
  fin_cases i <;> simp <;> ring

/-- p. 913, "nach dem Relativitätsprinzip A′²/8π als die Lichtenergie im bewegten System": the wave of k has the
mean energy density A′²/8π = `amp2E (fieldT 1 V v A)`/8π over its period 2π/ω′ at any point of k, by `eq913Density`
applied to the wave of k (its normal (a′, b′, c′) is a unit vector, `eq912Aberration`, and its amplitudes are
transverse to it, `transverse_in_k`). For |v| < V, ω ≠ 0, direction cosines and transverse amplitudes. -/
theorem density_in_k {V v ω a b c : ℝ} (A : Fin 6 → ℝ) (hv : |v| < V) (hω : ω ≠ 0) (hd : IsDirection a b c)
    (hT : Transverse A a b c) (ξ η ζ τ₀ : ℝ) :
    ∫ τ in τ₀..τ₀ + 2 * Real.pi / omega' V v ω a,
        energyDensity (prime6 1 V v (planeWave A ω a b c V) (ev ξ η ζ τ))
      = 2 * Real.pi / omega' V v ω a * (amp2E (fieldT 1 V v A) / (8 * Real.pi)) := by
  rw [prime6_planeWave A hv hd]
  have hω' : omega' V v ω a ≠ 0 :=
    mul_ne_zero (mul_ne_zero hω (beta_pos hv).ne') (direction_den_pos hv hd).ne'
  have hd' : IsDirection (a' V v a) (b' V v a b) (c' V v a c) := (eq912Aberration V v a b c 0 hv hd).2.1
  have hT' := transverse_in_k A hv hω hd hT
  exact (eq913Density V (omega' V v ω a) (a' V v a) (b' V v a b) (c' V v a c) (fieldT 1 V v A) hd' hT').1
    hω' ξ η ζ τ₀

/-- p. 915, the prose "auftreffende … Energie" and "sich entfernende Energie": both fluxes are positive under the
incidence condition v < V cos φ (the light overtakes the mirror), for |v| < V, A ≠ 0 and direction cosines (cos φ, b,
c): the arriving energy is A²/8π (V cos φ − v) and the leaving energy A‴²/8π (−V cos φ‴ + v) = A‴²/8π · V(1 −
(v/V)²)(cos φ − v/V)/(1 − 2(v/V) cos φ + (v/V)²), with A‴ ≠ 0. -/
theorem flux_pos {V v φ A b c : ℝ} (hv : |v| < V) (hA : A ≠ 0) (hd : IsDirection (Real.cos φ) b c)
    (hinc : v < V * Real.cos φ) :
    0 < fluxIn V v A (Real.cos φ)
      ∧ 0 < fluxOut V v (ampl' V (-v) (ampRefl (ampl' V v A (Real.cos φ))) (cosRefl (a' V v (Real.cos φ))))
          (a' V (-v) (cosRefl (a' V v (Real.cos φ)))) := by
  have hV : 0 < V := V_pos_of_abs_lt hv
  obtain ⟨q, rfl⟩ : ∃ q, v = V * q := ⟨v / V, by field_simp⟩
  have hqq : V * q / V = q := mul_div_cancel_left₀ q hV.ne'
  have h1 : 0 < 1 - q ^ 2 := by have := one_sub_sq_pos hv; rwa [hqq] at this
  have hc2 : Real.cos φ ^ 2 ≤ 1 := by
    change Real.cos φ ^ 2 + b ^ 2 + c ^ 2 = 1 at hd
    nlinarith [sq_nonneg b, sq_nonneg c]
  have hD : 0 < 1 - 2 * q * Real.cos φ + q ^ 2 := by
    nlinarith [sq_nonneg (Real.cos φ - q)]
  have hqc : q < Real.cos φ := lt_of_mul_lt_mul_left hinc hV.le
  obtain ⟨-, -, -, -, h5, h6, -, -⟩ := eq915Back V (V * q) 0 φ A b c hv hd
  simp only [hqq] at h5 h6
  refine ⟨?_, ?_⟩
  · unfold fluxIn
    have : 0 < V * Real.cos φ - V * q := by linarith
    positivity
  · rw [h5, h6]
    unfold fluxOut
    have hA3 : A * (1 - 2 * q * Real.cos φ + q ^ 2) / (1 - q ^ 2) ≠ 0 :=
      div_ne_zero (mul_ne_zero hA hD.ne') h1.ne'
    have hA3sq : 0 < (A * (1 - 2 * q * Real.cos φ + q ^ 2) / (1 - q ^ 2)) ^ 2 := by positivity
    have hpi : 0 < 8 * Real.pi := by positivity
    refine mul_pos (div_pos hA3sq hpi) ?_
    have e : -V * -(((1 + q ^ 2) * Real.cos φ - 2 * q) / (1 - 2 * q * Real.cos φ + q ^ 2)) + V * q
        = V * (1 - q ^ 2) * (Real.cos φ - q) / (1 - 2 * q * Real.cos φ + q ^ 2) := by
      rw [eq_div_iff hD.ne']
      have hND : ((1 + q ^ 2) * Real.cos φ - 2 * q) / (1 - 2 * q * Real.cos φ + q ^ 2)
          * (1 - 2 * q * Real.cos φ + q ^ 2) = (1 + q ^ 2) * Real.cos φ - 2 * q := div_mul_cancel₀ _ hD.ne'
      linear_combination V * hND
    rw [e]
    have : 0 < Real.cos φ - q := by linarith
    positivity

end Einstein1905.Elektrodynamik
