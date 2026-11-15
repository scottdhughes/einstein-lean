import EinsteinFormal.Naeherung1916.Statements47
import EinsteinFormal.Naeherung1916.Proofs46
import EinsteinFormal.Gravitationswellen1918.Proofs42

/-!
# Proofs for *Näherungsweise Integration der Feldgleichungen der Gravitation* (1916), § 3 and the Nachtrag, leg 47

The eleven Props of `Statements47.lean`. § 3 is the computation that § 4 of *Über Gravitationswellen* (1918) redoes, and
most of its steps are lemmas of leg 42 (`EinsteinFormal.Gravitationswellen1918.Proofs42`); the Nachtrag uses § 2's
arrays and lemmas of leg 46 (`EinsteinFormal.Naeherung1916.Proofs46`); both opened by name.

* The mean and the total of p. 695: Σ A² and (Σ A_αα)² as traces, unchanged under QAQᵀ by leg 42's `conj_gram` and
  `trace_conj` (`sumsq_eq_trace`, `diag_sum_eq_trace`); every unit α goes to (1, 0, 0) by a rotation of determinant 1
  (`det_orth_sq`, `exists_rot_frame`, from leg 42's `exists_frame` and a reflection), so an invariant S′ with the
  value of (20) at (1, 0, 0) is leg 42's `ext20` (`ext20_e1`, `ext20_conj`); the mean is leg 42's `mean_ext20`, the
  gap `earlier_gap`, the radial case `brk30_iff`; `eqMean695`, `eqTotal695`.
* The units: the third derivative of J_s(τ/c) by Mathlib's `iteratedDeriv_comp_const_mul` (`iter3_scale`), the rate
  in erg per second by the chain rule, the iff through ϰX(1 − c)/(24πc⁴), the numbers with 3.1415 < π < 3.1416
  (`Real.pi_gt_d4`, `Real.pi_lt_d4`); `eqUnits695`.
* The Nachtrag's display for the Ansatz is (c_ν q_μ + c_μ q_ν) f″ with q = αc, by leg 41's `pdx_wave`, `box_wave`
  (Σ_λ c_λ² = 0), with no symmetry of α (`pdx2_wave`, `lhsNx_wave`); q is the rows (16) for symmetric α
  (`mulVec_cw`, by leg 46's `rows16_eq`); the ten equations hold exactly when q = 0 (`ten_iff`: the equation 11 gives
  q₁ = 0, then the equations μ1 give the rest); det(−1 + sα) by Mathlib's `Matrix.det_one_add_smul` and `det_neg`
  (`detg_smul`); `eqField696`.
* The ten equations with the trace: every solution is leg 46's `sum17` of its six constants (`eq_sum17`), whose
  trace is u₃ + u₅ (`trace_sum17`); d − f is symmetric with (16) (`typDF_symm`, `typDF_16`); the five arrays are
  independent by their entries 14, 24, 34, 23, 22 (`Fintype.linearIndependent_iff`); type a with v = 1 is a solution
  with α₁₁ ≠ 0; `eqTen696`.
* The coordinate waves: det(−1 + s·typ) by the expansion along the first row and `Matrix.det_fin_three`
  (`detg_typA` … `detg_typDF`; i² = −1 cancels the s² terms of a, b, c); ξ_ν = λ_ν F(x₁ − t) (`xiW_eq`) has
  ∂ξ_ν/∂x_μ = c_μ λ_ν F′ (leg 41's `pdx_wv`), so the symmetrized array is F′ (λcᵀ + cλᵀ) = F′ gam161 λ and the
  divergence F′ Σ λ_ν c_ν (`symd_xiW`, `divxi_xiW`); a, b, c are gam161 of λ = −(iv/2) c, −iv e₂, −iv e₃ with
  Σ λc = 0 (`typA_gam`, `typB_gam`, `typC_gam`, `lcA`, `lcB`, `lcC`, `wave_symd`); `eqGauge696`.
* The plane field of p. 694: for M(t − x₁) the derivatives are leg 42's `pdx_tw`, (4) is `div5x_mw`, t of (11) is
  leg 42's `t9errx` by its definition (`t9errx_mw`); with (4) the array of the M′ is symmetric with (16), so its sum of
  squares is M′₂₂² + 2M′₂₃² + M′₃₃² (leg 46's `sumsq16`), and ∂/∂t along the wave is the derivative of the profile
  (`pdc_tw`); `plane_t11x`. The control `Mc` with its derivatives (`hasDerivAt_Mc`); `eqPlane694`.
* (19): the Aufpunkt by `PiLp.norm_single`, (19) is `far7a` by definition, the bound is leg 42's `eqFar162`; `eq19`.
* The rows of p. 694: leg 42's partial integrations `eqMom_i`, `eqEn_ij` at the weights x₂ and x₂²/2
  (`rows694_i`), then (20), (21) with T₂₄ = T₄₂ and their combination as functions of the time; `eqRows694`.
* (22), (23)–(23b): leg 42's `eq22_ij` at the components 22, 33, 23 and `far7a`; the printed (23b) through
  ϰ/(4πR) ≠ 0; the witness is leg 42's radiating system turned to the x₂-axis (`ρv`, `Tv`, `cd_B1`, `cd_ρv`,
  `far_Av`, `far_B1`, `far_ρv`, `isoSys_Tv`, `divT_Tv`, `Tv33`, `vint_Tv11`), with J̈₂₂ = 12s ∫b and J̈₂₃ = 0
  (`d2Jm_v`); `eq23`.
* The intensity: the wave of (23)–(23b) is leg 42's `wave3` of the profiles `prof` (`M3`, `W3`, `wave3_W3`), it
  satisfies (4), and (18) for it is ϰ/64π²R² times the bracket of the J⃛ (`int695_scalar`, with leg 42's
  `hasDerivAt_prof`); `eqInt695`.
* Further lemmas. The linearized Riemann tensor `riemL` of −1 + γ: Schwarz's theorem for `pdc` and `pdx` (`pdx_eq`,
  `pdc2_comm`, `pdx2_eq`, `pdx2_comm`), the third derivatives in any order (`contDiff_pdx`, `p3_swap23`, `p3_swap12`),
  the second derivatives of a shift (`pdx_add`, restated since leg 44's is not imported; `pdx2_symd`), so a C³ shift has
  none (`riemL_symd`); for a wave (`riemL_wave`) the coordinate waves gam161 λ have none (`gam161_eq`, `riemL_gam161`),
  e and d − f have v f″/2 (`riemL_typE`, `riemL_typDF`), and through `riemL_congr` no C³ shift gives them near a point
  where v f″ ≠ 0; `no_shift_typE_typDF`. The linear shifts (`linF`, `pdx_lin`, `xiLinE`, `xiLinDF`, `symd_xiLinE`,
  `symd_xiLinDF`, `contDiff_lin`) give the constant arrays e and d − f; `lin_shift_controls`. The representative reading
  (`gam161_add`, `lamRep`, `lamRep_c`, `lamRep_eq`, `nachtrag_rep`); `nachtrag_representative`. With α_μ4 = 0;
  `nachtrag_gauge4`, `nachtrag_gauge4_conv`. The intensity of diag(0, k, 0); `ext20_diag_e2`.
-/

set_option autoImplicit false

open Einstein1915.Nov4 (Pt pd)
open Einstein1916.Grundlage (delta)
open Einstein1918.Gravitationswellen (pdx pdc cw cr wave14 div5x box6x trx gam161 Sp pt3 sp3 isoSys divT dx4 vint Jm
  J3 ret7 far7a prof wave3 ext20 dmean brk30 conj_gram conj_symm exists_frame ext20_e1 ext20_conj mean_ext20 brk30_iff
  earlier_gap t9errx cv pdx_tw div5x_mw t9errx_mw sym_apply hasDerivAt_prof eqMom_i eqEn_ij vint_const_mul vint_zero_of
  eqFar162 eq22_ij Φw bw contDiff_Φw cd_A schwarz contDiff_pd pd_zero_far Φw_far ofReal_contDiff pdc_ofReal diffC
  pdx_zero' A_eq sp3_pt3 pdc_const_mul pdx_congr diff_pdc)
open Matrix Finset Filter Topology MeasureTheory
open scoped ContDiff

namespace Einstein1916.Naeherung

/-! ## The mean over directions and the total of p. 695 -/

theorem sumsq_eq_trace (M : Matrix (Fin 3) (Fin 3) ℝ) : ∑ μ, ∑ ν, M μ ν ^ 2 = (M * Mᵀ).trace := by
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_three]; ring

theorem diag_sum_eq_trace (M : Matrix (Fin 3) (Fin 3) ℝ) : ∑ μ, M μ μ = M.trace := rfl

theorem det_orth_sq {Q : Matrix (Fin 3) (Fin 3) ℝ} (hQ : Qᵀ * Q = 1) : Q.det ^ 2 = 1 := by
  have h := congrArg Matrix.det hQ
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  rw [sq]; exact h

/-- Every unit α is carried to (1, 0, 0) by a rotation. -/
theorem exists_rot_frame (α : Fin 3 → ℝ) (hα : ∑ i, α i ^ 2 = 1) :
    ∃ Q : Matrix (Fin 3) (Fin 3) ℝ, Qᵀ * Q = 1 ∧ Q.det = 1 ∧ Q *ᵥ α = ![1, 0, 0] := by
  obtain ⟨Q, hQ, hQα⟩ := exists_frame α hα
  have hd := det_orth_sq hQ
  have hpm : Q.det = 1 ∨ Q.det = -1 := by
    have : (Q.det - 1) * (Q.det + 1) = 0 := by ring_nf; linarith
    rcases mul_eq_zero.1 this with h | h
    · left; linarith
    · right; linarith
  rcases hpm with h1 | h1
  · exact ⟨Q, hQ, h1, hQα⟩
  · set D : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![1, 1, -1]
    have hD : Dᵀ * D = 1 := by
      rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1; funext i; fin_cases i <;> norm_num
    refine ⟨D * Q, ?_, ?_, ?_⟩
    · rw [Matrix.transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Dᵀ, hD, Matrix.one_mul, hQ]
    · rw [Matrix.det_mul, h1]; simp [D, Matrix.det_diagonal, Fin.prod_univ_three]
    · rw [← Matrix.mulVec_mulVec, hQα]
      ext i; fin_cases i <;> simp [D, Matrix.mulVec, dotProduct, Matrix.diagonal]

theorem eqMean695 : EqMean695 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro A Q hQ
    refine ⟨?_, ?_⟩
    · rw [sumsq_eq_trace, sumsq_eq_trace, conj_gram hQ, Einstein1918.Gravitationswellen.trace_conj hQ]
    · rw [diag_sum_eq_trace, diag_sum_eq_trace, Einstein1918.Gravitationswellen.trace_conj hQ]
  · intro j
    simp [Matrix.one_apply]; ring
  · intro a b
    constructor
    · intro h
      have h1 := h 1
      simp [Matrix.one_apply] at h1
      linarith
    · intro h j
      simp [Matrix.one_apply]
      linear_combination j ^ 2 * h
  · intro S' hinv he1 A hA α hα
    obtain ⟨Q, hQ, hdet, hQα⟩ := exists_rot_frame α hα
    have hs : (Q * A * Qᵀ)ᵀ = Q * A * Qᵀ := conj_symm hA Q
    rw [← hinv A Q α hQ hdet, hQα, he1 _ hs, ← ext20_e1 hs, ← hQα, ext20_conj hQ]
  · intro A hA
    refine ⟨mean_ext20 hA, ?_⟩
    rw [← (brk30_iff hA).2]
    simp only [brk30]
    constructor <;> intro h <;> linarith
  · have hs : (Matrix.diagonal ![(1 : ℝ), 0, 0])ᵀ = Matrix.diagonal ![(1 : ℝ), 0, 0] := Matrix.diagonal_transpose _
    rw [mean_ext20 hs]
    simp [Matrix.diagonal, Fin.sum_univ_three]
    norm_num
  · simp [Matrix.diagonal, Fin.sum_univ_three]

theorem eqTotal695 : EqTotal695 := by
  intro κ R K hR
  have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
  refine ⟨?_, fun hK => ⟨?_, earlier_gap κ R hR K hK, (brk30_iff hK).1, (brk30_iff hK).2⟩⟩
  · field_simp; ring
  · rw [mean_ext20 hK]; field_simp; ring

/-! ## The units of p. 695 -/

theorem iter3_scale (c : ℝ) (Js : ℝ → ℝ) (_hc : c ≠ 0) (hJ : ContDiff ℝ 3 Js) (τ : ℝ) :
    iteratedDeriv 3 (fun τ' => Js (τ' / c)) τ = iteratedDeriv 3 Js (τ / c) / c ^ 3 := by
  have h := iteratedDeriv_comp_const_mul (n := 3) (f := Js) (by exact_mod_cast hJ) c⁻¹
  have e : (fun τ' => Js (τ' / c)) = fun x => Js (c⁻¹ * x) := by funext x; rw [div_eq_inv_mul]
  rw [e, h]
  simp only [div_eq_inv_mul, inv_pow]

theorem eqUnits695 : EqUnits695 := by
  refine ⟨fun c Js hc hJ τ => iter3_scale c Js hc hJ τ, ?_, ?_, ?_, ?_, ?_⟩
  · intro κ c Js E hc hJ hE s
    have hc0 : c ≠ 0 := hc.ne'
    have h1 := (hE (c * s)).comp s ((hasDerivAt_id s).const_mul c)
    have h2 := h1.const_mul (c ^ 2)
    convert h2 using 1
    · rfl
    have hit : ∀ i j, iteratedDeriv 3 (fun τ' => Js i j (τ' / c)) (c * s) = iteratedDeriv 3 (Js i j) s / c ^ 3 :=
      fun i j => by rw [iter3_scale c _ hc0 (hJ i j), mul_div_cancel_left₀ s hc0]
    simp only [hit, mul_one, div_pow, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun (i : Fin 3) _ => Finset.sum_congr rfl (fun (j : Fin 3) _ => ?_))
    have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  · intro κ c X hc
    have hπ : 0 < Real.pi := Real.pi_pos
    have key : κ / (24 * Real.pi * c ^ 4) * X - κ / (24 * Real.pi * c ^ 3) * X
        = κ * X * (1 - c) / (24 * Real.pi * c ^ 4) := by
      field_simp
    have hden : (24 * Real.pi * c ^ 4) ≠ 0 := by positivity
    rw [← sub_eq_zero, key, div_eq_zero_iff, mul_eq_zero, mul_eq_zero, sub_eq_zero]
    constructor
    · rintro (((h | h) | h) | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h.symm)
      · exact absurd h hden
    · rintro (h | h | h)
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inl (Or.inr h.symm)
  · intro G c hc
    have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp; ring
  · intro G c hG1 hG2 hc1 hc2
    have p1 := Real.pi_gt_d4
    have p2 := Real.pi_lt_d4
    have hc0 : 0 < c := by linarith
    have hcc : 0 < c ^ 2 := by positivity
    have hc2' : c ^ 2 ≤ 2.999e10 ^ 2 := pow_le_pow_left₀ hc0.le hc2 2
    have hc1' : 2.997e10 ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by norm_num) hc1 2
    have hpg1 : 3.1415 * 6.67e-8 ≤ Real.pi * G := mul_le_mul p1.le hG1 (by norm_num) Real.pi_pos.le
    have hpg2 : Real.pi * G ≤ 3.1416 * 6.68e-8 := mul_le_mul p2.le hG2 (by linarith) (by norm_num)
    constructor
    · rw [lt_div_iff₀ hcc]; nlinarith
    · rw [div_lt_iff₀ hcc]; nlinarith
  · intro c hc1 hc2
    have p1 := Real.pi_gt_d4
    have p2 := Real.pi_lt_d4
    have hc0 : 0 < c := by linarith
    have h3a : c ^ 3 ≤ 3e10 ^ 3 := pow_le_pow_left₀ hc0.le hc2 3
    have h3b : 2.997e10 ^ 3 ≤ c ^ 3 := pow_le_pow_left₀ (by norm_num) hc1 3
    have h4a : c ^ 4 ≤ 3e10 ^ 4 := pow_le_pow_left₀ hc0.le hc2 4
    have h4b : 2.997e10 ^ 4 ≤ c ^ 4 := pow_le_pow_left₀ (by norm_num) hc1 4
    have hp3 : 0 < 24 * Real.pi * c ^ 3 := by positivity
    have hp4 : 0 < 24 * Real.pi * c ^ 4 := by positivity
    have q1 : Real.pi * c ^ 3 ≤ 3.1416 * 3e10 ^ 3 := mul_le_mul p2.le h3a (by positivity) (by norm_num)
    have q2 : 3.1415 * 2.997e10 ^ 3 ≤ Real.pi * c ^ 3 := mul_le_mul p1.le h3b (by norm_num) Real.pi_pos.le
    have q3 : Real.pi * c ^ 4 ≤ 3.1416 * 3e10 ^ 4 := mul_le_mul p2.le h4a (by positivity) (by norm_num)
    have q4 : 3.1415 * 2.997e10 ^ 4 ≤ Real.pi * c ^ 4 := mul_le_mul p1.le h4b (by norm_num) Real.pi_pos.le
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [lt_div_iff₀ hp3]; nlinarith
    · rw [div_lt_iff₀ hp3]; nlinarith
    · rw [lt_div_iff₀ hp4]; nlinarith
    · rw [div_lt_iff₀ hp4]; nlinarith

/-! ## The Nachtrag, p. 696 -/

theorem pdx2_wave (α : Matrix (Fin 4) (Fin 4) ℂ) (f : ℝ → ℝ) (y : Pt) (hf : ContDiffAt ℝ 2 f (y 0 - y 3))
    (μ ν a b : Fin 4) :
    pdx (fun z => pdx (fun w => wave14 α f w μ ν) a z) b y
      = α μ ν * cw a * cw b * ((deriv (deriv f) (y 0 - y 3) : ℝ) : ℂ) := by
  have hd := Einstein1918.Gravitationswellen.eventually_diff f y hf
  have he : (fun z => pdx (fun w => wave14 α f w μ ν) a z)
      =ᶠ[𝓝 y] fun z => (α μ ν * cw a) * ((deriv f (z 0 - z 3) : ℝ) : ℂ) :=
    hd.mono fun z hz => Einstein1918.Gravitationswellen.pdx_wave α f z hz μ ν a
  rw [Einstein1918.Gravitationswellen.pdx_congr he,
    Einstein1918.Gravitationswellen.pdx_wv _ _ y (Einstein1918.Gravitationswellen.diff_deriv f _ hf)]

/-- The display of the Nachtrag for the Ansatz, with no symmetry of α. -/
theorem lhsNx_wave (α : Matrix (Fin 4) (Fin 4) ℂ) (f : ℝ → ℝ) (y : Pt) (hf : ContDiffAt ℝ 2 f (y 0 - y 3))
    (μ ν : Fin 4) :
    lhsNx (wave14 α f) μ ν y
      = (cw ν * (α *ᵥ cw) μ + cw μ * (α *ᵥ cw) ν) * ((deriv (deriv f) (y 0 - y 3) : ℝ) : ℂ) := by
  simp only [lhsNx, pdx2_wave α f y hf, Einstein1918.Gravitationswellen.box_wave α f y hf, Matrix.mulVec,
    dotProduct, Fin.sum_univ_four]
  ring

theorem mulVec_cw {α : Matrix (Fin 4) (Fin 4) ℂ} (hs : αᵀ = α) : α *ᵥ cw = rows16 α := by
  funext μ
  rw [rows16_eq hs μ]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four, cw]
  ring

theorem ten_iff (q : Fin 4 → ℂ) : (∀ μ ν : Fin 4, cw ν * q μ + cw μ * q ν = 0) ↔ ∀ μ, q μ = 0 := by
  constructor
  · intro h μ
    have h0 : q 0 = 0 := by
      have := h 0 0
      simp only [cw, Matrix.cons_val_zero] at this
      linear_combination this / 2
    have := h μ 0
    simp only [cw, Matrix.cons_val_zero, one_mul, h0, mul_zero, add_zero] at this
    exact this
  · intro h μ ν
    simp [h]

theorem detg_smul (α : Matrix (Fin 4) (Fin 4) ℂ) (s : ℂ) :
    detg (s • α) = 1 + (-α).trace * s
      + (det (1 + (Polynomial.X : Polynomial ℂ) • (-α).map Polynomial.C)).divX.divX.eval s * s ^ 2 := by
  have e : (-1 + s • α : Matrix (Fin 4) (Fin 4) ℂ) = -(1 + s • (-α)) := by
    rw [smul_neg, neg_add, neg_neg]
  rw [detg, e, Matrix.det_neg, Matrix.det_one_add_smul]
  simp only [Fintype.card_fin]
  ring

theorem eqField696 : EqField696 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro Γ μ ν y hΓ
    have h : trx Γ = fun _ => 0 := funext hΓ
    simp [lhs2x, h, pdx, pdc]
  · norm_num [detg, Matrix.det_neg]
  · intro α
    set P := (det (1 + (Polynomial.X : Polynomial ℂ) • (-α).map Polynomial.C)).divX.divX
    have hP := (P.hasDerivAt (0 : ℂ)).mul (hasDerivAt_pow 2 (0 : ℂ))
    have h := (((hasDerivAt_id (0 : ℂ)).const_mul ((-α).trace)).const_add 1).add hP
    convert h using 1
    · funext s
      rw [detg_smul]
      rfl
    · simp [Matrix.trace_neg]
  · intro α f y _hs hf μ ν
    exact lhsNx_wave α f y hf μ ν
  · intro α hs
    exact mulVec_cw hs
  · intro α f y hs hf hf2
    have hc : ((deriv (deriv f) (y 0 - y 3) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hf2
    simp only [lhsNx_wave α f y hf, mul_eq_zero, hc, or_false]
    rw [ten_iff, mulVec_cw hs]

theorem trace_sum17 (u : Fin 6 → ℂ) : (sum17 u).trace = u 3 + u 5 := by
  simp [Matrix.trace, Fin.sum_univ_four, sum17, typA, typB, typC, typD, typE, typF]
  ring

theorem typDF_symm (v : ℂ) : (typD v - typF v)ᵀ = typD v - typF v := by
  rw [Matrix.transpose_sub, typD_symm, typF_symm]

theorem typDF_16 (v : ℂ) (μ : Fin 4) : rows16 (typD v - typF v) μ = 0 := by
  fin_cases μ <;> simp [rows16, typD, typF]

theorem eqTen696 : EqTen696 := by
  have hA : typA 1 0 0 ≠ 0 := by simp [typA, Complex.I_ne_zero]
  have hten : ∀ {X : Matrix (Fin 4) (Fin 4) ℂ}, Xᵀ = X → (∀ μ, rows16 X μ = 0) →
      ∀ μ ν : Fin 4, cw ν * (X *ᵥ cw) μ + cw μ * (X *ᵥ cw) ν = 0 := fun hs h => by
    rw [ten_iff, mulVec_cw hs]; exact h
  refine ⟨?_, ?_, ?_, ?_, hA, ?_, ?_, ?_⟩
  · intro α hs
    constructor
    · rintro ⟨h, htr⟩
      have h16 : ∀ μ, rows16 α μ = 0 := by rw [← mulVec_cw hs]; exact (ten_iff _).1 h
      refine ⟨_, eq_sum17 hs h16, ?_⟩
      have ht := trace_sum17 ![α 0 3, α 1 3, α 2 3, α 1 1, α 1 2, α 2 2]
      rw [← eq_sum17 hs h16, htr] at ht
      exact ht.symm
    · rintro ⟨u, rfl, hu⟩
      exact ⟨hten (sum17_symm u) (sum17_16 u), by rw [trace_sum17]; exact hu⟩
  · rw [Fintype.linearIndependent_iff]
    intro g hg i
    have e03 := congrFun (congrFun hg 0) 3
    have e13 := congrFun (congrFun hg 1) 3
    have e23 := congrFun (congrFun hg 2) 3
    have e12 := congrFun (congrFun hg 1) 2
    have e11 := congrFun (congrFun hg 1) 1
    simp [Fin.sum_univ_five, typA, typB, typC, typD, typE, typF] at e03 e13 e23 e12 e11
    fin_cases i
    · exact e03
    · exact e13
    · exact e23
    · exact e12
    · exact e11
  · intro u hu
    have h5 : u 5 = -u 3 := by linear_combination hu
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sum17, typA, typB, typC, typD, typE, typF, h5, mul_comm]
  · intro v f y hf X hX
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
    rcases hX with rfl | rfl | rfl | rfl | rfl
    · refine ⟨fun μ ν => ?_, by simp [Matrix.trace, Fin.sum_univ_four, typA]⟩
      rw [lhsNx_wave _ f y hf, hten (typA_symm v) (typA_16 v), zero_mul]
    · refine ⟨fun μ ν => ?_, by simp [Matrix.trace, Fin.sum_univ_four, typB]⟩
      rw [lhsNx_wave _ f y hf, hten (typB_symm v) (typB_16 v), zero_mul]
    · refine ⟨fun μ ν => ?_, by simp [Matrix.trace, Fin.sum_univ_four, typC]⟩
      rw [lhsNx_wave _ f y hf, hten (typC_symm v) (typC_16 v), zero_mul]
    · refine ⟨fun μ ν => ?_, by simp [Matrix.trace, Fin.sum_univ_four, typE]⟩
      rw [lhsNx_wave _ f y hf, hten (typE_symm v) (typE_16 v), zero_mul]
    · refine ⟨fun μ ν => ?_, by simp [Matrix.trace, Fin.sum_univ_four, typD, typF]⟩
      rw [lhsNx_wave _ f y hf, hten (typDF_symm v) (typDF_16 v), zero_mul]
  · simp [typB, Complex.I_ne_zero]
  · simp [typC, Complex.I_ne_zero]
  · intro h
    exact hA (h (typA 1) (typA_symm 1) (hten (typA_symm 1) (typA_16 1))
      (by simp [Matrix.trace, Fin.sum_univ_four, typA]) 0 0 (by decide))

theorem detg_typA (v s : ℂ) : detg (s • typA v) = 1 := by
  rw [detg, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, typA, Matrix.one_apply]
  linear_combination (-(s ^ 2 * v ^ 2)) * Complex.I_sq

theorem detg_typB (v s : ℂ) : detg (s • typB v) = 1 := by
  rw [detg, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, typB, Matrix.one_apply]
  linear_combination (-(s ^ 2 * v ^ 2)) * Complex.I_sq

theorem detg_typC (v s : ℂ) : detg (s • typC v) = 1 := by
  rw [detg, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, typC, Matrix.one_apply]
  linear_combination (-(s ^ 2 * v ^ 2)) * Complex.I_sq

theorem detg_typE (v s : ℂ) : detg (s • typE v) = 1 - s ^ 2 * v ^ 2 := by
  rw [detg, Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Fin.succAbove, typE, Matrix.one_apply]
  ring

theorem detg_typDF (v s : ℂ) : detg (s • (typD v - typF v)) = 1 - s ^ 2 * v ^ 2 := by
  rw [detg, Matrix.det_succ_row_zero]
  simp [Matrix.det_fin_three, Fin.succAbove, typD, typF, Matrix.one_apply]
  ring

theorem xiW_eq (l : Fin 4 → ℂ) (F : ℝ → ℝ) (ν : Fin 4) :
    xiW l F ν = fun z => l ν * ((F (z 0 - z 3) : ℝ) : ℂ) := rfl

theorem symd_xiW (l : Fin 4 → ℂ) (F : ℝ → ℝ) (y : Pt) (hF : DifferentiableAt ℝ F (y 0 - y 3)) :
    symd (xiW l F) y = ((deriv F (y 0 - y 3) : ℝ) : ℂ) • gam161 l := by
  ext μ ν
  simp only [symd, Matrix.of_apply, xiW_eq, Einstein1918.Gravitationswellen.pdx_wv _ F y hF, Matrix.smul_apply,
    smul_eq_mul]
  fin_cases μ <;> fin_cases ν <;> simp [gam161, cw] <;> ring

theorem divxi_xiW (l : Fin 4 → ℂ) (F : ℝ → ℝ) (y : Pt) (hF : DifferentiableAt ℝ F (y 0 - y 3)) :
    divxi (xiW l F) y = ((deriv F (y 0 - y 3) : ℝ) : ℂ) * ∑ ν, l ν * cw ν := by
  simp only [divxi, xiW_eq, Einstein1918.Gravitationswellen.pdx_wv _ F y hF, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν _ => ?_
  ring

theorem typA_gam (v : ℂ) : typA v = gam161 (-(Complex.I * v / 2) • cw) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [typA, gam161, cw] <;> ring_nf <;> simp [Complex.I_sq]

theorem typB_gam (v : ℂ) : typB v = gam161 (Pi.single 1 (-(Complex.I * v))) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [typB, gam161] <;> ring_nf <;> simp [Complex.I_sq]

theorem typC_gam (v : ℂ) : typC v = gam161 (Pi.single 2 (-(Complex.I * v))) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [typC, gam161] <;> ring_nf <;> simp [Complex.I_sq]

theorem lcA (v : ℂ) : ∑ ν, (-(Complex.I * v / 2) • cw) ν * cw ν = 0 := by
  simp [Fin.sum_univ_four, cw]
  linear_combination (-(Complex.I * v / 2)) * Complex.I_sq

theorem lcB (v : ℂ) : ∑ ν, (Pi.single 1 (-(Complex.I * v)) : Fin 4 → ℂ) ν * cw ν = 0 := by
  simp [Fin.sum_univ_four, cw]

theorem lcC (v : ℂ) : ∑ ν, (Pi.single 2 (-(Complex.I * v)) : Fin 4 → ℂ) ν * cw ν = 0 := by
  simp [Fin.sum_univ_four, cw]

theorem wave_symd (X : Matrix (Fin 4) (Fin 4) ℂ) (l : Fin 4 → ℂ) (hX : X = gam161 l) (F : ℝ → ℝ) (y : Pt)
    (hF : DifferentiableAt ℝ F (y 0 - y 3)) : wave14 X (deriv F) y = symd (xiW l F) y := by
  rw [symd_xiW l F y hF, ← hX]
  ext μ ν
  simp [Einstein1918.Gravitationswellen.wave14_apply, mul_comm]

theorem eqGauge696 : EqGauge696 := by
  refine ⟨fun v s => ⟨detg_typA v s, detg_typB v s, detg_typC v s, detg_typE v s, detg_typDF v s⟩,
    fun v => ⟨typA_gam v, typB_gam v, typC_gam v, lcA v, lcB v, lcC v⟩,
    fun l F y hF => ⟨symd_xiW l F y hF, divxi_xiW l F y hF⟩, ?_, ?_⟩
  · intro v F y hF
    refine ⟨wave_symd _ _ (typA_gam v) F y hF, wave_symd _ _ (typB_gam v) F y hF, wave_symd _ _ (typC_gam v) F y hF,
      ?_, ?_, ?_⟩
    · rw [divxi_xiW _ F y hF, lcA, mul_zero]
    · rw [divxi_xiW _ F y hF, lcB, mul_zero]
    · rw [divxi_xiW _ F y hF, lcC, mul_zero]
  · intro l
    simp [gam161]

/-! ## p. 694: the plane field, (19), the rows (20), (21) -/

theorem pdc_tw (g : ℝ → ℂ) (y : Pt) (hg : DifferentiableAt ℝ g (y 3 - y 0)) :
    pdc (fun z : Pt => g (z 3 - z 0)) 3 y = deriv g (y 3 - y 0) := by
  have h3 := pdx_tw g y hg 3
  have e : pdx (fun z : Pt => g (z 3 - z 0)) 3 y = -Complex.I * pdc (fun z : Pt => g (z 3 - z 0)) 3 y := by
    simp [pdx]
  have hc : cv 3 = -Complex.I := by simp [cv]
  rw [e, hc] at h3
  exact mul_left_cancel₀ (neg_ne_zero.mpr Complex.I_ne_zero) h3

/-- (1/i) t₄₁ of (11) is (18) for every symmetric plane field M(t − x₁) with (4) at the point. -/
theorem plane_t11x (κ : ℝ) (M : ℝ → Matrix (Fin 4) (Fin 4) ℂ) (y : Pt) (hs : ∀ s, (M s)ᵀ = M s)
    (hd : ∀ α β, DifferentiableAt ℝ (fun s => M s α β) (y 3 - y 0))
    (hdiv : ∀ μ, div5x (fun z => M (z 3 - z 0)) μ y = 0) :
    t11x (fun z => M (z 3 - z 0)) κ 3 0 y / Complex.I = rhs18 (fun z => M (z 3 - z 0)) κ y := by
  set D : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun α β => deriv (fun s => M s α β) (y 3 - y 0) with hD
  have hDs : Dᵀ = D := by
    ext i j
    simp only [hD, Matrix.transpose_apply, Matrix.of_apply]
    congr 1; funext s; exact sym_apply (hs s) i j
  have h16 : ∀ μ, rows16 D μ = 0 := by
    intro μ
    rw [rows16_eq hDs μ]
    have h := hdiv μ
    rw [div5x_mw M y hd μ] at h
    simp only [Fin.sum_univ_four, cv, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h
    simp only [hD, Matrix.of_apply]
    linear_combination -h
  have hsum : ∑ α, ∑ β, deriv (fun s => M s α β) (y 3 - y 0) ^ 2 = D 1 1 ^ 2 + 2 * D 1 2 ^ 2 + D 2 2 ^ 2 :=
    sumsq16 hDs h16
  rw [show t11x (fun z => M (z 3 - z 0)) κ 3 0 y = t9errx (fun z => M (z 3 - z 0)) κ 3 0 y from rfl,
    t9errx_mw M κ y hd, hsum, rhs18, pdc_tw (fun s => M s 1 1) y (hd 1 1), pdc_tw (fun s => M s 1 2) y (hd 1 2),
    pdc_tw (fun s => M s 2 2) y (hd 2 2)]
  simp only [hD, Matrix.of_apply]
  rw [show cv 3 * cv 0 = Complex.I by simp [cv], mul_div_assoc, mul_div_cancel_left₀ _ Complex.I_ne_zero]

/-- The control field: the component 11 equal to t − x₁, all others 0. -/
noncomputable def Mc (s : ℝ) : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun μ ν => if μ = 0 ∧ ν = 0 then (s : ℂ) else 0

theorem hasDerivAt_Mc (α β : Fin 4) (s : ℝ) :
    HasDerivAt (fun s => Mc s α β) (if α = 0 ∧ β = 0 then 1 else 0) s := by
  by_cases h : α = 0 ∧ β = 0
  · obtain ⟨rfl, rfl⟩ := h
    simpa [Mc] using (hasDerivAt_id s).ofReal_comp
  · simp only [Mc, Matrix.of_apply, h, ite_false]
    exact hasDerivAt_const s 0

theorem eqPlane694 : EqPlane694 := by
  refine ⟨fun κ M y hs hd hdiv => plane_t11x κ M y hs hd hdiv, ?_⟩
  intro κ y hκ
  have hF : (fun z : Pt => Matrix.of fun μ ν : Fin 4 => if μ = 0 ∧ ν = 0 then ((z 3 - z 0 : ℝ) : ℂ) else 0)
      = fun z => Mc (z 3 - z 0) := rfl
  have hd : ∀ α β, DifferentiableAt ℝ (fun s => Mc s α β) (y 3 - y 0) :=
    fun α β => (hasDerivAt_Mc α β _).differentiableAt
  have hD : ∀ α β, deriv (fun s => Mc s α β) (y 3 - y 0) = if α = 0 ∧ β = 0 then 1 else 0 :=
    fun α β => (hasDerivAt_Mc α β _).deriv
  rw [hF]
  refine ⟨?_, ?_, ?_⟩
  · rw [div5x_mw Mc y hd 0]
    simp [cv, hD]
  · rw [show t11x (fun z => Mc (z 3 - z 0)) κ 3 0 y = t9errx (fun z => Mc (z 3 - z 0)) κ 3 0 y from rfl,
      t9errx_mw Mc κ y hd]
    have hs : ∑ α : Fin 4, ∑ β : Fin 4, deriv (fun s => Mc s α β) (y 3 - y 0) ^ 2 = 1 := by
      simp only [hD, Fin.sum_univ_four]
      norm_num
    rw [hs, show cv 3 * cv 0 = Complex.I by simp [cv], mul_one, div_div, mul_comm (4 * (κ : ℂ)) Complex.I,
      ← div_div, div_self Complex.I_ne_zero]
  · rw [rhs18, pdc_tw (fun s => Mc s 1 1) y (hd 1 1), pdc_tw (fun s => Mc s 1 2) y (hd 1 2),
      pdc_tw (fun s => Mc s 2 2) y (hd 2 2)]
    simp [hD]

theorem eq19 : Eq19 := by
  refine ⟨fun R => ⟨by simp, by simp, by simp, by rw [PiLp.norm_single, Real.norm_eq_abs]⟩, fun κ R t T => rfl, ?_⟩
  intro κ a M₀ M₁ R t T hT hz h0 h1 ha haR
  exact eqFar162 κ a M₀ M₁ R t T 1 1 _ hT hz h0 h1 ha
    (by rw [PiLp.norm_single, Real.norm_eq_abs, abs_of_pos (by linarith)]) haR

theorem rows694_i {T : Fin 4 → Fin 4 → Pt → ℂ} {a : ℝ} (hT : isoSys T a) (t : ℝ) :
    vint (fun y => (y 1 : ℂ) * divT T 1 y) t = -vint (T 1 1) t + dx4 (vint fun y => T 1 3 y * (y 1 : ℂ)) t
    ∧ vint (fun y => (y 1 : ℂ) ^ 2 / 2 * divT T 3 y) t
        = -vint (fun y => T 3 1 y * (y 1 : ℂ)) t + dx4 (vint fun y => T 3 3 y * ((y 1 : ℂ) ^ 2 / 2)) t := by
  constructor
  · have e : (vint fun y => T 1 3 y * ((y 1 : ℝ) : ℂ)) = vint fun y => ((y 1 : ℝ) : ℂ) * T 1 3 y := by
      congr 1; funext y; ring
    rw [e]
    exact eqMom_i hT 1 1 t
  · have h := eqEn_ij hT 1 1 t
    rw [show Fin.castSucc (1 : Fin 3) = (1 : Fin 4) from rfl] at h
    have eL : vint (fun y => ((y 1 : ℝ) : ℂ) ^ 2 / 2 * divT T 3 y) t
        = 1 / 2 * vint (fun y => ((y 1 : ℝ) : ℂ) * ((y 1 : ℝ) : ℂ) * divT T 3 y) t := by
      rw [← vint_const_mul]; congr 1; funext y; ring
    have eT : vint (fun y => T 3 1 y * ((y 1 : ℝ) : ℂ)) t = ∫ x : Sp, ((x 1 : ℝ) : ℂ) * T 3 1 (pt3 x t) := by
      simp only [vint]; congr 1; funext x; rw [mul_comm]; rfl
    have eD : (vint fun y => T 3 3 y * (((y 1 : ℝ) : ℂ) ^ 2 / 2))
        = fun s => 1 / 2 * (vint fun y => ((y 1 : ℝ) : ℂ) * ((y 1 : ℝ) : ℂ) * T 3 3 y) s := by
      funext s; rw [← vint_const_mul]; congr 1; funext y; ring
    rw [eL, h, eT, eD]
    simp only [dx4, deriv_const_mul_field']
    ring

theorem eqRows694 : EqRows694 := by
  refine ⟨fun T a hT t => rows694_i hT t, ?_, ?_, ?_⟩
  · intro T a hT hd t
    rw [← (rows694_i hT t).1]
    exact vint_zero_of _ t fun y => by rw [hd y, mul_zero]
  · intro T a hT hd t
    rw [hT.2.1 1 3, ← (rows694_i hT t).2]
    exact vint_zero_of _ t fun y => by rw [hd y, mul_zero]
  · intro T a hT hd1 hd3 t
    have h2 : ∀ s, -vint (T 1 1) s + dx4 (vint fun y => T 1 3 y * (y 1 : ℂ)) s = 0 := fun s => by
      rw [← (rows694_i hT s).1]
      exact vint_zero_of _ s fun y => by rw [hd1 y, mul_zero]
    have h3 : ∀ s, -vint (fun y => T 1 3 y * (y 1 : ℂ)) s
        + dx4 (vint fun y => T 3 3 y * ((y 1 : ℂ) ^ 2 / 2)) s = 0 := fun s => by
      rw [hT.2.1 1 3, ← (rows694_i hT s).2]
      exact vint_zero_of _ s fun y => by rw [hd3 y, mul_zero]
    have hf : (vint fun y => T 1 3 y * (y 1 : ℂ)) = dx4 (vint fun y => T 3 3 y * ((y 1 : ℂ) ^ 2 / 2)) :=
      funext fun s => by linear_combination -(h3 s)
    have h := h2 t
    rw [hf] at h
    linear_combination -h

/-! ## p. 695: (22), (23), (23a), (23b), the intensity -/

/-- The witness of leg 42 turned to the x₂-axis: Φ = t³ φ(x), ρ = ∂²Φ/∂x₂². -/
noncomputable def ρv : Pt → ℝ := pd (pd Φw 1) 1

/-- T₂₂ = ∂²Φ/∂t², T₂₄ = T₄₂ = −i ∂²Φ/∂t∂x₂, T₄₄ = −ρ, every other component 0. -/
noncomputable def Tv (μ ν : Fin 4) : Pt → ℂ := fun y =>
  !![0, 0, 0, 0;
     0, (pd (pd Φw 3) 3 y : ℂ), 0, -Complex.I * (pd (pd Φw 3) 1 y : ℂ);
     0, 0, 0, 0;
     0, -Complex.I * (pd (pd Φw 3) 1 y : ℂ), 0, ((-ρv y : ℝ) : ℂ)] μ ν

theorem cd_B1 : ContDiff ℝ ∞ (pd (pd Φw 3) 1) := contDiff_pd (contDiff_pd contDiff_Φw 3) 1
theorem cd_ρv : ContDiff ℝ ∞ ρv := contDiff_pd (contDiff_pd contDiff_Φw 1) 1

theorem far_Av : ∀ (x : Sp) (s : ℝ), 2 < ‖x‖ → pd (pd Φw 3) 3 (pt3 x s) = 0 :=
  pd_zero_far (pd_zero_far Φw_far 3) 3
theorem far_B1 : ∀ (x : Sp) (s : ℝ), 2 < ‖x‖ → pd (pd Φw 3) 1 (pt3 x s) = 0 :=
  pd_zero_far (pd_zero_far Φw_far 3) 1
theorem far_ρv : ∀ (x : Sp) (s : ℝ), 2 < ‖x‖ → ρv (pt3 x s) = 0 :=
  pd_zero_far (pd_zero_far Φw_far 1) 1

theorem isoSys_Tv : isoSys Tv 2 := by
  refine ⟨fun μ ν => ?_, fun μ ν => ?_, fun μ ν x s hx => ?_⟩
  · fin_cases μ <;> fin_cases ν <;> simp
    all_goals first
      | exact contDiff_const
      | exact ofReal_contDiff cd_A
      | exact contDiff_const.mul (ofReal_contDiff cd_B1)
      | exact ofReal_contDiff (cd_ρv.neg)
  · funext y; fin_cases μ <;> fin_cases ν <;> simp [Tv]
  · fin_cases μ <;> fin_cases ν <;> simp [Tv, far_Av x s hx, far_B1 x s hx, far_ρv x s hx]

theorem divT_Tv (μ : Fin 4) (y : Pt) : divT Tv μ y = 0 := by
  have dA := (cd_A.differentiable (by simp)) y
  have dB := (cd_B1.differentiable (by simp)) y
  have dρ := (cd_ρv.differentiable (by simp)) y
  have e1 : pd (pd (pd Φw 3) 3) 1 y = pd (pd (pd Φw 3) 1) 3 y :=
    congrFun (schwarz (pd Φw 3) (contDiff_pd contDiff_Φw 3) 3 1) y
  have e2 : pd (pd (pd Φw 3) 1) 1 y = pd ρv 3 y := by
    rw [schwarz Φw contDiff_Φw 3 1, ρv, schwarz (pd Φw 1) (contDiff_pd contDiff_Φw 1) 3 1]
  have hneg : pd (fun z => -ρv z) 3 y = -pd ρv 3 y := by
    have h4 : HasFDerivAt (fun z => -ρv z) (-fderiv ℝ ρv y) y := dρ.hasFDerivAt.neg
    rw [pd, h4.fderiv]; rfl
  have hA1 : pdx (fun z => (pd (pd Φw 3) 3 z : ℂ)) 1 y = (pd (pd (pd Φw 3) 3) 1 y : ℂ) := by
    rw [show pdx (fun z => (pd (pd Φw 3) 3 z : ℂ)) 1 y = pdc (fun z => (pd (pd Φw 3) 3 z : ℂ)) 1 y by simp [pdx]]
    exact pdc_ofReal dA 1
  have hB : ∀ c : Fin 4, pdc (fun z => -Complex.I * (pd (pd Φw 3) 1 z : ℂ)) c y
      = -Complex.I * (pd (pd (pd Φw 3) 1) c y : ℂ) := fun c => by
    rw [pdc_const_mul _ _ y (diffC dB) c, pdc_ofReal dB c]
  have hD3 : pdc (fun z => ((-ρv z : ℝ) : ℂ)) 3 y = (-pd ρv 3 y : ℂ) := by
    rw [pdc_ofReal (f := fun z => -ρv z) dρ.neg 3, hneg]; push_cast; ring
  have z0 : ∀ ν : Fin 4, Tv 0 ν = fun _ => 0 := fun ν => by funext z; fin_cases ν <;> simp [Tv]
  have z2 : ∀ ν : Fin 4, Tv 2 ν = fun _ => 0 := fun ν => by funext z; fin_cases ν <;> simp [Tv]
  have t11 : Tv 1 1 = fun z => (pd (pd Φw 3) 3 z : ℂ) := by funext z; simp [Tv]
  have t13 : Tv 1 3 = fun z => -Complex.I * (pd (pd Φw 3) 1 z : ℂ) := by funext z; simp [Tv]
  have t31 : Tv 3 1 = fun z => -Complex.I * (pd (pd Φw 3) 1 z : ℂ) := by funext z; simp [Tv]
  have t33 : Tv 3 3 = fun z => ((-ρv z : ℝ) : ℂ) := by funext z; simp [Tv]
  have t10 : Tv 1 0 = fun _ => 0 := by funext z; simp [Tv]
  have t12 : Tv 1 2 = fun _ => 0 := by funext z; simp [Tv]
  have t30 : Tv 3 0 = fun _ => 0 := by funext z; simp [Tv]
  have t32 : Tv 3 2 = fun _ => 0 := by funext z; simp [Tv]
  fin_cases μ <;> simp only [divT, Fin.sum_univ_four, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
  · simp [z0, pdx_zero']
  · rw [t10, t11, t12, t13, hA1, pdx_zero', pdx_zero']
    simp only [pdx, ↓reduceIte, hB, e1]
    ring_nf; simp [Complex.I_sq]
  · simp [z2, pdx_zero']
  · rw [t30, t31, t32, t33, pdx_zero', pdx_zero']
    simp only [pdx, ↓reduceIte, hB, hD3, e2]
    simp

theorem Tv33 (y : Pt) : Tv 3 3 y = -(ρv y : ℂ) := by simp [Tv]

theorem vint_Tv11 (t : ℝ) : vint (Tv 1 1) t = ((6 * t * ∫ x, bw x : ℝ) : ℂ) := by
  have h : ∀ x : Sp, Tv 1 1 (pt3 x t) = ((6 * t * bw x : ℝ) : ℂ) := fun x => by
    simp [Tv, A_eq, sp3_pt3]
  simp only [vint, h, integral_complex_ofReal, integral_const_mul]

theorem d2Jm_v (s : ℝ) :
    deriv (deriv (Jm ρv 1 1)) s = 12 * s * ∫ x, bw x ∧ deriv (deriv (Jm ρv 1 2)) s = 0 := by
  have k11 := eq22_ij isoSys_Tv divT_Tv Tv33 1 1 s
  have k12 := eq22_ij isoSys_Tv divT_Tv Tv33 1 2 s
  rw [show Fin.castSucc (1 : Fin 3) = (1 : Fin 4) from rfl] at k11 k12
  rw [show Fin.castSucc (2 : Fin 3) = (2 : Fin 4) from rfl] at k12
  rw [vint_Tv11] at k11
  have e12 : vint (Tv 1 2) s = 0 := vint_zero_of _ s fun y => by simp [Tv]
  rw [e12] at k12
  have a11 := Complex.ofReal_inj.1 k11
  have a12 : (0 : ℝ) = 1 / 2 * deriv (deriv (Jm ρv 1 2)) s := by exact_mod_cast k12
  constructor <;> linarith

theorem eq23 : Eq23 := by
  refine ⟨fun T ρ a hT hd hρ κ R t => ?_, ?_⟩
  · have f : ∀ i j : Fin 3, far7a κ T R i.castSucc j.castSucc t
        = ((-(κ / (4 * Real.pi * R)) * deriv (deriv (Jm ρ i j)) (t - R) : ℝ) : ℂ) := by
      intro i j
      rw [far7a, eq22_ij hT hd hρ i j (t - R)]
      push_cast
      ring
    refine ⟨eq22_ij hT hd hρ 1 1 t, f 1 1, f 2 2, f 1 2, fun hR => ?_⟩
    have h12 : far7a κ T R 1 2 t = ((-(κ / (4 * Real.pi * R)) * deriv (deriv (Jm ρ 1 2)) (t - R) : ℝ) : ℂ) :=
      f 1 2
    have hden : 4 * Real.pi * R ≠ 0 := mul_ne_zero (mul_ne_zero four_ne_zero Real.pi_ne_zero) hR
    rw [h12, Complex.ofReal_inj, mul_eq_mul_left_iff, neg_eq_zero, div_eq_zero_iff, or_iff_left hden]
    exact or_comm
  · refine ⟨Tv, ρv, 2, isoSys_Tv, divT_Tv, Tv33, contDiff_infty.1 cd_ρv 3, far_ρv, fun s hs => ?_⟩
    have hC : 0 < ∫ x, bw x := bw.integral_pos
    rw [(d2Jm_v s).1, (d2Jm_v s).2]
    have : 12 * s * ∫ x, bw x ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hs) hC.ne'
    exact this

/-- The array of the wave of (23)–(23b) as a function of t − x₁. -/
noncomputable def M3 (g22 g23 g33 : ℝ → ℂ) (s : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![0, 0, 0, 0; 0, g22 s, g23 s, 0; 0, g23 s, g33 s, 0; 0, 0, 0, 0]

/-- The array of p. 695's wave: the profiles of (23), (23b) with ∫ρyz dV, (23a). -/
noncomputable def W3 (κ R : ℝ) (ρ : Pt → ℝ) : ℝ → Matrix (Fin 4) (Fin 4) ℂ :=
  M3 (prof κ R ρ 1 1) (prof κ R ρ 1 2) (prof κ R ρ 2 2)

theorem wave3_W3 (κ R : ℝ) (ρ : Pt → ℝ) :
    wave3 (prof κ R ρ 1 1) (prof κ R ρ 1 2) (prof κ R ρ 2 2) = fun z => W3 κ R ρ (z 3 - z 0) := rfl

theorem int695_scalar (κ R u v w : ℝ) :
    ((((-(κ / (4 * Real.pi * R)) * u : ℝ) : ℂ)) ^ 2 + 2 * (((-(κ / (4 * Real.pi * R)) * v : ℝ) : ℂ)) ^ 2
        + (((-(κ / (4 * Real.pi * R)) * w : ℝ) : ℂ)) ^ 2) / (4 * (κ : ℂ))
      = ((κ / (64 * Real.pi ^ 2 * R ^ 2) * (u ^ 2 + 2 * v ^ 2 + w ^ 2) : ℝ) : ℂ) := by
  have hr : ((-(κ / (4 * Real.pi * R)) * u) ^ 2 + 2 * (-(κ / (4 * Real.pi * R)) * v) ^ 2
      + (-(κ / (4 * Real.pi * R)) * w) ^ 2) / (4 * κ)
        = κ / (64 * Real.pi ^ 2 * R ^ 2) * (u ^ 2 + 2 * v ^ 2 + w ^ 2) := by
    rcases eq_or_ne κ 0 with rfl | hκ
    · simp
    rcases eq_or_ne R 0 with rfl | hR
    · simp
    have hπ : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
    ring
  rw [← hr]
  push_cast
  ring

theorem eqInt695 : EqInt695 := by
  intro ρ a κ R hρ hz y
  have hp := fun i j => hasDerivAt_prof hρ hz κ R i j (y 3 - y 0)
  have hM : ∀ α β, DifferentiableAt ℝ (fun s => W3 κ R ρ s α β) (y 3 - y 0) := by
    intro α β
    fin_cases α <;> fin_cases β <;> simp [W3, M3] <;>
      first | exact (hp 1 1).differentiableAt | exact (hp 1 2).differentiableAt | exact (hp 2 2).differentiableAt
  have hsym : ∀ s, (W3 κ R ρ s)ᵀ = W3 κ R ρ s := by
    intro s; ext i j; fin_cases i <;> fin_cases j <;> simp [W3, M3]
  have hdiv : ∀ μ, div5x (fun z => W3 κ R ρ (z 3 - z 0)) μ y = 0 := by
    intro μ
    rw [div5x_mw _ y hM μ]
    fin_cases μ <;> simp [Fin.sum_univ_four, cv, W3, M3]
  rw [wave3_W3]
  refine ⟨?_, plane_t11x κ _ y hsym hM hdiv⟩
  rw [rhs18, pdc_tw (fun s => W3 κ R ρ s 1 1) y (hM 1 1), pdc_tw (fun s => W3 κ R ρ s 1 2) y (hM 1 2),
    pdc_tw (fun s => W3 κ R ρ s 2 2) y (hM 2 2)]
  have e11 : (fun s => W3 κ R ρ s 1 1) = prof κ R ρ 1 1 := by funext s; simp [W3, M3]
  have e12 : (fun s => W3 κ R ρ s 1 2) = prof κ R ρ 1 2 := by funext s; simp [W3, M3]
  have e22 : (fun s => W3 κ R ρ s 2 2) = prof κ R ρ 2 2 := by funext s; simp [W3, M3]
  rw [e11, e12, e22, (hp 1 1).deriv, (hp 1 2).deriv, (hp 2 2).deriv]
  exact int695_scalar κ R _ _ _

/-! ## Further lemmas -/

/-- The linearized Riemann tensor of g_μν = −δ_μν + γ_μν (x₄ = it), all indices down, at y:
½ (∂²γ_μσ/∂x_ν∂x_ρ + ∂²γ_νρ/∂x_μ∂x_σ − ∂²γ_νσ/∂x_μ∂x_ρ − ∂²γ_μρ/∂x_ν∂x_σ). -/
noncomputable def riemL (Γ : Pt → Matrix (Fin 4) (Fin 4) ℂ) (μ ν ρ σ : Fin 4) (y : Pt) : ℂ :=
  (pdx (fun z => pdx (fun w => Γ w μ σ) ν z) ρ y + pdx (fun z => pdx (fun w => Γ w ν ρ) μ z) σ y
    - pdx (fun z => pdx (fun w => Γ w ν σ) μ z) ρ y - pdx (fun z => pdx (fun w => Γ w μ ρ) ν z) σ y) / 2

/-- The factor of `pdx`: −i for the time, 1 for space. -/
theorem pdx_eq (F : Pt → ℂ) (c : Fin 4) (z : Pt) :
    pdx F c z = (if c = 3 then -Complex.I else 1) * pdc F c z := by
  unfold pdx
  split_ifs with h
  · subst h; simp
  · simp

/-- Schwarz for `pdc`, a complex-valued function of the four real coordinates. -/
theorem pdc2_comm {F : Pt → ℂ} {y : Pt} (hF : ContDiffAt ℝ 2 F y) (a b : Fin 4) :
    pdc (fun z => pdc F a z) b y = pdc (fun z => pdc F b z) a y := by
  have key : ∀ a b : Fin 4,
      pdc (fun z => pdc F a z) b y = fderiv ℝ (fderiv ℝ F) y (Pi.single b 1) (Pi.single a 1) := by
    intro a b
    show fderiv ℝ (fun z => fderiv ℝ F z (Pi.single a 1)) y (Pi.single b 1) = _
    rw [fderiv_clm_apply (((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)))
      (differentiableAt_const _)]
    simp
  rw [key, key]
  exact (hF.isSymmSndFDerivAt (by simp)).eq _ _

theorem pdx2_eq {F : Pt → ℂ} {y : Pt} (hF : ContDiffAt ℝ 2 F y) (a b : Fin 4) :
    pdx (fun z => pdx F a z) b y
      = (if b = 3 then -Complex.I else 1) * (if a = 3 then -Complex.I else 1) * pdc (fun z => pdc F a z) b y := by
  rw [pdx_eq]
  simp_rw [pdx_eq F a]
  rw [pdc_const_mul _ _ y (diff_pdc F y hF a)]
  ring

/-- Schwarz for `pdx`. -/
theorem pdx2_comm {F : Pt → ℂ} {y : Pt} (hF : ContDiffAt ℝ 2 F y) (a b : Fin 4) :
    pdx (fun z => pdx F a z) b y = pdx (fun z => pdx F b z) a y := by
  rw [pdx2_eq hF, pdx2_eq hF, pdc2_comm hF]
  ring

theorem contDiff_pdx {F : Pt → ℂ} {m : ℕ} (hF : ContDiff ℝ (m + 1) F) (a : Fin 4) :
    ContDiff ℝ m (fun z => pdx F a z) := by
  have h1 : ContDiff ℝ m (fun z => pdc F a z) :=
    (hF.fderiv_right (m := m) (by simp)).clm_apply contDiff_const
  simp_rw [pdx_eq F a]
  exact contDiff_const.mul h1

theorem pdx_add {F G : Pt → ℂ} {z : Pt} (hF : DifferentiableAt ℝ F z) (hG : DifferentiableAt ℝ G z) (c : Fin 4) :
    pdx (fun w => F w + G w) c z = pdx F c z + pdx G c z := by
  rw [pdx_eq, pdx_eq, pdx_eq]
  unfold pdc
  rw [fderiv_fun_add hF hG]
  simp only [FunLike.coe_add, Pi.add_apply]
  ring

/-- The third derivatives of a C³ function do not depend on the order. -/
theorem p3_swap23 {F : Pt → ℂ} (hF : ContDiff ℝ 3 F) (a b c : Fin 4) (y : Pt) :
    pdx (fun z => pdx (fun w => pdx F a w) b z) c y = pdx (fun z => pdx (fun w => pdx F a w) c z) b y :=
  pdx2_comm ((contDiff_pdx (m := 2) hF a).contDiffAt) b c

theorem p3_swap12 {F : Pt → ℂ} (hF : ContDiff ℝ 3 F) (a b c : Fin 4) (y : Pt) :
    pdx (fun z => pdx (fun w => pdx F a w) b z) c y = pdx (fun z => pdx (fun w => pdx F b w) a z) c y := by
  have e : (fun z => pdx (fun w => pdx F a w) b z) = fun z => pdx (fun w => pdx F b w) a z :=
    funext fun z => pdx2_comm ((hF.of_le (by norm_num)).contDiffAt) a b
  rw [e]

/-- The second derivatives of the array ∂ξ_ν/∂x_μ + ∂ξ_μ/∂x_ν. -/
theorem pdx2_symd {ξ : Fin 4 → Pt → ℂ} (hξ : ∀ ν, ContDiff ℝ 3 (ξ ν)) (μ σ ν ρ : Fin 4) (y : Pt) :
    pdx (fun z => pdx (fun w => symd ξ w μ σ) ν z) ρ y
      = pdx (fun z => pdx (fun w => pdx (ξ σ) μ w) ν z) ρ y + pdx (fun z => pdx (fun w => pdx (ξ μ) σ w) ν z) ρ y := by
  have d1 : ∀ (F : Pt → ℂ), ContDiff ℝ 3 F → ∀ a z, DifferentiableAt ℝ (fun w => pdx F a w) z :=
    fun F hF a z => ((contDiff_pdx (m := 2) hF a).differentiable (by norm_num)) z
  have d2 : ∀ (F : Pt → ℂ), ContDiff ℝ 3 F → ∀ a b z,
      DifferentiableAt ℝ (fun z' => pdx (fun w => pdx F a w) b z') z :=
    fun F hF a b z => ((contDiff_pdx (m := 1) (contDiff_pdx (m := 2) hF a) b).differentiable (by norm_num)) z
  have e : (fun z => pdx (fun w => symd ξ w μ σ) ν z)
      = fun z => pdx (fun w => pdx (ξ σ) μ w) ν z + pdx (fun w => pdx (ξ μ) σ w) ν z := by
    funext z
    exact pdx_add (d1 _ (hξ σ) μ z) (d1 _ (hξ μ) σ z) ν
  rw [e]
  exact pdx_add (d2 _ (hξ σ) μ ν y) (d2 _ (hξ μ) σ ν y) ρ

/-- A coordinate shift has no linearized curvature: for every C³ shift ξ the linearized Riemann tensor of
∂ξ_ν/∂x_μ + ∂ξ_μ/∂x_ν is 0 everywhere. -/
theorem riemL_symd {ξ : Fin 4 → Pt → ℂ} (hξ : ∀ ν, ContDiff ℝ 3 (ξ ν)) (μ ν ρ σ : Fin 4) (y : Pt) :
    riemL (symd ξ) μ ν ρ σ y = 0 := by
  unfold riemL
  rw [pdx2_symd hξ μ σ ν ρ, pdx2_symd hξ ν ρ μ σ, pdx2_symd hξ ν σ μ ρ, pdx2_symd hξ μ ρ ν σ]
  rw [p3_swap12 (hξ σ) μ ν ρ, p3_swap12 (hξ ρ) ν μ σ]
  have h1 : pdx (fun z => pdx (fun w => pdx (ξ μ) σ w) ν z) ρ y
      = pdx (fun z => pdx (fun w => pdx (ξ μ) ρ w) ν z) σ y := by
    rw [p3_swap23 (hξ μ) σ ν ρ, p3_swap12 (hξ μ) σ ρ ν, p3_swap23 (hξ μ) ρ σ ν]
  have h2 : pdx (fun z => pdx (fun w => pdx (ξ ν) ρ w) μ z) σ y
      = pdx (fun z => pdx (fun w => pdx (ξ ν) σ w) μ z) ρ y := by
    rw [p3_swap23 (hξ ν) ρ μ σ, p3_swap12 (hξ ν) ρ σ μ, p3_swap23 (hξ ν) σ ρ μ]
  rw [h1, h2]
  ring

/-- The linearized Riemann tensor of a wave γ_μν = α_μν f(x₁ + ix₄), for any α. -/
theorem riemL_wave (X : Matrix (Fin 4) (Fin 4) ℂ) (f : ℝ → ℝ) (y : Pt) (hf : ContDiffAt ℝ 2 f (y 0 - y 3))
    (μ ν ρ σ : Fin 4) :
    riemL (wave14 X f) μ ν ρ σ y
      = (X μ σ * cw ν * cw ρ + X ν ρ * cw μ * cw σ - X ν σ * cw μ * cw ρ - X μ ρ * cw ν * cw σ)
        * ((deriv (deriv f) (y 0 - y 3) : ℝ) : ℂ) / 2 := by
  simp only [riemL, pdx2_wave X f y hf]
  ring

theorem gam161_eq (l : Fin 4 → ℂ) (μ ν : Fin 4) : gam161 l μ ν = l μ * cw ν + cw μ * l ν := by
  fin_cases μ <;> fin_cases ν <;> simp [gam161, cw] <;> ring

/-- The coordinate waves gam161 λ (the types a, b, c among them) have no linearized curvature. -/
theorem riemL_gam161 (l : Fin 4 → ℂ) (f : ℝ → ℝ) (y : Pt) (hf : ContDiffAt ℝ 2 f (y 0 - y 3))
    (μ ν ρ σ : Fin 4) : riemL (wave14 (gam161 l) f) μ ν ρ σ y = 0 := by
  rw [riemL_wave _ f y hf]
  simp only [gam161_eq]
  ring

/-- The waves e and d − f have curvature where f″ ≠ 0: R₂₁₁₃ = v f″/2 for e, R₂₁₁₂ = v f″/2 for d − f. -/
theorem riemL_typE (v : ℂ) (f : ℝ → ℝ) (y : Pt) (hf : ContDiffAt ℝ 2 f (y 0 - y 3)) :
    riemL (wave14 (typE v) f) 1 0 0 2 y = v * ((deriv (deriv f) (y 0 - y 3) : ℝ) : ℂ) / 2 := by
  rw [riemL_wave _ f y hf]
  simp [typE, cw]

theorem riemL_typDF (v : ℂ) (f : ℝ → ℝ) (y : Pt) (hf : ContDiffAt ℝ 2 f (y 0 - y 3)) :
    riemL (wave14 (typD v - typF v) f) 1 0 0 1 y = v * ((deriv (deriv f) (y 0 - y 3) : ℝ) : ℂ) / 2 := by
  rw [riemL_wave _ f y hf]
  simp [typD, typF, cw]

theorem riemL_congr {Γ Γ' : Pt → Matrix (Fin 4) (Fin 4) ℂ} {y : Pt} (h : Γ =ᶠ[𝓝 y] Γ') (μ ν ρ σ : Fin 4) :
    riemL Γ μ ν ρ σ y = riemL Γ' μ ν ρ σ y := by
  have e2 : ∀ a b c d : Fin 4,
      pdx (fun z => pdx (fun w => Γ w a b) c z) d y = pdx (fun z => pdx (fun w => Γ' w a b) c z) d y := by
    intro a b c d
    apply pdx_congr
    filter_upwards [h.eventually_nhds] with z hz
    exact pdx_congr (hz.mono fun w hw => by rw [hw]) c
  simp only [riemL, e2]

/-- No C³ coordinate shift gives the wave e or the wave d − f on a neighbourhood of a point where v f″ ≠ 0: the
shift has no linearized curvature (`riemL_symd`), the waves have. -/
theorem no_shift_typE_typDF (v : ℂ) (hv : v ≠ 0) (f : ℝ → ℝ) (y : Pt) (hf : ContDiffAt ℝ 2 f (y 0 - y 3))
    (hf2 : deriv (deriv f) (y 0 - y 3) ≠ 0) (ξ : Fin 4 → Pt → ℂ) (hξ : ∀ ν, ContDiff ℝ 3 (ξ ν)) :
    ¬ (∀ᶠ z in 𝓝 y, wave14 (typE v) f z = symd ξ z)
    ∧ ¬ (∀ᶠ z in 𝓝 y, wave14 (typD v - typF v) f z = symd ξ z) := by
  have hne : v * ((deriv (deriv f) (y 0 - y 3) : ℝ) : ℂ) / 2 ≠ 0 := by
    have : ((deriv (deriv f) (y 0 - y 3) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hf2
    exact div_ne_zero (mul_ne_zero hv this) two_ne_zero
  refine ⟨fun h => hne ?_, fun h => hne ?_⟩
  · rw [← riemL_typE v f y hf, riemL_congr h, riemL_symd hξ]
  · rw [← riemL_typDF v f y hf, riemL_congr h, riemL_symd hξ]

/-- `gam161` is additive in λ. -/
theorem gam161_add (l m : Fin 4 → ℂ) : gam161 (l + m) = gam161 l + gam161 m := by
  ext μ ν
  simp only [Matrix.add_apply, gam161_eq, Pi.add_apply]
  ring

/-- The λ of the representative reading: the a, b, c part of `sum17 u` is gam161 λ (`nachtrag_rep`). -/
noncomputable def lamRep (u : Fin 6 → ℂ) : Fin 4 → ℂ :=
  -(Complex.I * u 0 / 2) • cw + Pi.single 1 (-(Complex.I * u 1)) + Pi.single 2 (-(Complex.I * u 2))

theorem lamRep_c (u : Fin 6 → ℂ) : ∑ ν, lamRep u ν * cw ν = 0 := by
  simp only [lamRep, Pi.add_apply, add_mul, Finset.sum_add_distrib, lcA, lcB, lcC, add_zero]

theorem lamRep_eq (u : Fin 6 → ℂ) :
    lamRep u
      = ![-(Complex.I * u 0 / 2), -(Complex.I * u 1), -(Complex.I * u 2), -(Complex.I * u 0 / 2) * Complex.I] := by
  funext i
  fin_cases i <;> simp only [lamRep, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply] <;> simp [cw]

/-- With u₃ + u₅ = 0 (trace 0) the solution `sum17 u` is a coordinate wave gam161 λ plus u₄ e + u₃ (d − f). -/
theorem nachtrag_rep (u : Fin 6 → ℂ) (hu : u 3 + u 5 = 0) :
    sum17 u = gam161 (lamRep u) + u 4 • typE 1 + u 3 • (typD 1 - typF 1) := by
  have h5 : u 5 = -u 3 := by linear_combination hu
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sum17, lamRep_eq, gam161_eq, typA, typB, typC, typD, typE, typF, cw, h5] <;>
    first
    | ring1
    | linear_combination u 0 * Complex.I_sq
    | linear_combination u 1 * Complex.I_sq
    | linear_combination u 2 * Complex.I_sq
    | linear_combination Complex.I * u 0 * Complex.I_sq

/-- The representative reading of the Nachtrag: every symmetric solution of the ten equations with trace 0 is a
coordinate wave gam161 λ with Σ λ_ν c_ν = 0 (pure gauge, `riemL_gam161`) plus α₂₃ e + α₂₂ (d − f). -/
theorem nachtrag_representative (α : Matrix (Fin 4) (Fin 4) ℂ) (hs : αᵀ = α)
    (h : ∀ μ ν : Fin 4, cw ν * (α *ᵥ cw) μ + cw μ * (α *ᵥ cw) ν = 0) (htr : α.trace = 0) :
    ∃ l : Fin 4 → ℂ, ∑ ν, l ν * cw ν = 0 ∧ α = gam161 l + α 1 2 • typE 1 + α 1 1 • (typD 1 - typF 1) := by
  obtain ⟨u, rfl, hu⟩ := (eqTen696.1 α hs).1 ⟨h, htr⟩
  refine ⟨lamRep u, lamRep_c u, ?_⟩
  have e12 : sum17 u 1 2 = u 4 := by simp [sum17, typA, typB, typC, typD, typE, typF]
  have e11 : sum17 u 1 1 = u 3 := by simp [sum17, typA, typB, typC, typD, typE, typF]
  rw [e12, e11]
  exact nachtrag_rep u hu

/-- The Nachtrag with the added condition α_μ4 = 0: the ten equations and the trace leave α₂₂, α₂₃, α₃₃ only, with
α₂₂ + α₃₃ = 0, that is α₂₃ e + α₂₂ (d − f). -/
theorem nachtrag_gauge4 (α : Matrix (Fin 4) (Fin 4) ℂ) (hs : αᵀ = α)
    (h : ∀ μ ν : Fin 4, cw ν * (α *ᵥ cw) μ + cw μ * (α *ᵥ cw) ν = 0) (htr : α.trace = 0)
    (h4 : ∀ μ, α μ 3 = 0) : α = α 1 2 • typE 1 + α 1 1 • (typD 1 - typF 1) := by
  have h16 : ∀ μ, rows16 α μ = 0 := by rw [← mulVec_cw hs]; exact (ten_iff _).1 h
  have s : ∀ μ ν, α ν μ = α μ ν := fun μ ν => by
    have := congrFun (congrFun hs μ) ν
    simpa [Matrix.transpose_apply] using this
  have h00 : α 0 0 = 0 := by have := h16 0; simpa [rows16, h4] using this
  have h01 : α 0 1 = 0 := by have := h16 1; simpa [rows16, h4] using this
  have h02 : α 0 2 = 0 := by have := h16 2; simpa [rows16, h4] using this
  have h22 : α 2 2 = -α 1 1 := by
    simp [Matrix.trace, Fin.sum_univ_four, h00, h4] at htr
    linear_combination htr
  have h10 : α 1 0 = 0 := by rw [s]; exact h01
  have h20 : α 2 0 = 0 := by rw [s]; exact h02
  have h21 : α 2 1 = α 1 2 := s 1 2
  have h3 : ∀ μ, α 3 μ = 0 := fun μ => by rw [s]; exact h4 μ
  ext i j
  fin_cases i <;> fin_cases j <;> simp [typD, typE, typF, h00, h01, h02, h10, h20, h21, h22, h3, h4]

/-- The converse: every α₂₃ e + α₂₂ (d − f) is symmetric, satisfies the ten equations, has trace 0 and α_μ4 = 0, so
with α_μ4 = 0 the solutions form a plane. -/
theorem nachtrag_gauge4_conv (p q : ℂ) :
    let X := p • typE 1 + q • (typD 1 - typF 1)
    Xᵀ = X ∧ (∀ μ ν : Fin 4, cw ν * (X *ᵥ cw) μ + cw μ * (X *ᵥ cw) ν = 0) ∧ X.trace = 0 ∧ ∀ μ, X μ 3 = 0 := by
  intro X
  have hs : Xᵀ = X := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [X, typD, typE, typF]
  refine ⟨hs, ?_, ?_, ?_⟩
  · rw [ten_iff, mulVec_cw hs]
    intro μ
    fin_cases μ <;> simp [X, rows16, typD, typE, typF]
  · simp [X, Matrix.trace, Fin.sum_univ_four, typD, typE, typF]
  · intro μ
    fin_cases μ <;> simp [X, typD, typE, typF]

/-- The linear function a x_k. -/
noncomputable def linF (a : ℂ) (k : Fin 4) : Pt → ℂ := fun z => a * ((z k : ℝ) : ℂ)

/-- ∂/∂x_c of a x_k: (1 or −i) times a δ_kc. -/
theorem pdx_lin (k c : Fin 4) (a : ℂ) (y : Pt) :
    pdx (linF a k) c y = (if c = 3 then -Complex.I else 1) * (if k = c then a else 0) := by
  rw [pdx_eq]
  unfold linF
  rw [pdc_const_mul a _ y (diffC (differentiableAt_apply k y)) c,
    pdc_ofReal (differentiableAt_apply k y)]
  have hp : pd (fun z : Pt => z k) c y = if k = c then 1 else 0 := by
    simp only [pd]
    rw [(hasFDerivAt_apply k y).fderiv]
    simp [Pi.single_apply]
  rw [hp]
  split_ifs <;> simp

/-- A linear shift for e: ξ = (0, v x₃/2, v x₂/2, 0) (Lean's indices 1, 2 are x₂, x₃). -/
noncomputable def xiLinE (v : ℂ) : Fin 4 → Pt → ℂ :=
  ![fun _ => 0, linF (v / 2) 2, linF (v / 2) 1, fun _ => 0]

/-- A linear shift for d − f: ξ = (0, v x₂/2, −v x₃/2, 0). -/
noncomputable def xiLinDF (v : ℂ) : Fin 4 → Pt → ℂ :=
  ![fun _ => 0, linF (v / 2) 1, linF (-(v / 2)) 2, fun _ => 0]

theorem symd_xiLinE (v : ℂ) (y : Pt) : symd (xiLinE v) y = typE v := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;> simp [symd, xiLinE, pdx_lin, pdx_zero', typE]

theorem symd_xiLinDF (v : ℂ) (y : Pt) : symd (xiLinDF v) y = typD v - typF v := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;> simp [symd, xiLinDF, pdx_lin, pdx_zero', typD, typF]
  ring

theorem contDiff_lin (k : Fin 4) (a : ℂ) : ContDiff ℝ 3 (linF a k) :=
  contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_pi.1 contDiff_id k : ContDiff ℝ 3 fun x : Pt => x k))

/-- The controls of `no_shift_typE_typDF`: the linear shifts are C³ and give the waves e and d − f with the profile
f ≡ 1 (f″ = 0) everywhere, so its hypothesis f″ ≠ 0 is needed. -/
theorem lin_shift_controls (v : ℂ) :
    (∀ ν, ContDiff ℝ 3 (xiLinE v ν)) ∧ (∀ ν, ContDiff ℝ 3 (xiLinDF v ν))
    ∧ (∀ z, wave14 (typE v) (fun _ => 1) z = symd (xiLinE v) z)
    ∧ (∀ z, wave14 (typD v - typF v) (fun _ => 1) z = symd (xiLinDF v) z) := by
  refine ⟨fun ν => ?_, fun ν => ?_, fun z => ?_, fun z => ?_⟩
  · fin_cases ν
    · exact contDiff_const
    · exact contDiff_lin 2 (v / 2)
    · exact contDiff_lin 1 (v / 2)
    · exact contDiff_const
  · fin_cases ν
    · exact contDiff_const
    · exact contDiff_lin 1 (v / 2)
    · exact contDiff_lin 2 (-(v / 2))
    · exact contDiff_const
  · rw [symd_xiLinE]
    ext μ ν
    simp [wave14]
  · rw [symd_xiLinDF]
    ext μ ν
    simp [wave14]

/-- The directional intensity (20) of the moment diag(0, k, 0): 0 along e₂, k² along e₁ and e₃. -/
theorem ext20_diag_e2 (k : ℝ) :
    ext20 (Matrix.diagonal ![0, k, 0]) ![0, 1, 0] = 0 ∧ ext20 (Matrix.diagonal ![0, k, 0]) ![1, 0, 0] = k ^ 2
      ∧ ext20 (Matrix.diagonal ![0, k, 0]) ![0, 0, 1] = k ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · simp [ext20, Fin.sum_univ_three, Matrix.diagonal]
    ring
  · simp [ext20, Fin.sum_univ_three, Matrix.diagonal]
  · simp [ext20, Fin.sum_univ_three, Matrix.diagonal]

end Einstein1916.Naeherung
