import EinsteinFormal.Naeherung1916.Statements46
import EinsteinFormal.Gravitationswellen1918.Proofs41

/-!
# Proofs for *Näherungsweise Integration der Feldgleichungen der Gravitation* (1916), § 2, leg 46

The nine Props of `Statements46.lean`. § 2 uses the Ansatz of § 3 of *Über Gravitationswellen* (1918), and most steps
are lemmas of leg 41 (`EinsteinFormal.Gravitationswellen1918.Proofs41`), opened by name.

* (15): x₁ + ix₄ = x₁ − t by i² = −1; the travel along x₁ and (6) with T = 0 are leg 41's `wave14_travel` and
  `box_wave`; `eq15`.
* (16): for symmetric α the printed rows are α_μ1 + iα_μ4 (`rows16_eq`, `h15_of_rows16`), and the left side of (4) is
  leg 41's `div5_wave`; the array `a12N` satisfies (4) for every f with its second printed row 1; `eq16`.
* The six free constants and (17): the ten entries μ ≤ ν determine a symmetric array; the types are symmetric and
  satisfy (16) (`typA_symm` … `typF_symm`, `typA_16` … `typF_16`, `sum17_symm`, `sum17_16`), every symmetric
  solution of (16) is `sum17` of its six constants (`eq_sum17`); `eqSix692`, `eq17`.
* The rotations about x₁: `rotX_orth`, `rotX_A`, `rotX_BC`, `rotX_DEF` entrywise with cos² + sin² = 1 and
  cos 2θ = cos² − sin², sin 2θ = 2 sin cos over ℂ; the trace is kept under every Λ with ΛᵀΛ = 1 (`trace_conj`, by
  `mul_eq_one_comm`), so no such Λ carries a type d or f into a type e; `eqTypes693`.
* t of (11) for the wave: c_μ c_σ f′² Σ_αβ α_αβ²/4ϰ (`t11x_wave`, as leg 41's `t9x_wave` with Σ_λ c_λ² = 0), the
  current (`t11x_t41`); its divergence by leg 41's pattern for (8) (`pdx_congr`, `pdx_wv`, `sum_cw_sq`); t of (9) of
  1918 is t of (11) less its trace terms, by unfolding; `eqCurrent693`.
* The rows a)–f): Σ_αβ α_αβ² of each type (`sumsq_typA` … `sumsq_typF`: 0, 0, 0, v², 2v², v²), ∂γ′_μν/∂t = −α_μν f′
  (`pdc_wave_t`), and the iff clauses through (qv)²/4ϰ = 0 (`div_four_eq_zero`, `zero_eq_div4`, `twice_eq_div4`);
  `eqRows693`.
* (18): Σ_αβ α_αβ² = α₂₂² + 2α₂₃² + α₃₃² and Σ_α α_αα = α₂₂ + α₃₃ for symmetric α with (16) (`sumsq16`, `trace16`,
  by leg 41's `rel15`); the real case through ofReal; `eq18`.
* (18) against (9) of 1918: (1/i) t₄₁ of (9) is f′²/4ϰ times leg 41's `Kq` (`t9x_t41`), every t of (9) is 0 where
  `Kq` is (`t9x_zero_of_Kq`), (20) of 1918 is symmetric and satisfies (16) (`gp20_symm`, `gp20_16`), and the iff of
  (i) through (q(α₂₂ + α₃₃))²/8ϰ = 0 (`quad8`, `div_c_eq_zero`); `eqErr693`.
* Further lemmas: under every Λ with ΛᵀΛ = 1 the six types fall into the four classes {a}, {b, c}, {d, f}, {e}, by the
  trace, the trace of the square and the vanishing of the square, which ΛᵀXΛ keeps (`conj_sq`, `conj_eq_zero_iff`,
  `trace_typ6`, `trace_sq_typ6`, `sq_typ6_eq_zero`), each class realized by the rotations by 0 and π/2 (`rotX_zero`,
  `eqTypes693` (v)); `types693_four_classes`. `a12N` satisfies (4) for every f: a derivative along a line on which the
  field is constant is 0, differentiable or not (`fderiv_line_const`); `a12N_div_every_f`. The constant profile with α =
  1 satisfies (4) and (6), not (16); `const_wave_4_6_not16`.
-/

set_option autoImplicit false

open Einstein1915.Nov4 (Pt)
open Einstein1916.Grundlage (delta)
open Einstein1918.Gravitationswellen (pdx pdc cw cr xE wave14 div5x box6x trx t9x gp20 Kq wave14_apply pdx_wave
  pdc_wv pdx_wv pdx_congr sum_cw_sq wave14_travel box_wave div5_wave t9x_wave eventually_diff diff_deriv rel15
  sym_apply t41_wave brk16)
open Matrix Finset Filter Topology
open scoped ContDiff

namespace Einstein1916.Naeherung

/-! ## Helpers -/

/-- For symmetric α the rows of (16) as printed are α_μ1 + iα_μ4. -/
theorem rows16_eq {α : Matrix (Fin 4) (Fin 4) ℂ} (hs : αᵀ = α) (μ : Fin 4) :
    rows16 α μ = α μ 0 + Complex.I * α μ 3 := by
  have s10 := sym_apply hs 0 1
  have s20 := sym_apply hs 0 2
  have s30 := sym_apply hs 0 3
  fin_cases μ <;> simp [rows16, s10, s20, s30]

theorem h15_of_rows16 {α : Matrix (Fin 4) (Fin 4) ℂ} (hs : αᵀ = α) (h : ∀ μ : Fin 4, rows16 α μ = 0) :
    ∀ μ : Fin 4, α μ 0 + Complex.I * α μ 3 = 0 := fun μ => by rw [← rows16_eq hs μ]; exact h μ

/-- ∂γ′_μν/∂t of the wave (15): −α_μν f′. -/
theorem pdc_wave_t (α : Matrix (Fin 4) (Fin 4) ℂ) (f : ℝ → ℝ) (y : Pt) (hf : DifferentiableAt ℝ f (y 0 - y 3))
    (μ ν : Fin 4) :
    pdc (fun z => wave14 α f z μ ν) 3 y = -(α μ ν * ((deriv f (y 0 - y 3) : ℝ) : ℂ)) := by
  simp only [wave14_apply]
  rw [pdc_wv (α μ ν) f y hf 3]
  simp [cr]

/-- t_μσ of (11) for the wave (15). -/
theorem t11x_wave (α : Matrix (Fin 4) (Fin 4) ℂ) (f : ℝ → ℝ) (κ : ℝ) (y : Pt)
    (hf : DifferentiableAt ℝ f (y 0 - y 3)) (μ σ : Fin 4) :
    t11x (wave14 α f) κ μ σ y
      = cw μ * cw σ * ((deriv f (y 0 - y 3) : ℝ) : ℂ) ^ 2 * (∑ a, ∑ b, α a b ^ 2) / (4 * (κ : ℂ)) := by
  simp only [t11x, pdx_wave α f y hf]
  set q : ℂ := ((deriv f (y 0 - y 3) : ℝ) : ℂ)
  have h1 : ∀ a b : Fin 4, ∑ l, (α a b * cw l * q) ^ 2 = 0 := by
    intro a b
    have : ∑ l, (α a b * cw l * q) ^ 2 = α a b ^ 2 * q ^ 2 * ∑ l, cw l ^ 2 := by
      rw [Finset.mul_sum]; congr 1; funext l; ring
    rw [this, sum_cw_sq, mul_zero]
  have h3 : ∑ a, ∑ b, α a b * cw μ * q * (α a b * cw σ * q) = cw μ * cw σ * q ^ 2 * ∑ a, ∑ b, α a b ^ 2 := by
    rw [Finset.mul_sum]; congr 1; funext a; rw [Finset.mul_sum]; congr 1; funext b; ring
  simp only [h1, Finset.sum_const_zero, h3]
  ring

theorem t11x_t41 (α : Matrix (Fin 4) (Fin 4) ℂ) (f : ℝ → ℝ) (κ : ℝ) (y : Pt)
    (hf : DifferentiableAt ℝ f (y 0 - y 3)) :
    t11x (wave14 α f) κ 3 0 y / Complex.I
      = ((deriv f (y 0 - y 3) : ℝ) : ℂ) ^ 2 / (4 * (κ : ℂ)) * ∑ a, ∑ b, α a b ^ 2 := by
  rw [t11x_wave α f κ y hf]
  simp only [cw, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero]
  field_simp

/-- Σ over ordered pairs of α_αβ² for symmetric α with (16): α₂₂² + 2α₂₃² + α₃₃². -/
theorem sumsq16 {α : Matrix (Fin 4) (Fin 4) ℂ} (hs : αᵀ = α) (h : ∀ μ : Fin 4, rows16 α μ = 0) :
    ∑ a, ∑ b, α a b ^ 2 = α 1 1 ^ 2 + 2 * α 1 2 ^ 2 + α 2 2 ^ 2 := by
  obtain ⟨h03, h13, h23, h33, h10, h20, h30, h21, h31, h32⟩ := rel15 hs (h15_of_rows16 hs h)
  simp only [Fin.sum_univ_four, h03, h13, h23, h33, h10, h20, h30, h21, h31, h32]
  linear_combination (2 * (α 0 0 ^ 2 + α 0 1 ^ 2 + α 0 2 ^ 2)) * Complex.I_sq

theorem trace16 {α : Matrix (Fin 4) (Fin 4) ℂ} (hs : αᵀ = α) (h : ∀ μ : Fin 4, rows16 α μ = 0) :
    ∑ a, α a a = α 1 1 + α 2 2 := by
  obtain ⟨h03, h13, h23, h33, h10, h20, h30, h21, h31, h32⟩ := rel15 hs (h15_of_rows16 hs h)
  simp only [Fin.sum_univ_four, h33]
  ring

theorem typA_symm (v : ℂ) : (typA v)ᵀ = typA v := by ext i j; fin_cases i <;> fin_cases j <;> simp [typA]
theorem typB_symm (v : ℂ) : (typB v)ᵀ = typB v := by ext i j; fin_cases i <;> fin_cases j <;> simp [typB]
theorem typC_symm (v : ℂ) : (typC v)ᵀ = typC v := by ext i j; fin_cases i <;> fin_cases j <;> simp [typC]
theorem typD_symm (v : ℂ) : (typD v)ᵀ = typD v := by ext i j; fin_cases i <;> fin_cases j <;> simp [typD]
theorem typE_symm (v : ℂ) : (typE v)ᵀ = typE v := by ext i j; fin_cases i <;> fin_cases j <;> simp [typE]
theorem typF_symm (v : ℂ) : (typF v)ᵀ = typF v := by ext i j; fin_cases i <;> fin_cases j <;> simp [typF]

theorem typA_16 (v : ℂ) (μ : Fin 4) : rows16 (typA v) μ = 0 := by
  fin_cases μ <;> simp [rows16, typA]
  linear_combination v * Complex.I_sq
theorem typB_16 (v : ℂ) (μ : Fin 4) : rows16 (typB v) μ = 0 := by fin_cases μ <;> simp [rows16, typB]
theorem typC_16 (v : ℂ) (μ : Fin 4) : rows16 (typC v) μ = 0 := by fin_cases μ <;> simp [rows16, typC]
theorem typD_16 (v : ℂ) (μ : Fin 4) : rows16 (typD v) μ = 0 := by fin_cases μ <;> simp [rows16, typD]
theorem typE_16 (v : ℂ) (μ : Fin 4) : rows16 (typE v) μ = 0 := by fin_cases μ <;> simp [rows16, typE]
theorem typF_16 (v : ℂ) (μ : Fin 4) : rows16 (typF v) μ = 0 := by fin_cases μ <;> simp [rows16, typF]

theorem sum17_symm (u : Fin 6 → ℂ) : (sum17 u)ᵀ = sum17 u := by
  simp only [sum17, transpose_add, typA_symm, typB_symm, typC_symm, typD_symm, typE_symm, typF_symm]

theorem sum17_16 (u : Fin 6 → ℂ) (μ : Fin 4) : rows16 (sum17 u) μ = 0 := by
  fin_cases μ <;> simp [rows16, sum17, typA, typB, typC, typD, typE, typF]
  linear_combination u 0 * Complex.I_sq

theorem eq_sum17 {α : Matrix (Fin 4) (Fin 4) ℂ} (hs : αᵀ = α) (h : ∀ μ : Fin 4, rows16 α μ = 0) :
    α = sum17 ![α 0 3, α 1 3, α 2 3, α 1 1, α 1 2, α 2 2] := by
  have r0 := h 0
  have r1 := h 1
  have r2 := h 2
  have r3 := h 3
  simp only [rows16, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three,
    Matrix.head_cons, Matrix.tail_cons] at r0 r1 r2 r3
  have e00 : α 0 0 = -Complex.I * α 0 3 := by linear_combination r0
  have e01 : α 0 1 = -Complex.I * α 1 3 := by linear_combination r1
  have e02 : α 0 2 = -Complex.I * α 2 3 := by linear_combination r2
  have e33 : α 3 3 = Complex.I * α 0 3 := by linear_combination (-Complex.I) * r3 + α 3 3 * Complex.I_sq
  have s10 : α 1 0 = -Complex.I * α 1 3 := by rw [sym_apply hs 0 1, e01]
  have s20 : α 2 0 = -Complex.I * α 2 3 := by rw [sym_apply hs 0 2, e02]
  have s30 : α 3 0 = α 0 3 := sym_apply hs 0 3
  have s21 : α 2 1 = α 1 2 := sym_apply hs 1 2
  have s31 : α 3 1 = α 1 3 := sym_apply hs 1 3
  have s32 : α 3 2 = α 2 3 := sym_apply hs 2 3
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sum17, typA, typB, typC, typD, typE, typF, e00, e01, e02, e33, s10, s20, s30, s21, s31, s32]

theorem sumsq_typA (v : ℂ) : ∑ a, ∑ b, typA v a b ^ 2 = 0 := by
  simp [Fin.sum_univ_four, typA]
  linear_combination 2 * v ^ 2 * Complex.I_sq

theorem sumsq_typB (v : ℂ) : ∑ a, ∑ b, typB v a b ^ 2 = 0 := by
  simp [Fin.sum_univ_four, typB]
  linear_combination 2 * v ^ 2 * Complex.I_sq

theorem sumsq_typC (v : ℂ) : ∑ a, ∑ b, typC v a b ^ 2 = 0 := by
  simp [Fin.sum_univ_four, typC]
  linear_combination 2 * v ^ 2 * Complex.I_sq

theorem sumsq_typD (v : ℂ) : ∑ a, ∑ b, typD v a b ^ 2 = v ^ 2 := by simp [Fin.sum_univ_four, typD]

theorem sumsq_typE (v : ℂ) : ∑ a, ∑ b, typE v a b ^ 2 = 2 * v ^ 2 := by
  simp [Fin.sum_univ_four, typE]
  ring

theorem sumsq_typF (v : ℂ) : ∑ a, ∑ b, typF v a b ^ 2 = v ^ 2 := by simp [Fin.sum_univ_four, typF]

theorem div_four_eq_zero {κ : ℝ} (hκ : κ ≠ 0) (X : ℂ) : X / (4 * (κ : ℂ)) = 0 ↔ X = 0 := by
  have hκ' : (4 * (κ : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast hκ)
  rw [div_eq_zero_iff]
  simp [hκ']

/-- The rotation about the x₁-axis is orthogonal. -/
theorem rotX_orth (θ : ℝ) : (rotX θ)ᵀ * rotX θ = 1 := by
  have h := Complex.cos_sq_add_sin_sq (θ : ℂ)
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotX, Matrix.mul_apply, Fin.sum_univ_four] <;>
    first | ring1 | linear_combination h

theorem rotX_A (θ : ℝ) (v : ℂ) : (rotX θ)ᵀ * typA v * rotX θ = typA v := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotX, typA, Matrix.mul_apply, Fin.sum_univ_four]

theorem rotX_BC (θ : ℝ) (u v : ℂ) : (rotX θ)ᵀ * (typB u + typC v) * rotX θ
    = typB (u * Real.cos θ + v * Real.sin θ) + typC (-u * Real.sin θ + v * Real.cos θ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotX, typB, typC, Matrix.mul_apply, Fin.sum_univ_four] <;> ring1

theorem rotX_DEF (θ : ℝ) (a b c : ℂ) : (rotX θ)ᵀ * (typD a + typE b + typF c) * rotX θ
    = typD ((a + c) / 2 + ((a - c) / 2 * Real.cos (2 * θ) + b * Real.sin (2 * θ)))
      + typE (-((a - c) / 2) * Real.sin (2 * θ) + b * Real.cos (2 * θ))
      + typF ((a + c) / 2 - ((a - c) / 2 * Real.cos (2 * θ) + b * Real.sin (2 * θ))) := by
  have h := Complex.cos_sq_add_sin_sq (θ : ℂ)
  have hc : Complex.cos (2 * (θ : ℂ)) = Complex.cos θ ^ 2 - Complex.sin θ ^ 2 := by
    rw [Complex.cos_two_mul]; linear_combination h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rotX, typD, typE, typF, Matrix.mul_apply, Fin.sum_univ_four, hc, Complex.sin_two_mul] <;>
    first | ring1 | linear_combination (a / 2 + c / 2) * h

theorem trace_conj {Λ X : Matrix (Fin 4) (Fin 4) ℂ} (h : Λᵀ * Λ = 1) : (Λᵀ * X * Λ).trace = X.trace := by
  have h' : Λ * Λᵀ = 1 := mul_eq_one_comm.mp h
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, h', Matrix.one_mul]

/-! ## The nine Props -/

theorem eq15 : Eq15 := by
  refine ⟨fun z => ?_, fun α f z s => wave14_travel α f z s, fun α f y hf μ ν => box_wave α f y hf μ ν⟩
  simp only [xE, Matrix.cons_val_zero, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
  push_cast
  linear_combination ((z 3 : ℝ) : ℂ) * Complex.I_sq

theorem eq16 : Eq16 := by
  refine ⟨fun α f y hs hf => ⟨fun μ => ?_, fun hne => ?_⟩, fun f y hf => ⟨fun μ => ?_, ?_⟩⟩
  · rw [div5_wave α f y hf μ, rows16_eq hs μ]
  · have hne' : ((deriv f (y 0 - y 3) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hne
    simp only [div5_wave α f y hf, ← rows16_eq hs, mul_eq_zero, hne', or_false]
  · rw [div5_wave a12N f y hf μ]
    fin_cases μ <;> simp [a12N]
  · simp [rows16, a12N]

theorem eqSix692 : EqSix692 := by
  refine ⟨fun a => ?_, fun a14 a24 a34 a22 a23 a33 => ?_⟩
  · refine ⟨Matrix.of fun μ ν => if μ ≤ ν then a μ ν else a ν μ, ⟨?_, fun μ ν h => by simp [h]⟩, ?_⟩
    · ext i j
      simp only [transpose_apply, of_apply]
      rcases lt_trichotomy i j with h | h | h
      · simp [h.le, not_le.mpr h]
      · subst h; simp
      · simp [h.le, not_le.mpr h]
    · rintro β ⟨hs, hb⟩
      ext i j
      simp only [of_apply]
      split_ifs with h
      · exact hb i j h
      · rw [sym_apply hs j i]
        exact hb j i (le_of_lt (not_le.mp h))
  · refine ⟨sum17 ![a14, a24, a34, a22, a23, a33], ⟨sum17_symm _, sum17_16 _, ?_⟩, ?_⟩
    · simp [sum17, typA, typB, typC, typD, typE, typF]
    · rintro β ⟨hs, h, e03, e13, e23, e11, e12, e22⟩
      rw [eq_sum17 hs h, e03, e13, e23, e11, e12, e22]

theorem eq17 : Eq17 := by
  refine ⟨fun α hs => ⟨fun hz => ⟨?_, ?_⟩, fun hz => ⟨?_, ?_⟩, fun hz => ⟨?_, ?_⟩, fun hz => ?_, fun hz => ?_,
    fun hz => ?_⟩, ?_, fun α hs h => eq_sum17 hs h, fun u w h => ?_, fun α β f z => ?_⟩
  · rintro ⟨c1, c2⟩
    have e00 : α 0 0 = -Complex.I * α 0 3 := by linear_combination c1
    have e33 : α 3 3 = Complex.I * α 0 3 := by linear_combination (-Complex.I) * c2 + α 3 3 * Complex.I_sq
    have s30 : α 3 0 = α 0 3 := sym_apply hs 0 3
    ext i j
    fin_cases i <;> fin_cases j <;> simp [typA, e00, e33, s30, hz]
  · intro he
    have e00 := congrFun (congrFun he 0) 0
    have e33 := congrFun (congrFun he 3) 3
    simp [typA] at e00 e33
    constructor
    · rw [e00]; ring
    · rw [e33]; linear_combination α 0 3 * Complex.I_sq
  · intro c1
    have e01 : α 0 1 = -Complex.I * α 1 3 := by linear_combination c1
    have s10 : α 1 0 = -Complex.I * α 1 3 := by rw [sym_apply hs 0 1, e01]
    have s31 : α 3 1 = α 1 3 := sym_apply hs 1 3
    ext i j
    fin_cases i <;> fin_cases j <;> simp [typB, e01, s10, s31, hz]
  · intro he
    have e01 := congrFun (congrFun he 0) 1
    simp [typB] at e01
    rw [e01]; ring
  · intro c1
    have e02 : α 0 2 = -Complex.I * α 2 3 := by linear_combination c1
    have s20 : α 2 0 = -Complex.I * α 2 3 := by rw [sym_apply hs 0 2, e02]
    have s32 : α 3 2 = α 2 3 := sym_apply hs 2 3
    ext i j
    fin_cases i <;> fin_cases j <;> simp [typC, e02, s20, s32, hz]
  · intro he
    have e02 := congrFun (congrFun he 0) 2
    simp [typC] at e02
    rw [e02]; ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [typD, hz]
  · have s21 : α 2 1 = α 1 2 := sym_apply hs 1 2
    ext i j
    fin_cases i <;> fin_cases j <;> simp [typE, s21, hz]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [typF, hz]
  · intro v X hX
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
    rcases hX with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨typA_symm v, typA_16 v⟩
    · exact ⟨typB_symm v, typB_16 v⟩
    · exact ⟨typC_symm v, typC_16 v⟩
    · exact ⟨typD_symm v, typD_16 v⟩
    · exact ⟨typE_symm v, typE_16 v⟩
    · exact ⟨typF_symm v, typF_16 v⟩
  · have e := fun i j => congrFun (congrFun h i) j
    funext k
    fin_cases k
    · simpa [sum17, typA, typB, typC, typD, typE, typF] using e 0 3
    · simpa [sum17, typA, typB, typC, typD, typE, typF] using e 1 3
    · simpa [sum17, typA, typB, typC, typD, typE, typF] using e 2 3
    · simpa [sum17, typA, typB, typC, typD, typE, typF] using e 1 1
    · simpa [sum17, typA, typB, typC, typD, typE, typF] using e 1 2
    · simpa [sum17, typA, typB, typC, typD, typE, typF] using e 2 2
  · ext μ ν
    simp [wave14, add_mul]

theorem eqTypes693 : EqTypes693 := by
  refine ⟨rotX_orth, rotX_A, rotX_BC, rotX_DEF, fun u => ⟨?_, ?_, ?_, ?_⟩, fun u => ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotX, typB, typC, Matrix.mul_apply, Fin.sum_univ_four, Real.cos_pi_div_two, Real.sin_pi_div_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotX, typB, typC, Matrix.mul_apply, Fin.sum_univ_four, Real.cos_pi_div_two, Real.sin_pi_div_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotX, typD, typF, Matrix.mul_apply, Fin.sum_univ_four, Real.cos_pi_div_two, Real.sin_pi_div_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [rotX, typD, typF, Matrix.mul_apply, Fin.sum_univ_four, Real.cos_pi_div_two, Real.sin_pi_div_two]
  · have h := rotX_DEF (Real.pi / 4) 0 u 0
    have h2 : 2 * (Real.pi / 4) = Real.pi / 2 := by ring
    have hD : typD 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [typD]
    have hF : typF 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [typF]
    have hE : typE 0 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [typE]
    rw [h2, hD, hF, zero_add, add_zero] at h
    rw [h]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two, hE]
  · intro Λ hΛ v u hv
    constructor
    · intro he
      have ht := congrArg Matrix.trace he
      rw [trace_conj hΛ] at ht
      simp [Matrix.trace, Fin.sum_univ_four, typD, typE] at ht
      exact hv ht
    · intro he
      have ht := congrArg Matrix.trace he
      rw [trace_conj hΛ] at ht
      simp [Matrix.trace, Fin.sum_univ_four, typF, typE] at ht
      exact hv ht

theorem eqCurrent693 : EqCurrent693 := by
  refine ⟨fun α f κ y hf => ⟨t11x_wave α f κ y hf, t11x_t41 α f κ y hf, fun μ σ h => ?_⟩,
    fun α f κ y hf μ => ?_, fun Γ κ μ σ y => ?_⟩
  · rw [t11x_wave α f κ y hf]
    rcases h with rfl | rfl | rfl | rfl <;> simp [cw]
  · have hd := eventually_diff f y hf
    have hg : DifferentiableAt ℝ (fun s => deriv f s ^ 2) (y 0 - y 3) := (diff_deriv f _ hf).pow 2
    set S : ℂ := ∑ a, ∑ b, α a b ^ 2
    have key : ∀ σ : Fin 4, pdx (t11x (wave14 α f) κ μ σ) σ y
        = cw μ * cw σ * S / (4 * (κ : ℂ)) * cw σ * ((deriv (fun s => deriv f s ^ 2) (y 0 - y 3) : ℝ) : ℂ) := by
      intro σ
      have he : t11x (wave14 α f) κ μ σ
          =ᶠ[𝓝 y] fun z => (cw μ * cw σ * S / (4 * (κ : ℂ))) * (((fun s => deriv f s ^ 2) (z 0 - z 3) : ℝ) : ℂ) :=
        hd.mono fun z hz => by rw [t11x_wave α f κ z hz]; push_cast; ring
      rw [pdx_congr he]
      exact pdx_wv _ (fun s => deriv f s ^ 2) y hg σ
    simp only [key]
    have : ∑ σ, cw μ * cw σ * S / (4 * (κ : ℂ)) * cw σ * ((deriv (fun s => deriv f s ^ 2) (y 0 - y 3) : ℝ) : ℂ)
        = cw μ * S / (4 * (κ : ℂ)) * ((deriv (fun s => deriv f s ^ 2) (y 0 - y 3) : ℝ) : ℂ) * ∑ σ, cw σ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ => by ring
    rw [this, sum_cw_sq, mul_zero]
  · simp only [t9x, t11x]
    ring


theorem t9x_t41 (α : Matrix (Fin 4) (Fin 4) ℂ) (f : ℝ → ℝ) (κ : ℝ) (y : Pt)
    (hf : DifferentiableAt ℝ f (y 0 - y 3)) :
    t9x (wave14 α f) κ 3 0 y / Complex.I = ((deriv f (y 0 - y 3) : ℝ) : ℂ) ^ 2 / (4 * (κ : ℂ)) * Kq α := by
  rw [t9x_wave α f κ y hf]
  simp only [cw, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero]
  field_simp

theorem div_c_eq_zero {c : ℂ} (hc : c ≠ 0) (X : ℂ) : X / c = 0 ↔ X = 0 := by
  rw [div_eq_zero_iff]
  simp [hc]

theorem zero_eq_div4 {κ : ℝ} (hκ : κ ≠ 0) (q v : ℂ) : (0 = q ^ 2 / (4 * (κ : ℂ)) * v ^ 2) ↔ q * v = 0 := by
  refine eq_comm.trans ?_
  rw [show q ^ 2 / (4 * (κ : ℂ)) * v ^ 2 = (q * v) ^ 2 / (4 * (κ : ℂ)) by ring, div_four_eq_zero hκ,
    pow_eq_zero_iff two_ne_zero]

theorem twice_eq_div4 {κ : ℝ} (hκ : κ ≠ 0) (q v : ℂ) :
    q ^ 2 / (4 * (κ : ℂ)) * (2 * v ^ 2) = q ^ 2 / (4 * (κ : ℂ)) * v ^ 2 ↔ q * v = 0 := by
  rw [show q ^ 2 / (4 * (κ : ℂ)) * (2 * v ^ 2) = (q * v) ^ 2 / (4 * (κ : ℂ)) + q ^ 2 / (4 * (κ : ℂ)) * v ^ 2 by ring,
    add_eq_right, div_four_eq_zero hκ, pow_eq_zero_iff two_ne_zero]

theorem quad8 {κ : ℝ} (hκ : κ ≠ 0) (a b Q : ℂ) :
    1 / (8 * (κ : ℂ)) * (-(a * Q) + -(b * Q)) ^ 2 = 0 ↔ Q * (a + b) = 0 := by
  have h8 : (8 * (κ : ℂ)) ≠ 0 := mul_ne_zero (by norm_num) (by exact_mod_cast hκ)
  rw [show 1 / (8 * (κ : ℂ)) * (-(a * Q) + -(b * Q)) ^ 2 = (Q * (a + b)) ^ 2 / (8 * (κ : ℂ)) by ring,
    div_c_eq_zero h8, pow_eq_zero_iff two_ne_zero]

theorem gp20_symm (l : Fin 4 → ℂ) : (gp20 l)ᵀ = gp20 l := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [gp20]

theorem gp20_16 (l : Fin 4 → ℂ) (μ : Fin 4) : rows16 (gp20 l) μ = 0 := by
  fin_cases μ
  · simp [rows16, gp20]; linear_combination l 0 * Complex.I_sq
  · simp [rows16, gp20]; linear_combination l 1 * Complex.I_sq
  · simp [rows16, gp20]; linear_combination l 2 * Complex.I_sq
  · simp [rows16, gp20]; linear_combination l 3 * Complex.I_sq

theorem t9x_zero_of_Kq {α : Matrix (Fin 4) (Fin 4) ℂ} (hK : Kq α = 0) (f : ℝ → ℝ) (κ : ℝ) (y : Pt)
    (hf : DifferentiableAt ℝ f (y 0 - y 3)) (μ σ : Fin 4) : t9x (wave14 α f) κ μ σ y = 0 := by
  rw [t9x_wave α f κ y hf, hK]
  simp

theorem eqRows693 : EqRows693 := by
  intro κ f y hκ hf v
  have z := fun (α : Matrix (Fin 4) (Fin 4) ℂ) μ σ (h : μ = 1 ∨ μ = 2 ∨ σ = 1 ∨ σ = 2) =>
    (eqCurrent693.1 α f κ y hf).2.2 μ σ h
  have hA0 : typA v 0 0 ^ 2 + typA v 0 3 ^ 2 + typA v 3 0 ^ 2 + typA v 3 3 ^ 2 = 0 := by
    simp [typA]; linear_combination 2 * v ^ 2 * Complex.I_sq
  have hA1 : typA v 0 0 ^ 2 + typA v 0 3 ^ 2 + typA v 3 3 ^ 2 = -v ^ 2 := by
    simp [typA]; linear_combination 2 * v ^ 2 * Complex.I_sq
  have hB0 : typB v 0 1 ^ 2 + typB v 1 0 ^ 2 + typB v 1 3 ^ 2 + typB v 3 1 ^ 2 = 0 := by
    simp [typB]; linear_combination 2 * v ^ 2 * Complex.I_sq
  have hB1 : typB v 0 1 ^ 2 + typB v 1 3 ^ 2 = 0 := by
    simp [typB]; linear_combination v ^ 2 * Complex.I_sq
  have hC0 : typC v 0 2 ^ 2 + typC v 2 0 ^ 2 + typC v 2 3 ^ 2 + typC v 3 2 ^ 2 = 0 := by
    simp [typC]; linear_combination 2 * v ^ 2 * Complex.I_sq
  have hC1 : typC v 0 2 ^ 2 + typC v 2 3 ^ 2 = 0 := by
    simp [typC]; linear_combination v ^ 2 * Complex.I_sq
  have d11 : typD v 1 1 = v := by simp [typD]
  have e12 : typE v 1 2 = v := by simp [typE]
  have f22 : typF v 2 2 = v := by simp [typF]
  refine ⟨⟨?_, hA0, hA1⟩, ⟨?_, ?_, hB1, ?_⟩, ⟨?_, ?_, hC1, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [t11x_t41 _ f κ y hf, sumsq_typA, hA0]
  · rw [t11x_t41 _ f κ y hf, sumsq_typB, hB0]
  · simp only [t11x_t41 _ f κ y hf, sumsq_typB, hB1, mul_zero]
  · rw [t11x_t41 _ f κ y hf, sumsq_typB, hB1]
  · rw [t11x_t41 _ f κ y hf, sumsq_typC, hC0]
  · simp only [t11x_t41 _ f κ y hf, sumsq_typC, hC1, mul_zero]
  · rw [t11x_t41 _ f κ y hf, sumsq_typC, hC1]
  · rw [t11x_t41 _ f κ y hf, sumsq_typD, d11]
  · rw [t11x_t41 _ f κ y hf, sumsq_typD, pdc_wave_t _ f y hf 1 1, d11]
    ring
  · rw [z _ 1 1 (Or.inl rfl), zero_div, d11]
    exact zero_eq_div4 hκ _ v
  · rw [t11x_t41 _ f κ y hf, sumsq_typE, e12]
    ring
  · rw [t11x_t41 _ f κ y hf, sumsq_typE, pdc_wave_t _ f y hf 1 2, e12]
    ring
  · rw [t11x_t41 _ f κ y hf, sumsq_typE, e12]
    exact twice_eq_div4 hκ _ v
  · rw [z _ 1 2 (Or.inl rfl), zero_div, e12]
    exact zero_eq_div4 hκ _ v
  · rw [t11x_t41 _ f κ y hf, sumsq_typF, f22]
  · rw [t11x_t41 _ f κ y hf, sumsq_typF, pdc_wave_t _ f y hf 2 2, f22]
    ring
  · rw [z _ 2 2 (Or.inr (Or.inl rfl)), zero_div, f22]
    exact zero_eq_div4 hκ _ v

theorem eq18 : Eq18 := by
  refine ⟨fun κ α f y hs h hf => ⟨?_, ?_⟩, fun κ u f y hf => ?_,
    fun κ α f y hκ hs h h11 h12 h22 hf hne => ?_, fun κ f y hf => ?_⟩
  · rw [t11x_t41 α f κ y hf, sumsq16 hs h]
    simp only [rhs18, pdc_wave_t α f y hf]
    ring
  · rw [t11x_t41 α f κ y hf, sumsq16 hs h]
  · have hs' : (typD (u 3) + typE (u 4) + typF (u 5))ᵀ = typD (u 3) + typE (u 4) + typF (u 5) := by
      simp only [transpose_add, typD_symm, typE_symm, typF_symm]
    have h16 : ∀ μ : Fin 4, rows16 (typD (u 3) + typE (u 4) + typF (u 5)) μ = 0 := by
      intro μ; fin_cases μ <;> simp [rows16, typD, typE, typF]
    rw [t11x_wave _ f κ y hf, t11x_wave _ f κ y hf, sumsq16 (sum17_symm u) (sum17_16 u), sumsq16 hs' h16]
    simp [sum17, typA, typB, typC, typD, typE, typF]
  · obtain ⟨a, ha⟩ : ∃ a : ℝ, α 1 1 = a := ⟨(α 1 1).re, Complex.ext (by simp) (by simp [h11])⟩
    obtain ⟨b, hb⟩ : ∃ b : ℝ, α 1 2 = b := ⟨(α 1 2).re, Complex.ext (by simp) (by simp [h12])⟩
    obtain ⟨c, hc⟩ : ∃ c : ℝ, α 2 2 = c := ⟨(α 2 2).re, Complex.ext (by simp) (by simp [h22])⟩
    have key : t11x (wave14 α f) κ 3 0 y / Complex.I
        = ((deriv f (y 0 - y 3) ^ 2 / (4 * κ) * (a ^ 2 + 2 * b ^ 2 + c ^ 2) : ℝ) : ℂ) := by
      rw [t11x_t41 α f κ y hf, sumsq16 hs h, ha, hb, hc]
      push_cast
      ring
    have hd : 0 < deriv f (y 0 - y 3) ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 hne))
    have hpos : 0 < deriv f (y 0 - y 3) ^ 2 / (4 * κ) := div_pos hd (by linarith)
    refine ⟨by rw [key]; exact Complex.ofReal_im _, by rw [key, Complex.ofReal_re]; positivity, fun h0 => ?_⟩
    have hX : deriv f (y 0 - y 3) ^ 2 / (4 * κ) * (a ^ 2 + 2 * b ^ 2 + c ^ 2) = 0 := by
      have e := key
      rw [h0, zero_div] at e
      exact_mod_cast e.symm
    have hS : a ^ 2 + 2 * b ^ 2 + c ^ 2 = 0 := (mul_eq_zero.mp hX).resolve_left hpos.ne'
    have ha2 : a ^ 2 = 0 := by linarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    have hb2 : b ^ 2 = 0 := by linarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    have hc2 : c ^ 2 = 0 := by linarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    refine ⟨?_, ?_, ?_⟩
    · rw [ha, (pow_eq_zero_iff two_ne_zero).mp ha2, Complex.ofReal_zero]
    · rw [hb, (pow_eq_zero_iff two_ne_zero).mp hb2, Complex.ofReal_zero]
    · rw [hc, (pow_eq_zero_iff two_ne_zero).mp hc2, Complex.ofReal_zero]
  · have hS : ∑ a, ∑ b, (typD 1 + typF Complex.I) a b ^ 2 = 0 := by simp [Fin.sum_univ_four, typD, typF]
    rw [t11x_wave _ f κ y hf, hS]
    simp

theorem eqErr693 : EqErr693 := by
  refine ⟨fun κ α f y hκ hs h hf => ?_, fun κ v f y hf => ?_, fun κ l f y hf => ?_, fun κ f y hf => ?_⟩
  · have hK : Kq α = (α 1 1 ^ 2 + 2 * α 1 2 ^ 2 + α 2 2 ^ 2) - 1 / 2 * (α 1 1 + α 2 2) ^ 2 := by
      simp only [Kq, sumsq16 hs h, trace16 hs h]
    have e1 : t9x (wave14 α f) κ 3 0 y / Complex.I = rhs18 (wave14 α f) κ y
        - 1 / (8 * (κ : ℂ)) * (pdc (fun z => wave14 α f z 1 1) 3 y + pdc (fun z => wave14 α f z 2 2) 3 y) ^ 2 := by
      rw [t9x_t41 α f κ y hf, hK]
      simp only [rhs18, pdc_wave_t α f y hf]
      ring
    refine ⟨e1, ?_, ?_⟩
    · rw [t9x_t41 α f κ y hf, hK]
      simp only [pdc_wave_t α f y hf]
      ring
    · rw [e1, sub_eq_self, pdc_wave_t α f y hf, pdc_wave_t α f y hf]
      exact quad8 hκ _ _ _
  · have d11 : typD v 1 1 = v := by simp [typD]
    have d12 : typD v 1 2 = 0 := by simp [typD]
    have d22 : typD v 2 2 = 0 := by simp [typD]
    have trD : ∑ a, typD v a a = v := by simp [Fin.sum_univ_four, typD]
    simp only [rhs18, pdc_wave_t _ f y hf]
    rw [t9x_t41 _ f κ y hf, Kq, sumsq_typD, trD, d11, d12, d22]
    ring
  · have g11 : gp20 l 1 1 = -l 0 - Complex.I * l 3 := by simp [gp20]
    have g12 : gp20 l 1 2 = 0 := by simp [gp20]
    have g22 : gp20 l 2 2 = -l 0 - Complex.I * l 3 := by simp [gp20]
    have hK : Kq (gp20 l) = 0 := by
      simp only [Kq, sumsq16 (gp20_symm l) (gp20_16 l), trace16 (gp20_symm l) (gp20_16 l), g11, g12, g22]
      ring
    refine ⟨gp20_symm l, gp20_16 l, t9x_zero_of_Kq hK f κ y hf, ?_⟩
    rw [t11x_t41 _ f κ y hf, sumsq16 (gp20_symm l) (gp20_16 l), g11, g12, g22]
    ring
  · have hs : (typD 1 + typF 1)ᵀ = typD 1 + typF 1 := by simp only [transpose_add, typD_symm, typF_symm]
    have h16 : ∀ μ : Fin 4, rows16 (typD 1 + typF 1) μ = 0 := by
      intro μ; fin_cases μ <;> simp [rows16, typD, typF]
    have b11 : (typD 1 + typF 1) 1 1 = 1 := by simp [typD, typF]
    have b12 : (typD 1 + typF 1) 1 2 = 0 := by simp [typD, typF]
    have b22 : (typD 1 + typF 1) 2 2 = 1 := by simp [typD, typF]
    have hK : Kq (typD 1 + typF 1) = 0 := by
      simp only [Kq, sumsq16 hs h16, trace16 hs h16, b11, b12, b22]
      ring
    refine ⟨t9x_zero_of_Kq hK f κ y hf, ?_⟩
    rw [t11x_t41 _ f κ y hf, sumsq16 hs h16, b11, b12, b22]
    ring

/-! ## Further lemmas -/

/-! ### Four classes of the six types -/

/-- The six types of (17) by their letter: 0 a, 1 b, 2 c, 3 d, 4 e, 5 f. -/
noncomputable def typ6 (i : Fin 6) (v : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  ![typA v, typB v, typC v, typD v, typE v, typF v] i

/-- The class of each type under the transformations with ΛᵀΛ = 1: {a}, {b, c}, {d, f}, {e}. -/
def cls6 : Fin 6 → Fin 4 := ![0, 1, 1, 2, 3, 2]

theorem conj_sq {Λ X : Matrix (Fin 4) (Fin 4) ℂ} (h : Λᵀ * Λ = 1) :
    (Λᵀ * X * Λ) * (Λᵀ * X * Λ) = Λᵀ * (X * X) * Λ := by
  have h' : Λ * Λᵀ = 1 := mul_eq_one_comm.mp h
  calc (Λᵀ * X * Λ) * (Λᵀ * X * Λ) = Λᵀ * X * (Λ * Λᵀ) * X * Λ := by simp only [Matrix.mul_assoc]
    _ = Λᵀ * (X * X) * Λ := by rw [h', Matrix.mul_one]; simp only [Matrix.mul_assoc]

theorem conj_eq_zero_iff {Λ X : Matrix (Fin 4) (Fin 4) ℂ} (h : Λᵀ * Λ = 1) : Λᵀ * X * Λ = 0 ↔ X = 0 := by
  have h' : Λ * Λᵀ = 1 := mul_eq_one_comm.mp h
  constructor
  · intro hx
    calc X = Λ * (Λᵀ * X * Λ) * Λᵀ := by
          simp only [← Matrix.mul_assoc, h', Matrix.one_mul]; rw [Matrix.mul_assoc, h', Matrix.mul_one]
      _ = 0 := by rw [hx, Matrix.mul_zero, Matrix.zero_mul]
  · rintro rfl; simp

theorem typ6_zero (i : Fin 6) : typ6 i 0 = 0 := by
  ext a b; fin_cases i <;> fin_cases a <;> fin_cases b <;> simp [typ6, typA, typB, typC, typD, typE, typF]

theorem typ6_eq_zero {i : Fin 6} {v : ℂ} (h : typ6 i v = 0) : v = 0 := by
  fin_cases i
  · simpa [typ6, typA] using congrFun (congrFun h 0) 3
  · simpa [typ6, typB] using congrFun (congrFun h 1) 3
  · simpa [typ6, typC] using congrFun (congrFun h 2) 3
  · simpa [typ6, typD] using congrFun (congrFun h 1) 1
  · simpa [typ6, typE] using congrFun (congrFun h 1) 2
  · simpa [typ6, typF] using congrFun (congrFun h 2) 2

theorem trace_typ6 (i : Fin 6) (v : ℂ) : (typ6 i v).trace = ![0, 0, 0, v, 0, v] i := by
  fin_cases i <;> simp [typ6, typA, typB, typC, typD, typE, typF, Matrix.trace, Fin.sum_univ_four]

theorem trace_sq_typ6 (i : Fin 6) (v : ℂ) :
    (typ6 i v * typ6 i v).trace = ![0, 0, 0, v ^ 2, 2 * v ^ 2, v ^ 2] i := by
  fin_cases i <;> simp [typ6, typA, typB, typC, typD, typE, typF, Matrix.trace, Fin.sum_univ_four] <;>
    first | ring1 | linear_combination (2 * v ^ 2) * Complex.I_sq

/-- The square of a type is 0 exactly for type a or the zero parameter: A(v)² = 0, while (B(v)²)₁₁ = (C(v)²)₁₁ =
−v², (D(v)²)₂₂ = (E(v)²)₂₂ = v², (F(v)²)₃₃ = v². -/
theorem sq_typ6_eq_zero (i : Fin 6) (v : ℂ) : typ6 i v * typ6 i v = 0 ↔ i = 0 ∨ v = 0 := by
  constructor
  · intro h
    fin_cases i
    · left; rfl
    · right; simpa [typ6, typB, Matrix.mul_apply, Fin.sum_univ_four] using congrFun (congrFun h 0) 0
    · right; simpa [typ6, typC, Matrix.mul_apply, Fin.sum_univ_four] using congrFun (congrFun h 0) 0
    · right; simpa [typ6, typD, Matrix.mul_apply, Fin.sum_univ_four] using congrFun (congrFun h 1) 1
    · right; simpa [typ6, typE, Matrix.mul_apply, Fin.sum_univ_four] using congrFun (congrFun h 1) 1
    · right; simpa [typ6, typF, Matrix.mul_apply, Fin.sum_univ_four] using congrFun (congrFun h 2) 2
  · rintro (rfl | rfl)
    · ext a b
      fin_cases a <;> fin_cases b <;> simp [typ6, typA, Matrix.mul_apply, Fin.sum_univ_four] <;>
        first | ring1 | linear_combination v ^ 2 * Complex.I_sq
    · rw [typ6_zero, Matrix.mul_zero]

theorem rotX_zero : rotX 0 = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [rotX]

/-- A sharpening of p. 693: (i) for every Λ with ΛᵀΛ = 1 and v ≠ 0, Λᵀ X Λ of a wave of one type is a wave of another
type only within the classes {a}, {b, c}, {d, f}, {e}: the trace (0 for a, b, c, e; v for d, f), the trace of the square
(2v² for e, 0 for a, b, c) and the vanishing of the square (for a alone) are kept; (ii) within a class the rotations
about x₁ by 0 or π/2 carry each type into each, so the six types give four classes under these transformations where p.
693 counts three. -/
theorem types693_four_classes :
    (∀ Λ : Matrix (Fin 4) (Fin 4) ℂ, Λᵀ * Λ = 1 → ∀ (i j : Fin 6) (v u : ℂ), v ≠ 0 →
      Λᵀ * typ6 i v * Λ = typ6 j u → cls6 i = cls6 j)
    ∧ ∀ (i j : Fin 6) (v : ℂ), cls6 i = cls6 j → ∃ θ : ℝ, ∃ u : ℂ, (rotX θ)ᵀ * typ6 i v * rotX θ = typ6 j u := by
  refine ⟨fun Λ hΛ i j v u hv h => ?_, fun i j v hc => ?_⟩
  · have ht : (typ6 j u).trace = (typ6 i v).trace := by rw [← h]; exact trace_conj hΛ
    have hs : (typ6 j u * typ6 j u).trace = (typ6 i v * typ6 i v).trace := by
      rw [← h, conj_sq hΛ]; exact trace_conj hΛ
    have hz : typ6 j u * typ6 j u = 0 ↔ typ6 i v * typ6 i v = 0 := by rw [← h, conj_sq hΛ, conj_eq_zero_iff hΛ]
    have huv : u = 0 → v = 0 := fun hu => typ6_eq_zero ((conj_eq_zero_iff hΛ).mp (by rw [h, hu, typ6_zero]))
    rw [trace_typ6, trace_typ6] at ht
    rw [trace_sq_typ6, trace_sq_typ6] at hs
    rw [sq_typ6_eq_zero, sq_typ6_eq_zero] at hz
    clear h hΛ
    fin_cases i <;> fin_cases j <;> simp [cls6] <;> simp at ht hs hz <;>
      first
      | exact absurd (huv ‹u = 0›) hv
      | exact absurd ‹v = 0› hv
      | exact absurd ‹0 = v›.symm hv
  · have h90 := eqTypes693.2.2.2.2.1 v
    have hsame : ∀ k : Fin 6, ∃ θ : ℝ, ∃ u : ℂ, (rotX θ)ᵀ * typ6 k v * rotX θ = typ6 k u :=
      fun k => ⟨0, v, by rw [rotX_zero]; simp⟩
    fin_cases i <;> fin_cases j <;> simp [cls6] at hc
    · exact hsame 0
    · exact hsame 1
    · show ∃ θ : ℝ, ∃ u : ℂ, (rotX θ)ᵀ * typB v * rotX θ = typC u
      exact ⟨_, _, h90.1⟩
    · show ∃ θ : ℝ, ∃ u : ℂ, (rotX θ)ᵀ * typC v * rotX θ = typB u
      exact ⟨_, _, h90.2.1⟩
    · exact hsame 2
    · exact hsame 3
    · show ∃ θ : ℝ, ∃ u : ℂ, (rotX θ)ᵀ * typD v * rotX θ = typF u
      exact ⟨_, _, h90.2.2.1⟩
    · exact hsame 4
    · show ∃ θ : ℝ, ∃ u : ℂ, (rotX θ)ᵀ * typF v * rotX θ = typD u
      exact ⟨_, _, h90.2.2.2⟩
    · exact hsame 5

/-! ### The control of `Eq16` (ii) for every f, and the constant profile -/

/-- The derivative of F at y along e is 0 where F is constant along the line through y in the direction e, whether F
is differentiable at y or not (Mathlib's `fderiv` is 0 where F is not). -/
theorem fderiv_line_const {F : Pt → ℂ} {y e : Pt} (hc : ∀ s : ℝ, F (y + s • e) = F y) : fderiv ℝ F y e = 0 := by
  by_cases hd : DifferentiableAt ℝ F y
  · have hl : HasDerivAt (fun s : ℝ => y + s • e) e 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add y
    have hd' : HasFDerivAt F (fderiv ℝ F y) ((fun s : ℝ => y + s • e) 0) := by simpa using hd.hasFDerivAt
    have hcomp := hd'.comp_hasDerivAt (0 : ℝ) hl
    have hconst : (F ∘ fun s : ℝ => y + s • e) = fun _ => F y := funext fun s => hc s
    rw [hconst] at hcomp
    exact (hasDerivAt_const (0 : ℝ) (F y)).unique hcomp |>.symm
  · exact (fderiv_zero_of_not_differentiableAt hd).symm ▸ rfl

/-- `a12N` satisfies (4) for every f, with no differentiability: its one nonzero entry γ′₁₂ = f(x₁ − t) is
differentiated along x₂. -/
theorem a12N_div_every_f (f : ℝ → ℝ) (y : Pt) (μ : Fin 4) : div5x (wave14 a12N f) μ y = 0 := by
  have key : ∀ α : Fin 4, pdx (fun z => wave14 a12N f z μ α) α y = 0 := by
    intro α
    by_cases h : μ = 0 ∧ α = 1
    · obtain ⟨rfl, rfl⟩ := h
      have h01 : pdc (fun z => wave14 a12N f z 0 1) 1 y = 0 := by
        apply fderiv_line_const
        intro s
        simp [wave14, a12N]
      simpa [pdx] using h01
    · have hz : (fun z => wave14 a12N f z μ α) = fun _ => 0 := by funext z; simp [wave14, a12N, h]
      rw [hz]; simp [pdx, pdc]
  exact Finset.sum_eq_zero fun α _ => key α

/-- The constant profile f ≡ 1 with α = 1 satisfies (4) and (6) at every point, with T = 0, and not (16): the first
printed row is 1. So the inference of p. 692 from (4) to (16) needs f′ ≠ 0 (`Eq16` (i)), and the decomposition of `Eq17`
(iii) needs (16) as its hypothesis. -/
theorem const_wave_4_6_not16 (y : Pt) :
    (∀ μ : Fin 4, div5x (wave14 1 fun _ => 1) μ y = 0)
    ∧ (∀ μ ν : Fin 4, box6x (wave14 1 fun _ => 1) μ ν y = 0) ∧ rows16 (1 : Matrix (Fin 4) (Fin 4) ℂ) 0 = 1 := by
  have hc : ∀ μ ν : Fin 4,
      (fun z => wave14 1 (fun _ => (1 : ℝ)) z μ ν) = fun _ => (1 : Matrix (Fin 4) (Fin 4) ℂ) μ ν := by
    intro μ ν; funext z; simp [wave14]
  refine ⟨fun μ => ?_, fun μ ν => ?_, by simp [rows16]⟩
  · simp only [div5x, hc]; simp [pdx, pdc]
  · simp only [box6x, hc]; simp [pdx, pdc]

end Einstein1916.Naeherung
