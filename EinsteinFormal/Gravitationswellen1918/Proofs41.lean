import EinsteinFormal.Gravitationswellen1918.Statements41

/-!
# Proofs for *Über Gravitationswellen* (1918), § 3, leg 41

The ten Props of `Statements41.lean`.

* Derivatives in x₄ = it: z ↦ z₀ − z₃ is the continuous linear map `projU`, with value (1, 0, 0, −1)_c on the c-th
  unit vector (`cr`, `projU_single`); for k f(z₀ − z₃) the chain rule through `Complex.ofRealCLM` gives ∂/∂z_c =
  k cr_c f′ (`hasFDerivAt_wv`, `pdc_wv`), and with the −i of `pdx` at c = 4, k c_c f′ (`pdx_wv`); `pdc` and `pdx`
  depend only on the germ of the field (`pdc_congr`, `pdx_congr`).
* (14): ∂γ′_μν/∂x_λ = α_μν c_λ f′ (`wave14_apply`, `pdx_wave`; for γ′, `trx_wave`, `pdx_trx_wave`). Where f is C² at
  x₁ − t, f is differentiable near it (`eventually_diff`) and f′ differentiable there (`diff_deriv`), so the second
  derivatives are α_μν c_α² f″, and Σ_α c_α² = 0 (`sum_cw_sq`, `box_wave`); the operator of (iii) by (−i)(−i) = −1
  and the derivative of a constant multiple (`diff_pdc`, `pdc_const_mul`, `box_real`); `eq14`.
* (15): Σ_α α_μα c_α f′ = (α_μ1 + iα_μ4) f′ (`div5_wave`); `eq15`.
* (16): t_μσ = c_μ c_σ f′² Kq/4ϰ with Kq = Σ_αβ α_αβ² − ½ (Σ_α α_αα)², the δ_μσ terms vanishing by Σ_λ c_λ² = 0
  (`Kq`, `t9x_wave`). Under the symmetry and (15) every entry of α is fixed by α₁₁, α₁₂, α₁₃, α₂₂, α₂₃, α₃₃
  (`sym_apply`, `rel15_one`, `rel15`), and Kq = 2 · brk16 (`Kq_eq`), so t₄₁/i = (1/2ϰ) f′² brk16 (`t41_wave`). (8)
  with T = 0: near the point t_μσ is the constant c_μ c_σ Kq/4ϰ times (f′)² at x₁ − t, whose `pdx` along σ is that
  constant times c_σ ((f′)²)′, and Σ_σ c_σ² = 0 again. The witness by `aProper_symm`, `aProper_15`; `eq16`.
* The six constants of p. 160: `mat6` is the symmetric array with (15) and six given entries (`mat6_symm`, `mat6_15`),
  and every symmetric α with (15) is `mat6` of its own entries (`eq_mat6`): existence and uniqueness. By
  `t9x_wave_eq` the t_μσ depend on α only through brk16; the real case from the real part of brk16 = 0, a sum of two
  squares; `aProper 1 i` has brk16 = 1 + i² = 0; `eqSix160`.
* (17) entry by entry through `eq_mat6`; `eq17`. The two "reelle": real and imaginary parts entry by entry;
  `eqReal160`.
* (18), (19), the ds² row: x_ν = j_ν z_ν with j = (1, 1, 1, i) (`jv`, `xE_eq`), so x′_ν has the derivative
  j_ν e_ν − λ_ν φ′ `projU` (`hasFDerivAt_coord19`), and `pdx` gives δ_νμ − λ_ν φ′ c_μ, with i · i = −1 at ν = μ = 4
  (`pdx_coord19`); the ds² row and −JᵀJ by expansion (`jac19_ds`, `jac19_gram`); along ελ the γ array scales with ε
  (`gam161_smul`), and −JᵀJ is −1 + ε p γ − ε² p² (Σ_ν λ_ν²) c cᵀ, a polynomial in ε (`jac19_first`); `eq19`.
* (20), (21): (3) of the γ array entry by entry (`prime3x_gam`); (20) as printed differs from it at the entry (4, 1)
  by i(λ₂ − λ₁); (20) is (17) by i · i = −1 (`gp20_scheme`); (17) determines its four numbers (`scheme17_inj`), with
  the inverse λ = ((a − d)/2, b, c, i(a + d)/2) (`gp20_exists_unique`); with φ′ = f the wave is f(x₁ − t) times its
  array (`wave14_eq_smul`); `eq20`, `eq21`.
* The two types of p. 161: the decomposition entry by entry through `eq_mat6`, the t_μσ equal by `t9x_wave_eq`;
  Λ orthogonal and Λᵀ aProper(a, 0) Λ = aProper(0, −a) through (√2)² = 2 (`sqrt2_sq_R`, `sqrt2_sq_C`, `rot45_orth`,
  `rot45_aProper`); Λ fixes z₀ and z₃, so the wave transforms as its array (`rot45_wave`); the witnesses e₂, e₃ for
  b ≠ 0 and (0, s, ±s, 0), s = √2/2, for b = 0; `eqTypes161`.
* Further lemmas: the wave travels along +x₁ with the speed of light (`wave14_travel`); f′ ≠ 0 is needed in `Eq15` (i)
  (`eq15_needs_fderiv`) and the symmetry of α in `Eq16` (i) (`a23`, `eq16_needs_symm`); over ℂ `Eq21` (iv) misses
  `aProper 1 i` (`energyFree_not_gp20`), while for real α₂₂, α₃₃, α₂₃ and f′ ≠ 0 it reaches every wave that carries no
  energy (`energyFree_real`); t₁₄/i = −t₄₄ = t₁₁ = t₄₁/i and every t_μσ with an index 2 or 3 is 0
  (`flux_momentum_energy`), and −t₄₄ ≥ 0 for ϰ > 0 and real α₂₂, α₃₃, α₂₃ (`energy_nonneg`); the rotation by θ about x₁
  turns ((α₂₂ − α₃₃)/2, α₂₃) by 2θ and keeps the bracket of (16) (`rotCS`, `rotCS_aProper`, `brk16_aProper`, `rotθ`,
  `rotθ_pi_div_four`, `rotθ_orth`, `rotθ_aProper`). det J = 1 − φ′(λ₁ + iλ₄) by the matrix determinant lemma
  (`det_jac19`), 0 for the λ = (1, 0, 0, 0), φ(s) = s (`jac19_singular`), not 0 along ελ for ε near 0
  (`jac19_det_eventually`); c cᵀ is (17) (`vecMulVec_cw`), so (3) of the exact γ of (19) is (17) at every order in λ
  (`prime3x_exact19`); every continuous f has a primitive, so (21) can be met (`primitive_of_continuous`,
  `eq21_continuous`); the transverse area to second order (`transverse_area`).
-/

set_option autoImplicit false

open Einstein1915.Nov4 (Pt)
open Einstein1916.Grundlage (delta)
open Matrix Finset Filter Topology
open scoped ContDiff

namespace Einstein1918.Gravitationswellen

/-! ## Derivatives in x₄ = it -/

/-- z ↦ z₀ − z₃ as a continuous linear map. -/
noncomputable def projU : Pt →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 0
    - ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3

theorem projU_apply (z : Pt) : projU z = z 0 - z 3 := rfl

/-- c_l of x₁ − t along the real coordinates: (1, 0, 0, −1). -/
noncomputable def cr : Fin 4 → ℝ := ![1, 0, 0, -1]

theorem projU_single (l : Fin 4) : projU (Pi.single l 1) = cr l := by
  fin_cases l <;> simp [projU, cr]

theorem hasFDerivAt_wv (k : ℂ) (f : ℝ → ℝ) (y : Pt) (hf : DifferentiableAt ℝ f (y 0 - y 3)) :
    HasFDerivAt (fun z : Pt => k * (f (z 0 - z 3) : ℂ))
      (k • (Complex.ofRealCLM.comp (deriv f (y 0 - y 3) • projU))) y := by
  have hU : HasFDerivAt (fun z : Pt => z 0 - z 3) projU y :=
    (hasFDerivAt_apply (𝕜 := ℝ) 0 y).sub (hasFDerivAt_apply (𝕜 := ℝ) 3 y)
  have hg : HasFDerivAt (fun z : Pt => f (z 0 - z 3)) (deriv f (y 0 - y 3) • projU) y :=
    hf.hasDerivAt.comp_hasFDerivAt y hU
  have hc : HasFDerivAt (fun z : Pt => (f (z 0 - z 3) : ℂ)) (Complex.ofRealCLM.comp (deriv f (y 0 - y 3) • projU)) y :=
    Complex.ofRealCLM.hasFDerivAt.comp y hg
  exact hc.const_smul k

theorem pdc_wv (k : ℂ) (f : ℝ → ℝ) (y : Pt) (hf : DifferentiableAt ℝ f (y 0 - y 3)) (l : Fin 4) :
    pdc (fun z : Pt => k * (f (z 0 - z 3) : ℂ)) l y = k * (cr l : ℂ) * ((deriv f (y 0 - y 3) : ℝ) : ℂ) := by
  rw [pdc, (hasFDerivAt_wv k f y hf).fderiv]
  simp only [_root_.smul_apply, ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
    projU_single, smul_eq_mul]
  push_cast
  ring

theorem pdx_wv (k : ℂ) (f : ℝ → ℝ) (y : Pt) (hf : DifferentiableAt ℝ f (y 0 - y 3)) (l : Fin 4) :
    pdx (fun z : Pt => k * (f (z 0 - z 3) : ℂ)) l y = k * cw l * ((deriv f (y 0 - y 3) : ℝ) : ℂ) := by
  rw [pdx]
  split_ifs with h
  · subst h; rw [pdc_wv k f y hf]; simp [cr, cw]; ring
  · rw [pdc_wv k f y hf]; fin_cases l <;> simp_all [cr, cw]

theorem pdc_congr {F G : Pt → ℂ} {y : Pt} (h : F =ᶠ[𝓝 y] G) (c : Fin 4) : pdc F c y = pdc G c y := by
  simp only [pdc, h.fderiv_eq]

theorem pdx_congr {F G : Pt → ℂ} {y : Pt} (h : F =ᶠ[𝓝 y] G) (c : Fin 4) : pdx F c y = pdx G c y := by
  simp only [pdx, pdc_congr h]

theorem wave14_apply (α : Matrix (Fin 4) (Fin 4) ℂ) (f : ℝ → ℝ) (z : Pt) (μ ν : Fin 4) :
    wave14 α f z μ ν = α μ ν * ((f (z 0 - z 3) : ℝ) : ℂ) := by
  simp [wave14]

theorem pdx_wave (α : Matrix (Fin 4) (Fin 4) ℂ) (f : ℝ → ℝ) (y : Pt) (hf : DifferentiableAt ℝ f (y 0 - y 3))
    (μ ν l : Fin 4) :
    pdx (fun z => wave14 α f z μ ν) l y = α μ ν * cw l * ((deriv f (y 0 - y 3) : ℝ) : ℂ) := by
  simp only [wave14_apply]
  exact pdx_wv (α μ ν) f y hf l

theorem trx_wave (α : Matrix (Fin 4) (Fin 4) ℂ) (f : ℝ → ℝ) :
    trx (wave14 α f) = fun z => (∑ a, α a a) * ((f (z 0 - z 3) : ℝ) : ℂ) := by
  funext z
  simp only [trx, wave14_apply, Finset.sum_mul]

theorem pdx_trx_wave (α : Matrix (Fin 4) (Fin 4) ℂ) (f : ℝ → ℝ) (y : Pt) (hf : DifferentiableAt ℝ f (y 0 - y 3))
    (l : Fin 4) :
    pdx (trx (wave14 α f)) l y = (∑ a, α a a) * cw l * ((deriv f (y 0 - y 3) : ℝ) : ℂ) := by
  rw [trx_wave]
  exact pdx_wv _ f y hf l

theorem sum_cw_sq : ∑ l, cw l ^ 2 = 0 := by
  simp [Fin.sum_univ_four, cw]

/-- Near a point where f is C², f is differentiable at x₁ − t. -/
theorem eventually_diff (f : ℝ → ℝ) (y : Pt) (hf : ContDiffAt ℝ 2 f (y 0 - y 3)) :
    ∀ᶠ z in 𝓝 y, DifferentiableAt ℝ f (z 0 - z 3) := by
  have h1 : ∀ᶠ s in 𝓝 (y 0 - y 3), DifferentiableAt ℝ f s :=
    (hf.eventually (by simp)).mono fun s hs => hs.differentiableAt (by norm_num)
  have hc : Tendsto (fun z : Pt => z 0 - z 3) (𝓝 y) (𝓝 (y 0 - y 3)) := by
    have h := projU.continuous.tendsto y
    have hfun : (⇑projU) = fun z : Pt => z 0 - z 3 := funext projU_apply
    rw [hfun] at h
    exact h
  exact hc.eventually h1

theorem diff_deriv (f : ℝ → ℝ) (s : ℝ) (hf : ContDiffAt ℝ 2 f s) : DifferentiableAt ℝ (deriv f) s := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) s := hf.fderiv_right (m := 1) (by norm_num)
  have h2 : DifferentiableAt ℝ (fun t => fderiv ℝ f t 1) s :=
    (h1.differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)
  exact h2

/-! ## (14), (15) -/

theorem box_wave (α : Matrix (Fin 4) (Fin 4) ℂ) (f : ℝ → ℝ) (y : Pt) (hf : ContDiffAt ℝ 2 f (y 0 - y 3))
    (μ ν : Fin 4) : box6x (wave14 α f) μ ν y = 0 := by
  have hd := eventually_diff f y hf
  have key : ∀ a : Fin 4, pdx (fun z => pdx (fun w => wave14 α f w μ ν) a z) a y
      = α μ ν * cw a * cw a * ((deriv (deriv f) (y 0 - y 3) : ℝ) : ℂ) := by
    intro a
    have he : (fun z => pdx (fun w => wave14 α f w μ ν) a z)
        =ᶠ[𝓝 y] fun z => (α μ ν * cw a) * ((deriv f (z 0 - z 3) : ℝ) : ℂ) :=
      hd.mono fun z hz => pdx_wave α f z hz μ ν a
    rw [pdx_congr he, pdx_wv _ _ y (diff_deriv f _ hf)]
  simp only [box6x, key]
  have : ∑ a, α μ ν * cw a * cw a * ((deriv (deriv f) (y 0 - y 3) : ℝ) : ℂ)
      = α μ ν * ((deriv (deriv f) (y 0 - y 3) : ℝ) : ℂ) * ∑ a, cw a ^ 2 := by
    rw [Finset.mul_sum]; congr 1; funext a; ring
  rw [this, sum_cw_sq, mul_zero]

theorem diff_pdc (F : Pt → ℂ) (y : Pt) (hF : ContDiffAt ℝ 2 F y) (c : Fin 4) :
    DifferentiableAt ℝ (fun z => pdc F c z) y := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ F) y := hF.fderiv_right (m := 1) (by norm_num)
  exact (h1.differentiableAt (by norm_num)).clm_apply (differentiableAt_const _)

theorem pdc_const_mul (k : ℂ) (G : Pt → ℂ) (y : Pt) (hG : DifferentiableAt ℝ G y) (c : Fin 4) :
    pdc (fun z => k * G z) c y = k * pdc G c y := by
  have h : HasFDerivAt (fun z => k * G z) (k • fderiv ℝ G y) y := hG.hasFDerivAt.const_smul k
  rw [pdc, h.fderiv]
  rfl

theorem box_real (F : Pt → ℂ) (y : Pt) (hF : ContDiffAt ℝ 2 F y) :
    ∑ a, pdx (fun z => pdx F a z) a y
      = pdc (fun z => pdc F 0 z) 0 y + pdc (fun z => pdc F 1 z) 1 y + pdc (fun z => pdc F 2 z) 2 y
        - pdc (fun z => pdc F 3 z) 3 y := by
  have h3 : pdx (fun z => pdx F 3 z) 3 y = -pdc (fun z => pdc F 3 z) 3 y := by
    simp only [pdx, ite_true]
    rw [pdc_const_mul _ _ y (diff_pdc F y hF 3)]
    linear_combination (pdc (fun z => pdc F 3 z) 3 y) * Complex.I_mul_I
  rw [Fin.sum_univ_four, h3]
  simp [pdx]
  ring

theorem eq14 : Eq14 :=
  ⟨fun α f y hf μ ν l => pdx_wave α f y hf μ ν l, fun α f y hf μ ν => box_wave α f y hf μ ν,
    fun F y hF => box_real F y hF⟩

theorem div5_wave (α : Matrix (Fin 4) (Fin 4) ℂ) (f : ℝ → ℝ) (y : Pt) (hf : DifferentiableAt ℝ f (y 0 - y 3))
    (μ : Fin 4) : div5x (wave14 α f) μ y = (α μ 0 + Complex.I * α μ 3) * ((deriv f (y 0 - y 3) : ℝ) : ℂ) := by
  simp only [div5x, pdx_wave α f y hf, Fin.sum_univ_four, cw]
  simp
  ring

theorem eq15 : Eq15 := by
  refine ⟨fun α f y hf => ⟨div5_wave α f y hf, fun hne => ?_⟩, fun α f h15 y hf => ?_⟩
  · have hne' : ((deriv f (y 0 - y 3) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hne
    simp only [div5_wave α f y hf, mul_eq_zero, hne', or_false]
  · refine ⟨fun μ => ?_, fun μ ν => box_wave α f y hf μ ν⟩
    rw [div5_wave α f y (hf.differentiableAt (by norm_num)), h15 μ, zero_mul]

/-! ## (9) for the plane wave, (16) -/

/-- Σ_αβ α_αβ² − ½ (Σ_α α_αα)². -/
noncomputable def Kq (α : Matrix (Fin 4) (Fin 4) ℂ) : ℂ := ∑ a, ∑ b, α a b ^ 2 - 1 / 2 * (∑ a, α a a) ^ 2

theorem t9x_wave (α : Matrix (Fin 4) (Fin 4) ℂ) (f : ℝ → ℝ) (κ : ℝ) (y : Pt)
    (hf : DifferentiableAt ℝ f (y 0 - y 3)) (μ σ : Fin 4) :
    t9x (wave14 α f) κ μ σ y
      = cw μ * cw σ * ((deriv f (y 0 - y 3) : ℝ) : ℂ) ^ 2 * Kq α / (4 * (κ : ℂ)) := by
  simp only [t9x, pdx_wave α f y hf, pdx_trx_wave α f y hf]
  set q : ℂ := ((deriv f (y 0 - y 3) : ℝ) : ℂ)
  have h1 : ∀ a b : Fin 4, ∑ l, (α a b * cw l * q) ^ 2 = 0 := by
    intro a b
    have : ∑ l, (α a b * cw l * q) ^ 2 = α a b ^ 2 * q ^ 2 * ∑ l, cw l ^ 2 := by
      rw [Finset.mul_sum]; congr 1; funext l; ring
    rw [this, sum_cw_sq, mul_zero]
  have h2 : ∑ l, ((∑ a, α a a) * cw l * q) ^ 2 = 0 := by
    have : ∑ l, ((∑ a, α a a) * cw l * q) ^ 2 = (∑ a, α a a) ^ 2 * q ^ 2 * ∑ l, cw l ^ 2 := by
      rw [Finset.mul_sum]; congr 1; funext l; ring
    rw [this, sum_cw_sq, mul_zero]
  have h3 : ∑ a, ∑ b, α a b * cw μ * q * (α a b * cw σ * q) = cw μ * cw σ * q ^ 2 * ∑ a, ∑ b, α a b ^ 2 := by
    rw [Finset.mul_sum]; congr 1; funext a; rw [Finset.mul_sum]; congr 1; funext b; ring
  simp only [h1, Finset.sum_const_zero, h2, h3, Kq]
  ring

theorem sym_apply {α : Matrix (Fin 4) (Fin 4) ℂ} (hs : αᵀ = α) (i j : Fin 4) : α j i = α i j := by
  have := congrFun (congrFun hs i) j
  simpa [Matrix.transpose_apply] using this

theorem rel15_one {α : Matrix (Fin 4) (Fin 4) ℂ} (h15 : ∀ μ : Fin 4, α μ 0 + Complex.I * α μ 3 = 0) (μ : Fin 4) :
    α μ 3 = Complex.I * α μ 0 := by
  linear_combination (-Complex.I) * h15 μ + α μ 3 * Complex.I_sq

/-- The entries of a symmetric α with (15) in terms of α₁₁, α₁₂, α₁₃, α₂₂, α₂₃, α₃₃. -/
theorem rel15 {α : Matrix (Fin 4) (Fin 4) ℂ} (hs : αᵀ = α)
    (h15 : ∀ μ : Fin 4, α μ 0 + Complex.I * α μ 3 = 0) :
    α 0 3 = Complex.I * α 0 0 ∧ α 1 3 = Complex.I * α 0 1 ∧ α 2 3 = Complex.I * α 0 2 ∧ α 3 3 = -α 0 0
    ∧ α 1 0 = α 0 1 ∧ α 2 0 = α 0 2 ∧ α 3 0 = Complex.I * α 0 0 ∧ α 2 1 = α 1 2
    ∧ α 3 1 = Complex.I * α 0 1 ∧ α 3 2 = Complex.I * α 0 2 := by
  have e03 := rel15_one h15 0
  have e13 := rel15_one h15 1
  have e23 := rel15_one h15 2
  have e33 := rel15_one h15 3
  have s10 := sym_apply hs 0 1
  have s20 := sym_apply hs 0 2
  have s30 := sym_apply hs 0 3
  have s21 := sym_apply hs 1 2
  have s31 := sym_apply hs 1 3
  have s32 := sym_apply hs 2 3
  refine ⟨e03, by rw [e13, s10], by rw [e23, s20], ?_, s10, s20, by rw [s30, e03], s21, by rw [s31, e13, s10],
    by rw [s32, e23, s20]⟩
  rw [e33, s30, e03]
  linear_combination α 0 0 * Complex.I_sq

theorem Kq_eq (α : Matrix (Fin 4) (Fin 4) ℂ) (hs : αᵀ = α) (h15 : ∀ μ : Fin 4, α μ 0 + Complex.I * α μ 3 = 0) :
    Kq α = 2 * brk16 α := by
  obtain ⟨h03, h13, h23, h33, h10, h20, h30, h21, h31, h32⟩ := rel15 hs h15
  simp only [Kq, brk16, Fin.sum_univ_four, h03, h13, h23, h33, h10, h20, h30, h21, h31, h32]
  linear_combination (2 * (α 0 0 ^ 2 + α 0 1 ^ 2 + α 0 2 ^ 2)) * Complex.I_sq

theorem t41_wave (κ : ℝ) (hκ : κ ≠ 0) (α : Matrix (Fin 4) (Fin 4) ℂ) (hs : αᵀ = α)
    (h15 : ∀ μ : Fin 4, α μ 0 + Complex.I * α μ 3 = 0) (f : ℝ → ℝ) (y : Pt) (hf : DifferentiableAt ℝ f (y 0 - y 3)) :
    t9x (wave14 α f) κ 3 0 y / Complex.I
      = 1 / (2 * (κ : ℂ)) * ((deriv f (y 0 - y 3) : ℝ) : ℂ) ^ 2 * brk16 α := by
  have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
  rw [t9x_wave α f κ y hf, Kq_eq α hs h15]
  simp only [cw, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero]
  field_simp
  ring

theorem aProper_symm (a b : ℂ) : (aProper a b)ᵀ = aProper a b := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [aProper]

theorem aProper_15 (a b : ℂ) (μ : Fin 4) : aProper a b μ 0 + Complex.I * aProper a b μ 3 = 0 := by
  fin_cases μ <;> simp [aProper]

set_option maxHeartbeats 1000000 in
theorem eq16 : Eq16 := by
  refine ⟨fun κ hκ α hs h15 f y => ⟨fun hf => ⟨t41_wave κ hκ α hs h15 f y hf, fun μ σ => ?_, ?_⟩, fun hf μ => ?_⟩,
    fun y => ?_⟩
  · have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
    rw [t9x_wave α f κ y hf, t9x_wave α f κ y hf]
    simp only [cw, Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, Matrix.cons_val_zero]
    field_simp
  · have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
    rw [t41_wave κ hκ α hs h15 f y hf]
    constructor
    · intro h
      have h2 : ((deriv f (y 0 - y 3) : ℝ) : ℂ) ^ 2 * brk16 α / (4 * (κ : ℂ)) = 0 := by
        linear_combination h
      rcases div_eq_zero_iff.mp h2 with h3 | h3
      · exact h3
      · exact absurd h3 (mul_ne_zero (by norm_num) hκ')
    · intro h
      linear_combination (1 / (2 * (κ : ℂ)) - 1 / (4 * (κ : ℂ))) * h
  · have hd := eventually_diff f y hf
    have hg : DifferentiableAt ℝ (fun s => deriv f s ^ 2) (y 0 - y 3) := (diff_deriv f _ hf).pow 2
    have key : ∀ σ : Fin 4, pdx (t9x (wave14 α f) κ μ σ) σ y
        = cw μ * cw σ * Kq α / (4 * (κ : ℂ)) * cw σ * ((deriv (fun s => deriv f s ^ 2) (y 0 - y 3) : ℝ) : ℂ) := by
      intro σ
      have he : t9x (wave14 α f) κ μ σ
          =ᶠ[𝓝 y] fun z => (cw μ * cw σ * Kq α / (4 * (κ : ℂ))) * (((fun s => deriv f s ^ 2) (z 0 - z 3) : ℝ) : ℂ) :=
        hd.mono fun z hz => by rw [t9x_wave α f κ z hz]; push_cast; ring
      rw [pdx_congr he]
      exact pdx_wv _ (fun s => deriv f s ^ 2) y hg σ
    simp only [key]
    have : ∑ σ, cw μ * cw σ * Kq α / (4 * (κ : ℂ)) * cw σ
        * ((deriv (fun s => deriv f s ^ 2) (y 0 - y 3) : ℝ) : ℂ)
        = cw μ * Kq α / (4 * (κ : ℂ)) * ((deriv (fun s => deriv f s ^ 2) (y 0 - y 3) : ℝ) : ℂ)
          * ∑ σ, cw σ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun σ _ => by ring
    rw [this, sum_cw_sq, mul_zero]
  · have h := t41_wave 1 one_ne_zero (aProper 1 0) (aProper_symm 1 0) (aProper_15 1 0) id y differentiableAt_id
    rw [h, deriv_id]
    simp [brk16, aProper]

/-! ## The six constants, (17), the two "reelle" -/

/-- The symmetric array with (15) and the given α₁₁, α₁₂, α₁₃, α₂₂, α₂₃, α₃₃. -/
noncomputable def mat6 (a11 a12 a13 a22 a23 a33 : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![a11, a12, a13, Complex.I * a11;
     a12, a22, a23, Complex.I * a12;
     a13, a23, a33, Complex.I * a13;
     Complex.I * a11, Complex.I * a12, Complex.I * a13, -a11]

theorem eq_mat6 {α : Matrix (Fin 4) (Fin 4) ℂ} (hs : αᵀ = α) (h15 : ∀ μ : Fin 4, α μ 0 + Complex.I * α μ 3 = 0) :
    α = mat6 (α 0 0) (α 0 1) (α 0 2) (α 1 1) (α 1 2) (α 2 2) := by
  obtain ⟨h03, h13, h23, h33, h10, h20, h30, h21, h31, h32⟩ := rel15 hs h15
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat6, h03, h13, h23, h33, h10, h20, h30, h21, h31, h32]

theorem mat6_symm (a11 a12 a13 a22 a23 a33 : ℂ) : (mat6 a11 a12 a13 a22 a23 a33)ᵀ = mat6 a11 a12 a13 a22 a23 a33 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [mat6]

theorem mat6_15 (a11 a12 a13 a22 a23 a33 : ℂ) (μ : Fin 4) :
    mat6 a11 a12 a13 a22 a23 a33 μ 0 + Complex.I * mat6 a11 a12 a13 a22 a23 a33 μ 3 = 0 := by
  fin_cases μ <;> simp [mat6] <;> ring_nf <;> simp [Complex.I_sq]

theorem t9x_wave_eq (κ : ℝ) (α : Matrix (Fin 4) (Fin 4) ℂ) (hs : αᵀ = α)
    (h15 : ∀ μ : Fin 4, α μ 0 + Complex.I * α μ 3 = 0) (f : ℝ → ℝ) (y : Pt) (hf : DifferentiableAt ℝ f (y 0 - y 3))
    (μ σ : Fin 4) :
    t9x (wave14 α f) κ μ σ y = cw μ * cw σ * ((deriv f (y 0 - y 3) : ℝ) : ℂ) ^ 2 * (2 * brk16 α) / (4 * (κ : ℂ)) := by
  rw [t9x_wave α f κ y hf, Kq_eq α hs h15]

theorem eqSix160 : EqSix160 := by
  refine ⟨fun a11 a12 a13 a22 a23 a33 => ?_, fun κ α β _ hsα hsβ h15α h15β h1 h2 f y hf μ σ => ?_,
    fun κ α _ hs h15 h1 h2 f y hf μ σ => ?_, fun κ α hκ hs h15 h11 h22 h12 f y hf hne ht => ?_,
    fun κ f y _ hf μ σ => ?_⟩
  · refine ⟨mat6 a11 a12 a13 a22 a23 a33, ⟨mat6_symm _ _ _ _ _ _, mat6_15 _ _ _ _ _ _, by simp [mat6],
      by simp [mat6], by simp [mat6], by simp [mat6], by simp [mat6], by simp [mat6]⟩, ?_⟩
    rintro β ⟨hs, h15, e00, e01, e02, e11, e12, e22⟩
    rw [eq_mat6 hs h15, e00, e01, e02, e11, e12, e22]
  · rw [t9x_wave_eq κ α hsα h15α f y hf, t9x_wave_eq κ β hsβ h15β f y hf, brk16, brk16, h1, h2]
  · rw [t9x_wave_eq κ α hs h15 f y hf, brk16, h1, h2]
    ring
  · have hq : ((deriv f (y 0 - y 3) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hne
    have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
    have h0 := t41_wave κ hκ α hs h15 f y hf
    rw [ht, zero_div] at h0
    have hb : brk16 α = 0 := by
      have h3 : ((deriv f (y 0 - y 3) : ℝ) : ℂ) ^ 2 * brk16 α = 0 := by
        have h4 := h0.symm
        rw [mul_assoc] at h4
        rcases mul_eq_zero.mp h4 with h5 | h5
        · exact absurd h5 (by simp [hκ'])
        · exact h5
      rcases mul_eq_zero.mp h3 with h5 | h5
      · exact absurd (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h5) hq
      · exact h5
    have hre := congrArg Complex.re hb
    have hd : ((α 1 1 - α 2 2) / 2).im = 0 := by simp [h11, h22]
    simp only [brk16, Complex.add_re, pow_two, Complex.mul_re, hd, h12, mul_zero, sub_zero,
      Complex.zero_re] at hre
    have hx : ((α 1 1 - α 2 2) / 2).re = 0 := by nlinarith [sq_nonneg ((α 1 1 - α 2 2) / 2).re, sq_nonneg (α 1 2).re]
    have hy : (α 1 2).re = 0 := by nlinarith [sq_nonneg ((α 1 1 - α 2 2) / 2).re, sq_nonneg (α 1 2).re]
    constructor
    · have : (α 1 1 - α 2 2) / 2 = 0 := Complex.ext hx hd
      linear_combination 2 * this
    · exact Complex.ext hy h12
  · rw [t9x_wave_eq κ _ (aProper_symm 1 Complex.I) (aProper_15 1 Complex.I) f y hf]
    have : brk16 (aProper 1 Complex.I) = 0 := by
      simp [brk16, aProper]
    rw [this]; ring

theorem eq17 : Eq17 := by
  refine ⟨fun α hs h15 => ⟨fun ⟨h1, h2⟩ => ?_, fun h => ?_⟩, fun a b c d => ⟨?_, fun μ => ?_, by simp [scheme17],
    by simp [scheme17]⟩, fun a b c d a' b' c' d' h => ?_⟩
  · rw [eq_mat6 hs h15]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat6, scheme17, h1, h2]
  · have e1 := congrFun (congrFun h 1) 1
    have e2 := congrFun (congrFun h 2) 2
    have e3 := congrFun (congrFun h 1) 2
    simp [scheme17] at e1 e2 e3
    exact ⟨e2 ▸ rfl, e3⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [scheme17]
  · fin_cases μ <;> simp [scheme17] <;> ring_nf <;> simp [Complex.I_sq]
  · have e1 := congrFun (congrFun h 0) 0
    have e2 := congrFun (congrFun h 0) 1
    have e3 := congrFun (congrFun h 0) 2
    have e4 := congrFun (congrFun h 1) 1
    simp [scheme17] at e1 e2 e3 e4
    exact ⟨e1, e2, e3, e4⟩

theorem eqReal160 : EqReal160 := by
  refine ⟨fun A => ⟨fun h μ => ?_, fun h μ => ?_⟩, fun a b c d => ⟨fun i j hi hj => ?_, fun i hi => ?_, ?_⟩,
    fun l0 l1 l2 m φ z => ⟨fun ν hν => ?_, ?_, ?_, ?_⟩, fun l φ z => ⟨fun h => ?_, fun h => ?_⟩⟩
  · have := h μ
    rw [Complex.ext_iff] at this
    simp at this
    exact ⟨this.1, this.2⟩
  · simp [(h μ).1, (h μ).2]
  · fin_cases i <;> fin_cases j <;> simp_all [scheme17]
  · fin_cases i <;> simp_all [scheme17]
  · simp [scheme17]
  · fin_cases ν <;> simp_all [coord19, xE]
  · simp [coord19, xE]
  · simp
  · simp
  · simpa [coord19, xE] using h
  · simpa using h

/-! ## (18), (19), the ds² row and the γ array -/

/-- ∂x_ν/∂z_ν for Einstein's coordinates: 1, 1, 1, i. -/
noncomputable def jv : Fin 4 → ℂ := ![1, 1, 1, Complex.I]

theorem xE_eq (z : Pt) (ν : Fin 4) : xE z ν = jv ν * ((z ν : ℝ) : ℂ) := by
  fin_cases ν <;> simp [xE, jv]

theorem hasFDerivAt_coord19 (l : Fin 4 → ℂ) (φ : ℝ → ℝ) (y : Pt) (hφ : DifferentiableAt ℝ φ (y 0 - y 3))
    (ν : Fin 4) :
    HasFDerivAt (fun z => coord19 l φ z ν)
      (jv ν • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) ν))
        - l ν • (Complex.ofRealCLM.comp (deriv φ (y 0 - y 3) • projU))) y := by
  have h1 : HasFDerivAt (fun z : Pt => jv ν * ((z ν : ℝ) : ℂ))
      (jv ν • (Complex.ofRealCLM.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) ν))) y :=
    (Complex.ofRealCLM.hasFDerivAt.comp y (hasFDerivAt_apply (𝕜 := ℝ) ν y)).const_smul (jv ν)
  have hfun : (fun z => coord19 l φ z ν) = fun z => jv ν * ((z ν : ℝ) : ℂ) - l ν * ((φ (z 0 - z 3) : ℝ) : ℂ) := by
    funext z; simp only [coord19, xE_eq]
  rw [hfun]
  exact h1.sub (hasFDerivAt_wv (l ν) φ y hφ)

theorem pdx_coord19 (l : Fin 4 → ℂ) (φ : ℝ → ℝ) (y : Pt) (hφ : DifferentiableAt ℝ φ (y 0 - y 3)) (ν μ : Fin 4) :
    pdx (fun z => coord19 l φ z ν) μ y = jac19 l ((deriv φ (y 0 - y 3) : ℝ) : ℂ) ν μ := by
  have hd := (hasFDerivAt_coord19 l φ y hφ ν).fderiv
  simp only [pdx, pdc, hd, _root_.sub_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, ContinuousLinearMap.proj_apply, projU_single, smul_eq_mul]
  fin_cases ν <;> fin_cases μ <;> simp [jv, cr, jac19, delta, cw, mul_add, Complex.I_mul_I]
  all_goals ring

theorem jac19_ds (l dx : Fin 4 → ℂ) (p : ℂ) :
    -∑ ν, (∑ μ, jac19 l p ν μ * dx μ) ^ 2
      = -∑ ν, dx ν ^ 2 + 2 * p * (dx 0 + Complex.I * dx 3) * ∑ ν, l ν * dx ν
        - p ^ 2 * (∑ ν, l ν ^ 2) * (dx 0 + Complex.I * dx 3) ^ 2 := by
  simp [jac19, delta, cw, Fin.sum_univ_four]
  ring

theorem jac19_gram (l : Fin 4 → ℂ) (p : ℂ) :
    -((jac19 l p)ᵀ * jac19 l p) = -1 + p • gam161 l - (p ^ 2 * ∑ ν, l ν ^ 2) • Matrix.vecMulVec cw cw := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp only [Matrix.neg_apply, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
      Matrix.one_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_four, jac19, gam161,
      delta, cw, smul_eq_mul, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, if_true, if_false,
      Matrix.cons_val, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_one,
      Complex.ofReal_zero] <;>
    (ring_nf; try simp only [Complex.I_sq]; try ring)

theorem gam161_smul (e : ℂ) (l : Fin 4 → ℂ) : gam161 (e • l) = e • gam161 l := by
  ext μ ν; fin_cases μ <;> fin_cases ν <;> simp [gam161] <;> ring

theorem jac19_first (l : Fin 4 → ℂ) (p : ℂ) (μ ν : Fin 4) :
    HasDerivAt (fun ε : ℝ => (-((jac19 ((ε : ℂ) • l) p)ᵀ * jac19 ((ε : ℂ) • l) p)) μ ν) (p * gam161 l μ ν) 0 := by
  have hfun : (fun ε : ℝ => (-((jac19 ((ε : ℂ) • l) p)ᵀ * jac19 ((ε : ℂ) • l) p)) μ ν)
      = fun ε : ℝ => -(1 : Matrix (Fin 4) (Fin 4) ℂ) μ ν + (ε : ℂ) * (p * gam161 l μ ν)
          - (ε : ℂ) ^ 2 * (p ^ 2 * (∑ i, l i ^ 2) * Matrix.vecMulVec cw cw μ ν) := by
    funext ε
    rw [jac19_gram, gam161_smul]
    have hsq : ∑ i, ((ε : ℂ) • l) i ^ 2 = (ε : ℂ) ^ 2 * ∑ i, l i ^ 2 := by
      simp [Fin.sum_univ_four]; ring
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, hsq, smul_eq_mul]
    ring
  rw [hfun]
  have hof : HasDerivAt (fun x : ℝ => (x : ℂ)) 1 0 := by simpa using (hasDerivAt_id (0 : ℝ)).ofReal_comp
  have h := ((hasDerivAt_const (0 : ℝ) (-(1 : Matrix (Fin 4) (Fin 4) ℂ) μ ν)).add
    (hof.mul_const (p * gam161 l μ ν))).sub
    ((hof.pow 2).mul_const (p ^ 2 * (∑ i, l i ^ 2) * Matrix.vecMulVec cw cw μ ν))
  convert h using 1
  simp

theorem eq19 : Eq19 :=
  ⟨fun l φ y hφ ν μ => pdx_coord19 l φ y hφ ν μ, jac19_ds, jac19_gram, jac19_first⟩

/-! ## (20), (21) -/

theorem prime3x_gam (l : Fin 4 → ℂ) (p : ℂ) : prime3x (p • gam161 l) = p • gp20 l := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;> simp [prime3x, gam161, gp20, delta, Fin.sum_univ_four] <;> ring

theorem eq20 : Eq20 := by
  refine ⟨prime3x_gam, fun l => ?_⟩
  have h1 : prime3x (gam161 l) = gp20 l := by simpa using prime3x_gam l 1
  rw [h1]
  constructor
  · intro h
    have e := congrFun (congrFun h 3) 0
    simp [gp20lit, gp20] at e
    exact e.symm
  · intro h
    ext μ ν
    fin_cases μ <;> fin_cases ν <;> simp [gp20lit, gp20, h]

theorem gp20_scheme (l : Fin 4 → ℂ) :
    gp20 l = scheme17 (l 0 - Complex.I * l 3) (l 1) (l 2) (-l 0 - Complex.I * l 3) := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;> simp [gp20, scheme17] <;> ring_nf <;> simp [Complex.I_sq]

theorem scheme17_inj {a b c d a' b' c' d' : ℂ} (h : scheme17 a b c d = scheme17 a' b' c' d') :
    a = a' ∧ b = b' ∧ c = c' ∧ d = d' := by
  have e1 := congrFun (congrFun h 0) 0
  have e2 := congrFun (congrFun h 0) 1
  have e3 := congrFun (congrFun h 0) 2
  have e4 := congrFun (congrFun h 1) 1
  simp [scheme17] at e1 e2 e3 e4
  exact ⟨e1, e2, e3, e4⟩

theorem gp20_exists_unique (a b c d : ℂ) : ∃! l : Fin 4 → ℂ, gp20 l = scheme17 a b c d := by
  refine ⟨![(a - d) / 2, b, c, Complex.I * (a + d) / 2], ?_, fun l hl => ?_⟩
  · beta_reduce
    rw [gp20_scheme]
    congr 1
    · simp; linear_combination (-(a + d) / 2) * Complex.I_sq
    · simp; linear_combination (-(a + d) / 2) * Complex.I_sq
  · beta_reduce at hl
    rw [gp20_scheme] at hl
    obtain ⟨h1, h2, h3, h4⟩ := scheme17_inj hl
    funext i
    fin_cases i
    · simp; linear_combination (1 / 2) * h1 - (1 / 2) * h4
    · simpa using h2
    · simpa using h3
    · simp; linear_combination (Complex.I / 2) * h1 + (Complex.I / 2) * h4 + l 3 * Complex.I_sq

theorem eq21 : Eq21 := by
  refine ⟨gp20_scheme, gp20_exists_unique, fun l φ f hφ z => ?_, fun α hs h15 h11 h12 => ?_⟩
  · rw [prime3x_gam, gp20_scheme, (hφ _).deriv]
    ext μ ν
    simp [wave14, mul_comm]
  · have h := (eq17.1 α hs h15).mp ⟨h11, h12⟩
    obtain ⟨l, hl, -⟩ := gp20_exists_unique (α 0 0) (α 0 1) (α 0 2) (α 1 1)
    exact ⟨l, h.trans hl.symm⟩

/-! ## The two types of p. 161 -/

theorem wave14_eq_smul (α : Matrix (Fin 4) (Fin 4) ℂ) (f : ℝ → ℝ) (z : Pt) :
    wave14 α f z = ((f (z 0 - z 3) : ℝ) : ℂ) • α := by
  ext μ ν; simp [wave14, mul_comm]

theorem sqrt2_sq_C : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem sqrt2_sq_R : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem rot45_orth : rot45ᵀ * rot45 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rot45, Matrix.mul_apply, Fin.sum_univ_four] <;>
    ring_nf <;> simp

theorem rot45_aProper (a : ℂ) :
    (rot45.map Complex.ofRealHom)ᵀ * aProper a 0 * rot45.map Complex.ofRealHom = aProper 0 (-a) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rot45, aProper, Matrix.mul_apply, Fin.sum_univ_four] <;> ring_nf <;> simp [sqrt2_sq_C] <;> ring

theorem rot45_wave (α : Matrix (Fin 4) (Fin 4) ℂ) (f : ℝ → ℝ) (z : Pt) :
    (rot45.map Complex.ofRealHom)ᵀ * wave14 α f (rot45 *ᵥ z) * rot45.map Complex.ofRealHom
      = wave14 ((rot45.map Complex.ofRealHom)ᵀ * α * rot45.map Complex.ofRealHom) f z := by
  have h0 : (rot45 *ᵥ z) 0 = z 0 := by simp [rot45, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  have h3 : (rot45 *ᵥ z) 3 = z 3 := by simp [rot45, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
  rw [wave14_eq_smul, wave14_eq_smul, h0, h3, Matrix.mul_smul, Matrix.smul_mul]

theorem eqTypes161 : EqTypes161 := by
  refine ⟨fun α hs h15 => ⟨?_, fun κ f y _ hf μ σ => ?_⟩, fun G => ⟨?_, ?_⟩,
    ⟨rot45_orth, rot45_aProper, rot45_wave, fun a => ?_⟩, fun a b => ⟨fun μ ν h => ?_, ?_, fun hab => ?_⟩⟩
  · conv_lhs => rw [eq_mat6 hs h15]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [mat6, scheme17, aProper] <;> ring
  · rw [t9x_wave_eq κ α hs h15 f y hf,
      t9x_wave_eq κ _ (aProper_symm _ _) (aProper_15 _ _) f y hf]
    simp [brk16, aProper]
  · simp [prime3x, delta]
  · simp [prime3x, delta]
  · simp [brk16, aProper]
  · fin_cases μ <;> fin_cases ν <;> simp_all [aProper]
  · simp [aProper]
  · by_cases hb : b = 0
    · have ha : a ≠ 0 := by rintro rfl; exact hab (by rw [hb])
      refine ⟨![0, Real.sqrt 2 / 2, Real.sqrt 2 / 2, 0], ![0, Real.sqrt 2 / 2, -(Real.sqrt 2 / 2), 0],
        by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_⟩
      · simp [Fin.sum_univ_four]
      · simp [Fin.sum_univ_four]; ring_nf; rw [sqrt2_sq_R]; norm_num
      · simp [Fin.sum_univ_four]; ring_nf; rw [sqrt2_sq_R]; norm_num
      · simp [Fin.sum_univ_four, aProper, hb]
        ring_nf
        exact ha
    · refine ⟨![0, 1, 0, 0], ![0, 0, 1, 0], by simp, by simp, by simp, by simp, by simp [Fin.sum_univ_four],
        by simp [Fin.sum_univ_four], by simp [Fin.sum_univ_four], ?_⟩
      simp [Fin.sum_univ_four, aProper]
      exact hb

/-! ## Further lemmas -/

/-- f(x₁ + ix₄) = f(x₁ − t) travels along the positive x₁-axis with the speed of light: the wave (14) is the same at z
and at z moved by s along x₁ and by s in t. -/
theorem wave14_travel (α : Matrix (Fin 4) (Fin 4) ℂ) (f : ℝ → ℝ) (z : Pt) (s : ℝ) :
    wave14 α f (z + s • (Pi.single 0 1 + Pi.single 3 1)) = wave14 α f z := by
  have h : (z + s • (Pi.single 0 1 + Pi.single 3 1 : Pt)) 0 - (z + s • (Pi.single 0 1 + Pi.single 3 1 : Pt)) 3
      = z 0 - z 3 := by
    simp
  ext μ ν
  simp only [wave14, Matrix.of_apply, h]

/-- f′ ≠ 0 is needed in `Eq15` (i): for a constant f the left side of (5) vanishes for every α, with (15) or without it
(here α = 1, for which α₁₁ + iα₁₄ = 1). -/
theorem eq15_needs_fderiv : ∃ (α : Matrix (Fin 4) (Fin 4) ℂ) (f : ℝ → ℝ) (y : Pt),
    (∀ μ : Fin 4, div5x (wave14 α f) μ y = 0) ∧ ¬ ∀ μ : Fin 4, α μ 0 + Complex.I * α μ 3 = 0 := by
  refine ⟨1, fun _ => 0, 0, fun μ => ?_, fun h => ?_⟩
  · rw [div5_wave 1 _ 0 (differentiableAt_const _) μ]
    simp
  · have := h 0
    simp at this

/-- The array with α₂₃ = 1 and every other entry 0. -/
noncomputable def a23 : Matrix (Fin 4) (Fin 4) ℂ := Matrix.of fun i j => if i = 1 ∧ j = 2 then 1 else 0

/-- The symmetry of α is needed in `Eq16` (i): `a23` satisfies (15), is not symmetric, has the bracket of (16) equal to
1, and for f(s) = s its t₄₁/i is 1/4ϰ, where `Eq16` (i) would give 1/2ϰ. -/
theorem eq16_needs_symm (κ : ℝ) (hκ : κ ≠ 0) (y : Pt) :
    (∀ μ : Fin 4, a23 μ 0 + Complex.I * a23 μ 3 = 0) ∧ a23ᵀ ≠ a23 ∧ brk16 a23 = 1
    ∧ t9x (wave14 a23 id) κ 3 0 y / Complex.I = 1 / (4 * (κ : ℂ)) := by
  have hκ' : (κ : ℂ) ≠ 0 := by exact_mod_cast hκ
  refine ⟨fun μ => by fin_cases μ <;> simp [a23], fun h => ?_, by simp [brk16, a23], ?_⟩
  · have := congrFun (congrFun h 1) 2
    simp [a23] at this
  · have hK : Kq a23 = 1 := by
      rw [Kq]; simp only [Fin.sum_univ_four]; simp [a23]
    rw [t9x_wave a23 id κ y differentiableAt_id, deriv_id, hK]
    simp [cw]
    field_simp
    rw [Complex.I_sq]; norm_num

/-- Over ℂ, `Eq21` (iv) does not reach every wave that carries no energy: `aProper 1 i` is symmetric, satisfies (15) and
has every t_μσ = 0 (`EqSix160` (v)), but it is no array (20). -/
theorem energyFree_not_gp20 (l : Fin 4 → ℂ) : gp20 l ≠ aProper 1 Complex.I := by
  intro h
  have e1 := congrFun (congrFun h 1) 1
  have e2 := congrFun (congrFun h 2) 2
  simp [gp20, aProper] at e1 e2
  rw [e1] at e2
  norm_num at e2

/-- For real α₂₂, α₃₃, α₂₃, ϰ ≠ 0 and f′ ≠ 0, a symmetric α with (15) carries no energy (every t_μσ of (9) is 0) exactly
when α₂₂ = α₃₃ and α₂₃ = 0, and then it is an array (20): in this case `Eq21` (iv) reaches every wave that carries no
energy. -/
theorem energyFree_real (κ : ℝ) (hκ : κ ≠ 0) (α : Matrix (Fin 4) (Fin 4) ℂ) (hs : αᵀ = α)
    (h15 : ∀ μ : Fin 4, α μ 0 + Complex.I * α μ 3 = 0) (h11 : (α 1 1).im = 0) (h22 : (α 2 2).im = 0)
    (h12 : (α 1 2).im = 0) (f : ℝ → ℝ) (y : Pt) (hf : DifferentiableAt ℝ f (y 0 - y 3))
    (hne : deriv f (y 0 - y 3) ≠ 0) :
    ((∀ μ σ : Fin 4, t9x (wave14 α f) κ μ σ y = 0) ↔ α 1 1 = α 2 2 ∧ α 1 2 = 0)
    ∧ ((∀ μ σ : Fin 4, t9x (wave14 α f) κ μ σ y = 0) → ∃ l : Fin 4 → ℂ, α = gp20 l) := by
  have key : (∀ μ σ : Fin 4, t9x (wave14 α f) κ μ σ y = 0) ↔ α 1 1 = α 2 2 ∧ α 1 2 = 0 := by
    constructor
    · intro h
      obtain ⟨e1, e2⟩ := eqSix160.2.2.2.1 κ α hκ hs h15 h11 h22 h12 f y hf hne (h 3 0)
      exact ⟨sub_eq_zero.mp e1, e2⟩
    · rintro ⟨e1, e2⟩
      exact eqSix160.2.2.1 κ α hκ hs h15 (sub_eq_zero.mpr e1) e2 f y hf
  refine ⟨key, fun h => ?_⟩
  obtain ⟨e1, e2⟩ := key.mp h
  exact eq21.2.2.2 α hs h15 e1 e2

/-- "Dichte des Energiestromes, des Impulses und der Energie sind durch (16) gegeben": for symmetric α with (15), ϰ ≠ 0
and f differentiable at x₁ − t, the momentum density t₁₄/i, the energy density −t₄₄ and t₁₁ all equal the energy flux
t₄₁/i of (16), and every t_μσ with an index 2 or 3 is 0: the relations of a plane wave moving along x₁ with the speed of
light. -/
theorem flux_momentum_energy (κ : ℝ) (hκ : κ ≠ 0) (α : Matrix (Fin 4) (Fin 4) ℂ) (hs : αᵀ = α)
    (h15 : ∀ μ : Fin 4, α μ 0 + Complex.I * α μ 3 = 0) (f : ℝ → ℝ) (y : Pt) (hf : DifferentiableAt ℝ f (y 0 - y 3)) :
    t9x (wave14 α f) κ 0 3 y / Complex.I = t9x (wave14 α f) κ 3 0 y / Complex.I
    ∧ -t9x (wave14 α f) κ 3 3 y = t9x (wave14 α f) κ 3 0 y / Complex.I
    ∧ t9x (wave14 α f) κ 0 0 y = t9x (wave14 α f) κ 3 0 y / Complex.I
    ∧ ∀ μ σ : Fin 4, (μ = 1 ∨ μ = 2 ∨ σ = 1 ∨ σ = 2) → t9x (wave14 α f) κ μ σ y = 0 := by
  have h2 := ((eq16.1 κ hκ α hs h15 f y).1 hf).2.1
  have hI : Complex.I ≠ 0 := Complex.I_ne_zero
  refine ⟨?_, ?_, ?_, fun μ σ h => ?_⟩
  · rw [h2 0 3]; simp [cw]
    linear_combination (t9x (wave14 α f) κ 3 0 y * Complex.I) * Complex.I_sq
  · rw [h2 3 3]; simp [cw]
  · rw [h2 0 0]; simp [cw]
  · rw [h2 μ σ]
    rcases h with rfl | rfl | rfl | rfl <;> simp [cw]

/-- For ϰ > 0 and real α₂₂, α₃₃, α₂₃ (α symmetric with (15)), the energy density −t₄₄ = t₄₁/i is a real number ≥ 0. -/
theorem energy_nonneg (κ : ℝ) (hκ : 0 < κ) (α : Matrix (Fin 4) (Fin 4) ℂ) (hs : αᵀ = α)
    (h15 : ∀ μ : Fin 4, α μ 0 + Complex.I * α μ 3 = 0) (h11 : (α 1 1).im = 0) (h22 : (α 2 2).im = 0)
    (h12 : (α 1 2).im = 0) (f : ℝ → ℝ) (y : Pt) (hf : DifferentiableAt ℝ f (y 0 - y 3)) :
    (-t9x (wave14 α f) κ 3 3 y).im = 0 ∧ 0 ≤ (-t9x (wave14 α f) κ 3 3 y).re := by
  obtain ⟨a, ha⟩ : ∃ a : ℝ, α 1 1 = a := ⟨(α 1 1).re, Complex.ext (by simp) (by simp [h11])⟩
  obtain ⟨b, hb⟩ : ∃ b : ℝ, α 2 2 = b := ⟨(α 2 2).re, Complex.ext (by simp) (by simp [h22])⟩
  obtain ⟨c, hc⟩ : ∃ c : ℝ, α 1 2 = c := ⟨(α 1 2).re, Complex.ext (by simp) (by simp [h12])⟩
  have h1 := (flux_momentum_energy κ hκ.ne' α hs h15 f y hf).2.1
  rw [h1, t41_wave κ hκ.ne' α hs h15 f y hf, brk16, ha, hb, hc]
  have : 1 / (2 * (κ : ℂ)) * ((deriv f (y 0 - y 3) : ℝ) : ℂ) ^ 2 * ((((a : ℂ) - b) / 2) ^ 2 + (c : ℂ) ^ 2)
      = ((1 / (2 * κ) * deriv f (y 0 - y 3) ^ 2 * (((a - b) / 2) ^ 2 + c ^ 2) : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.ofReal_im, Complex.ofReal_re]
  exact ⟨rfl, by positivity⟩

/-- The rotation about the x₁-axis with cosine c and sine s, x = Λx′. -/
noncomputable def rotCS (c s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1, 0, 0, 0;
     0, c, -s, 0;
     0, s, c, 0;
     0, 0, 0, 1]

/-- Λᵀ `aProper a b` Λ for the rotation with cosine c and sine s: the pair (a, b) turns by the double angle. -/
theorem rotCS_aProper (c s : ℝ) (a b : ℂ) :
    ((rotCS c s).map Complex.ofRealHom)ᵀ * aProper a b * (rotCS c s).map Complex.ofRealHom
      = aProper (a * ((c : ℂ) ^ 2 - (s : ℂ) ^ 2) + b * (2 * c * s))
          (-a * (2 * c * s) + b * ((c : ℂ) ^ 2 - (s : ℂ) ^ 2)) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotCS, aProper, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

theorem brk16_aProper (a b : ℂ) : brk16 (aProper a b) = a ^ 2 + b ^ 2 := by
  simp [brk16, aProper]

/-- The rotation by θ about the x₁-axis. -/
noncomputable def rotθ (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ := rotCS (Real.cos θ) (Real.sin θ)

theorem rotθ_pi_div_four : rotθ (Real.pi / 4) = rot45 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotθ, rotCS, rot45, Real.cos_pi_div_four, Real.sin_pi_div_four]

theorem rotθ_orth (θ : ℝ) : (rotθ θ)ᵀ * rotθ θ = 1 := by
  have h := Real.sin_sq_add_cos_sq θ
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotθ, rotCS, Matrix.mul_apply, Fin.sum_univ_four] <;>
    nlinarith [h]

/-- "Diese beiden Typen unterscheiden sich nicht dem Wesen, sondern nur der Orientierung nach voneinander", at every
angle: the rotation by θ about the direction of propagation carries `aProper a b` into `aProper (a cos 2θ + b sin 2θ)
(−a sin 2θ + b cos 2θ)`, so the pair ((α₂₂ − α₃₃)/2, α₂₃) turns by 2θ (period π: the wave is of spin two), θ = 45° gives
`EqTypes161` (iii), and the bracket of (16) is the same in every orientation. -/
theorem rotθ_aProper (θ : ℝ) (a b : ℂ) :
    ((rotθ θ).map Complex.ofRealHom)ᵀ * aProper a b * (rotθ θ).map Complex.ofRealHom
      = aProper (a * Real.cos (2 * θ) + b * Real.sin (2 * θ)) (-a * Real.sin (2 * θ) + b * Real.cos (2 * θ))
    ∧ brk16 (aProper (a * Real.cos (2 * θ) + b * Real.sin (2 * θ)) (-a * Real.sin (2 * θ) + b * Real.cos (2 * θ)))
      = brk16 (aProper a b) := by
  have hc : ((Real.cos (2 * θ) : ℝ) : ℂ) = (Real.cos θ : ℂ) ^ 2 - (Real.sin θ : ℂ) ^ 2 := by
    have h1 := Real.cos_two_mul θ
    have h2 := Real.sin_sq_add_cos_sq θ
    have : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := by linear_combination h1 + h2
    rw [this]; push_cast; ring
  have hs : ((Real.sin (2 * θ) : ℝ) : ℂ) = 2 * (Real.cos θ : ℂ) * (Real.sin θ : ℂ) := by
    rw [Real.sin_two_mul]; push_cast; ring
  have hsc : (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 = 1 := by
    rw [← Complex.ofReal_pow, ← Complex.ofReal_pow, ← Complex.ofReal_add, Real.sin_sq_add_cos_sq]; simp
  refine ⟨?_, ?_⟩
  · rw [hc, hs, rotθ, rotCS_aProper]
  · rw [brk16_aProper, brk16_aProper, hc, hs]
    linear_combination ((a ^ 2 + b ^ 2) * ((Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 + 1)) * hsc

/-! ### Further lemmas, continued -/

/-- Whether (19) is a change of coordinates: J − 1 = −φ′ λ cᵀ has rank one, so by the matrix determinant lemma det J = 1
− φ′(λ₁ + iλ₄). -/
theorem det_jac19 (l : Fin 4 → ℂ) (p : ℂ) : (jac19 l p).det = 1 - p * (l 0 + Complex.I * l 3) := by
  have h : jac19 l p = 1 + replicateCol Unit (fun ν => -(l ν * p)) * replicateRow Unit cw := by
    rw [← vecMulVec_eq Unit]
    ext ν μ
    fin_cases ν <;> fin_cases μ <;> simp [jac19, delta, vecMulVec, cw] <;> ring
  rw [h, det_one_add_replicateCol_mul_replicateRow]
  simp [cw, dotProduct, Fin.sum_univ_four]
  ring

/-- The example: λ = (1, 0, 0, 0) with φ(s) = s (φ′ = 1) gives x′₁ = t, and det J = 0: for finite λ, (19) is not always
a change of coordinates. -/
theorem jac19_singular : (jac19 ![1, 0, 0, 0] 1).det = 0 := by
  rw [det_jac19]; simp

/-- Along ελ, as `Eq19` (iv) reads "unendlich kleine Konstanten", det J ≠ 0 for every ε near 0: the condition (19)
needs at a point to be a change of coordinates there. -/
theorem jac19_det_eventually (l : Fin 4 → ℂ) (p : ℂ) :
    ∀ᶠ (ε : ℝ) in 𝓝 0, (jac19 ((ε : ℂ) • l) p).det ≠ 0 := by
  have hc : Continuous (fun ε : ℝ => (jac19 ((ε : ℂ) • l) p).det) := by
    simp only [det_jac19, Pi.smul_apply, smul_eq_mul]
    fun_prop
  have h0 : (jac19 (((0 : ℝ) : ℂ) • l) p).det ≠ 0 := by rw [det_jac19]; simp
  exact hc.continuousAt.eventually_ne h0

/-- c cᵀ is the array (17) with α = 1, β = γ = δ = 0. -/
theorem vecMulVec_cw : Matrix.vecMulVec cw cw = scheme17 1 0 0 0 := by
  ext μ ν
  fin_cases μ <;> fin_cases ν <;> simp [vecMulVec, cw, scheme17]

/-- `Eq21` (iii) beyond the first-order γ: the exact γ of (19), g + δ with g = −JᵀJ, put through (3), is again an array
(17), at every order in λ: its second-degree part −φ′²(Σλ²) c cᵀ is (17) with α = −φ′²Σλ², and it is traceless, so (3)
leaves it as it is. Unprinted. -/
theorem prime3x_exact19 (l : Fin 4 → ℂ) (p : ℂ) :
    prime3x (-((jac19 l p)ᵀ * jac19 l p) + 1)
      = scheme17 (p * (l 0 - Complex.I * l 3) - p ^ 2 * ∑ ν, l ν ^ 2) (p * l 1) (p * l 2)
          (p * (-l 0 - Complex.I * l 3)) := by
  rw [jac19_gram, vecMulVec_cw]
  ext μ ν
  fin_cases μ <;> fin_cases ν <;>
    simp [prime3x, gam161, scheme17, delta, Fin.sum_univ_four] <;>
    (ring_nf; try simp only [Complex.I_sq]; try ring)

/-- `Eq21` (iii) assumes φ′ = f, which costs nothing: every continuous f has a primitive φ, φ(u) = ∫₀ᵘ f. -/
theorem primitive_of_continuous (f : ℝ → ℝ) (hf : Continuous f) : ∃ φ : ℝ → ℝ, ∀ s, HasDerivAt φ (f s) s :=
  ⟨fun u => ∫ x in (0 : ℝ)..u, f x, fun s => (hf.integral_hasStrictDerivAt 0 s).hasDerivAt⟩

/-- So for every continuous f there is a φ with (21), and with it `Eq21` (iii): (3) of φ′ times the γ array of p. 161
is the wave (14) with the array (17) of `Eq21` (i). -/
theorem eq21_continuous (l : Fin 4 → ℂ) (f : ℝ → ℝ) (hf : Continuous f) :
    ∃ φ : ℝ → ℝ, (∀ s, HasDerivAt φ (f s) s) ∧ ∀ z : Pt,
      prime3x (((deriv φ (z 0 - z 3) : ℝ) : ℂ) • gam161 l)
        = wave14 (scheme17 (l 0 - Complex.I * l 3) (l 1) (l 2) (-l 0 - Complex.I * l 3)) f z := by
  obtain ⟨φ, hφ⟩ := primitive_of_continuous f hf
  exact ⟨φ, hφ, eq21.2.2.1 l φ f hφ⟩

/-- The area computation: on the plane of x₂, x₃ the spatial metric −g of `aProper a b` with amplitude ε is 1 − ε (a, b;
b, −a); its determinant has no first-order term, 1 − ε²(a² + b²). -/
theorem transverse_area (ε a b : ℝ) :
    !![1 - ε * a, -(ε * b); -(ε * b), 1 + ε * a].det = 1 - ε ^ 2 * (a ^ 2 + b ^ 2) := by
  simp [Matrix.det_fin_two]; ring

end Einstein1918.Gravitationswellen
